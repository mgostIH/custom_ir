//! Preserve defined x86 status bits without choosing architecturally undefined ones.
use std::{collections::{BTreeMap, BTreeSet}, mem};

use arch_common::Lifted;
use arch_x86::{AF, CF, OF, PF, SF, UNDEFINED_FLAGS, ZF};
use ir_core::{ast::{Binding, Bits, Block, BlockId, Edge, Inst, Op, Operand, RegId, Term, TrapReason, ValueId, Width}, provenance::Site};

pub(super) const FLAGS: [RegId; 6] = [CF, PF, AF, ZF, SF, OF];

pub(super) fn validity(reg: RegId) -> Option<RegId> {
    FLAGS.contains(&reg).then(|| RegId(u16::MAX - reg.0))
}

fn boolean(value: bool) -> Bits { Bits::from_u64(Width::B1, u64::from(value)) }

fn fresh(next: &mut u64) -> Result<ValueId, &'static str> {
    let id = u32::try_from(*next).map_err(|_| "no fresh SSA ID for x86 status guard")?;
    *next += 1;
    Ok(ValueId(id))
}

/// The lifter exposes undefined status bits as direct extracts from a host input.
/// Replace that input only when none of its values can escape a status write.
/// An unsupported expression must not make any undefined write look valid.
fn isolated_flags(unit: &mut Lifted, next: &mut u64) -> Result<(BTreeSet<ValueId>, BTreeMap<ValueId, Operand>), &'static str> {
    const UNSUPPORTED: &str = "unsupported propagation of undefined x86 status";
    let insts = || unit.function.blocks.iter().flat_map(|b| &b.insts);
    let roots: BTreeSet<_> = insts().filter(|i| i.op == Op::ReadInput(UNDEFINED_FLAGS, Width::B16))
        .flat_map(|i| i.results.iter().map(|r| r.id)).collect();
    let mut shadows = BTreeMap::new();
    if !roots.is_empty() {
        let has_root = |arg: &Operand| matches!(arg, Operand::Value(id) if roots.contains(id));
        for inst in insts().filter(|inst| inst.args.iter().any(has_root)) {
            if !matches!((&inst.op, inst.args.as_slice()), (Op::Extract { width: Width::B1, .. }, [Operand::Value(_)])) {
                return Err(UNSUPPORTED);
            }
            for result in &inst.results { shadows.insert(result.id, Operand::Imm(boolean(false))); }
        }
        // Linked L1 may route status values through joins. Track the
        // transitive parameter uses, including cycles, before rewriting.
        let mut forwards = BTreeMap::<ValueId, Vec<ValueId>>::new();
        for edge in unit.function.blocks.iter().flat_map(|b| b.term.edges()) {
            for (arg, param) in edge.args.iter().zip(&unit.function.blocks[edge.block.0 as usize].params) {
                if has_root(arg) { return Err(UNSUPPORTED); }
                if param.width == Width::B1 && let Operand::Value(id) = arg {
                    forwards.entry(*id).or_default().push(param.id);
                }
            }
        }
        let mut pending: Vec<_> = shadows.keys().copied().collect();
        while let Some(id) = pending.pop() {
            for &param in forwards.get(&id).into_iter().flatten() {
                if let std::collections::btree_map::Entry::Vacant(slot) = shadows.entry(param) {
                    slot.insert(Operand::Value(fresh(next)?));
                    pending.push(param);
                }
            }
        }
        let has_bit = |arg: &Operand| matches!(arg, Operand::Value(id) if shadows.contains_key(id));
        for inst in insts().filter(|inst| inst.args.iter().any(has_bit)) {
            if !matches!(inst.op, Op::WriteReg(reg, Width::B1) if validity(reg).is_some()) {
                return Err(UNSUPPORTED);
            }
        }
        for block in &unit.function.blocks {
            let escapes = |arg: &Operand| has_root(arg) || has_bit(arg);
            if match &block.term {
                Term::BranchIf { cond, .. } => escapes(cond),
                Term::Return(values) => values.iter().any(escapes),
                Term::Call { context, target, .. } | Term::IndirectJump { context, target } => escapes(context) || escapes(target),
                Term::Jump(_) | Term::TrapExit(_) => false,
            } { return Err(UNSUPPORTED); }
        }
        // A joined bit is undefined only on the incoming paths which
        // actually supplied an undefined value.
        let mut slots = BTreeMap::<BlockId, Vec<usize>>::new();
        for (i, block) in unit.function.blocks.iter_mut().enumerate() {
            for n in 0..block.params.len() {
                if let Some(&Operand::Value(id)) = shadows.get(&block.params[n].id) {
                    slots.entry(BlockId(i as u32)).or_default().push(n);
                    block.params.push(Binding { id, width: Width::B1 });
                }
            }
        }
        for edge in unit.function.blocks.iter_mut().flat_map(|b| b.term.edges_mut()) {
            if let Some(indices) = slots.get(&edge.block) {
                for &n in indices { edge.args.push(status_bit_validity(&edge.args[n], &shadows)); }
            }
        }
    }
    Ok((roots, shadows))
}

fn status_bit_validity(value: &Operand, shadows: &BTreeMap<ValueId, Operand>) -> Operand {
    if let Operand::Value(id) = value && let Some(valid) = shadows.get(id) { return valid.clone(); }
    Operand::Imm(boolean(true))
}

/// A validity shadow survives calls and stop snapshots like a register. The trap
/// is unimplemented (not infeasible) for symbolic execution as well.
#[allow(clippy::wildcard_enum_match_arm, reason = "only status register operations and their named undefined input are rewritten")]
pub(super) fn guard(unit: &mut Lifted) -> Result<(), &'static str> {
    let is_status = |op: &Op| matches!(op, Op::ReadReg(reg, _) | Op::WriteReg(reg, _) if validity(*reg).is_some())
        || matches!(op, Op::ReadInput(UNDEFINED_FLAGS, Width::B16));
    if !unit.function.blocks.iter().flat_map(|b| &b.insts).any(|i| is_status(&i.op)) { return Ok(()); }
    let mut next = unit.function.params.iter().chain(unit.function.blocks.iter().flat_map(|b| {
        b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
    })).map(|r| u64::from(r.id.0) + 1).max().unwrap_or(0);
    let (roots, shadows) = isolated_flags(unit, &mut next)?;
    let mut source = mem::take(&mut unit.provenance);
    let blocks = &mut unit.function.blocks;
    for ordinal in 0..blocks.len() {
        let first = BlockId(ordinal as u32);
        let mut current = first;
        let instructions = mem::take(&mut blocks[ordinal].insts);
        let term = mem::replace(&mut blocks[ordinal].term, Term::TrapExit(TrapReason::Unimplemented));
        for (index, mut inst) in instructions.into_iter().enumerate() {
            let bundle = source.remove(&Site::Inst(first, index));
            let mut shadow_write = None;
            match inst.op {
                Op::ReadInput(UNDEFINED_FLAGS, Width::B16) if roots.contains(&inst.results[0].id) => {
                    inst.op = Op::Const(Bits::from_u64(Width::B16, 0));
                }
                Op::WriteReg(reg, Width::B1) if validity(reg).is_some() => {
                    let shadow = validity(reg).expect("status register");
                    let valid = status_bit_validity(&inst.args[0], &shadows);
                    if matches!(&valid, Operand::Imm(bits) if bits.low_u64() == 0) {
                        inst.op = Op::WriteReg(shadow, Width::B1);
                        inst.args[0] = valid;
                    } else {
                        // Fuel may expire between any two operations. Hide a
                        // joined carrier before writing it and publish its
                        // path-specific validity only after the write.
                        if matches!(valid, Operand::Value(_)) {
                            blocks[current.0 as usize].insts.push(Inst { results: Vec::new(),
                                op: Op::WriteReg(shadow, Width::B1), args: vec![Operand::Imm(boolean(false))] });
                        }
                        shadow_write = Some(Inst { results: Vec::new(), op: Op::WriteReg(shadow, Width::B1), args: vec![valid] });
                    }
                }
                Op::ReadReg(reg, Width::B1) if validity(reg).is_some() => {
                    let shadow = validity(reg).expect("status register");
                    let valid = Binding { id: fresh(&mut next)?, width: Width::B1 };
                    let after = BlockId(blocks.len() as u32);
                    let trap = BlockId(after.0 + 1);
                    let block = &mut blocks[current.0 as usize];
                    block.insts.push(Inst { results: vec![valid], op: Op::ReadReg(shadow, Width::B1), args: Vec::new() });
                    block.term = Term::BranchIf { cond: Operand::Value(valid.id), yes: Edge { block: after, args: Vec::new() },
                        no: Edge { block: trap, args: Vec::new() } };
                    for block in [current, trap] {
                        if let Some(bundle) = &bundle { unit.provenance.insert(Site::Term(block), bundle.clone()); }
                    }
                    for id in [after, trap] {
                        debug_assert_eq!(id.0 as usize, blocks.len());
                        blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::TrapExit(TrapReason::Unimplemented) });
                    }
                    current = after;
                }
                _ => ()
            }
            let body = &mut blocks[current.0 as usize];
            if let Some(bundle) = bundle { unit.provenance.insert(Site::Inst(current, body.insts.len()), bundle); }
            body.insts.push(inst);
            body.insts.extend(shadow_write);
        }
        blocks[current.0 as usize].term = term;
        if let Some(bundle) = source.remove(&Site::Term(first)) { unit.provenance.insert(Site::Term(current), bundle); }
        if let Some(call) = &mut unit.direct_call && call.block == first { call.block = current; }
        if let Some(call) = &mut unit.computed_call && call.block == first { call.block = current; }
    }
    Ok(())
}

pub(super) fn may_be_undefined(body: &ir_core::ast::Function, reg: RegId) -> bool {
    validity(reg).is_some_and(|id| body.blocks.iter().flat_map(|b| &b.insts)
        .any(|i| i.op == Op::WriteReg(id, Width::B1) && !matches!(&i.args[..], [Operand::Imm(bits)] if bits.low_u64() == 1)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maximum_ssa_id_cannot_wrap_status_bindings() -> Result<(), String> {
        let body = ir_core::text::parse("fn @status() -> () {
            entry:
              %0:bv64 = read_reg[0, bv64]
              %4294967295:bv1 = read_reg[20, bv1]
              ret
        }")?;
        ir_core::verify::verify(&body)?;
        let mut unit = Lifted::new(body, Default::default(), 0);
        assert!(guard(&mut unit).is_err());
        Ok(())
    }
}
