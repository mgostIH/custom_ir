//! Preserve defined x86 status bits without choosing architecturally undefined ones.
use std::{collections::{BTreeMap, BTreeSet}, mem, sync::Arc};

use arch_common::Lifted;
use arch_common::registers::x86::{AF, CF, OF, PF, SF, ZF};
use arch_x86::UNDEFINED_FLAGS;
use ir_core::{
    ast::{Binary, Binding, Bits, Block, BlockId, Edge, Inst, Op, Operand, RegId, Term, TrapReason, ValueId, Width},
    provenance::{Provenance, Site, SourceInst},
};

pub(super) const FLAGS: [RegId; 6] = [CF, PF, AF, ZF, SF, OF];

pub(super) fn validity(reg: RegId) -> Option<RegId> {
    FLAGS.contains(&reg).then(|| RegId(u16::MAX - reg.0))
}

pub(super) fn is_validity(reg: RegId) -> bool {
    FLAGS.contains(&RegId(u16::MAX - reg.0))
}

fn boolean(value: bool) -> Bits { Bits::from_u64(Width::B1, u64::from(value)) }

fn is_imm_bool(op: &Operand, expected: bool) -> bool {
    matches!(op, Operand::Imm(bits) if bits.width() == Width::B1 && (bits.low_u64() != 0) == expected)
}

struct Alloc {
    used: BTreeSet<ValueId>,
    next: u64,
}

impl Alloc {
    fn new(function: &ir_core::ast::Function) -> Self {
        let used: BTreeSet<ValueId> = function.params.iter().chain(function.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|r| r.id).collect();
        let next = used.last().map_or(0, |id| u64::from(id.0) + 1);
        Self { used, next }
    }

    fn fresh(&mut self) -> Result<ValueId, &'static str> {
        if let Ok(id) = u32::try_from(self.next) {
            self.next += 1;
            let value = ValueId(id);
            self.used.insert(value);
            return Ok(value);
        }
        // Sparse high IDs (e.g. %4294967295): scan from 0 for the first unused ID.
        for candidate in 0..=u32::MAX {
            let value = ValueId(candidate);
            if self.used.insert(value) {
                return Ok(value);
            }
        }
        Err("no fresh SSA ID for x86 status guard")
    }
}

struct Tracking {
    roots: BTreeSet<ValueId>,
    shadows: BTreeMap<ValueId, Operand>,
    param_slots: BTreeMap<BlockId, Vec<usize>>,
    inst_valid_id: BTreeMap<(BlockId, usize), ValueId>,
}

/// Instrument every `ReadInput(UNDEFINED_FLAGS, bv16)` root with exact per-SSA-value
/// dynamic validity (`bv1`: `1` = defined, `0` = undefined). Status register writes
/// record their operand's dynamic validity into the register's shadow; `Select` picks
/// the selected arm's validity; non-status writes, memory/trapping ops, and control
/// transfers trap dynamically if and only if an undefined value reaches them.
fn plan_tracking(unit: &mut Lifted, alloc: &mut Alloc) -> Result<Tracking, &'static str> {
    let roots: BTreeSet<_> = unit.function.blocks.iter().flat_map(|b| &b.insts)
        .filter(|i| i.op == Op::ReadInput(UNDEFINED_FLAGS, Width::B16))
        .flat_map(|i| i.results.iter().map(|r| r.id))
        .collect();
    if roots.is_empty() {
        return Ok(Tracking {
            roots,
            shadows: BTreeMap::new(),
            param_slots: BTreeMap::new(),
            inst_valid_id: BTreeMap::new(),
        });
    }

    // 1. Discover all SSA values and block parameters reachable from undefined-flag roots
    //    through total non-trapping operations and block-parameter edges.
    let mut tracked = roots.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for block in &unit.function.blocks {
            for inst in &block.insts {
                if inst.op.is_total_pure()
                    && inst.args.iter().any(|a| matches!(a, Operand::Value(id) if tracked.contains(id)))
                {
                    for res in &inst.results {
                        changed |= tracked.insert(res.id);
                    }
                }
            }
            for edge in block.term.edges() {
                for (arg, param) in edge.args.iter().zip(&unit.function.blocks[edge.block.0 as usize].params) {
                    if matches!(arg, Operand::Value(id) if tracked.contains(id)) {
                        changed |= tracked.insert(param.id);
                    }
                }
            }
        }
    }

    // 2. Identify values that are statically always undefined (`0:bv1`) so no extra
    //    instructions are emitted for straight-line extracts and constants.
    let mut const_false = roots.clone();
    changed = true;
    while changed {
        changed = false;
        for block in &unit.function.blocks {
            for inst in &block.insts {
                if !inst.op.is_total_pure() || inst.results.is_empty() || !tracked.contains(&inst.results[0].id) {
                    continue;
                }
                let is_false = |arg: &Operand| matches!(arg, Operand::Value(id) if const_false.contains(id));
                let result_false = if inst.op == Op::Select && inst.args.len() == 3 {
                    is_false(&inst.args[0]) || (is_false(&inst.args[1]) && is_false(&inst.args[2]))
                } else {
                    inst.args.iter().any(is_false)
                };
                if result_false {
                    for res in &inst.results {
                        changed |= const_false.insert(res.id);
                    }
                }
            }
        }
    }

    // 3. Pre-allocate validity operands for every tracked block parameter and non-constant
    //    tracked instruction so arbitrary block ordering remains SSA-valid.
    let mut shadows: BTreeMap<ValueId, Operand> = const_false.iter()
        .map(|&id| (id, Operand::Imm(boolean(false))))
        .collect();
    let mut param_slots = BTreeMap::<BlockId, Vec<usize>>::new();
    for (i, block) in unit.function.blocks.iter_mut().enumerate() {
        for n in 0..block.params.len() {
            if tracked.contains(&block.params[n].id) {
                let vid = alloc.fresh()?;
                shadows.insert(block.params[n].id, Operand::Value(vid));
                param_slots.entry(BlockId(i as u32)).or_default().push(n);
                block.params.push(Binding { id: vid, width: Width::B1 });
            }
        }
    }
    let mut inst_valid_id = BTreeMap::<(BlockId, usize), ValueId>::new();
    for (i, block) in unit.function.blocks.iter().enumerate() {
        for (idx, inst) in block.insts.iter().enumerate() {
            if inst.op.is_total_pure()
                && !inst.results.is_empty()
                && tracked.contains(&inst.results[0].id)
                && !const_false.contains(&inst.results[0].id)
            {
                let vid = alloc.fresh()?;
                inst_valid_id.insert((BlockId(i as u32), idx), vid);
                for res in &inst.results {
                    shadows.insert(res.id, Operand::Value(vid));
                }
            }
        }
    }

    Ok(Tracking { roots, shadows, param_slots, inst_valid_id })
}

fn status_bit_validity(value: &Operand, shadows: &BTreeMap<ValueId, Operand>) -> Operand {
    if let Operand::Value(id) = value && let Some(valid) = shadows.get(id) { return valid.clone(); }
    Operand::Imm(boolean(true))
}

fn combine_valid(
    args: &[Operand],
    shadows: &BTreeMap<ValueId, Operand>,
    out: &mut Vec<Inst>,
    alloc: &mut Alloc,
) -> Result<Option<Operand>, &'static str> {
    let mut dynamic = Vec::<ValueId>::new();
    for arg in args {
        let valid = status_bit_validity(arg, shadows);
        if is_imm_bool(&valid, false) {
            return Ok(Some(Operand::Imm(boolean(false))));
        }
        if let Operand::Value(id) = valid && !dynamic.contains(&id) {
            dynamic.push(id);
        }
    }
    let mut iter = dynamic.into_iter();
    let Some(first) = iter.next() else { return Ok(None); };
    let mut acc = Operand::Value(first);
    for next in iter {
        let id = alloc.fresh()?;
        out.push(Inst {
            results: vec![Binding { id, width: Width::B1 }],
            op: Op::Binary(Binary::And),
            args: vec![acc, Operand::Value(next)],
        });
        acc = Operand::Value(id);
    }
    Ok(Some(acc))
}

fn emit_validity_binding(
    inst: &Inst,
    target: ValueId,
    shadows: &BTreeMap<ValueId, Operand>,
    out: &mut Vec<Inst>,
    alloc: &mut Alloc,
) -> Result<(), &'static str> {
    let bind = Binding { id: target, width: Width::B1 };
    if inst.op == Op::Select && inst.args.len() == 3 {
        let vc = status_bit_validity(&inst.args[0], shadows);
        let va = status_bit_validity(&inst.args[1], shadows);
        let vb = status_bit_validity(&inst.args[2], shadows);
        if va == vb {
            let rhs = if is_imm_bool(&vc, true) { Operand::Imm(boolean(true)) } else { vc };
            out.push(Inst { results: vec![bind], op: Op::Binary(Binary::And), args: vec![va, rhs] });
        } else if is_imm_bool(&vc, true) {
            out.push(Inst { results: vec![bind], op: Op::Select, args: vec![inst.args[0].clone(), va, vb] });
        } else {
            let sel = alloc.fresh()?;
            out.push(Inst {
                results: vec![Binding { id: sel, width: Width::B1 }],
                op: Op::Select,
                args: vec![inst.args[0].clone(), va, vb],
            });
            out.push(Inst { results: vec![bind], op: Op::Binary(Binary::And), args: vec![vc, Operand::Value(sel)] });
        }
        return Ok(());
    }
    match combine_valid(&inst.args, shadows, out, alloc)? {
        Some(cond) => out.push(Inst {
            results: vec![bind],
            op: Op::Binary(Binary::And),
            args: vec![cond, Operand::Imm(boolean(true))],
        }),
        None => out.push(Inst { results: vec![bind], op: Op::Const(boolean(true)), args: Vec::new() }),
    }
    Ok(())
}

fn emit_guard(
    blocks: &mut Vec<Block>,
    provenance: &mut Provenance,
    current: BlockId,
    cond: Operand,
    bundle: &Option<Arc<[SourceInst]>>,
) -> BlockId {
    let after = BlockId(blocks.len() as u32);
    let trap = BlockId(after.0 + 1);
    blocks[current.0 as usize].term = Term::BranchIf {
        cond,
        yes: Edge { block: after, args: Vec::new() },
        no: Edge { block: trap, args: Vec::new() },
    };
    for block in [current, trap] {
        if let Some(bundle) = bundle { provenance.insert(Site::Term(block), bundle.clone()); }
    }
    for id in [after, trap] {
        debug_assert_eq!(id.0 as usize, blocks.len());
        blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::TrapExit(TrapReason::Unimplemented) });
    }
    after
}

/// A validity shadow survives calls and stop snapshots like a register. The trap
/// is unimplemented (not infeasible) for symbolic execution as well.
#[allow(clippy::wildcard_enum_match_arm, reason = "only status register operations and their named undefined input are rewritten")]
pub(super) fn guard(unit: &mut Lifted) -> Result<(), &'static str> {
    let is_status = |op: &Op| matches!(op, Op::ReadReg(reg, _) | Op::WriteReg(reg, _) if validity(*reg).is_some() || is_validity(*reg))
        || matches!(op, Op::ReadInput(UNDEFINED_FLAGS, Width::B16));
    if !unit.function.blocks.iter().flat_map(|b| &b.insts).any(|i| is_status(&i.op)) { return Ok(()); }
    let mut alloc = Alloc::new(&unit.function);
    let tracking = plan_tracking(unit, &mut alloc)?;
    let mut source = mem::take(&mut unit.provenance);
    for ordinal in 0..unit.function.blocks.len() {
        let blocks = &mut unit.function.blocks;
        let first = BlockId(ordinal as u32);
        let mut current = first;
        let instructions = mem::take(&mut blocks[ordinal].insts);
        let mut term = mem::replace(&mut blocks[ordinal].term, Term::TrapExit(TrapReason::Unimplemented));
        for (index, mut inst) in instructions.into_iter().enumerate() {
            let bundle = source.remove(&Site::Inst(first, index));
            let mut shadow_write = None;
            let mut valid_target = None;
            match inst.op {
                Op::ReadInput(UNDEFINED_FLAGS, Width::B16) if tracking.roots.contains(&inst.results[0].id) => {
                    inst.op = Op::Const(Bits::from_u64(Width::B16, 0));
                }
                Op::WriteReg(reg, Width::B1) if is_validity(reg) => {
                    // Replayed residuals can publish a more restrictive
                    // validity bit. Only a carrier write can restore it.
                    if !is_imm_bool(&inst.args[0], false) {
                        let prior = Binding { id: alloc.fresh()?, width: Width::B1 };
                        let valid = Binding { id: alloc.fresh()?, width: Width::B1 };
                        let out = &mut blocks[current.0 as usize].insts;
                        out.push(Inst { results: vec![prior], op: Op::ReadReg(reg, Width::B1), args: vec![] });
                        out.push(Inst { results: vec![valid], op: Op::Binary(Binary::And),
                            args: vec![Operand::Value(prior.id), inst.args[0].clone()] });
                        inst.args[0] = Operand::Value(valid.id);
                    }
                }
                Op::WriteReg(reg, Width::B1) if validity(reg).is_some() => {
                    let shadow = validity(reg).expect("status register");
                    let valid = status_bit_validity(&inst.args[0], &tracking.shadows);
                    if is_imm_bool(&valid, false) {
                        inst.op = Op::WriteReg(shadow, Width::B1);
                        inst.args[0] = valid;
                    } else {
                        // Fuel may expire between any two operations. Hide a
                        // dynamic carrier before writing it and publish its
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
                    let valid = Binding { id: alloc.fresh()?, width: Width::B1 };
                    blocks[current.0 as usize].insts.push(Inst {
                        results: vec![valid], op: Op::ReadReg(shadow, Width::B1), args: Vec::new(),
                    });
                    current = emit_guard(blocks, &mut unit.provenance, current, Operand::Value(valid.id), &bundle);
                }
                _ => {
                    if let Some(&vid) = tracking.inst_valid_id.get(&(first, index)) {
                        valid_target = Some(vid);
                    } else if !inst.op.is_total_pure()
                        && let Some(cond) = combine_valid(&inst.args, &tracking.shadows, &mut blocks[current.0 as usize].insts, &mut alloc)?
                    {
                        current = emit_guard(blocks, &mut unit.provenance, current, cond, &bundle);
                    }
                }
            }
            let body = &mut blocks[current.0 as usize];
            if let Some(bundle) = bundle { unit.provenance.insert(Site::Inst(current, body.insts.len()), bundle); }
            if let Some(vid) = valid_target {
                let mut valid_insts = Vec::new();
                emit_validity_binding(&inst, vid, &tracking.shadows, &mut valid_insts, &mut alloc)?;
                body.insts.push(inst);
                body.insts.extend(valid_insts);
            } else {
                body.insts.push(inst);
                body.insts.extend(shadow_write);
            }
        }
        let term_bundle = source.remove(&Site::Term(first));
        let term_args: Vec<Operand> = match &term {
            Term::BranchIf { cond, .. } => vec![cond.clone()],
            Term::Return(values) => values.clone(),
            Term::Call { context, target, .. } | Term::IndirectJump { context, target } => vec![context.clone(), target.clone()],
            Term::Jump(_) | Term::TrapExit(_) => Vec::new(),
        };
        if let Some(cond) = combine_valid(&term_args, &tracking.shadows, &mut blocks[current.0 as usize].insts, &mut alloc)? {
            current = emit_guard(blocks, &mut unit.provenance, current, cond, &term_bundle);
        }
        for edge in term.edges_mut() {
            if let Some(indices) = tracking.param_slots.get(&edge.block) {
                for &n in indices { edge.args.push(status_bit_validity(&edge.args[n], &tracking.shadows)); }
            }
        }
        blocks[current.0 as usize].term = term;
        if let Some(bundle) = term_bundle { unit.provenance.insert(Site::Term(current), bundle); }
        if current != first {
            unit.exits.remap_blocks(|id| if id == first { current } else { id });
        }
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
    fn split_status_read_preserves_the_sequential_exit() -> Result<(), String> {
        let body = ir_core::text::parse("fn @guarded() -> () {
            entry:
              %flag:bv1 = read_reg[20, bv1]
              ret
        }")?;
        let exits = arch_common::Exits::new(arch_common::Transfer::Other, [Some(BlockId(0)), None]);
        let mut unit = Lifted::new(body, Default::default(), 0).with_exits(exits);
        guard(&mut unit)?;
        let exit = (0..unit.function.blocks.len()).map(|i| BlockId(i as u32))
            .find(|&block| unit.exits.is_fallthrough(block)).expect("sequential exit");
        assert_ne!(exit, BlockId(0));
        assert!(matches!(unit.function.blocks[exit.0 as usize].term, Term::Return(_)));
        Ok(())
    }

    #[test]
    fn maximum_ssa_id_allocates_free_lower_id_without_wrapping() -> Result<(), String> {
        let body = ir_core::text::parse("fn @status() -> () {
            entry:
              %0:bv64 = read_reg[0, bv64]
              %4294967295:bv1 = read_reg[20, bv1]
              ret
        }")?;
        ir_core::verify::verify(&body)?;
        let mut unit = Lifted::new(body, Default::default(), 0);
        guard(&mut unit)?;
        ir_core::verify::verify(&unit.function)?;
        Ok(())
    }

    #[test]
    fn select_and_join_undefined_flag_preserve_defined_arms_and_remove_sentinel() -> Result<(), String> {
        let body = ir_core::text::parse("fn @shift_like(%c: bv1) -> () {
            entry:
              %u:bv16 = read_input[0, bv16]
              %b:bv1 = extract[11, bv1] %u
              %s:bv1 = select %c, 1:bv1, %b
              write_reg[22, bv1] %s
              ret
        }")?;
        ir_core::verify::verify(&body)?;
        let mut unit = Lifted::new(body, Default::default(), 0);
        guard(&mut unit)?;
        ir_core::verify::verify(&unit.function)?;
        assert!(may_be_undefined(&unit.function, OF));
        assert!(!unit.function.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| i.op == Op::ReadInput(UNDEFINED_FLAGS, Width::B16)));
        Ok(())
    }
}
