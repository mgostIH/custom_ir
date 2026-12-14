//! Local, fixed-displacement memory witnesses. A route is recorded only when
//! the whole control prefix is a single chain of supported argument tests.
use super::*;
use crate::{FieldGuard, ParamField, MAX_FIELD_GUARDS, MAX_PARAM_FIELDS};
use ir_core::ast::{Binary, Inst, Operand, Unary};

pub(super) fn collect(f: &Function, summary: &RegionEffects, entry: Address, abi: &Abi<'_>, inputs: &[u16],
    hint: impl Fn(Site) -> Option<crate::FieldType>) -> (Vec<ParamField>, bool) {
    let mut truncated = false;
    let mut fields = Vec::new();
    let effects = &summary.effects[&entry];
    for (region, leaf) in summary.local_parameter_accesses(entry) {
        let Some((register, offset)) = leaf.field else { continue };
        if !abi.is_arg_register(RegId(register)) || inputs.binary_search(&register).is_err() { continue; }
        if fields.len() == MAX_PARAM_FIELDS { truncated = true; break; }
        let site = Site::Inst(BlockId(leaf.site.0), leaf.site.1 as usize);
        fields.push(ParamField { site: leaf.site, register, offset, arithmetic: region.arithmetic, width: leaf.width.bits(),
            write: leaf.write, source: leaf.source.map(Into::into), type_hint: hint(site),
            guarded: effects.guarded_sites.contains(&site), guards: Vec::new() });
    }
    fields.sort_unstable();
    fields.dedup();
    if fields.is_empty() || !f.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. })) { return (fields, truncated); }
    let mut parents = vec![None; f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        for edge in b.term.edges() {
            let parent = &mut parents[edge.block.0 as usize];
            *parent = Some(if parent.is_some() { usize::MAX } else { i });
        }
    }
    if parents[0].is_some() { return (fields, truncated); }
    let mut budget = 32_768usize;
    for group in fields.chunk_by_mut(|a, b| a.site.0 == b.site.0) {
        if budget == 0 { break; }
        let Some(guards) = route(f, &parents, group[0].site.0 as usize, &mut budget) else { continue };
        if guards.is_empty() || guards.iter().any(|g| !abi.is_arg_register(RegId(g.register))
            || inputs.binary_search(&g.register).is_err()) { continue; }
        for field in group {
            if guards.iter().all(|g| g.register != field.register) { field.guards.clone_from(&guards); }
        }
    }
    (fields, truncated)
}

fn route(f: &Function, parents: &[Option<usize>], mut child: usize, budget: &mut usize) -> Option<Vec<FieldGuard>> {
    let mut guards = Vec::new();
    while child != 0 {
        *budget = budget.checked_sub(1)?;
        let parent = parents[child]?;
        let b = f.blocks.get(parent)?;
        match &b.term {
            Term::Jump(_) => {}
            Term::BranchIf { cond, yes, .. } if guards.len() < MAX_FIELD_GUARDS => {
                let mut slice = Slice { f, parents, block: parent, end: b.insts.len(), budget };
                guards.push(slice.condition(cond, yes.block.0 as usize == child)?);
            }
            Term::BranchIf { .. } | Term::Call { .. } | Term::IndirectJump { .. }
            | Term::Return(_) | Term::TrapExit(_) => return None,
        }
        child = parent;
    }
    guards.reverse();
    Some(guards)
}

/// Trace an unsigned index only through operations which cannot increase it.
/// A re-entered entry, join or clobbered lane has no such certificate.
pub(super) fn index_lane(f: &Function, block: BlockId, index: ir_core::ast::ValueId) -> Option<u16> {
    let mut parents = vec![None; f.blocks.len()];
    for (i,b) in f.blocks.iter().enumerate() {
        for e in b.term.edges() {
            let p = &mut parents[e.block.0 as usize];
            *p = Some(if p.is_some() { usize::MAX } else { i });
        }
    }
    if parents[0].is_some() { return None; }
    let mut budget = 2048;
    let mut slice = Slice { f, parents: &parents, block: block.0 as usize,
        end: f.blocks[block.0 as usize].insts.len(), budget: &mut budget };
    let root = Operand::Value(index);
    let mut arg = &root;
    loop {
        let inst = slice.definition(arg)?;
        match (&inst.op, inst.args.as_slice()) {
            (Op::ZExt(_) | Op::Trunc(_) | Op::Extract { .. }, [x])
            | (Op::Binary(Binary::And | Binary::LShr | Binary::URem), [x, Operand::Imm(_)])
            | (Op::Binary(Binary::And), [Operand::Imm(_), x]) => arg = x,
            (Op::ReadReg(reg, _), []) => {
                while slice.has_instruction()? {
                    let op = &slice.previous()?.op;
                    if matches!(op, Op::WriteReg(dst, _) if dst == reg)
                        || MemoryContract::Normal.register_effect(op) == RegisterEffect::Clobber { return None; }
                }
                return Some(reg.0);
            }
            _ => return None,
        }
    }
}

// Move strictly backwards along the same prefix. In particular a read_reg
// after a register definition is not an observation of the ABI entry lane.
struct Slice<'a, 'b> {
    f: &'a Function,
    parents: &'a [Option<usize>],
    block: usize,
    end: usize,
    budget: &'b mut usize,
}

impl<'a> Slice<'a, '_> {
    fn has_instruction(&mut self) -> Option<bool> {
        while self.end == 0 && self.block != 0 {
            *self.budget = self.budget.checked_sub(1)?;
            self.block = self.parents[self.block]?;
            let b = self.f.blocks.get(self.block)?;
            if matches!(b.term, Term::Call { .. }) { return None; }
            self.end = b.insts.len();
        }
        Some(self.end != 0)
    }

    fn previous(&mut self) -> Option<&'a Inst> {
        if !self.has_instruction()? { return None; }
        *self.budget = self.budget.checked_sub(1)?;
        self.end -= 1;
        Some(&self.f.blocks[self.block].insts[self.end])
    }

    fn definition(&mut self, arg: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = arg else { return None };
        loop {
            let inst = self.previous()?;
            if matches!(inst.results.as_slice(), [binding] if binding.id == *id) { return Some(inst); }
        }
    }

    fn condition(&mut self, mut arg: &'a Operand, mut taken: bool) -> Option<FieldGuard> {
        let block = self.block as u32;
        let (mut value, width, equal) = loop {
            let inst = self.definition(arg)?;
            match (&inst.op, inst.args.as_slice()) {
                (Op::Unary(Unary::Not), [test]) => { taken = !taken; arg = test; }
                (Op::Binary(op @ (Binary::Eq | Binary::Ne)), [x, Operand::Imm(c)] | [Operand::Imm(c), x]) => {
                    arg = x;
                    break (c.low_u64(), c.width().bits(), taken == (*op == Binary::Eq));
                }
                _ => return None,
            }
        };
        if width > 64 { return None; }
        let register = loop {
            let inst = self.definition(arg)?;
            match (&inst.op, inst.args.as_slice()) {
                (Op::Trunc(_) | Op::Extract { lo: 0, .. }, [x]) => arg = x,
                // Canonical zero flags often compare a subtraction against zero.
                (Op::Binary(Binary::Sub | Binary::Xor), [x, Operand::Imm(c)])
                    if value == 0 && c.width().bits() == width => { value = c.low_u64(); arg = x; }
                (Op::ReadReg(reg, bits), []) if bits.bits() >= width => {
                    while self.has_instruction()? {
                        let op = &self.previous()?.op;
                        if matches!(op, Op::WriteReg(dst, _) if dst == reg)
                            || MemoryContract::Normal.register_effect(op) == RegisterEffect::Clobber { return None; }
                    }
                    break reg.0;
                }
                _ => return None,
            }
        };
        Some(FieldGuard { block, register, width, equal, value })
    }
}

#[test]
fn entry_selector_does_not_cross_host_clobbers() -> Result<(), String> {
    for clobber in ["", "barrier[23]", "device_write[9, bv8] 0:bv8"] {
        let f = ir_core::text::parse(&format!("fn @dispatch() -> () {{
            entry:
              %p: bv32 = read_reg[0, bv32]
              {clobber}
              %s: bv32 = read_reg[1, bv32]
              %c: bv1 = eq %s, 7:bv32
              br_if %c, store, done
            store:
              write_mem[bv8, le, align=1] %p, 1:bv8
              ret
            done:
              ret
        }}"))?;
        let mut budget = 100;
        let guard = route(&f, &[None, Some(0), Some(0)], 1, &mut budget);
        assert_eq!(guard.is_some(), clobber.is_empty(), "{clobber}");
    }
    Ok(())
}
