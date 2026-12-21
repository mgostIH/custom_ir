use std::collections::{BTreeSet, HashSet};

use arch_common::Lifted;
use ir_core::{ast::*, provenance::{Address, ExitRole}};

use crate::view::address_operands;

pub(super) struct Dispatch {
    pub origin: BlockId,
    /// The original terminator had a computed operand before guards rewrote it.
    pub computed: bool,
    pub attempted: BTreeSet<Address>,
    pub project_entries: BTreeSet<Address>,
    pub accepted: BTreeSet<Address>,
    pub last_guard: Option<BlockId>,
    pub sat_proved: bool,
}

impl Dispatch {
    pub(super) fn new(origin: BlockId, computed: bool) -> Self {
        Self { origin, computed, attempted: BTreeSet::new(), project_entries: BTreeSet::new(),
            accepted: BTreeSet::new(), sat_proved: false, last_guard: None }
    }

    pub(super) fn under_target_limit(&self, target: Address, limit: usize) -> bool {
        self.attempted.len() + self.project_entries.len() < limit
            || self.attempted.contains(&target) || self.project_entries.contains(&target)
    }
}

/// The two blocks introduced by a comparison and its taken constant exit.
pub(super) const GUARD_BLOCKS: usize = 2;

pub(super) struct ValueIds {
    used: HashSet<ValueId>,
    next: u64,
}

impl ValueIds {
    pub(super) fn new(f: &Function) -> Self {
        let used = f.params.iter().chain(f.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|p| p.id).collect();
        Self { used, next: 0 }
    }

    fn bit(&mut self, insts: &mut Vec<Inst>, op: Binary, lhs: Operand, rhs: Operand) -> Result<Operand, String> {
        let id = loop {
            let id = ValueId(u32::try_from(self.next).map_err(|_| "SSA identifier space exhausted")?);
            self.next += 1;
            if !self.used.contains(&id) { break id; }
        };
        insts.push(Inst {
            results: vec![Binding { id, width: Width::B1 }],
            op: Op::Binary(op),
            args: vec![lhs, rhs],
        });
        Ok(Operand::Value(id))
    }
}

/// Compare the complete machine address, including its decode context. The
/// original transfer remains the failure edge unless it is proven unreachable.
pub(super) fn guard(
    unit: &mut Lifted,
    exit: BlockId,
    target: Address,
    width: Width,
    ids: &mut ValueIds,
) -> Result<BlockId, String> {
    let blocks = &mut unit.function.blocks;
    let yes = BlockId(u32::try_from(blocks.len()).map_err(|_| "too many window blocks")?);
    let no = BlockId(yes.0.checked_add(1).ok_or("too many window blocks")?);
    let b = &mut blocks[exit.0 as usize];
    let Term::IndirectJump { context, target: original } = &b.term else {
        return Err("dispatch source is no longer an indirect transfer".into());
    };
    let (ctx, dst) = address_operands(width, target);
    let ctx_match = ids.bit(&mut b.insts, Binary::Eq, context.clone(), ctx.clone())?;
    let pc_match = ids.bit(&mut b.insts, Binary::Eq, original.clone(), dst.clone())?;
    let cond = ids.bit(&mut b.insts, Binary::And, ctx_match, pc_match)?;
    let residual = std::mem::replace(&mut b.term, Term::BranchIf {
        cond,
        yes: Edge { block: yes, args: vec![] },
        no: Edge { block: no, args: vec![] },
    });
    blocks.push(Block { params: vec![], insts: vec![], term: Term::IndirectJump { context: ctx, target: dst } });
    blocks.push(Block { params: vec![], insts: vec![], term: residual });
    for arm in [yes, no] {
        unit.provenance.derive_exit(exit, arm, Some(ExitRole::Dispatch(arm)));
    }
    Ok(no)
}

pub(super) fn close(unit: &mut Lifted, guard: BlockId) -> Result<(), String> {
    let term = &mut unit.function.blocks[guard.0 as usize].term;
    let Term::BranchIf { yes, .. } = term else {
        return Err("missing final dispatch guard".into());
    };
    *term = Term::Jump(yes.clone());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intermediate_dispatch_guard_is_not_a_selected_jump_after_cleanup() -> Result<(), String> {
        let entry = Address { context: ContextId(0), pc: 0x1000 };
        let f = ir_core::text::parse("fn @dispatch(%target: bv32) -> () {
            entry: indirect_jump 0:bv32, %target
        }")?;
        let mut ids = ValueIds::new(&f);
        let mut unit = Lifted::new(f, Default::default(), 4);
        unit.bind_origins(entry);
        let first = BlockId(0);
        let middle = guard(&mut unit, first, Address { pc: 0x2000, ..entry }, Width::B32, &mut ids)?;
        let residual = guard(&mut unit, middle, Address { pc: 0x3000, ..entry }, Width::B32, &mut ids)?;
        let original = unit.provenance.transfer(first).ok_or("missing initial dispatch")?;
        let last = unit.provenance.transfer(residual).ok_or("missing residual jump")?;
        let skipped = unit.provenance.transfer(middle).ok_or("missing intermediate guard")?;
        assert_eq!(original.machine, skipped.machine);
        assert_eq!(original.machine, last.machine);
        let selected = [original, last];
        let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
        let output = ir_passes::cleanup_with_sources(input)?.transformed.body;
        let live: Vec<_> = output.function().blocks.iter().enumerate()
            .filter_map(|(i, _)| output.provenance().transfer(BlockId(i as u32))).collect();
        assert!(live.contains(&skipped));
        assert_eq!(live.iter().filter(|t| selected.contains(t)).count(), 2);
        assert!(!selected.contains(&skipped));
        Ok(())
    }
}
