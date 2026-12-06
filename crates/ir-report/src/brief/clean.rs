//! Presentation-only liveness for flags and the PC at modeled call boundaries.
use crate::dossier::Input;
use ir_analysis::{effects::Effects, extract::destination, view::IrView};
use ir_core::{
    ast::{Block, Function, Op, RegId, Term},
    memory::{MemoryContract, RegisterEffect},
    provenance::Address,
};
use std::collections::{BTreeMap, VecDeque};

const ALL: u8 = 0b1_1111;

pub(super) fn mask(input: &Input<'_>, reg: RegId) -> u8 {
    match input.supplements.reg_names.and_then(|name| name(reg)) {
        Some("n") => 1 << 0,
        Some("z") => 1 << 1,
        Some("c") => 1 << 2,
        Some("v") => 1 << 3,
        Some("pc") => 1 << 4,
        _ => 0,
    }
}

/// Restrict the omission to the instruction suffix local to the call, never
/// crossing a read or a potentially observable operation.
pub(super) fn suffix_start(block: &Block, dead: u8) -> usize {
    let len = block.insts.len();
    if dead == 0 { return len; }
    block.insts.iter().rposition(|inst| !inst.op.is_total_pure() && !matches!(inst.op, Op::WriteReg(..)))
        .map_or(0, |previous| previous + 1)
}

#[derive(Clone, Copy)]
struct Transfer { reads: u8, kills: u8 }

impl Transfer {
    const PASS: Self = Self { reads: 0, kills: 0 };
    const OPAQUE: Self = Self { reads: ALL, kills: 0 };

    fn before(self, after: u8) -> u8 { self.reads | (after & !self.kills) }
}

fn call(input: &Input<'_>, effects: &BTreeMap<Address, Effects>, term: &Term) -> Transfer {
    // An image-matched index does not establish the live immutable-memory
    // and analysis contracts. Only effects from the live module can kill a value.
    let Some(e) = destination(term).and_then(|target| effects.get(&target))
        .filter(|e| e.register_transfer_safe())
    else { return Transfer::OPAQUE; };
    let bits = |set: &std::collections::BTreeSet<RegId>| set.iter().fold(0, |m, &r| m | mask(input, r));
    let kills = bits(&e.must_write_regs);
    let reads = (bits(&e.register_inputs) | bits(&e.raw_register_inputs)) & !kills;
    Transfer { reads, kills }
}

pub(super) fn dead_at_calls(
    input: &Input<'_>, body: &Function, effects: &BTreeMap<Address, Effects>,
) -> Option<Vec<u8>> {
    if input.isa != "gba" || input.memory != MemoryContract::Normal || !matches!(input.view, IrView::Clean { .. })
        || input.supplements.reg_names.is_none() || !body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }))
    {
        return None;
    }
    let mut at_term = Vec::with_capacity(body.blocks.len());
    let mut at_start = Vec::with_capacity(body.blocks.len());
    let mut candidates = false;
    for block in &body.blocks {
        let transfer = match &block.term {
            Term::Jump(_) | Term::BranchIf { .. } => Transfer::PASS,
            // A caller can observe machine state beyond the ABI result ports,
            // even after a proved normal return. Retain every tracked value.
            Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => Transfer::OPAQUE,
            term @ Term::Call { .. } => {
                let transfer = call(input, effects, term);
                candidates |= transfer.reads != ALL;
                transfer
            }
        };
        at_term.push(transfer);
        let mut start = transfer;
        for inst in block.insts.iter().rev() {
            if let Op::ReadReg(r, _) = inst.op {
                start.reads |= mask(input, r);
            } else if let Op::WriteReg(r, _) = inst.op {
                let written = mask(input, r);
                start.reads &= !written;
                start.kills |= written;
            } else if input.memory.register_effect(&inst.op) != RegisterEffect::Preserve {
                start = Transfer::OPAQUE;
            }
        }
        at_start.push(start);
    }
    if !candidates { return None; }

    let predecessors = super::ir::cfg_predecessors(body);
    let mut live = vec![0; body.blocks.len()];
    let mut queued = vec![true; body.blocks.len()];
    let mut work: VecDeque<_> = (0..body.blocks.len()).rev().collect();
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let successors = body.blocks[n].term.edges().fold(0, |m, edge| m | live[edge.block.0 as usize]);
        let before = at_start[n].before(successors);
        if before == live[n] { continue; }
        live[n] = before;
        for &(from, _) in &predecessors[n] {
            let from = from.0 as usize;
            if !std::mem::replace(&mut queued[from], true) { work.push_back(from); }
        }
    }
    Some(body.blocks.iter().zip(at_term).map(|(block, transfer)| match &block.term {
        Term::Call { continuation, .. } => ALL & !transfer.before(live[continuation.block.0 as usize]),
        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => 0,
    }).collect())
}
