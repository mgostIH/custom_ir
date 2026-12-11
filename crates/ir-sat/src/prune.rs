//! Exact, optional presentation proofs. No discovery, rewriting or solver work on the index path.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use ir_analysis::frame::Frame;
use ir_core::{ast::{Bits, BlockId, Function, Op, Operand, Term, TrapReason, ValueId}, provenance::{Address, Provenance, Site}};

use crate::{check::{Scope, register_at_terminator}, path::{self, Encode, Limits, query::{Answer, Queries}}};

#[derive(Clone, Copy)]
pub struct Budget {
    /// A fixed number of independently capped projections for the whole function.
    pub sites: usize,
    pub per_site: Limits,
}

impl Default for Budget {
    fn default() -> Self {
        Self { sites: 16, per_site: Limits { max_blocks: 48, max_ops: 384, max_ticks: 2_000_000,
            max_calls: 6, max_gates: 24_000, max_table_cells: 4096 } }
    }
}

/// Only an exact feasible projection with an UNSAT alternative can produce these facts.
#[derive(Default)]
pub struct Proofs {
    branches: Vec<(BlockId, bool)>,
    pub constants: BTreeMap<ValueId, Bits>,
}

pub struct PrunedBranch {
    pub original_block: BlockId,
    pub original_dead_target: BlockId,
    pub source: Option<Address>,
    pub dead_target_source: Option<Address>,
}

impl Proofs {
    pub fn changes_cfg(&self) -> bool { !self.branches.is_empty() }

    /// Apply to the same body that generated these proofs. Keep SSA IDs intact and
    /// remap every surviving site; only edges from removed predecessors disappear.
    pub fn apply(&self, function: &mut Function, provenance: &mut Provenance) -> Vec<PrunedBranch> {
        // Earliest retained source within a block, including an instruction when
        // the block's terminator is unsourced.
        let target_source = |at| {
            provenance.range(Site::Inst(at, 0)..).next()
                .filter(|(site, _)| matches!(site, Site::Inst(block, _) if *block == at))
                .map(|(_, bundle)| bundle)
                .or_else(|| provenance.get(&Site::Term(at)))
                .and_then(|bundle| bundle.first()).map(|inst| inst.address)
        };
        let mut notes = Vec::with_capacity(self.branches.len());
        for &(at, live_yes) in &self.branches {
            let term = &mut function.blocks[at.0 as usize].term;
            let Term::BranchIf { yes, no, .. } = term else { unreachable!("prune plan requires its source body") };
            let dead = if live_yes { no.block } else { yes.block };
            notes.push(PrunedBranch { original_block: at, original_dead_target: dead,
                source: provenance.get(&Site::Term(at)).and_then(|bundle| bundle.last()).map(|i| i.address),
                dead_target_source: target_source(dead) });
            *term = Term::Jump(if live_yes { yes } else { no }.clone());
        }
        let mut live = vec![false; function.blocks.len()];
        let mut pending = vec![BlockId(0)];
        while let Some(at) = pending.pop() {
            if std::mem::replace(&mut live[at.0 as usize], true) { continue; }
            pending.extend(function.blocks[at.0 as usize].term.edges().map(|edge| edge.block));
        }
        let mut next = 0;
        let ids: Vec<_> = live.iter().map(|&live| live.then(|| {
            let id = BlockId(next);
            next += 1;
            id
        })).collect();
        let mut n = 0;
        function.blocks.retain_mut(|block| {
            let keep = live[n];
            n += 1;
            if keep {
                for edge in block.term.edges_mut() {
                    edge.block = ids[edge.block.0 as usize].expect("reachable edge stays reachable");
                }
            }
            keep
        });
        *provenance = std::mem::take(provenance).into_iter().filter_map(|(site, bundle)| {
            let site = match site {
                Site::Inst(at, i) => Site::Inst(ids[at.0 as usize]?, i),
                Site::Term(at) => Site::Term(ids[at.0 as usize]?),
            };
            Some((site, bundle))
        }).collect();
        notes.retain(|note| live[note.original_block.0 as usize]);
        notes
    }
}

/// A SAT model establishes a feasible observation and supplies its candidate value;
/// the second query must rule out every different value. Inexact paths are never used.
fn unique(scope: &Scope<'_, '_>, site: Site, value: &Operand) -> Result<Option<Bits>, String> {
    let Encode::Projected(p) = path::encode_site(scope, site, &[value], false, None)? else { return Ok(None); };
    if !p.exact { return Ok(None); }
    let word = p.outputs[0];
    let mut q = Queries::from_budget(p.solver, p.query_budget);
    let Answer::Sat(model) = q.solve(&[p.guard])? else { return Ok(None); };
    let candidate = q.bits(&model, word)?;
    let constant = crate::word::constant(q.terms(), &candidate);
    let equal = q.terms().eq(word, constant);
    let different = q.terms().not(equal);
    Ok(matches!(q.solve(&[p.guard, different])?, Answer::Unsat).then_some(candidate))
}

/// Select branch conditions first, then candidate SSA values consumed by returns
/// and calls. A folded value is established at its definition, not at a later
/// particular use: the renderer may inline it into any use.
/// `returns` is frame evidence for this exact body and selected memory contract.
/// It classifies exits only; memory modeling still uses `scope`'s own contract.
pub fn plan(scope: &Scope<'_, '_>, abi: &Abi<'_>, sites: usize, returns: Option<&Frame>) -> Result<Proofs, String> {
    let f = scope.function();
    let mut proofs = Proofs::default();
    let synthetic_bailout = |reason| match reason {
        TrapReason::Unimplemented | TrapReason::FpControlState
        | TrapReason::FpSubnormal | TrapReason::FpRoundingMode => true,
        TrapReason::Arch(_) => false,
    };
    let machine_return = |at| returns.is_some_and(|frame| frame.machine_returns.contains_key(&at));
    // A synthetic bailout is not a hardware exit. Like a non-return jump,
    // it may reach another lifted block with state absent from the projection.
    if f.blocks.iter().enumerate().any(|(n, block)| {
        matches!(block.term, Term::TrapExit(reason) if synthetic_bailout(reason))
            || (matches!(block.term, Term::IndirectJump { .. }) && !machine_return(BlockId(n as u32)))
            || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(reason) if synthetic_bailout(reason)))
    }) {
        return Ok(proofs);
    }
    let mut remaining = sites;
    let syntactic_constants: BTreeSet<_> = f.blocks.iter().flat_map(|b| &b.insts).filter(|i|matches!(i.op, Op::Const(_)))
        .flat_map(|i| i.results.iter().map(|b| b.id)).collect();
    let mut candidates = BTreeSet::new();
    let mut mark = |value: &Operand| {
        if let Operand::Value(id) = value && !syntactic_constants.contains(id) { candidates.insert(*id); }
    };
    for (n, b) in f.blocks.iter().enumerate() {
        let at = BlockId(n as u32);
        if !scope.facts().reachable(at) { continue; }
        match &b.term {
            Term::BranchIf { cond, .. } if remaining > 0 && matches!(cond, Operand::Value(id) if !syntactic_constants.contains(id)) => {
                remaining -= 1;
                if let Some(bit) = unique(scope, Site::Term(at), cond)? {
                    proofs.branches.push((at, bit.low_u64() != 0));
                }
            }
            Term::Return(values) => values.iter().for_each(&mut mark),
            Term::Call { target, .. } => {
                mark(target);
                for reg in abi.all_arg_registers() {
                    if let Ok(value) = register_at_terminator(f, at, reg) { mark(&value); }
                }
            }
            Term::IndirectJump { .. } if machine_return(at) => {
                for reg in abi.all_result_registers() {
                    if let Ok(value) = register_at_terminator(f, at, reg) { mark(&value); }
                }
            }
            Term::Jump(_) | Term::TrapExit(_) | Term::BranchIf { .. } | Term::IndirectJump { .. } => {}
        }
        if remaining == 0 { return Ok(proofs); }
    }
    for (n, b) in f.blocks.iter().enumerate() {
        let at = BlockId(n as u32);
        for (i, inst) in b.insts.iter().enumerate().filter(|(_, inst)| inst.op.is_total_pure()) {
            for result in &inst.results {
                if !candidates.contains(&result.id) { continue; }
                let site = if i + 1 == b.insts.len() { Site::Term(at) } else { Site::Inst(at, i + 1) };
                if let Some(value) = unique(scope, site, &Operand::Value(result.id))? {
                    proofs.constants.insert(result.id, value);
                }
                remaining -= 1;
                if remaining == 0 { return Ok(proofs); }
            }
        }
    }
    Ok(proofs)
}
