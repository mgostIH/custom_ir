//! Exact, optional presentation proofs. No discovery, rewriting or solver work on the index path.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use ir_analysis::frame::{self, FrameContract};
use ir_core::{ast::{Bits, BlockId, ContextId, Function, Op, Operand, Term, TrapReason, ValueId}, provenance::{Address, Provenance, Site}};

use ir_passes::ReadOnlyImage;

use crate::{check::{Scope, SubjectIdentity, register_at_terminator}, path::{self, Encode, Limits, query::{Answer, Queries}}};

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
pub struct Proofs<'i> {
    subject: SubjectIdentity<'i>,
    branches: Vec<(BlockId, bool)>,
    constants: BTreeMap<ValueId, Bits>,
}

pub struct AppliedProofs {
    pub branches: Vec<PrunedBranch>,
    pub constants: BTreeMap<ValueId, Bits>,
}

pub struct PrunedBranch {
    pub original_block: BlockId,
    pub original_dead_target: BlockId,
    pub source: Option<Address>,
    pub dead_target_source: Option<Address>,
}

impl Proofs<'_> {
    pub fn changes_cfg(&self) -> bool { !self.branches.is_empty() }
    pub fn has_constants(&self) -> bool { !self.constants.is_empty() }

    fn check_subject(
        &self, function: &Function, readonly: &ReadOnlyImage<'_>, private_stack: Option<&Abi<'_>>, ordinary_ram: bool,
    ) -> Result<(), String> {
        self.subject.check(function, readonly, ordinary_ram)?;
        let frame = private_stack.map(|abi| ir_analysis::frame::recover(function, abi)).transpose()?;
        self.subject.check_frame(frame.as_ref())
    }

    /// Extract presentation constants without mutating the checked body.
    pub fn into_constants(
        self, function: &Function, readonly: &ReadOnlyImage<'_>, private_stack: Option<&Abi<'_>>, ordinary_ram: bool,
    ) -> Result<BTreeMap<ValueId, Bits>, String> {
        self.check_subject(function, readonly, private_stack, ordinary_ram)?;
        Ok(self.constants)
    }

    /// Apply to the same body that generated these proofs. Keep SSA IDs intact and
    /// remap every surviving site; only edges from removed predecessors disappear.
    pub fn apply(
        self, function: &mut Function, provenance: &mut Provenance, readonly: &ReadOnlyImage<'_>,
        private_stack: Option<&Abi<'_>>, ordinary_ram: bool,
    ) -> Result<AppliedProofs, String> {
        self.check_subject(function, readonly, private_stack, ordinary_ram)?;
        if self.branches.is_empty() {
            return Ok(AppliedProofs { branches: Vec::new(), constants: self.constants });
        }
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
            let Some(Term::BranchIf { yes, no, .. }) = function.blocks.get(at.0 as usize).map(|block| &block.term)
                else { return Err("prune plan refers to a missing branch".into()); };
            let dead = if live_yes { no.block } else { yes.block };
            notes.push(PrunedBranch { original_block: at, original_dead_target: dead,
                source: provenance.get(&Site::Term(at)).and_then(|bundle| bundle.last()).map(|i| i.address),
                dead_target_source: target_source(dead) });
            function.blocks[at.0 as usize].term = Term::Jump(if live_yes { yes } else { no }.clone());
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
                Site::Inst(at, i) => Site::Inst(ids.get(at.0 as usize).copied().flatten()?, i),
                Site::Term(at) => Site::Term(ids.get(at.0 as usize).copied().flatten()?),
            };
            Some((site, bundle))
        }).collect();
        notes.retain(|note| live[note.original_block.0 as usize]);
        Ok(AppliedProofs { branches: notes, constants: self.constants })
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
/// An optional machine context permits strict-memory return recovery for this
/// body. It does not grant private memory assumptions to the projection.
pub fn plan<'i>(scope: &Scope<'_, 'i>, abi: &Abi<'_>, sites: usize, context: Option<ContextId>) -> Result<Proofs<'i>, String> {
    if scope.guarded_calls.is_some() || scope.receipt_projection {
        return Err("pruning does not admit scoped call relations or receipt-only projections".into());
    }
    let f = scope.function();
    let strict_returns = match context {
        Some(context) if scope.frame().is_none() && f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) =>
            Some(frame::recover_at(f, abi, FrameContract::StrictFlatMemory, context)?),
        Some(_) | None => None,
    };
    let returns = scope.frame().or(strict_returns.as_ref());
    let mut proofs = Proofs { subject: scope.identity(), branches: Vec::new(), constants: BTreeMap::new() };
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

#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use ir_analysis::view::PreparedFunction;
    use ir_core::text::parse;

    use super::*;

    #[test]
    fn detached_plan_requires_its_original_body_and_contract() -> Result<(), String> {
        let f = parse("fn @subject(%x: bv8) -> bv8 {
            entry:
                %next: bv8 = add %x, 1:bv8
                %p: bv8 = mul %x, %next
                %odd: bv1 = trunc[bv1] %p
                br_if %odd, dead, live
            dead: ret 1:bv8
            live: ret %x
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let proof = || plan(&scope, &arch_gba::AAPCS, 8, None);
        let mut src = Provenance::new();
        let mut different = Function { name: "other".into(), ..f.clone() };
        assert!(proof()?.apply(&mut different, &mut src, &image, None, false).is_err());
        let mut mutated = f.clone();
        mutated.blocks[0].insts[0].args[1] = Operand::Imm(Bits::from_u64(ir_core::ast::Width::B8, 2));
        assert!(proof()?.apply(&mut mutated, &mut src, &image, None, false).is_err());
        assert!(matches!(mutated.blocks[0].term, Term::BranchIf { .. }));
        let mut matching = f.clone();
        assert!(proof()?.apply(&mut matching, &mut src, &image, None, true).is_err());
        let applied = proof()?.apply(&mut matching, &mut src, &image, None, false)?;
        assert!(matches!(matching.blocks[0].term, Term::Jump(_)));
        assert_eq!(applied.branches[0].original_dead_target, BlockId(1));
        ir_core::verify::verify(&matching)?;
        Ok(())
    }
}
