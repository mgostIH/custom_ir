//! Exact, optional presentation proofs. No discovery, rewriting or solver work on the index path.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use ir_analysis::frame::{self, FrameContract};
use ir_core::{ast::{Bits, BlockId, ContextId, Function, Op, Operand, RegId, Term, TrapReason, ValueId}, provenance::{Address, Provenance, Site}};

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

/// Coverage of the selected projections, independent of how many facts were proved.
/// Any interruption takes precedence over skipped sites. Already-proved facts stay valid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanOutcome {
    /// All selected projections ran to a decision, possibly proving no constants.
    Complete,
    Interrupted(Interruption),
    Skipped(SkipReason),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Interruption {
    /// A further eligible site existed beyond the plan's site cap.
    Sites,
    Budget(path::Budget),
    Solver,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SkipReason {
    NoCandidates,
    OpenControl,
    Unsupported,
    Loop,
    Inexact,
}

impl PlanOutcome {
    fn record(&mut self, next: Self) {
        match (*self, next) {
            (Self::Interrupted(_), _) => {}
            (_, Self::Interrupted(_)) | (Self::Complete | Self::Skipped(SkipReason::NoCandidates), _) => *self = next,
            (Self::Skipped(_), _) => {}
        }
    }

    fn unknown(reason: path::Unknown) -> Self {
        match reason {
            path::Unknown::Budget(limit) => Self::Interrupted(Interruption::Budget(limit)),
            path::Unknown::Unsupported => Self::Skipped(SkipReason::Unsupported),
            path::Unknown::Loop => Self::Skipped(SkipReason::Loop),
            path::Unknown::Imprecise(_) => Self::Skipped(SkipReason::Inexact),
            path::Unknown::Incomplete(_) | path::Unknown::Replay(_) => Self::Interrupted(Interruption::Solver),
        }
    }
}

/// Only an exact feasible projection with an UNSAT alternative can produce these facts.
pub struct Proofs<'i, 'abi> {
    outcome: PlanOutcome,
    subject: SubjectIdentity<'i>,
    provenance: Provenance,
    abi: &'abi Abi<'abi>,
    context: Option<ContextId>,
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

/// Inputs required to consume a detached pruning plan.
#[derive(Clone, Copy)]
pub struct Contract<'a, 'i> {
    pub readonly: &'a ReadOnlyImage<'i>,
    /// The same ABI object passed to [`plan`].
    pub abi: &'a Abi<'a>,
    pub context: Option<ContextId>,
    pub frame: FrameContract,
    pub ordinary_ram: bool,
}

impl Proofs<'_, '_> {
    /// Read before consuming the plan with `apply` or `into_constants`.
    pub fn outcome(&self) -> PlanOutcome { self.outcome }
    pub fn changes_cfg(&self) -> bool { !self.branches.is_empty() }
    pub fn has_constants(&self) -> bool { !self.constants.is_empty() }

    /// Original branch terminators and the proved surviving condition values.
    /// This does not claim that the rejected target is unreachable by other edges.
    pub fn branch_decisions(&self) -> impl Iterator<Item = (BlockId, bool)> + '_ {
        self.branches.iter().copied()
    }

    fn check_subject(
        &self, function: &Function, provenance: &Provenance, contract: Contract<'_, '_>,
    ) -> Result<(), String> {
        self.subject.check(function, contract.readonly, contract.ordinary_ram)?;
        if self.provenance != *provenance {
            return Err("proof subject does not match the provenance".into());
        }
        if self.context != contract.context || !std::ptr::eq(self.abi, contract.abi) {
            return Err("proof subject does not match the ABI or entry context".into());
        }
        let frame = matches!(contract.frame, FrameContract::AbiPrivateLocals)
            .then(|| frame::recover(function, contract.abi)).transpose()?;
        self.subject.check_frame(frame.as_ref())
    }

    /// Extract presentation constants only under the body, provenance and
    /// contract that established them, without mutating the body.
    pub fn into_constants(
        self, function: &Function, provenance: &Provenance, contract: Contract<'_, '_>,
    ) -> Result<BTreeMap<ValueId, Bits>, String> {
        self.check_subject(function, provenance, contract)?;
        Ok(self.constants)
    }

    /// Apply only to the same body, provenance and contract that generated these
    /// proofs. Keep SSA IDs intact and remap every surviving site.
    pub fn apply(
        self, function: &mut Function, provenance: &mut Provenance, contract: Contract<'_, '_>,
    ) -> Result<AppliedProofs, String> {
        self.check_subject(function, provenance, contract)?;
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
        *provenance = provenance.remap(|site| {
            let site = match site {
                Site::Inst(at, i) => Site::Inst(ids.get(at.0 as usize).copied().flatten()?, i),
                Site::Term(at) => Site::Term(ids.get(at.0 as usize).copied().flatten()?),
            };
            Some(site)
        });
        notes.retain(|note| live[note.original_block.0 as usize]);
        Ok(AppliedProofs { branches: notes, constants: self.constants })
    }
}

/// An interruption is not a completed search that found no constant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Constancy<T> {
    Constant(T),
    NotEstablished,
    Interrupted(path::Budget),
}

/// A SAT model establishes a feasible observation and supplies its candidate value;
/// the second query must rule out every different value. Inexact paths are never used.
fn unique(scope: &Scope<'_, '_>, site: Site, value: &Operand) -> Result<(Option<Bits>, PlanOutcome), String> {
    use PlanOutcome::*;
    let p = match path::encode_site(scope, site, &[value], false, None)? {
        Encode::Projected(p) => p,
        Encode::Limit(limit) => return Ok((None, Interrupted(Interruption::Budget(limit)))),
        Encode::Unsupported => return Ok((None, Skipped(SkipReason::Unsupported))),
        Encode::Loop => return Ok((None, Skipped(SkipReason::Loop))),
    };
    if !p.exact {
        // Capped ROM reads are encoded as fresh values, not Encode::Limit.
        if p.solver.terms().bool_value(p.capped) != Some(false) {
            return Ok((None, Interrupted(Interruption::Budget(path::Budget::TableBytes))));
        }
        // Audit-only continuation checks explicitly disclose `private_stack`;
        // only pure abstract-SP dependence may proceed, never any other loss.
        let private_stack_only = !scope.continuation_ranges.is_empty()
            && scope.has_private_frame()
            && !p.losses.is_empty()
            && p.losses
                .iter()
                .all(|(_, loss)| matches!(loss.cause, path::Cause::StackPointer));
        if !private_stack_only {
            return Ok((None, Skipped(SkipReason::Inexact)));
        }
    }
    let word = p.outputs[0];
    let mut q = Queries::from_budget(p.solver, p.query_budget);
    let model = match q.solve(&[p.guard])? {
        Answer::Sat(model) => model,
        Answer::Unsat => return Ok((None, Complete)),
        Answer::Unknown(reason) => return Ok((None, PlanOutcome::unknown(reason))),
    };
    let candidate = q.bits(&model, word)?;
    let constant = crate::word::constant(q.terms(), &candidate);
    let equal = q.terms().eq(word, constant);
    let different = q.terms().not(equal);
    Ok(match q.solve(&[p.guard, different])? {
        Answer::Unsat => (Some(candidate), Complete),
        Answer::Sat(_) => (None, Complete),
        Answer::Unknown(reason) => (None, PlanOutcome::unknown(reason)),
    })
}

/// Surviving condition of a reachable branch in the supplied IR. Unlike a
/// detached rewrite plan this borrows the subject and examines only one edge.
/// Machine clients must rule out transfers missing from the CFG separately.
/// An interrupted query is an error, not a completed non-decision.
pub fn constant_branch(scope: &Scope<'_, '_>, at: BlockId) -> Result<Option<bool>, String> {
    match excluded_branch(scope, at, &[])? {
        Constancy::Constant(live) => Ok(Some(live)),
        Constancy::NotEstablished => Ok(None),
        Constancy::Interrupted(limit) => Err(format!("branch proof interrupted: {limit}")),
    }
}

/// Audit-only exclusion under supplied normal-continuation postconditions.
/// UNSAT is sound on the overapproximation, but the other edge need not be
/// feasible. Never use these assumptions for replay or detached rewrites.
pub fn excluded_branch(scope: &Scope<'_, '_>, at: BlockId,
    returns: &[(BlockId,RegId,ir_analysis::value::AbsVal)]) -> Result<Constancy<bool>,String> {
    if scope.calls.is_some() && !returns.is_empty() {
        return Err("checked applications cannot be mixed with unchecked continuation assumptions".into());
    }
    let Some(Term::BranchIf { cond, .. }) = scope.function().blocks.get(at.0 as usize).map(|b| &b.term) else {
        return Err(format!("bb{} is not a conditional branch", at.0));
    };
    let mut scoped = *scope;
    scoped.continuation_ranges = returns;
    Ok(match unique(&scoped, Site::Term(at), cond)? {
        (Some(bit), _) => Constancy::Constant(bit.low_u64() != 0),
        (_, PlanOutcome::Interrupted(Interruption::Budget(limit))) => Constancy::Interrupted(limit),
        (_, PlanOutcome::Interrupted(reason)) => return Err(format!("branch proof interrupted: {reason:?}")),
        (_, PlanOutcome::Complete | PlanOutcome::Skipped(_)) => Constancy::NotEstablished,
    })
}

/// Select branch conditions first, then candidate SSA values consumed by returns
/// and calls. A folded value is established at its definition, not at a later
/// particular use: the renderer may inline it into any use.
/// An optional machine context permits strict-memory return recovery for this
/// body. It does not grant private memory assumptions to the projection.
pub fn plan<'i, 'abi>(
    scope: &Scope<'_, 'i>, provenance: &Provenance, abi: &'abi Abi<'abi>, sites: usize, context: Option<ContextId>,
) -> Result<Proofs<'i, 'abi>, String> {
    plan_selected(scope, provenance, abi, sites, context, None)
}

/// Explain a particular branch under the same admission and proof rules as `plan`.
pub fn plan_branch<'i, 'abi>(
    scope: &Scope<'_, 'i>, provenance: &Provenance, abi: &'abi Abi<'abi>, context: Option<ContextId>, at: BlockId,
) -> Result<Proofs<'i, 'abi>, String> {
    plan_selected(scope, provenance, abi, 1, context, Some(at))
}

/// An omitted machine behavior, not an architectural exit.
pub fn synthetic_exit(block: &ir_core::ast::Block) -> bool {
    let synthetic = |reason| match reason {
        TrapReason::Unimplemented | TrapReason::FpControlState
        | TrapReason::FpSubnormal | TrapReason::FpRoundingMode => true,
        TrapReason::Arch(_) => false,
    };
    matches!(block.term, Term::TrapExit(reason) if synthetic(reason))
        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(reason) if synthetic(reason)))
}

fn plan_selected<'i, 'abi>(
    scope: &Scope<'_, 'i>, provenance: &Provenance, abi: &'abi Abi<'abi>, sites: usize, context: Option<ContextId>,
    branch: Option<BlockId>,
) -> Result<Proofs<'i, 'abi>, String> {
    if !scope.entry_ranges.is_empty() {
        return Err("conditional entry premises cannot justify a detached rewrite".into());
    }
    if scope.calls.is_some() {
        return Err("a detached rewrite cannot depend on a scoped call plan".into());
    }
    let f = scope.function();
    let strict_returns = match context {
        Some(context) if scope.frame().is_none() && f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) =>
            Some(frame::recover_at(f, abi, FrameContract::StrictFlatMemory, context)?),
        Some(_) | None => None,
    };
    let returns = scope.frame().or(strict_returns.as_ref());
    let mut proofs = Proofs { outcome: PlanOutcome::Skipped(SkipReason::NoCandidates),
        subject: scope.identity(), provenance: provenance.clone(), abi, context,
        branches: Vec::new(), constants: BTreeMap::new() };
    let machine_return = |at| returns.is_some_and(|frame| frame.machine_returns.contains_key(&at));
    // A synthetic bailout is not a hardware exit. Like a non-return jump,
    // it may reach another lifted block with state absent from the projection.
    if f.blocks.iter().enumerate().any(|(n, block)| {
        synthetic_exit(block) || (matches!(block.term, Term::IndirectJump { .. }) && !machine_return(BlockId(n as u32)))
    }) {
        proofs.outcome = PlanOutcome::Skipped(SkipReason::OpenControl);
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
        if branch.is_some_and(|selected| selected != at || !matches!(b.term, Term::BranchIf { .. })) { continue; }
        match &b.term {
            Term::BranchIf { cond, .. } if matches!(cond, Operand::Value(id) if !syntactic_constants.contains(id)) => {
                if remaining == 0 {
                    proofs.outcome.record(PlanOutcome::Interrupted(Interruption::Sites));
                    return Ok(proofs);
                }
                remaining -= 1;
                let (bit, outcome) = unique(scope, Site::Term(at), cond)?;
                proofs.outcome.record(outcome);
                if let Some(bit) = bit {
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
    }
    if branch.is_some() { return Ok(proofs); }
    for (n, b) in f.blocks.iter().enumerate() {
        let at = BlockId(n as u32);
        for (i, inst) in b.insts.iter().enumerate().filter(|(_, inst)| inst.op.is_total_pure()) {
            for result in &inst.results {
                if !candidates.contains(&result.id) { continue; }
                let site = if i + 1 == b.insts.len() { Site::Term(at) } else { Site::Inst(at, i + 1) };
                if remaining == 0 {
                    proofs.outcome.record(PlanOutcome::Interrupted(Interruption::Sites));
                    return Ok(proofs);
                }
                remaining -= 1;
                let (value, outcome) = unique(scope, site, &Operand::Value(result.id))?;
                proofs.outcome.record(outcome);
                if let Some(value) = value {
                    proofs.constants.insert(result.id, value);
                }
            }
        }
    }
    Ok(proofs)
}

#[cfg(test)]
mod tests {
    use std::{borrow::Cow, sync::Arc};

    use ir_analysis::view::PreparedFunction;
    use ir_core::{provenance::SourceInst, text::parse};

    use super::*;

    #[test]
    fn audit_branch_requires_feasibility_and_unsat_alternative() -> Result<(), String> {
        let f = parse("fn @guards(%x: bv8) -> bv8 {
            entry:
                %small: bv1 = ult %x, 5:bv8
                br_if %small, inner, exit
            inner:
                %large: bv1 = ult 10:bv8, %x
                br_if %large, impossible, exit
            impossible:
                br_if %large, exit, other
            exit: ret 1:bv8
            other: ret 2:bv8
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        assert_eq!(constant_branch(&scope, BlockId(0))?, None);
        let src = Provenance::new();
        let check = |scope: &Scope<'_, '_>| plan_branch(scope, &src, &arch_common::abi::AAPCS, None, BlockId(0))
            .map(|p| p.outcome());
        assert_eq!(check(&scope)?, PlanOutcome::Complete);
        let budget = path::SolverBudget::new(1, Limits::default().max_ticks);
        assert_eq!(check(&scope.with_solver_budget(&budget))?, PlanOutcome::Interrupted(Interruption::Budget(path::Budget::Calls)));
        assert_eq!(constant_branch(&scope, BlockId(1))?, Some(false));
        assert_eq!(constant_branch(&scope, BlockId(2))?, None);
        let budget = path::SolverBudget::new(1, Limits::default().max_ticks);
        let error = constant_branch(&scope.with_solver_budget(&budget), BlockId(1))
            .expect_err("interrupted constant-branch query");
        assert!(error.contains("call limit"), "{error}");
        let budget = path::SolverBudget::new(1, Limits::default().max_ticks);
        assert_eq!(excluded_branch(&scope.with_solver_budget(&budget), BlockId(1), &[])?,
            Constancy::Interrupted(path::Budget::Calls));
        Ok(())
    }

    #[test]
    fn capped_rom_branch_is_interrupted_not_a_completed_check() -> Result<(), String> {
        let f = parse("fn @guard() -> () {
            entry:
                %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
                %set: bv1 = eq %w, 1:bv32
                br_if %set, yes, no
            yes: ret
            no: ret
        }")?;
        let ranges = [(0x1000, [1u8, 0, 0, 0].as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
        for (max_table_cells, expected) in [(3, Constancy::Interrupted(path::Budget::TableBytes)), (4, Constancy::Constant(true))] {
            let scope = Scope::new(&prepared, Limits { max_table_cells, ..Limits::default() });
            assert_eq!(excluded_branch(&scope, BlockId(0), &[])?, expected);
            let proof = plan(&scope, &Provenance::new(), &arch_common::abi::AAPCS, 1, None)?;
            assert_eq!(proof.outcome(), if max_table_cells == 3 {
                PlanOutcome::Interrupted(Interruption::Budget(path::Budget::TableBytes))
            } else { PlanOutcome::Complete });
        }
        Ok(())
    }

    #[test]
    fn normal_return_constraints_do_not_make_call_paths_replayable() -> Result<(),String> {
        let f = parse("fn @caller() -> () { entry:
 call 0:bv32, 4096:bv32, after
 after:
 %x: bv32 = read_reg[0, bv32]
 %test: bv1 = ult %x, 8:bv32
 br_if %test, yes, no
 yes: ret
 no: ret }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f),&image,None,false)?;
        let scope = Scope::new(&prepared,Limits::default());
        let result = ir_analysis::value::AbsVal::top(ir_core::ast::Width::B32).restrict_unsigned(0,7).expect("bounded");
        assert_eq!(excluded_branch(&scope,BlockId(1),&[(BlockId(0),RegId(0),result)])?,Constancy::Constant(true));
        assert_eq!(constant_branch(&scope,BlockId(1))?,None);
        assert!(!matches!(crate::check::reach(&scope,BlockId(2))?,crate::check::Verdict::Witnessed(_)));
        Ok(())
    }

    #[test]
    fn continuation_ranges_cannot_cover_other_losses() -> Result<(), String> {
        let image = ReadOnlyImage::new(&[])?;
        let result = ir_analysis::value::AbsVal::top(ir_core::ast::Width::B32).restrict_unsigned(0, 7).expect("bounded");
        for (prefix, at) in [
            ("call 0:bv32, 8192:bv32, second\n second:", BlockId(2)),
            ("%load:bv32 = read_mem[bv32,le,align=4] 0x1000:bv32", BlockId(1)),
        ] {
            let f = parse(&format!("fn @caller() -> () {{ entry:
                {prefix}
                call 0:bv32, 4096:bv32, after
                after: %x:bv32 = read_reg[0,bv32]
                %test:bv1 = ult %x,8:bv32
                br_if %test, yes, no
                yes: ret
                no: ret }}"))?;
            let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
            let scope = Scope::new(&prepared, Limits::default());
            assert_eq!(excluded_branch(&scope, at, &[(BlockId(at.0 - 1), RegId(0), result)])?,
                Constancy::NotEstablished, "{prefix}");
        }
        Ok(())
    }

    #[test]
    fn detached_plan_requires_its_original_body_and_contract() -> Result<(), String> {
        let f = parse("fn @subject(%x: bv8) -> bv1 {
            entry:
                %next: bv8 = add %x, 1:bv8
                %p: bv8 = mul %x, %next
                %odd: bv1 = trunc[bv1] %p
                br_if %odd, dead, live
            dead: ret 1:bv1
            live: ret %odd
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let abi = &arch_common::abi::AAPCS;
        let contract = Contract { readonly: &image, abi, context: None, frame: FrameContract::StrictFlatMemory,
            ordinary_ram: false };
        let site = Site::Term(BlockId(0));
        let source = Address { context: arch_common::registers::gba::ARM, pc: 0x1000 };
        let src = Provenance::from([(site, Arc::from([SourceInst { address: source, bytes: Box::new([0x10]) }]))]);
        let proof = || plan(&scope, &src, abi, 8, None);
        let selected = plan_branch(&scope, &src, abi, None, BlockId(0))?;
        assert_eq!(selected.outcome(), PlanOutcome::Complete);
        assert_eq!(proof()?.outcome(), PlanOutcome::Complete);
        let capped = plan(&scope, &src, abi, 1, None)?;
        assert_eq!(capped.outcome(), PlanOutcome::Interrupted(Interruption::Sites));
        assert!(capped.changes_cfg() && !capped.has_constants());
        assert_eq!(plan_branch(&scope, &src, abi, None, BlockId(1))?.outcome(),
            PlanOutcome::Skipped(SkipReason::NoCandidates));
        assert_eq!(selected.branch_decisions().collect::<Vec<_>>(), vec![(BlockId(0), false)]);
        assert!(!selected.has_constants());
        assert!(!plan_branch(&scope, &src, abi, None, BlockId(1))?.changes_cfg());
        let mut applied_src = src.clone();
        let mut different = Function { name: "other".into(), ..f.clone() };
        assert!(proof()?.apply(&mut different, &mut applied_src, contract).is_err());
        let mut mutated = f.clone();
        mutated.blocks[0].insts[0].args[1] = Operand::Imm(Bits::from_u64(ir_core::ast::Width::B8, 2));
        assert!(proof()?.apply(&mut mutated, &mut applied_src, contract).is_err());
        assert!(matches!(mutated.blocks[0].term, Term::BranchIf { .. }));
        let mut matching = f.clone();
        let wrong_memory = Contract { ordinary_ram: true, ..contract };
        assert!(proof()?.apply(&mut matching, &mut applied_src, wrong_memory).is_err());
        let mut stale = src.clone();
        let mut bytes = stale[&site].to_vec();
        bytes[0].bytes[0] = 0x11;
        stale.insert(site, Arc::from(bytes));
        let stale_before = stale.clone();
        assert_eq!(proof()?.apply(&mut matching, &mut stale, contract).err().as_deref(),
            Some("proof subject does not match the provenance"));
        assert_eq!(matching, f);
        assert_eq!(stale, stale_before);
        assert_eq!(proof()?.into_constants(&f, &stale, contract).err().as_deref(),
            Some("proof subject does not match the provenance"));
        assert!(!proof()?.into_constants(&f, &src, contract)?.is_empty());
        let applied = proof()?.apply(&mut matching, &mut applied_src, contract)?;
        assert!(matches!(matching.blocks[0].term, Term::Jump(_)));
        assert_eq!(applied.branches[0].original_dead_target, BlockId(1));
        assert_eq!(applied.branches[0].source, Some(source));
        ir_core::verify::verify(&matching)?;
        Ok(())
    }

    #[test]
    fn detached_strict_machine_return_plan_requires_its_abi_and_context() -> Result<(), String> {
        let f = parse("fn @leaf(%x: bv32) -> () { entry:
            %y: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %y
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, dead, alive
          dead:
            trap_exit[42]
          alive:
            %result: bv32 = zext[bv32] %odd
            write_reg[0, bv32] %result
            %lr: bv32 = read_reg[14, bv32]
            indirect_jump 0:bv32, %lr
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let abi = &Abi {
            return_address: arch_common::ReturnAddress::Link {
                reg: ir_core::ast::RegId(14), contexts: &[arch_common::registers::gba::ARM],
            },
            ..arch_common::abi::AAPCS
        };
        let context = Some(arch_common::registers::gba::ARM);
        let contract = Contract { readonly: &image, abi, context, frame: FrameContract::StrictFlatMemory,
            ordinary_ram: false };
        let src = Provenance::new();
        let proof = || plan(&scope, &src, abi, 8, context);
        let probe = proof()?;
        assert!(probe.changes_cfg() && probe.has_constants());
        let wrong_abi = Abi { return_address: arch_common::ReturnAddress::None, ..*abi };
        for (admission_abi, admission_context) in [(&wrong_abi, context), (abi, Some(arch_common::registers::gba::THUMB))] {
            let rejected = plan(&scope, &src, admission_abi, 8, admission_context)?;
            assert!(!rejected.changes_cfg() && !rejected.has_constants());
            assert_eq!(rejected.outcome(), PlanOutcome::Skipped(SkipReason::OpenControl));
        }
        let copied_abi = *abi;
        for (replay_abi, replay_context) in [(&wrong_abi, context), (&copied_abi, context), (abi, Some(arch_common::registers::gba::THUMB)), (abi, None)] {
            let mut matching = f.clone();
            let mut provenance = src.clone();
            let mismatch = Some("proof subject does not match the ABI or entry context");
            let replay = Contract { abi: replay_abi, context: replay_context, ..contract };
            assert_eq!(proof()?.apply(&mut matching, &mut provenance, replay).err().as_deref(), mismatch);
            assert_eq!(matching, f);
            assert_eq!(provenance, src);
            assert_eq!(proof()?.into_constants(&f, &src, replay).err().as_deref(), mismatch);
        }
        assert!(!probe.into_constants(&f, &src, contract)?.is_empty());
        Ok(())
    }
}
