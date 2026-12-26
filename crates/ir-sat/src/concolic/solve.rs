//! Incremental `sat-smt` solving over concolic path constraints using
//! `begin_family()` / `end_family()` and deterministic tick/gate budgets.
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use ir_core::ast::{ContextId, RegId};
use ir_core::provenance::Address;
use sat_smt::{BvVal, Config as SmtConfig, Model, Reason, SolveResult, Solver, Term, Terms};

use super::{
    Alternatives, Branch, Candidate, Coverage, Execution, Goal, Indirect, InputRead, OrderedRead,
    SolverLimits,
};
use crate::word;

const TICKS_PER_GATE: u64 = 4;
const DEFAULT_EXHAUSTIVE_LIMIT: u128 = 65_536;

/// Deterministic solver accounting across one or more `alternatives()` calls.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SolverStats {
    pub queries: u64,
    pub sat: u64,
    pub unsat: u64,
    pub unknown: u64,
    pub ticks: u64,
    pub gates: u64,
    pub conflicts: u64,
    pub decisions: u64,
    pub clipped_queries: u64,
}

impl SolverStats {
    pub fn merge(&mut self, other: Self) {
        self.queries = self.queries.saturating_add(other.queries);
        self.sat = self.sat.saturating_add(other.sat);
        self.unsat = self.unsat.saturating_add(other.unsat);
        self.unknown = self.unknown.saturating_add(other.unknown);
        self.ticks = self.ticks.saturating_add(other.ticks);
        self.gates = self.gates.saturating_add(other.gates);
        self.conflicts = self.conflicts.saturating_add(other.conflicts);
        self.decisions = self.decisions.saturating_add(other.decisions);
        self.clipped_queries = self.clipped_queries.saturating_add(other.clipped_queries);
    }
}

pub(super) struct Flip {
    pub(super) index: usize,
    pub(super) prefix: usize,
    pub(super) sources: usize,
    pub(super) function: Option<Address>,
}

#[derive(Clone, Copy)]
pub(super) enum Source {
    Param(usize),
    Reg { id: RegId, supplied: bool },
    Byte(u64),
    Read { read: InputRead, supplied: bool },
    OrderedRead { read: OrderedRead, supplied: bool },
}

#[derive(Clone, Copy)]
pub(super) struct Dispatch {
    pub(super) context: Option<Term>,
    pub(super) target: Option<Term>,
}

impl Dispatch {
    fn decode(self, terms: &Terms, model: &Model, concrete: Address) -> Address {
        let context = self.context.map_or(concrete.context, |term| {
            ContextId(
                model
                    .eval_bv(terms, term)
                    .map_or(u64::from(concrete.context.0), |v| v.low_u64()) as u32,
            )
        });
        let pc = self.target.map_or(concrete.pc, |term| {
            model
                .eval_bv(terms, term)
                .map_or(concrete.pc, |v| v.low_u64())
        });
        Address { context, pc }
    }

    fn distinct_from(self, terms: &mut Terms, concrete: Address, excluded: Address) -> Term {
        let mut clauses = Vec::with_capacity(2);
        for (term, conc, excl) in [
            (self.context, u64::from(concrete.context.0), u64::from(excluded.context.0)),
            (self.target, concrete.pc, excluded.pc),
        ] {
            match field_diff(terms, term, conc, excl) {
                Diff::AlwaysDifferent => return terms.tt(),
                Diff::AlwaysEqual => {}
                Diff::Cond(cond) => clauses.push(cond),
            }
        }
        match clauses.as_slice() {
            [] => terms.ff(),
            &[only] => only,
            many => terms.or(many),
        }
    }
}

enum Diff {
    AlwaysDifferent,
    AlwaysEqual,
    Cond(Term),
}

fn field_diff(terms: &mut Terms, word: Option<Term>, concrete: u64, excluded: u64) -> Diff {
    let Some(word) = word else {
        return if concrete != excluded {
            Diff::AlwaysDifferent
        } else {
            Diff::AlwaysEqual
        };
    };
    let w = terms.width(word);
    if w < 64 && excluded >> w != 0 {
        return Diff::AlwaysDifferent;
    }
    let val = terms.bv_u64(excluded, w);
    let eq = terms.eq(word, val);
    let neq = terms.not(eq);
    match terms.bool_value(neq) {
        Some(true) => Diff::AlwaysDifferent,
        Some(false) => Diff::AlwaysEqual,
        None => Diff::Cond(neq),
    }
}

pub(super) struct Analysis {
    solver: RefCell<Solver>,
    limits: SolverLimits,
    rom_ids: HashMap<usize, sat_smt::RomId>,
    pub(super) sources: Vec<(Source, Term)>,
    pub(super) path: Vec<Term>,
    pub(super) flips: Vec<Flip>,
    pub(super) dispatch: Option<Dispatch>,
}

impl Analysis {
    pub(super) fn new(limits: SolverLimits) -> Self {
        let cfg = SmtConfig {
            tick_limit: Some(limits.max_ticks),
            gate_limit: u64::try_from(limits.max_gates).unwrap_or(u64::MAX),
            term_limit: limits.term_limit,
            ..SmtConfig::default()
        };
        Self {
            solver: RefCell::new(Solver::with_config(cfg)),
            limits,
            rom_ids: HashMap::new(),
            sources: Vec::new(),
            path: Vec::new(),
            flips: Vec::new(),
            dispatch: None,
        }
    }

    pub(super) fn intern_rom(&mut self, index: usize, table: &sat_smt::RomTable) -> sat_smt::RomId {
        if let Some(&id) = self.rom_ids.get(&index) {
            return id;
        }
        let id = self.solver.borrow_mut().terms_mut().add_rom(table.clone());
        self.rom_ids.insert(index, id);
        id
    }

    pub(super) fn over_term_limit(&self) -> bool {
        self.solver.borrow().terms().over_limit()
    }

    pub(super) fn with_terms<R>(&self, f: impl FnOnce(&Terms) -> R) -> R {
        let solver = self.solver.borrow();
        f(solver.terms())
    }

    pub(super) fn with_terms_mut<R>(&self, f: impl FnOnce(&mut Terms) -> R) -> R {
        let mut solver = self.solver.borrow_mut();
        f(solver.terms_mut())
    }

    pub(super) fn push_path(&mut self, assertion: Term) {
        let solver = self.solver.borrow();
        if solver.terms().bool_value(assertion) != Some(true) {
            self.path.push(assertion);
        }
    }
}

struct FamilyScope<'a> {
    solver: &'a mut Solver,
}

impl<'a> FamilyScope<'a> {
    fn new(solver: &'a mut Solver) -> Self {
        solver.push();
        Self { solver }
    }
}

impl Drop for FamilyScope<'_> {
    fn drop(&mut self) {
        self.solver.end_family();
        self.solver.pop(1);
    }
}

fn solver_work(solver: &Solver) -> u64 {
    let stats = solver.stats();
    let points = u64::try_from(stats.exhaustive_points).unwrap_or(u64::MAX);
    stats
        .cdcl_ticks
        .saturating_add(stats.gates.saturating_mul(TICKS_PER_GATE))
        .saturating_add(points)
}

enum QueryOutcome {
    Sat(Model),
    Unsat,
    Clipped { stop_family: bool },
}

fn run_query(
    solver: &mut Solver,
    assumptions: &[Term],
    max_ticks: u64,
    start_work: u64,
    stats: &mut SolverStats,
) -> Result<QueryOutcome, String> {
    let used = solver_work(solver).saturating_sub(start_work);
    let remaining = max_ticks.saturating_sub(used);
    if remaining < TICKS_PER_GATE {
        stats.unknown += 1;
        stats.clipped_queries += 1;
        return Ok(QueryOutcome::Clipped { stop_family: true });
    }
    stats.queries += 1;
    solver.set_tick_limit(Some(remaining));
    // Cap exhaustive domain evaluation to the remaining tick budget so small-tick
    // queries cannot scan an entire bv8/bv16 domain before reporting TickLimit.
    solver.set_exhaustive_limit(u128::from(remaining).min(DEFAULT_EXHAUSTIVE_LIMIT));
    let before = solver_work(solver);
    let res = solver.check_sat_assuming(assumptions);
    let spent = solver_work(solver).saturating_sub(before);
    if spent > remaining {
        stats.unknown += 1;
        stats.clipped_queries += 1;
        return Ok(QueryOutcome::Clipped { stop_family: true });
    }
    match res {
        SolveResult::Sat(model) => {
            stats.sat += 1;
            Ok(QueryOutcome::Sat(model))
        }
        SolveResult::Unsat(_) => {
            stats.unsat += 1;
            Ok(QueryOutcome::Unsat)
        }
        SolveResult::Unknown(Reason::Internal(error)) => Err(format!("sat-smt: {error}")),
        SolveResult::Unknown(
            Reason::TickLimit | Reason::GateLimit | Reason::TermLimit,
        ) => {
            stats.unknown += 1;
            stats.clipped_queries += 1;
            Ok(QueryOutcome::Clipped { stop_family: true })
        }
        SolveResult::Unknown(Reason::RefinementLimit | Reason::Incomplete(_)) => {
            stats.unknown += 1;
            stats.clipped_queries += 1;
            Ok(QueryOutcome::Clipped { stop_family: false })
        }
    }
}

pub(super) trait AlternativesSink {
    fn can_admit(&self, goal_function: Option<Address>, goal: Goal) -> bool;
    fn accept(&mut self, candidate: Candidate) -> bool;
    fn stop_when_full(&self) -> bool;
}

pub(super) fn alternatives(
    execution: &Execution,
    analysis: &Analysis,
    covered: &Coverage,
    indirect_limit: usize,
    result: &mut Alternatives,
    mut sink: Option<&mut dyn AlternativesSink>,
) -> Result<bool, String> {
    if analysis.flips.is_empty() && analysis.dispatch.is_none() {
        return Ok(false);
    }
    let mut dropped = false;
    let mut solver = analysis.solver.borrow_mut();
    let start_work = solver_work(&solver);
    let start_stats = solver.stats().clone();
    let max_ticks = analysis.limits.max_ticks;

    let mut stats = SolverStats::default();
    let mut found: BTreeSet<(Option<Address>, Branch)> = execution
        .branches()
        .iter()
        .enumerate()
        .map(|(i, &b)| (execution.branch_function(i), b))
        .collect();

    if !analysis.flips.is_empty() {
        let common_prefix = analysis.flips.iter().map(|f| f.prefix).min().unwrap_or(0);
        let scope = FamilyScope::new(&mut solver);
        for &term in &analysis.path[..common_prefix] {
            scope.solver.assert(term);
        }
        scope.solver.begin_family();
        let mut assumptions = Vec::new();
        for flip in &analysis.flips {
            let branch = execution.branches()[flip.index];
            let opposite = Branch {
                taken: !branch.taken,
                ..branch
            };
            let goal = Goal::Branch(opposite);
            // Count any flip skipped because the static branch outcome was already
            // observed globally OR in another iteration/prefix of this same run.
            if covered.contains_scoped(flip.function, goal)
                || found.contains(&(flip.function, opposite))
            {
                result.coverage_pruned = result.coverage_pruned.saturating_add(1);
                continue;
            }
            if let Some(s) = sink.as_deref()
                && !s.can_admit(flip.function, goal)
            {
                dropped = true;
                if s.stop_when_full() {
                    break;
                }
                continue;
            }
            assumptions.clear();
            assumptions.extend_from_slice(&analysis.path[common_prefix..flip.prefix]);
            let negated = scope.solver.terms_mut().not(analysis.path[flip.prefix]);
            assumptions.push(negated);
            match run_query(scope.solver, &assumptions, max_ticks, start_work, &mut stats)? {
                QueryOutcome::Sat(model) => {
                    found.insert((flip.function, opposite));
                    let cand = build_candidate(
                        execution,
                        analysis,
                        scope.solver.terms(),
                        &model,
                        goal,
                        flip.function,
                        flip.index,
                        flip.sources,
                    )?;
                    if let Some(s) = sink.as_deref_mut() {
                        if !s.accept(cand) {
                            dropped = true;
                            if s.stop_when_full() {
                                break;
                            }
                        }
                    } else {
                        result.branches.push(cand);
                    }
                }
                QueryOutcome::Unsat => {}
                QueryOutcome::Clipped { stop_family: true } => break,
                QueryOutcome::Clipped { stop_family: false } => {}
            }
        }
    }

    if let (Some(indirect), Some(dispatch)) = (execution.indirect, analysis.dispatch) {
        let mut indirect_emitted = 0usize;
        let stop_early = sink.as_deref().is_some_and(|s| s.stop_when_full() && dropped);
        if !stop_early {
            let scope = FamilyScope::new(&mut solver);
            for &term in &analysis.path {
                scope.solver.assert(term);
            }
            let mut pre_excluded =
                covered.indirect_range_for(execution.indirect_function, indirect.site);
            pre_excluded.push(indirect.address);
            for excluded in pre_excluded {
                let clause =
                    dispatch.distinct_from(scope.solver.terms_mut(), indirect.address, excluded);
                if scope.solver.terms().bool_value(clause) != Some(true) {
                    scope.solver.assert(clause);
                }
            }
            scope.solver.begin_family();
            let mut extra_assumptions = Vec::new();
            loop {
                match run_query(
                    scope.solver,
                    &extra_assumptions,
                    max_ticks,
                    start_work,
                    &mut stats,
                )? {
                    QueryOutcome::Sat(model) => {
                        if indirect_emitted == indirect_limit {
                            result.indirect_complete = false;
                            break;
                        }
                        let address =
                            dispatch.decode(scope.solver.terms(), &model, indirect.address);
                        let goal = Goal::Indirect(Indirect {
                            address,
                            ..indirect
                        });
                        if let Some(s) = sink.as_deref()
                            && !s.can_admit(execution.indirect_function, goal)
                        {
                            dropped = true;
                            result.indirect_complete = false;
                            if s.stop_when_full() {
                                break;
                            }
                            let clause = dispatch.distinct_from(
                                scope.solver.terms_mut(),
                                indirect.address,
                                address,
                            );
                            if scope.solver.terms().bool_value(clause) != Some(true) {
                                extra_assumptions.push(clause);
                            }
                            continue;
                        }
                        let cand = build_candidate(
                            execution,
                            analysis,
                            scope.solver.terms(),
                            &model,
                            goal,
                            execution.indirect_function,
                            execution.branches().len(),
                            analysis.sources.len(),
                        )?;
                        indirect_emitted += 1;
                        if let Some(s) = sink.as_deref_mut() {
                            if !s.accept(cand) {
                                dropped = true;
                                result.indirect_complete = false;
                                if s.stop_when_full() {
                                    break;
                                }
                            }
                        } else {
                            result.indirect.push(cand);
                        }
                        let clause = dispatch.distinct_from(
                            scope.solver.terms_mut(),
                            indirect.address,
                            address,
                        );
                        if scope.solver.terms().bool_value(clause) != Some(true) {
                            extra_assumptions.push(clause);
                        }
                    }
                    QueryOutcome::Unsat => break,
                    QueryOutcome::Clipped { .. } => {
                        result.indirect_complete = false;
                        break;
                    }
                }
            }
        }
    }

    if stats.clipped_queries > 0 {
        result.indirect_complete = false;
    }
    let end_stats = solver.stats();
    stats.ticks = solver_work(&solver).saturating_sub(start_work);
    stats.gates = end_stats.gates.saturating_sub(start_stats.gates);
    stats.conflicts = end_stats.conflicts.saturating_sub(start_stats.conflicts);
    stats.decisions = end_stats.decisions.saturating_sub(start_stats.decisions);
    result.solver_stats = stats;
    Ok(dropped)
}

pub(super) fn pruning_summary(
    execution: &Execution,
    analysis: &Analysis,
    covered: &Coverage,
) -> (bool, u64) {
    let found: BTreeSet<(Option<Address>, Branch)> = execution
        .branches()
        .iter()
        .enumerate()
        .map(|(i, &b)| (execution.branch_function(i), b))
        .collect();
    let mut pending = analysis.dispatch.is_some() && execution.indirect.is_some();
    let mut pruned = 0u64;
    for flip in &analysis.flips {
        let branch = execution.branches()[flip.index];
        let opposite = Branch {
            taken: !branch.taken,
            ..branch
        };
        if covered.contains_scoped(flip.function, Goal::Branch(opposite))
            || found.contains(&(flip.function, opposite))
        {
            pruned = pruned.saturating_add(1);
        } else {
            pending = true;
        }
    }
    (pending, pruned)
}

#[allow(clippy::too_many_arguments)]
fn build_candidate(
    execution: &Execution,
    analysis: &Analysis,
    terms: &Terms,
    model: &Model,
    goal: Goal,
    goal_function: Option<Address>,
    prefix_len: usize,
    source_len: usize,
) -> Result<Candidate, String> {
    let mut inputs = execution.inputs.as_ref().clone();
    for &(source, term) in &analysis.sources[..source_len] {
        let bv = model
            .eval_bv(terms, term)
            .unwrap_or_else(|| BvVal::zero(terms.width(term)));
        let bits = word::bits_of(&bv)?;
        match source {
            Source::Param(index) => inputs.params[index] = bits,
            Source::Reg { id, .. } => {
                inputs.registers.insert(id, bits);
            }
            Source::Byte(address) => {
                inputs.memory.insert(address, bits.low_u64() as u8);
            }
            Source::Read { read, .. } => {
                inputs.reads.insert(read, bits);
            }
            Source::OrderedRead { read, .. } => {
                inputs.ordered_reads.insert(read, bits);
            }
        }
    }
    for &(source, _) in &analysis.sources[source_len..] {
        match source {
            Source::Reg {
                id,
                supplied: false,
            } => {
                inputs.registers.remove(&id);
            }
            Source::Read {
                read,
                supplied: false,
            } => {
                inputs.reads.remove(&read);
            }
            Source::OrderedRead {
                read,
                supplied: false,
            } => {
                inputs.ordered_reads.remove(&read);
            }
            Source::Param(_)
            | Source::Byte(_)
            | Source::Reg { supplied: true, .. }
            | Source::Read { supplied: true, .. }
            | Source::OrderedRead { supplied: true, .. } => {}
        }
    }
    Ok(Candidate {
        inputs: Arc::new(inputs),
        goal,
        goal_function,
        prefix: Arc::clone(&execution.branches),
        prefix_scopes: Arc::clone(&execution.branch_scopes),
        prefix_len,
    })
}
