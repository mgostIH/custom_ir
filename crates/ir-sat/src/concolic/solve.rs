//! Incremental `sat-smt` solving over concolic path constraints using
//! `begin_family()` / `end_family()` and deterministic tick/gate budgets.
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use ir_core::ast::{ContextId, RegId};
use ir_core::provenance::Address;
use sat_smt::{BvVal, Config as SmtConfig, ModelEvaluator, Reason, SolveResult, Solver, Term, Terms};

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
    /// Total charged work, including CDCL, linear solving, gates and exhaustive points.
    pub ticks: u64,
    pub gates: u64,
    pub conflicts: u64,
    pub decisions: u64,
    pub clipped_queries: u64,
    pub cdcl_ticks: u64,
    /// Deterministic algebraic work, including attempts that fell back to CDCL.
    /// The operation counters below are diagnostics, not additional charges.
    pub linear_work: u64,
    pub linear_rounds: u64,
    pub linear_row_ops: u64,
    pub linear_col_ops: u64,
    pub linear_fill_in: u64,
    pub linear_limb_work: u64,
    pub linear_exchanges: u64,
    pub linear_basis_builds: u64,
    pub linear_basis_reuses: u64,
    pub linear_eliminated_words: u64,
    pub linear_eliminated_bits: u64,
    pub linear_unsat: u64,
    pub linear_sat: u64,
    pub linear_fallbacks: u64,
    pub linear_last_fallback: Option<sat_smt::LinearFallback>,
}

impl SolverStats {
    pub fn merge(&mut self, other: Self) {
        macro_rules! add {
            ($($field:ident),* $(,)?) => {
                $(self.$field = self.$field.saturating_add(other.$field);)*
            };
        }
        add!(
            queries, sat, unsat, unknown, ticks, clipped_queries,
            gates, conflicts, decisions, cdcl_ticks, linear_work, linear_rounds,
            linear_row_ops, linear_col_ops, linear_fill_in, linear_limb_work,
            linear_exchanges, linear_basis_builds, linear_basis_reuses,
            linear_eliminated_words, linear_eliminated_bits, linear_unsat,
            linear_sat, linear_fallbacks,
        );
        self.linear_last_fallback = other.linear_last_fallback.or(self.linear_last_fallback);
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
    fn decode(self, eval: &mut ModelEvaluator<'_>, concrete: Address) -> Address {
        let context = self.context.map_or(concrete.context, |term| {
            ContextId(
                eval.eval_bv(term)
                    .map_or(u64::from(concrete.context.0), |v| v.low_u64()) as u32,
            )
        });
        let pc = self.target.map_or(concrete.pc, |term| {
            eval.eval_bv(term)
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

enum QueryOutcome {
    Sat(sat_smt::Model),
    Unsat,
    Clipped { stop_family: bool },
}

fn run_query(
    solver: &mut Solver,
    assumptions: &[Term],
    max_ticks: u64,
    stats: &mut SolverStats,
) -> Result<QueryOutcome, String> {
    let remaining = max_ticks.saturating_sub(stats.ticks);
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
    let res = solver.check_sat_assuming(assumptions);
    // Charge the check even on fallback or clipping. Linear work is disjoint from CDCL.
    let check = solver.last_check_telemetry();
    let spent = check
        .cdcl_ticks
        .saturating_add(check.linear_work)
        .saturating_add(check.fresh_gates.saturating_mul(TICKS_PER_GATE))
        .saturating_add(check.exhaustive_points);
    stats.ticks = stats.ticks.saturating_add(spent);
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

enum Goals {
    All { indirect_limit: usize },
    Branches { max_proposals: usize },
}

impl super::Run {
    /// One branch-only pass under this run's solver tick allowance. Neither
    /// infeasible flips nor skipped sites restart the family or its budget.
    pub(crate) fn alternatives_limited(
        &self,
        covered: &Coverage,
        max_proposals: usize,
    ) -> Result<Alternatives, String> {
        let mut result = Alternatives {
            branches: Vec::new(),
            indirect: Vec::new(),
            indirect_complete: self.execution.indirect.is_none(),
            coverage_pruned: 0,
            solver_stats: SolverStats::default(),
        };
        if max_proposals != 0 && let Some(analysis) = &self.analysis {
            enumerate(&self.execution, analysis, covered, Goals::Branches { max_proposals }, &mut result, None)?;
        }
        Ok(result)
    }
}

pub(super) fn alternatives(
    execution: &Execution,
    analysis: &Analysis,
    covered: &Coverage,
    indirect_limit: usize,
    result: &mut Alternatives,
    sink: Option<&mut dyn AlternativesSink>,
) -> Result<bool, String> {
    enumerate(execution, analysis, covered, Goals::All { indirect_limit }, result, sink)
}

fn enumerate(
    execution: &Execution,
    analysis: &Analysis,
    covered: &Coverage,
    goals: Goals,
    result: &mut Alternatives,
    mut sink: Option<&mut dyn AlternativesSink>,
) -> Result<bool, String> {
    if analysis.flips.is_empty() && analysis.dispatch.is_none() {
        return Ok(false);
    }
    let mut dropped = false;
    let mut solver = analysis.solver.borrow_mut();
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
            match run_query(scope.solver, &assumptions, max_ticks, &mut stats)? {
                QueryOutcome::Sat(model) => {
                    found.insert((flip.function, opposite));
                    let mut eval = model.evaluator(scope.solver.terms());
                    let cand = build_candidate(
                        execution,
                        analysis,
                        scope.solver.terms(),
                        &mut eval,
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
                        if let Goals::Branches { max_proposals } = goals
                            && result.branches.len() == max_proposals
                        {
                            break;
                        }
                    }
                }
                QueryOutcome::Unsat => {}
                QueryOutcome::Clipped { stop_family } => {
                    if stop_family || matches!(goals, Goals::Branches { .. }) {
                        break;
                    }
                }
            }
        }
    }

    if let Goals::All { indirect_limit } = goals
        && let (Some(indirect), Some(dispatch)) = (execution.indirect, analysis.dispatch)
    {
        let mut indirect_emitted = 0usize;
        let stop_early = sink.as_deref().is_some_and(|s| s.stop_when_full() && dropped);
        if stop_early {
            result.indirect_complete = false;
        } else {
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
                match run_query(scope.solver, &extra_assumptions, max_ticks, &mut stats)? {
                    QueryOutcome::Sat(model) => {
                        if indirect_emitted == indirect_limit {
                            result.indirect_complete = false;
                            break;
                        }
                        let mut eval = model.evaluator(scope.solver.terms());
                        let address = dispatch.decode(&mut eval, indirect.address);
                        let goal = Goal::Indirect(Indirect {
                            address,
                            ..indirect
                        });
                        if let Some(s) = sink.as_deref()
                            && !s.can_admit(execution.indirect_function, goal)
                        {
                            // All indirect targets from one site share the same steering
                            // distance, so stop immediately on the first queue rejection.
                            dropped = true;
                            result.indirect_complete = false;
                            break;
                        }
                        let cand = build_candidate(
                            execution,
                            analysis,
                            scope.solver.terms(),
                            &mut eval,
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
                                break;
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
    macro_rules! deltas {
        ($($field:ident),* $(,)?) => {
            $(stats.$field = end_stats.$field.saturating_sub(start_stats.$field);)*
        };
    }
    deltas!(
        gates, conflicts, decisions, cdcl_ticks, linear_work, linear_rounds,
        linear_row_ops, linear_col_ops, linear_fill_in, linear_limb_work,
        linear_exchanges, linear_basis_builds, linear_basis_reuses,
        linear_eliminated_words, linear_eliminated_bits, linear_unsat,
        linear_sat, linear_fallbacks,
    );
    // The solver retains its last decline across checks and repeated alternatives() calls.
    if stats.linear_fallbacks != 0 {
        stats.linear_last_fallback = end_stats.linear_last_fallback;
    }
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
    eval: &mut ModelEvaluator<'_>,
    goal: Goal,
    goal_function: Option<Address>,
    prefix_len: usize,
    source_len: usize,
) -> Result<Candidate, String> {
    let mut inputs = execution.inputs.as_ref().clone();
    for &(source, term) in &analysis.sources[..source_len] {
        let bv = eval
            .eval_bv(term)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::concolic::{Concolic, Config, Inputs};
    use ir_core::ast::{Bits, Width};

    #[test]
    fn one_slot_scans_a_long_path_once_and_stops_at_the_first_clip() -> Result<(), String> {
        // The first branch fixes x. All 256 repeats are infeasible flips;
        // the two final sites have distinct feasible flips of y.
        let f = ir_core::text::parse("fn @path(%x:bv8, %y:bv8) -> () {
            entry: %same:bv1 = eq %x, 0:bv8
                   br_if %same, test(0:bv8), done
            test(%i:bv8): br_if %same, advance, done
            advance: %next:bv8 = add %i, 1:bv8
                     %more:bv1 = ne %next, 0:bv8
                     br_if %more, test(%next), first
            first: %a:bv1 = eq %y, 1:bv8
                   br_if %a, done, second
            second: %b:bv1 = eq %y, 2:bv8
                    br_if %b, done, done
            done: ret
        }")?;
        let seed = Inputs {
            params: vec![Bits::from_u64(Width::B8, 0); 2],
            ..Inputs::default()
        };
        for ticks in [TICKS_PER_GATE - 1, 1_000_000] {
            let config = Config { parameters: BTreeSet::from([0, 1]), ..Config::default() };
            let guide = Concolic::new(&f, config)?.with_solver_limits(ticks, 10_000);
            let run = guide.run(&seed, &mut ir_eval::memory::Ram::default(), 2_000)?;
            let mut covered = Coverage::default();
            covered.branches.insert(Branch { taken: false, ..run.execution().branches()[0] });
            let flips = run.alternatives_limited(&covered, 1)?;
            let stats = flips.solver_stats;
            assert_eq!(flips.coverage_pruned, 1);
            assert!(stats.ticks <= ticks, "{stats:?}");
            if ticks < TICKS_PER_GATE {
                assert_eq!((stats.queries, stats.clipped_queries), (0, 1));
                assert!(flips.branches.is_empty());
            } else {
                assert_eq!((stats.unsat, stats.sat, stats.clipped_queries), (256, 1, 0));
                assert_eq!(flips.branches[0].inputs.params[1].low_u64(), 1);
            }
        }
        Ok(())
    }
}
