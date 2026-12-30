//! A bounded family of incremental queries over one projection's terms. Exhaustion
//! is neither UNSAT nor a counterexample.
use std::cell::Cell;
use ir_core::ast::Bits;
use sat_smt::{BvVal, Model, Reason, SolveResult, Solver, Term, Terms};

use super::{Budget, Unknown};

/// Largest input domain a single query may enumerate instead of solving.
const EXHAUSTIVE_POINTS: u128 = 1 << 16;
const TICKS_PER_GATE: u64 = 4;

#[derive(Debug)]
pub(crate) enum Answer {
    Sat(Model),
    Unsat,
    /// A budget or the solver's incompleteness: neither answer.
    Unknown(Unknown),
}

/// One request's solver allowance across independently encoded projections.
/// Track work separately from remaining allowance: the backend can report a
/// limit at a term boundary after charging that term's gates.
pub struct SolverBudget {
    max_calls: usize,
    max_ticks: u64,
    calls: Cell<usize>,
    ticks: Cell<u64>,
}

impl SolverBudget {
    pub fn new(calls: usize, ticks: u64) -> Self {
        Self { max_calls: calls, max_ticks: ticks, calls: Cell::new(0), ticks: Cell::new(0) }
    }

    pub fn remaining(&self) -> (usize, u64) {
        (self.max_calls - self.calls.get(), self.max_ticks.saturating_sub(self.ticks.get()))
    }

    pub fn work(&self) -> (usize, u64) { (self.calls.get(), self.ticks.get()) }
}

pub(crate) struct Queries<'a> {
    solver: Solver,
    budget: QueryBudget<'a>,
}

/// Shared by table-bound proofs during encoding and the final target queries.
pub(crate) struct QueryBudget<'a> {
    calls: usize,
    max_calls: usize,
    /// Work for the whole family, including checks that fall back from linear solving.
    max_ticks: u64,
    shared: Option<&'a SolverBudget>,
    /// ROM table bytes the family's encodings left (`None` before the first).
    table_bytes_left: Option<usize>,
}

impl<'a> Queries<'a> {
    #[cfg(test)]
    pub(crate) fn new(solver: Solver, max_calls: usize, max_ticks: u64) -> Self {
        Self { solver, budget: QueryBudget::new(max_calls, max_ticks) }
    }

    pub(crate) fn from_budget(solver: Solver, budget: QueryBudget<'a>) -> Self {
        Self { solver, budget }
    }

    pub(crate) fn into_parts(self) -> (Solver, QueryBudget<'a>) {
        (self.solver, self.budget)
    }

    pub(crate) fn calls(&self) -> usize {
        self.budget.calls
    }

    pub(crate) fn path_parts(&mut self) -> (&mut Solver, &mut QueryBudget<'a>) {
        (&mut self.solver, &mut self.budget)
    }

    pub(crate) fn terms(&mut self) -> &mut Terms {
        &mut self.solver
    }

    /// Adds `fact` permanently (for example, a blocking constraint).
    pub(crate) fn assert(&mut self, fact: Term) {
        self.solver.assert(fact);
    }

    /// Fix the common guard for every subsequent probe on this projection.
    pub(crate) fn begin_family(&mut self, guard: Term) {
        self.solver.assert(guard);
        self.solver.begin_family();
    }

    pub(crate) fn solve(&mut self, assumptions: &[Term]) -> Result<Answer, String> {
        self.budget.solve(&mut self.solver, assumptions)
    }

    /// The value of a word of at most 64 bits in `model`.
    pub(crate) fn value(&self, model: &Model, word: Term) -> u64 {
        model.eval_bv(&self.solver, word).map_or(0, |v| v.low_u64())
    }

    /// Whether a Boolean term holds in `model`.
    pub(crate) fn holds(&self, model: &Model, t: Term) -> bool {
        model.eval_bool(&self.solver, t).unwrap_or(false)
    }

    /// The value of a word of any width in `model`.
    pub(crate) fn bits(&self, model: &Model, word: Term) -> Result<Bits, String> {
        let value = model.eval_bv(&self.solver, word).unwrap_or_else(|| BvVal::zero(self.solver.terms().width(word)));
        crate::word::bits_of(&value)
    }
}

impl<'a> QueryBudget<'a> {
    pub(crate) fn new(max_calls: usize, max_ticks: u64) -> Self {
        Self { calls: 0, max_calls, max_ticks, shared: None, table_bytes_left: None }
    }

    pub(crate) fn with_shared(mut self, shared: Option<&'a SolverBudget>) -> Self {
        self.shared = shared;
        self
    }

    pub(crate) fn table_bytes_left(&self) -> Option<usize> {
        self.table_bytes_left
    }

    pub(crate) fn set_table_bytes_left(&mut self, left: usize) {
        self.table_bytes_left = Some(left);
    }

    /// Work so far: CDCL ticks, linear work, four per gate and one per exhaustive point.
    fn used(solver: &Solver) -> u64 {
        let stats = solver.stats();
        let points = u64::try_from(stats.exhaustive_points).unwrap_or(u64::MAX);
        stats.cdcl_ticks.saturating_add(stats.linear_work)
            .saturating_add(stats.gates.saturating_mul(TICKS_PER_GATE))
            .saturating_add(points)
    }

    pub(crate) fn solve(&mut self, solver: &mut Solver, assumptions: &[Term]) -> Result<Answer, String> {
        self.solve_with_enumeration(solver, assumptions, EXHAUSTIVE_POINTS)
    }

    pub(crate) fn solve_with_enumeration(&mut self, solver: &mut Solver, assumptions: &[Term], points: u128) -> Result<Answer, String> {
        let before = Self::used(solver);
        let (shared_calls, shared_ticks) = self.shared.map_or((usize::MAX, u64::MAX), SolverBudget::remaining);
        let remaining = self.max_ticks.saturating_sub(before).min(shared_ticks);
        if self.calls == self.max_calls || shared_calls == 0 {
            return Ok(Answer::Unknown(Unknown::Budget(Budget::Calls)));
        }
        if remaining < TICKS_PER_GATE {
            return Ok(Answer::Unknown(Unknown::Budget(Budget::Ticks)));
        }
        // The solver applies this check's tick allowance to *new* gates;
        // cached literals don't have to fund the unused lifetime gate cap.
        self.calls += 1;
        if let Some(budget) = self.shared { budget.calls.set(budget.calls.get() + 1); }
        solver.set_tick_limit(Some(remaining));
        solver.set_exhaustive_limit(points.min(u128::from(remaining)));
        let result = solver.check_sat_assuming(assumptions);
        let spent = Self::used(solver).saturating_sub(before);
        if let Some(budget) = self.shared { budget.ticks.set(budget.ticks.get().saturating_add(spent)); }
        Self::finish(result, spent, remaining)
    }

    fn finish(result: SolveResult, spent: u64, remaining: u64) -> Result<Answer, String> {
        // The locked sat_solver checks its budgets at term/refinement boundaries,
        // not at each gate. Charge the actual work, but discard *every* verdict
        // past the allowance, including a SAT witness or an UNSAT proof.
        if spent > remaining {
            return Ok(Answer::Unknown(Unknown::Budget(Budget::Ticks)));
        }
        Ok(match result {
            SolveResult::Sat(model) => Answer::Sat(model),
            SolveResult::Unsat(_) => Answer::Unsat,
            SolveResult::Unknown(Reason::Internal(error)) => return Err(format!("sat-smt: {error}")),
            SolveResult::Unknown(Reason::TickLimit) => Answer::Unknown(Unknown::Budget(Budget::Ticks)),
            SolveResult::Unknown(Reason::RefinementLimit) => Answer::Unknown(Unknown::Budget(Budget::Refinements)),
            SolveResult::Unknown(Reason::GateLimit) => Answer::Unknown(Unknown::Budget(Budget::Gates)),
            SolveResult::Unknown(Reason::TermLimit) => Answer::Unknown(Unknown::Budget(Budget::Terms)),
            SolveResult::Unknown(Reason::Incomplete(why)) => Answer::Unknown(Unknown::Incomplete(why)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_budget_limit_is_not_an_exhaustive_enumeration() -> Result<(), String> {
        let mut solver = Solver::new();
        let bit = solver.declare_bool("bit");
        let mut q = Queries::new(solver, 2, 1_000_000);
        for _ in 0..2 {
            let Answer::Sat(model) = q.solve(&[])? else { panic!("expected a fresh model") };
            let value = model.eval_bool(q.terms(), bit) == Some(true);
            let other = if value { q.terms().not(bit) } else { bit };
            q.assert(other);
        }
        assert!(matches!(q.solve(&[])?, Answer::Unknown(Unknown::Budget(Budget::Calls))));
        assert_eq!(q.calls(), 2);
        let mut no_ticks = Queries::new(Solver::new(), 1, 0);
        let fresh = no_ticks.terms().declare_bool("fresh");
        assert!(matches!(no_ticks.solve(&[fresh])?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        Ok(())
    }

    /// Five pigeons, four holes: no preprocessing pass decides it outright.
    fn pigeons(config: sat_smt::Config) -> Solver {
        let mut solver = Solver::with_config(sat_smt::Config { exhaustive_limit: 0, ..config });
        let p: Vec<Vec<Term>> = (0..5).map(|i| (0..4).map(|h| solver.declare_bool(&format!("p{i}_{h}"))).collect()).collect();
        for pigeon in &p {
            let some = solver.or(pigeon);
            solver.assert(some);
        }
        for hole in 0..4 {
            for i in 0..5 {
                for j in i + 1..5 {
                    let both = solver.and2(p[i][hole], p[j][hole]);
                    let never = solver.not(both);
                    solver.assert(never);
                }
            }
        }
        solver
    }

    #[test]
    fn exhausted_shared_ticks_prevent_solving_in_a_fresh_projection() -> Result<(), String> {
        let budget = SolverBudget::new(4, 200);
        let mut first = Queries::from_budget(pigeons(sat_smt::Config::default()),
            QueryBudget::new(4, 10_000_000).with_shared(Some(&budget)));
        assert!(matches!(first.solve(&[])?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        assert_eq!(budget.work(), (1, QueryBudget::used(&first.solver)));
        assert_eq!(budget.remaining(), (3, 0));
        let mut second = Queries::from_budget(Solver::new(), QueryBudget::new(4, 10_000_000).with_shared(Some(&budget)));
        assert!(matches!(second.solve(&[])?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        assert_eq!(second.calls(), 0);
        Ok(())
    }

    #[test]
    fn backend_overrun_discards_both_sat_and_unsat() -> Result<(), String> {
        let mut sat = Solver::new();
        let bit = sat.declare_bool("input");
        let result = sat.check_sat_assuming(&[bit]);
        assert!(matches!(result, SolveResult::Sat(_)));
        let mut unsat = pigeons(sat_smt::Config::default());
        let contradiction = unsat.check_sat();
        assert!(matches!(contradiction, SolveResult::Unsat(_)));
        for (result, spent) in [(result, QueryBudget::used(&sat)), (contradiction, QueryBudget::used(&unsat))] {
            assert!(spent > 0);
            assert!(matches!(QueryBudget::finish(result, spent, spent - 1)?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        }
        // Fund the linear pass measured above, then stop inside gate encoding
        // once ticks run out (with finish()'s overrun guard tested directly above).
        let ticks = unsat.stats().linear_work + 200;
        let mut query = Queries::new(pigeons(sat_smt::Config::default()), 1, ticks);
        assert!(matches!(query.solve(&[])?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        assert!(query.solver.stats().gates > 0);
        assert!(QueryBudget::used(&query.solver) > unsat.stats().linear_work);
        Ok(())
    }

    #[test]
    fn a_seed_does_not_reserve_all_remaining_gates() -> Result<(), String> {
        let mut solver = Solver::with_config(sat_smt::Config { prop_steps: 0, ..Default::default() });
        let x = solver.declare_bv("x", 32);
        let y = solver.declare_bv("y", 32);
        let guard = solver.bvult(x, y);
        let opposite = solver.not(guard);
        // Fund the seed's CDCL preprocessing but far fewer than the default
        // five million lifetime gates. No sibling needs any additional gate.
        let mut query = Queries::new(solver, 3, 1_000_000);
        query.begin_family(guard);
        let seed = query.solve(&[])?;
        assert!(matches!(seed, Answer::Sat(_)), "{seed:?}");
        let gates = query.solver.stats().gates;
        assert!(gates > 0 && query.solver.stats().cdcl_ticks > 0);
        assert!(matches!(query.solve(&[opposite])?, Answer::Unsat));
        let no = query.terms().ff();
        assert!(matches!(query.solve(&[no])?, Answer::Unsat));
        assert_eq!(query.solver.stats().gates, gates);
        Ok(())
    }

    #[test]
    fn a_single_remaining_tick_never_starts_bit_blasting() -> Result<(), String> {
        let budget = SolverBudget::new(4, 1);
        let mut query = Queries::from_budget(pigeons(sat_smt::Config::default()),
            QueryBudget::new(4, 10_000_000).with_shared(Some(&budget)));
        assert!(matches!(query.solve(&[])?, Answer::Unknown(Unknown::Budget(Budget::Ticks))));
        assert_eq!(query.solver.stats().checks, 0);
        assert_eq!(query.solver.stats().gates, 0);
        assert_eq!(budget.work(), (0, 0));
        assert_eq!(budget.remaining(), (4, 1));
        Ok(())
    }

    #[test]
    fn a_search_interrupted_by_its_budget_is_not_an_unsat_proof() -> Result<(), String> {
        for budget in [200, 100_000_000] {
            let mut query = Queries::new(pigeons(sat_smt::Config::default()), 10, budget);
            let answer = query.solve(&[])?;
            if budget == 200 {
                assert!(matches!(answer, Answer::Unknown(Unknown::Budget(Budget::Ticks))), "{answer:?}");
            } else {
                assert!(matches!(answer, Answer::Unsat), "{answer:?}");
            }
        }
        Ok(())
    }

    #[test]
    fn a_term_store_over_its_limit_is_not_an_unsat_proof() -> Result<(), String> {
        let mut query = Queries::new(pigeons(sat_smt::Config { term_limit: 10, ..Default::default() }), 10, 100_000_000);
        let answer = query.solve(&[])?;
        assert!(matches!(answer, Answer::Unknown(Unknown::Budget(Budget::Terms))), "{answer:?}");
        assert_eq!(Budget::Terms.to_string(), "term limit");
        Ok(())
    }
}
