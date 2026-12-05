//! A bounded family of incremental queries over one projection's terms. Exhaustion
//! is neither UNSAT nor a counterexample.
use ir_core::ast::Bits;
use sat_smt::{BvVal, Model, Reason, SolveResult, Solver, Term, Terms};

use super::{Budget, Unknown};

/// Largest input domain a single query may enumerate instead of solving.
const EXHAUSTIVE_POINTS: u128 = 1 << 16;

#[derive(Debug)]
pub(crate) enum Answer {
    Sat(Model),
    Unsat,
    /// A budget or the solver's incompleteness: neither answer.
    Unknown(Unknown),
}

pub(crate) struct Queries {
    solver: Solver,
    calls: usize,
    max_calls: usize,
    /// Work for the whole family: CDCL ticks plus four per bit-blasted gate.
    max_ticks: u64,
}

impl Queries {
    pub(crate) fn new(solver: Solver, max_calls: usize, max_ticks: u64) -> Self {
        Self { solver, calls: 0, max_calls, max_ticks }
    }

    pub(crate) fn calls(&self) -> usize {
        self.calls
    }

    pub(crate) fn terms(&mut self) -> &mut Terms {
        &mut self.solver
    }

    /// Adds `fact` permanently (for example, a blocking constraint).
    pub(crate) fn assert(&mut self, fact: Term) {
        self.solver.assert(fact);
    }

    /// Work so far: CDCL ticks, four per gate, and one per exhaustively evaluated point.
    fn used(&self) -> u64 {
        let stats = self.solver.stats();
        let points = u64::try_from(stats.exhaustive_points).unwrap_or(u64::MAX);
        stats.cdcl_ticks.saturating_add(stats.gates.saturating_mul(4)).saturating_add(points)
    }

    pub(crate) fn solve(&mut self, assumptions: &[Term]) -> Result<Answer, String> {
        let remaining = self.max_ticks.saturating_sub(self.used());
        if self.calls == self.max_calls {
            return Ok(Answer::Unknown(Unknown::Budget(Budget::Calls)));
        }
        if remaining == 0 {
            return Ok(Answer::Unknown(Unknown::Budget(Budget::Ticks)));
        }
        self.calls += 1;
        self.solver.set_tick_limit(Some(remaining));
        self.solver.set_exhaustive_limit(EXHAUSTIVE_POINTS.min(u128::from(remaining)));
        Ok(match self.solver.check_sat_assuming(assumptions) {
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
