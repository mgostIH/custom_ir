//! A bounded family of queries over a single completed AIG. Exhaustion is neither
//! UNSAT nor a counterexample. No solver internals escape the CDCL adapter.
use super::{Aig, Cdcl, Encoded, Lit, Model};
use crate::solver::Search;

#[derive(Debug)]
pub(crate) enum Answer {
    Sat(Model),
    Unsat,
    Limit,
}

pub(crate) struct Queries {
    cnf: Encoded<Cdcl>,
    calls: usize,
    max_calls: usize,
    /// Work ticks for the whole family, counted from the empty solver (the encoding's
    /// clauses are charged too).
    max_ticks: u64,
}

impl Queries {
    pub(crate) fn new(aig: &Aig, max_calls: usize, max_ticks: u64) -> Result<Self, String> {
        Ok(Self { cnf: aig.encode_with(Cdcl::for_queries)?, calls: 0, max_calls, max_ticks })
    }

    pub(crate) fn calls(&self) -> usize { self.calls }

    pub(crate) fn add_clause(&mut self, literals: &[Lit]) -> Result<(), String> {
        self.cnf.add_clause(literals)
    }

    pub(crate) fn solve(&mut self, assertions: &[Lit]) -> Result<Answer, String> {
        let remaining = self.max_ticks.saturating_sub(self.cnf.solver.ticks());
        if self.calls == self.max_calls || remaining == 0 { return Ok(Answer::Limit); }
        self.calls += 1;
        if !self.cnf.prepare(assertions, false)? { return Ok(Answer::Unsat); }
        Ok(match self.cnf.solver.search(&self.cnf.assumptions, Some(remaining))? {
            Search::Unsat => Answer::Unsat,
            Search::Limit => Answer::Limit,
            Search::Sat(bits) => Answer::Sat(Model(bits)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_exhausted_graph_cannot_even_prove_a_folded_constant() {
        let mut aig = Aig::bounded(2);
        let x = aig.input();
        let y = aig.input();
        let impossible = aig.and(x, !x);
        assert_eq!(impossible, Lit::FALSE);
        assert!(!aig.exhausted()); // no gate allocated for a constant fold
        let product = aig.and(x, y);
        assert!(aig.exhausted());
        assert_eq!(aig.node_count(), 2);
        let folded = aig.and(product, !product);
        assert!(aig.solve(&[folded]).is_err());
        assert!(aig.evaluate(&[true, true]).is_err());
        assert!(Queries::new(&aig, 1, 1).is_err());
    }

    #[test]
    fn a_budget_limit_is_not_an_exhaustive_enumeration() -> Result<(), String> {
        let mut aig = Aig::default();
        let bit = aig.input();
        let mut q = Queries::new(&aig, 2, 1_000_000)?;
        for _ in 0..2 {
            let Answer::Sat(model) = q.solve(&[])? else { panic!("expected a fresh model") };
            q.add_clause(&[if model.get(bit) { !bit } else { bit }])?;
        }
        assert!(matches!(q.solve(&[])?, Answer::Limit));
        assert_eq!(q.calls(), 2);
        let mut no_ticks = Queries::new(&aig, 1, 0)?;
        assert!(matches!(no_ticks.solve(&[bit])?, Answer::Limit));
        Ok(())
    }

    #[test]
    fn a_search_interrupted_after_learning_is_not_an_unsat_proof() -> Result<(), String> {
        // Five pigeons, four holes: no preprocessing pass decides it outright.
        let mut aig = Aig::default();
        let p: Vec<Vec<Lit>> = (0..5).map(|_| (0..4).map(|_| aig.input()).collect()).collect();
        for interrupted in [true, false] {
            let mut query = Queries::new(&aig, 10, 100_000_000)?;
            for pigeon in &p {
                query.add_clause(pigeon)?;
            }
            for hole in 0..4 {
                for i in 0..5 {
                    for j in i + 1..5 {
                        query.add_clause(&[!p[i][hole], !p[j][hole]])?;
                    }
                }
            }
            if interrupted {
                // A few ticks beyond the encoding: the call starts, then stops at its limit.
                query.max_ticks = query.cnf.solver.ticks() + 50;
                assert!(matches!(query.solve(&[])?, Answer::Limit));
                assert!(matches!(query.solve(&[])?, Answer::Limit));
                assert_eq!(query.calls(), 1);
            } else {
                assert!(matches!(query.solve(&[])?, Answer::Unsat));
            }
        }
        Ok(())
    }
}
