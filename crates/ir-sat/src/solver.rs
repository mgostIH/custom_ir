//! Only this adapter depends on the external solver's types. The boundary uses
//! signed DIMACS literals, temporary assumptions, total SAT models, and text DRAT.
use std::io::Write;

use sat_cdcl::{ProofFormat, Solver};
use sat_types::{Lit, Status, Var};

pub trait SatSolver: Sized {
    /// A fresh empty instance with variables numbered 1 through `variables`.
    fn new(variables: u32) -> Result<Self, String>;
    fn add_clause(&mut self, clause: &[i32]) -> Result<(), String>;
    /// `None` means UNSAT, never a timeout. Model index 0 corresponds to DIMACS 1.
    fn solve(&mut self, assumptions: &[i32]) -> Result<Option<Vec<bool>>, String>;
}

pub struct Cdcl {
    backend: Solver,
    variables: u32,
    scratch: Vec<Lit>,
}

pub(crate) enum Search {
    Sat(Vec<bool>),
    Unsat,
    Limit,
}

impl Cdcl {
    /// The recommended configuration (inprocessing, congruence, sweeping, elimination)
    /// for budgeted queries. Budgets are deterministic work ticks, which bound the
    /// preprocessing and inprocessing passes as well as the search.
    pub(crate) fn for_queries(variables: u32) -> Result<Self, String> {
        Self::from_solver(variables, Solver::new(sat_cdcl::Config::default()))
    }

    /// Install proof logging on a fresh solver, before the first input clause.
    pub(crate) fn with_proof(
        variables: u32,
        sink: impl Write + Send + 'static,
    ) -> Result<Self, String> {
        let mut solver = Self::for_queries(variables)?;
        solver.backend.set_proof(Box::new(sink), ProofFormat::Text);
        Ok(solver)
    }

    /// A single solve over permanent clauses, never under assumptions, within
    /// `max_ticks` of work (including the work of adding the clauses).
    pub(crate) fn search_with_proof_and_ticks(mut self, max_ticks: u64) -> (Result<Search, String>, u64) {
        if self.ticks() > max_ticks {
            let ticks = self.ticks();
            return (Ok(Search::Limit), ticks);
        }
        self.backend.set_tick_limit(Some(max_ticks));
        let status = self.backend.solve();
        let ticks = self.ticks();
        // A terminal result can precede the backend's next budget poll.
        if ticks > max_ticks {
            return (Ok(Search::Limit), ticks);
        }
        if let Err(e) = self.backend.finish_proof() {
            return (Err(format!("writing DRAT proof: {e}")), ticks);
        }
        (self.answer(status), ticks)
    }

    /// Cumulative deterministic work, including clause addition.
    pub(crate) fn ticks(&self) -> u64 {
        self.backend.stats().work_ticks()
    }

    fn from_solver(variables: u32, mut backend: Solver) -> Result<Self, String> {
        if variables > i32::MAX as u32 {
            return Err("DIMACS variable space exhausted".into());
        }
        backend.ensure_vars(variables);
        Ok(Self { backend, variables, scratch: Vec::new() })
    }

    /// Solves under `assumptions` with at most `max_ticks` more work (`None`: unlimited).
    pub(crate) fn search(&mut self, assumptions: &[i32], max_ticks: Option<u64>) -> Result<Search, String> {
        self.convert(assumptions)?;
        let now = self.ticks();
        self.backend.set_tick_limit(max_ticks.map(|t| now.saturating_add(t)));
        let status = self.backend.solve_with_assumptions(&self.scratch);
        self.answer(status)
    }

    fn answer(&self, status: Status) -> Result<Search, String> {
        match status {
            Status::Unsat => Ok(Search::Unsat),
            Status::Unknown => Ok(Search::Limit),
            Status::Sat => (0..self.variables)
                .map(|v| self.backend.model_value(Var::from_index(v).positive())
                    .ok_or("incomplete SAT model".into()))
                .collect::<Result<_, String>>().map(Search::Sat),
        }
    }

    fn convert(&mut self, clause: &[i32]) -> Result<(), String> {
        self.scratch.clear();
        for &value in clause {
            let lit = Lit::from_dimacs(value)
                .filter(|lit| lit.var().index() < self.variables as usize)
                .ok_or_else(|| {
                    format!(
                        "invalid SAT literal {value} for {} variables",
                        self.variables
                    )
                })?;
            self.scratch.push(lit);
        }
        Ok(())
    }
}

impl SatSolver for Cdcl {
    fn new(variables: u32) -> Result<Self, String> {
        Self::from_solver(variables, Solver::default())
    }

    fn add_clause(&mut self, clause: &[i32]) -> Result<(), String> {
        self.convert(clause)?;
        // A contradictory clause permanently makes this solver UNSAT, not invalid.
        self.backend.add_clause(&self.scratch);
        Ok(())
    }

    fn solve(&mut self, assumptions: &[i32]) -> Result<Option<Vec<bool>>, String> {
        match self.search(assumptions, None)? {
            Search::Sat(model) => Ok(Some(model)),
            Search::Unsat => Ok(None),
            Search::Limit => Err("SAT search returned unknown".into()),
        }
    }
}
