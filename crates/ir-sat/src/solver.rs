//! Only this adapter depends on the external solver's types. The boundary uses
//! signed DIMACS literals, temporary assumptions, and total SAT models.
use sat_cdcl::Solver;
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
    pub(crate) fn for_queries(variables: u32) -> Result<Self, String> {
        // The backend's conflict limit is a search limit. Disable its independent
        // preprocessing passes for these budgeted queries, not for other users.
        let config = sat_cdcl::Config {
            subsume: false,
            inprocess_int: 0,
            vivify_int: 0,
            walk_enabled: false,
            ..sat_cdcl::Config::baseline()
        };
        Self::from_solver(variables, Solver::new(config))
    }

    pub(crate) fn conflicts(&self) -> u64 {
        self.backend.stats().conflicts
    }

    fn from_solver(variables: u32, mut backend: Solver) -> Result<Self, String> {
        if variables > i32::MAX as u32 {
            return Err("DIMACS variable space exhausted".into());
        }
        backend.ensure_vars(variables);
        Ok(Self { backend, variables, scratch: Vec::new() })
    }

    pub(crate) fn search(&mut self, assumptions: &[i32], limit: Option<u64>) -> Result<Search, String> {
        self.convert(assumptions)?;
        self.backend.set_conflict_limit(limit);
        match self.backend.solve_with_assumptions(&self.scratch) {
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
