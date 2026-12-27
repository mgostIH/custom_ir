//! Fresh, non-incremental proof queries over exactly the clauses of an eager CNF.
use std::{
    io::{self, Write},
    sync::{Arc, Mutex},
};

use sat_types::{Cnf, dimacs::write_dimacs};

use super::{ExactError, Proof};
use crate::{Cdcl, SatSolver, solver::Search};

pub(super) enum Certified {
    /// Value of each CNF variable, by index.
    Sat(Vec<bool>),
    Unsat(Proof),
}

struct ProofOutput(Arc<Mutex<Vec<u8>>>);

impl Write for ProofOutput {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.0.lock().map_err(|_| io::Error::other("poisoned DRAT buffer"))?.write(data)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct DratStats {
    pub clauses: u64,
    pub ticks: u64,
}

pub(super) fn query(cnf: &Cnf, max_ticks: u64) -> Result<Certified, String> {
    query_with_stats(cnf, max_ticks, None).map_err(Into::into)
}

pub(super) fn query_with_stats(
    cnf: &Cnf,
    max_ticks: u64,
    mut stats_out: Option<&mut DratStats>,
) -> Result<Certified, ExactError> {
    let output = Arc::new(Mutex::new(Vec::new()));
    let mut solver = Cdcl::with_proof(cnf.num_vars(), ProofOutput(Arc::clone(&output)))?;
    let mut clause = Vec::new();
    let mut clause_count = 0u64;
    for lits in cnf.clauses() {
        clause.clear();
        clause.extend(lits.iter().map(|lit| lit.to_dimacs()));
        solver.add_clause(&clause)?;
        clause_count = clause_count.saturating_add(1);
        if solver.ticks() > max_ticks {
            if let Some(s) = stats_out.as_deref_mut() {
                s.clauses = clause_count;
                s.ticks = solver.ticks();
            }
            return Err(ExactError::Budget("SAT proof query tick limit exhausted".into()));
        }
    }
    let (search, ticks) = solver.search_with_proof_and_ticks(max_ticks);
    if let Some(s) = stats_out {
        s.clauses = clause_count;
        s.ticks = ticks;
    }
    match search? {
        Search::Sat(bits) => Ok(Certified::Sat(bits)),
        Search::Unsat => {
            let drat = Arc::into_inner(output)
                .ok_or("DRAT writer still attached")?
                .into_inner()
                .map_err(|_| "poisoned DRAT buffer")?;
            if drat != b"0\n" && !drat.ends_with(b"\n0\n") {
                return Err("missing final empty clause in DRAT proof".into());
            }
            // Serialize the original clauses, not the solver's simplified database.
            let mut dimacs = Vec::new();
            write_dimacs(&mut dimacs, cnf).map_err(|e| format!("writing DIMACS formula: {e}"))?;
            Ok(Certified::Unsat(Proof { dimacs, drat }))
        }
        Search::Limit => Err(ExactError::Budget("SAT proof query tick limit exhausted".into())),
    }
}

#[cfg(test)]
mod tests;
