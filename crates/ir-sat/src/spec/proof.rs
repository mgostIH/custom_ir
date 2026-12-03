//! Fresh, non-incremental proof queries over the AIG's original DIMACS clauses.
use std::{
    io::{self, Write},
    sync::{Arc, Mutex},
};

use super::Proof;
use crate::{Aig, Cdcl, Lit, Model, SatSolver, solver::Search};

pub(super) enum Certified {
    Sat(Model),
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

pub(super) fn query(aig: &Aig, assertions: &[Lit], max_conflicts: u64) -> Result<Certified, String> {
    let output = Arc::new(Mutex::new(Vec::new()));
    // Record exactly the input given to the solver, before it drops satisfied
    // clauses or simplifies any clause using root propagation.
    let (solver, dimacs) = aig.emit_cnf(
        assertions,
        |variables, clauses| {
            let solver = Cdcl::with_proof(variables, ProofOutput(Arc::clone(&output)))?;
            let mut dimacs = Vec::new();
            writeln!(dimacs, "p cnf {variables} {clauses}").map_err(dimacs_error)?;
            Ok((solver, dimacs))
        },
        |(solver, dimacs), clause| {
            solver.add_clause(clause)?;
            for lit in clause {
                write!(dimacs, "{lit} ").map_err(dimacs_error)?;
            }
            dimacs.write_all(b"0\n").map_err(dimacs_error)
        },
    )?;
    match solver.search_with_proof(max_conflicts)? {
        Search::Sat(bits) => Ok(Certified::Sat(Model(bits))),
        Search::Unsat => {
            let drat = Arc::into_inner(output)
                .ok_or("DRAT writer still attached")?
                .into_inner()
                .map_err(|_| "poisoned DRAT buffer")?;
            if drat != b"0\n" && !drat.ends_with(b"\n0\n") {
                return Err("missing final empty clause in DRAT proof".into());
            }
            Ok(Certified::Unsat(Proof { dimacs, drat }))
        }
        Search::Limit => Err("SAT proof query conflict limit exhausted".into()),
    }
}

fn dimacs_error(error: io::Error) -> String {
    format!("writing DIMACS formula: {error}")
}

#[cfg(test)]
mod tests;
