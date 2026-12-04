//! Emit counterexample queries for the optional Z3 translation validator
//! (`tools/verify_equiv.py`).
use std::io::{self, Write};

mod cases;

fn main() -> Result<(), String> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (name, query) in cases::all()? {
        writeln!(out, "; case {name}\n{query}").map_err(|error| format!("{name}: {error}"))?;
    }
    out.flush().map_err(|error| error.to_string())
}
