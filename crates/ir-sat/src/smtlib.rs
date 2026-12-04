//! Offline SMT-LIB2 solving with the sibling `sat-smt` solver: the native
//! replacement for the external `z3` CLI on the exporter's fixed-width queries.
use sat_smt::{Config, SolveResult, smtlib::run_script};

pub use sat_smt::UnsatCert;

/// The answer to one `check-sat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Sat,
    /// UNSAT, with how it was established.
    Unsat(UnsatCert),
    /// An exhausted budget or an undecided input: never a verdict.
    Unknown(String),
}

impl Answer {
    /// `sat`, `unsat` or `unknown`, as an SMT-LIB2 solver prints it.
    pub fn word(&self) -> &'static str {
        match self {
            Self::Sat => "sat",
            Self::Unsat(_) => "unsat",
            Self::Unknown(_) => "unknown",
        }
    }
}

/// Deterministic per-query budget (CDCL ticks plus gate work) for [`solve_with`].
pub const DEFAULT_TICKS: u64 = 2_000_000_000;

/// Runs a script and returns the answer to each of its `check-sat` commands.
pub fn solve(script: &str) -> Result<Vec<Answer>, String> {
    solve_with(script, Some(DEFAULT_TICKS))
}

/// [`solve`] with an explicit per-`check-sat` tick budget (`None`: unlimited).
pub fn solve_with(script: &str, tick_limit: Option<u64>) -> Result<Vec<Answer>, String> {
    let config = Config { tick_limit, ..Config::default() };
    let (_, results) = run_script(script, config)?;
    Ok(results
        .into_iter()
        .map(|r| match r {
            SolveResult::Sat(_) => Answer::Sat,
            SolveResult::Unsat(cert) => Answer::Unsat(cert),
            SolveResult::Unknown(reason) => Answer::Unknown(reason.to_string()),
        })
        .collect())
}
