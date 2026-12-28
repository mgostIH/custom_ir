//! Checked segment induction. A segment starts at entry or a fresh cut and
//! ends at the *first* successor cut or exit on each path. The graph supplies
//! the required edges independently of the executor's guarded results.
//!
//! The trusted adapter owns the program semantics, fresh live state (including
//! any ghost slots), and the common input domain. The kernel checks coverage,
//! initiation, preservation, progress and terminal assertions; solver unknown
//! and clipped executions are never proofs. Terms belong to one solver arena.
//! Evidence here is about those formulas, not authority to replace a machine
//! invocation, mint a receipt, or turn a cut countermodel into a replay.

mod check;
mod cut;
mod measure;
mod phase;
mod segment;

pub use check::{Checked, Execution};
pub use cut::{Annotation, Cut, Origin, Progress};
pub use measure::Unsigned;
pub use phase::{Boundary, Edge, Phase, PhaseGraph};
pub use segment::{Arm, Goal};

pub(crate) use check::{Discharge, QueryBudget, query};
pub(crate) use phase::Product;
pub(crate) use segment::{Frontier, Segment};

/// Errors name graph indices, not machine PCs. A cycle lists the closing
/// vertex twice, so even a self-edge has an unambiguous witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    EmptyGraph,
    InvalidCut(usize),
    InvalidTarget { phase: usize, target: usize },
    InvalidBoundary(usize),
    UnreachablePhase(usize),
    UncutCycle(Vec<usize>),
    MovingStutter { phase: usize, side: usize },
    MissingEdge { phase: usize, arm: usize },
    UnexpectedEdge { phase: usize, arm: usize },
    PathBudget { phase: usize },
    MissingRank { from: usize, to: usize },
    RankArity,
    RankWidth,
    InvalidTerm,
    Footprint(String),
    AmbientAssertions,
    EmptyDomain(Origin),
    Refuted { from: Origin, goal: Goal },
    Solver(sat_smt::Reason),
}

impl From<sat_smt::Reason> for Error {
    fn from(reason: sat_smt::Reason) -> Self {
        Self::Solver(reason)
    }
}
