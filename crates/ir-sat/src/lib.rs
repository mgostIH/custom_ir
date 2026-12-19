//! Exact fixed-width reasoning over IR bitvectors. No external solver process.
mod aig;
mod blast;
mod frontier;
pub mod check;
pub mod compare;
pub mod concolic;
pub mod contract;
pub mod deobf;
pub mod dep;
pub mod dossier;
pub mod equiv;
pub mod machine;
pub mod path;
pub mod probe;
pub mod prune;
pub mod receipt;
pub mod resolve;
pub mod sink;
pub mod spec;
pub mod symabs;
pub mod rules;
pub mod smtlib;
mod solver;
pub mod theorem;
mod word;

pub use aig::{Aig, Encoded, Lit, Model, Word};
pub use blast::blast;
pub use contract::{
    AccessPoint, Certificate, CheckedAnswer, InconclusiveReason, Precision, ProjectionRequest,
    ReplayedWitness,
};
pub use theorem::{TheoremCountermodel, TheoremFailure};
pub use solver::{Cdcl, SatSolver};
