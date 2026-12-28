//! In-process execution, lossless observation journals, and replay comparisons.
#![forbid(unsafe_code)]

pub mod dynamic;
pub mod engines;
pub mod ir_eval_machine;
pub mod journal;
mod rollback;

pub use ir_eval_machine::*;
pub use journal::EventJournal;
pub use rollback::with_checkpoint;
