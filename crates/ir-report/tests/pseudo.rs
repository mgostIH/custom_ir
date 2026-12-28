#![allow(
    clippy::unwrap_used,
    reason = "fixture construction and expected output are test assertions"
)]

#[path = "pseudo/clean.rs"]
mod clean;
#[path = "pseudo/visitor.rs"]
mod visitor;
#[path = "pseudo/pass2.rs"]
mod pass2;
#[path = "pseudo/anchored_locals.rs"]
mod anchored_locals;

// Keep the original root-level test names for exact test filters.
include!("pseudo/helpers.rs");
include!("pseudo/predicates.rs");
include!("pseudo/control_flow.rs");
include!("pseudo/spills.rs");
include!("pseudo/observers.rs");
include!("pseudo/indexed_calls.rs");
include!("pseudo/dispatch.rs");
include!("pseudo/flags.rs");
include!("pseudo/call_arguments.rs");
include!("pseudo/tail_calls.rs");
include!("pseudo/expressions.rs");
include!("pseudo/call_results.rs");
include!("pseudo/clobbers.rs");
include!("pseudo/preservation.rs");
include!("pseudo/continuations.rs");
include!("pseudo/presentation.rs");
