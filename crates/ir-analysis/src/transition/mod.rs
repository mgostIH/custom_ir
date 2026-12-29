//! Solver-independent transition slicer and structural candidate recovery (§4d.1, §5.8).
//!
//! Everything in this module is purely structural analysis over verified IR.
//! It emits [`TransitionCandidate`] descriptions and never depends on `sat-smt`
//! or issues verification authority.
pub mod boundary;
pub mod candidate;
pub mod coordinate;
pub mod effect;
pub mod recurrence;
pub mod region;

pub use boundary::{BoundaryCandidate, BoundaryRole, CutSet, SiteOrigin, select_cuts, verify_cut_set};
pub use candidate::{TransitionCandidate, TransitionReport, analyze_transitions};
pub use coordinate::{Coordinate, CoordinateRole, classify_coordinates};
pub use effect::{AliasStatus, CallEffect, EffectSummary, MemoryEffect, collect_effects};
pub use recurrence::{RecurrenceHint, recover_recurrences};
pub use region::{EdgeRef, RecurrentRegion, recover_regions};
