//! Register and may-memory effects over verified L1. Regions describe addresses
//! touched by observed operations, not object bounds or alias classes.

mod address;
mod coalesce;
mod delegation;
mod flow;
mod linked;
mod local;
mod origin;
mod out_writes;
mod summarize;
mod summary;
pub mod registers;

#[cfg(test)]
mod delegation_tests;
#[cfg(test)]
mod progression_tests;
#[cfg(test)]
mod tests;

pub use address::{MAX_LOAD_DEPTH, FreshSite, Link, MemoryRegion, RegionBase, Slot, SlotBase, Stride};
pub use delegation::{summarize_canonical_region_with_variants, summarize_region, summarize_region_with_variants, summarize_variant};
pub use local::{ImportedEffects, Variants, proved_variant};
pub use summarize::{Budget, SummaryError, summarize, summarize_detached, summarize_with_memory};
pub use summary::{
    MAX_CAUSE_SITES, MAX_RANGE_USES, CauseSet, CauseSites, DelegationLimits, Effects,
    FixedReturnCoverage, GroundedAccess, LeafAccess, ParameterAccess, Place, PlacedAccess,
    RangeUse, RegionEffects, RelativePlaces, Transfers, Truncation, UnknownCause, UnknownCauses,
};

pub use linked::{ExportSummary, Placement};
pub use out_writes::{LinkedInitializer, MAX_OUT_WRITES, OutWrite};
pub(crate) use out_writes::clear_of_field;
