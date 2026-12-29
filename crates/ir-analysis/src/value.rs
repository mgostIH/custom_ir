//! Sparse abstract values at block terminators of a verified SSA CFG.

mod analysis;
mod branches;
mod claims;
mod domain;
mod driver;
mod facts;
mod inputs;
mod relations;
mod returns;

#[cfg(test)]
mod tests;

pub use analysis::ValueAnalysis;
pub use driver::ValueError;
pub(crate) use analysis::stored_value;
pub(crate) use inputs::analyze_structural;
pub use inputs::{analyze, analyze_owned, analyze_call_registers, analyze_with_entry_stack_alignment, analyze_with_plain_ram_cell, PlainRamCell};
#[cfg(test)]
pub(crate) use inputs::analyze_verified_with_image;
pub(crate) use inputs::{
    analyze_frame_registers, analyze_frame_registers_cfg, analyze_invocation, analyze_owned_typed,
    analyze_registers, analyze_registers_cfg,
    analyze_verified_with_image_cfg, before_register_write, CallFacts, has_private_spills,
    Preserves, private_reloads, Returns, SpillFacts,
};
pub use returns::ReturnValues;
pub(crate) use returns::return_values;

pub use facts::{
    SaturationCounts, compare_saturation, optimize_with_fact_sources, optimize_with_facts,
    optimize_with_rule_packs,
};
pub(crate) use facts::clean_with_fact_sources;

pub(crate) use domain::transfer_into;
pub use domain::{AbsVal, transfer};
pub use claims::{
    RemainderBasis, RemainderClaim, RemainderEvidence, RemainderExit, RemainderObligations,
    RemainderScope, RemainderTransport, RemainderTrust, RemainderUse, ScopedRemainder,
};
pub use relations::Relation;

use ir_core::ast::{BlockId, Operand};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SatStatus {
    /// A sound proof of no reachable observation, not a missing or timed-out result.
    Unreachable,
    /// No solver projection was built; the baseline is not strengthened.
    NotProjected,
    /// Only some proof objectives were completed; the outer facts remain sound.
    Partial,
    /// The reported facts are optimal for the completed projection, which need not
    /// be exact for the real executions.
    Complete,
}

/// Caller-supplied SAT evidence for a scalar at a terminator. Witnesses are distinct
/// reachable bit patterns from exact projections; they do not enumerate all values.
#[derive(Clone, Debug)]
pub struct SatSample {
    pub function: ir_core::provenance::Address,
    pub block: BlockId,
    pub operand: Operand,
    pub baseline: Option<AbsVal>,
    pub outer: Option<AbsVal>,
    pub status: SatStatus,
    /// Why an incomplete projection or bounds search stopped. Not a proof claim.
    pub stopped: Option<String>,
    pub calls: usize,
    pub projection_exact: bool,
    pub witnesses: Vec<u64>,
}
