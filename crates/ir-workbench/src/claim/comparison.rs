use super::*;
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::{RamExit, RamLimits},
    receipt::{Axiom, MachineKind, Program, RamPlan},
    spec::{
        Contract as SpecContract, ExactLimits, SiteAxiomPlan,
        axioms::{AxiomVerdict, compare_with_axioms},
    },
};

use ir_core::ast::{RegId, Width};
use ir_sat::receipt::PremiseId;
use std::collections::BTreeSet;

mod axioms;
mod contract;
mod execution;
mod pinned;
mod sealed;
#[cfg(test)]
mod tests;

pub use axioms::{AxiomSubject, compare_axioms};
use axioms::{authenticate_plan, describe_plan};
#[cfg(test)]
use contract::all_ram_bytes_observed;
use contract::derive_spec_contract;
pub use contract::{ComparisonContract, ComparisonPremise, SubjectScope};
pub use execution::{
    CompareVerdict, Comparison, ComparisonBody, Originals, PropertySummary, compare, compare_properties,
};
use execution::{compare_measured, compare_measured_with_policy, unknown_comparison};
pub use pinned::{
    PinnedComparisonMetadata, PinnedComparisonOptions, PinnedComparisonResult, PinnedStackSpec,
    PreparedPinnedComparison, build_pinned_comparison, callee_saved_gprs, compare_pinned_sealed,
    compare_prepared_pinned, contract_for_prepared_pinned, expected_pinned_contract,
    prepare_pinned_comparison,
};
use pinned::{check_n64_region_aliases, check_writable_code};
pub(super) use sealed::compare_frozen_sealed;
use sealed::compare_spec_sealed_inner;
pub use sealed::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ConditionalEquivalence, EquivalenceRef,
    RelationalProofKind, RelationalVerdict, ReplayedDifference, SpecSealedOutcome, compare_sealed,
    compare_spec_sealed, compare_spec_sealed_with_diagnostics,
};

/// Explicit lift policy forwarded by [`super::snapshot::compare_snapshot`] so
/// frozen snapshot comparisons enforce parity and preserve every assumption in
/// the sealed [`ComparisonContract`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct SnapshotSidePolicy {
    pub default_mxcsr: bool,
    pub aligned_loads: bool,
    pub include_exceptions: bool,
    pub is_x86: bool,
}

#[derive(Clone, Eq, PartialEq)]
struct SubjectAuthKey {
    sha1: String,
    placement: ir_image::Placement,
    entry: Address,
    machine: ir_analysis::receipt::subject::MachineKind,
    boundary: Option<arch_common::call::ReturnBoundary>,
    mxcsr: bool,
}

impl SubjectAuthKey {
    fn of(subject: &AxiomSubject) -> Self {
        Self {
            sha1: subject.image_digest().to_owned(),
            placement: subject.image_placement(),
            entry: subject.program.entry(),
            machine: subject.program.machine(),
            boundary: subject.program.boundary(),
            mxcsr: subject.mxcsr,
        }
    }
}

struct AuthenticatedPlan {
    plan: Arc<SiteAxiomPlan>,
    subject: SubjectAuthKey,
}
