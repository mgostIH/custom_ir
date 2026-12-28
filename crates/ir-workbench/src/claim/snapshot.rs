//! Sealed conditional claims and equivalence checks over frozen code snapshots.
//!
//! Every verdict produced by [`check_snapshot`] or [`compare_snapshot`] binds
//! an explicit [`AssumesFrozenFetchWindow`] premise and a sealed
//! [`SnapshotOrigin`] (either [`SnapshotOriginView::SandboxEvaluated`] or
//! [`SnapshotOriginView::DetachedBytes`]). Frozen snapshot verdicts NEVER
//! produce `ProvedOnMachine` or `ClosedEquivalence`, and no sealed token in
//! this module implements `Deserialize`.
//!
//! ```compile_fail,E0308
//! use ir_workbench::claim::{ProvedOnMachine, snapshot::FrozenDecision};
//! fn promote(d: FrozenDecision) -> ProvedOnMachine { d.into() }
//! ```
//! ```compile_fail,E0308
//! use ir_workbench::claim::{ClosedEquivalence, snapshot::FrozenConditionalEquivalence};
//! fn promote(c: FrozenConditionalEquivalence) -> ClosedEquivalence { c.into() }
//! ```
//! ```compile_fail,E0277
//! use ir_workbench::claim::snapshot::SnapshotOrigin;
//! let _: SnapshotOrigin = serde_json::from_str("{}").unwrap();
//! ```
//! ```compile_fail,E0277
//! use ir_workbench::claim::snapshot::FrozenDecision;
//! let _: FrozenDecision = serde_json::from_str("{}").unwrap();
//! ```
//! ```compile_fail,E0277
//! use ir_workbench::claim::snapshot::FrozenConditionalEquivalence;
//! let _: FrozenConditionalEquivalence = serde_json::from_str("{}").unwrap();
//! ```
//! ```compile_fail,E0599
//! use ir_workbench::claim::snapshot::{FrozenSubject, FrozenSubjectOptions, SnapshotOrigin};
//! # fn forge(d: ir_analysis::snapshot::SnapshotDiscovery, o: SnapshotOrigin) {
//! let _ = FrozenSubject::new(d, o, FrozenSubjectOptions::default());
//! # }
//! ```

use arch_common::{Isa, Lifter, MachineTarget, sha256::Sha256};
use ir_analysis::{
    Pc,
    discover::Limits as DiscoveryLimits,
    snapshot::{CodeSnapshot, SnapshotDiscovery, SnapshotKey, discover_snapshot},
};
use ir_sat::compare::{self, Contract as CompareContract, Observe, Side};

use super::{
    AddressGuardPolicy, CheckError, CheckQuery, CheckedConclusion, CompareBlocker, ComparisonBody,
    ComparisonContract, ComparisonPremise, ConclusionScope, ConclusionStatus, ControlIssue,
    DomainSummary, Failure, IrSubject, LocalProofSummary, MachineSubject, OpenControlReason,
    Outcome, PremiseSummary, Property, QueryLimits, QueryTelemetry, ReachabilityResult,
    ReachabilitySummary, RelationalProofKind, RelationalVerdict, ReplayedDifference, Subject,
    SubjectData, Witness, assertion, bounds,
    comparison::{SnapshotSidePolicy, compare_frozen_sealed},
    control::machine_return,
    dependency, reach, sinks,
    solve::{Observation, QueryContext, reach_text},
};
use ir_analysis::frame::FrameContract;
use ir_core::provenance::{Address, Site};
use ir_passes::ReadOnlyImage;
use ir_sat::path::SolverBudget;
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub mod emitter;
pub mod journal;
#[cfg(test)]
mod journal_tests;
pub mod preservation;

fn sha256_hex(bytes: &[u8]) -> String {
    let mut sha = Sha256::new();
    sha.update(bytes);
    arch_common::hex_bytes(&sha.finish())
}

/// Explicit conditional premise stating that instruction fetch over
/// `[base, base + len)` in `context` returns the exact bytes committed by
/// `digest`.
///
/// Contains zero session-local epoch counters and does not implement `Deserialize`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct AssumesFrozenFetchWindow {
    digest: SnapshotKey,
    base: u64,
    len: usize,
    context: u32,
}

impl AssumesFrozenFetchWindow {
    fn from_snapshot(snapshot: &CodeSnapshot) -> Self {
        let placement = snapshot.placement();
        Self {
            digest: snapshot.key(),
            base: placement.base(),
            len: placement.len(),
            context: placement.arch_context().0,
        }
    }

    pub const fn digest(&self) -> SnapshotKey {
        self.digest
    }

    pub const fn base(&self) -> u64 {
        self.base
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        false
    }

    pub const fn context(&self) -> u32 {
        self.context
    }

    pub fn to_premise_summary(&self) -> PremiseSummary {
        PremiseSummary {
            kind: "assumes_frozen_fetch_window",
            id: Some(self.digest.to_hex()),
            detail: Some(format!(
                "base={:#x}:len={}:ctx{}",
                self.base, self.len, self.context
            )),
        }
    }

    fn to_json(&self) -> Value {
        json!({
            "kind": "assumes_frozen_fetch_window",
            "digest": self.digest.to_hex(),
            "base": self.base,
            "len": self.len,
            "context": self.context,
        })
    }
}

/// Adapter-reported observation at one stop, never a proof of publication.
/// The sparse content key and the selected fetch window are bound separately.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CaptureProvenance {
    pub cursor: ir_runtime::journal::Cursor,
    pub epoch: ir_protocol::Epoch,
    pub coverage: ir_protocol::CoverageKind,
    pub mapping: ir_protocol::Mapping,
    pub bundle_key: SnapshotKey,
    pub window_key: SnapshotKey,
}

impl Serialize for CaptureProvenance {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use ir_protocol::{CoverageKind, SharingEvidence};
        let sharing = match self.mapping.sharing_evidence {
            SharingEvidence::Unknown => json!({"kind": "unknown"}),
            SharingEvidence::Anonymous => json!({"kind": "anonymous"}),
            SharingEvidence::PrivateFile { backing_id } => json!({"kind": "private_file", "backing_id": backing_id}),
            SharingEvidence::SharedBacking { backing_id } => json!({"kind": "shared_backing", "backing_id": backing_id}),
        };
        json!({
            "session": self.cursor.session.get(), "branch": self.cursor.branch.get(),
            "sequence": self.cursor.sequence.get(), "epoch": self.epoch.0,
            "coverage": match self.coverage {
                CoverageKind::JournalObserved => "journal_observed",
                CoverageKind::StopBoundaryOnly => "stop_boundary_only",
            },
            "base": self.mapping.span.start, "len": self.mapping.span.len,
            "backing_incarnation_id": self.mapping.backing_incarnation_id,
            "backing_offset": self.mapping.backing_offset,
            "permissions": self.mapping.permissions.bits(), "sharing_evidence": sharing,
            "bundle_key": self.bundle_key.to_hex(), "window_key": self.window_key.to_hex(),
        }).serialize(serializer)
    }
}

/// Read-only view of a sealed [`SnapshotOrigin`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SnapshotOriginView<'a> {
    SandboxEvaluated {
        output_key: SnapshotKey,
        producer_digest: &'a str,
        producer_entry: Pc,
        stop_reason: &'a str,
    },
    DetachedBytes {
        digest: &'a str,
        capture: Option<&'a CaptureProvenance>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum SnapshotOriginKind {
    SandboxEvaluated {
        output_key: SnapshotKey,
        producer_digest: String,
        producer_entry: Pc,
        stop_reason: String,
    },
    DetachedBytes {
        digest: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        capture: Option<Box<CaptureProvenance>>,
    },
}

/// Provenance record for a frozen code snapshot.
///
/// The inner representation is private and does not implement `Deserialize`,
/// preventing JSON or struct-literal forgery, and [`FrozenSubject::from_snapshot`] checks
/// that `SandboxEvaluated::output_key` matches the exact [`SnapshotKey`] (bytes,
/// placement, target, context, and policy) so an origin cannot be cloned onto
/// another snapshot. Because `ir-workbench` does not depend on `ir-eval` outside
/// `[dev-dependencies]`, [`Self::from_trusted_sandbox_evaluation`] is a
/// trusted-materializer boundary constructor rather than a cross-crate
/// unforgeable capability; callers outside verified materializers must use
/// [`Self::detached_bytes`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct SnapshotOrigin(SnapshotOriginKind);

fn is_lowercase_hex_digest(text: &str) -> bool {
    matches!(text.len(), 40 | 64)
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

impl SnapshotOrigin {
    /// Mint a [`SnapshotOriginView::DetachedBytes`] origin bound to the exact
    /// SHA-256 digest of `snapshot.bytes()`.
    pub fn detached_bytes(snapshot: &CodeSnapshot) -> Self {
        Self(SnapshotOriginKind::DetachedBytes {
            digest: sha256_hex(snapshot.bytes()),
            capture: None,
        })
    }

    /// Record a live adapter's report on detached bytes. Like all detached
    /// origins this is conditional, not an authentication capability.
    pub fn from_observation(snapshot: &CodeSnapshot, capture: CaptureProvenance) -> Result<Self, String> {
        let place = snapshot.placement();
        if capture.window_key != snapshot.key()
            || capture.mapping.validate(place.target()).is_err()
            || capture.mapping.span.start != place.base()
            || capture.mapping.span.len != place.len() as u64
            || !capture.mapping.permissions.executable()
        {
            return Err("capture does not describe this executable snapshot".into());
        }
        Ok(Self(SnapshotOriginKind::DetachedBytes {
            digest: sha256_hex(snapshot.bytes()),
            capture: Some(Box::new(capture)),
        }))
    }

    pub fn capture(&self) -> Option<&CaptureProvenance> {
        match &self.0 {
            SnapshotOriginKind::DetachedBytes { capture, .. } => capture.as_deref(),
            SnapshotOriginKind::SandboxEvaluated { .. } => None,
        }
    }

    /// Trusted-materializer boundary constructor recording a
    /// [`SnapshotOriginView::SandboxEvaluated`] origin bound to `snapshot.key()`.
    ///
    /// Intended solely for verified sandbox materializers (such as
    /// `ir_sdk::frozen::materialize`). Validates that `producer_digest` is a
    /// lowercase hex SHA-1 (40 chars) or SHA-256 (64 chars) digest and
    /// `stop_reason` is non-empty, and binds `output_key` to `snapshot.key()`
    /// so this origin cannot be transplanted onto different bytes, VAs,
    /// contexts, or policies.
    pub fn from_trusted_sandbox_evaluation(
        snapshot: &CodeSnapshot,
        producer_digest: impl Into<String>,
        producer_entry: Address,
        stop_reason: impl Into<String>,
    ) -> Result<Self, String> {
        let producer_digest = producer_digest.into();
        let stop_reason = stop_reason.into();
        if !is_lowercase_hex_digest(&producer_digest) {
            return Err(
                "sandbox origin requires a lowercase hex SHA-1 (40) or SHA-256 (64) producer digest"
                    .into(),
            );
        }
        if stop_reason.is_empty() {
            return Err("sandbox origin requires a non-empty stop reason".into());
        }
        Ok(Self(SnapshotOriginKind::SandboxEvaluated {
            output_key: snapshot.key(),
            producer_digest,
            producer_entry: Pc::from(producer_entry),
            stop_reason,
        }))
    }

    /// Rebind a verified origin solely for a `CommitPoint::Exit -> Terminator`
    /// observation upgrade over identical bytes, placement, target, context,
    /// and lifting flags.
    pub fn for_policy_re_lift(
        &self,
        original: &CodeSnapshot,
        relifted: &CodeSnapshot,
    ) -> Result<Self, String> {
        self.verify_against(original)?;
        if original.placement() != relifted.placement() || original.bytes() != relifted.bytes() {
            return Err("policy re-lift cannot change snapshot placement or bytes".into());
        }
        let op = original.policy();
        let rp = relifted.policy();
        if op.policy_version != rp.policy_version
            || op.include_exceptions != rp.include_exceptions
            || op.default_mxcsr != rp.default_mxcsr
            || op.aligned_loads != rp.aligned_loads
            || op.commits != ir_core::observation::CommitPoint::Exit
            || rp.commits != ir_core::observation::CommitPoint::Terminator
        {
            return Err(
                "policy re-lift permits only CommitPoint::Exit -> Terminator with identical lift flags"
                    .into(),
            );
        }
        Ok(match &self.0 {
            SnapshotOriginKind::SandboxEvaluated {
                output_key: _,
                producer_digest,
                producer_entry,
                stop_reason,
            } => Self(SnapshotOriginKind::SandboxEvaluated {
                output_key: relifted.key(),
                producer_digest: producer_digest.clone(),
                producer_entry: *producer_entry,
                stop_reason: stop_reason.clone(),
            }),
            SnapshotOriginKind::DetachedBytes { digest, capture } => Self(SnapshotOriginKind::DetachedBytes {
                digest: digest.clone(),
                capture: capture.as_deref().map(|record| Box::new(CaptureProvenance {
                    window_key: relifted.key(), ..*record
                })),
            }),
        })
    }

    pub fn view(&self) -> SnapshotOriginView<'_> {
        match &self.0 {
            SnapshotOriginKind::SandboxEvaluated {
                output_key,
                producer_digest,
                producer_entry,
                stop_reason,
            } => SnapshotOriginView::SandboxEvaluated {
                output_key: *output_key,
                producer_digest,
                producer_entry: *producer_entry,
                stop_reason,
            },
            SnapshotOriginKind::DetachedBytes { digest, capture } => {
                SnapshotOriginView::DetachedBytes { digest, capture: capture.as_deref() }
            }
        }
    }

    pub const fn is_sandbox_evaluated(&self) -> bool {
        matches!(self.0, SnapshotOriginKind::SandboxEvaluated { .. })
    }

    pub const fn is_detached(&self) -> bool {
        matches!(self.0, SnapshotOriginKind::DetachedBytes { .. })
    }

    fn verify_against(&self, snapshot: &CodeSnapshot) -> Result<(), String> {
        match &self.0 {
            SnapshotOriginKind::DetachedBytes { digest, capture } => {
                if capture.as_ref().is_some_and(|record| record.window_key != snapshot.key()) {
                    return Err("capture origin window key mismatch".into());
                }
                let actual = sha256_hex(snapshot.bytes());
                if *digest != actual {
                    return Err(format!(
                        "detached snapshot origin digest mismatch: expected {actual}, got {digest}"
                    ));
                }
            }
            SnapshotOriginKind::SandboxEvaluated { output_key, .. } => {
                let actual = snapshot.key();
                if *output_key != actual {
                    return Err(format!(
                        "sandbox snapshot origin output key mismatch: expected {actual}, got {output_key}"
                    ));
                }
            }
        }
        Ok(())
    }
}

/// Analysis options bound into a [`FrozenSubject`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FrozenSubjectOptions {
    pub ordinary_ram: bool,
    pub private_stack: bool,
    pub aligned_loads: bool,
    pub default_mxcsr: bool,
}

fn static_lifter_for(target: MachineTarget) -> &'static dyn Lifter {
    match target.profile().isa() {
        Isa::X86_64 => &arch_x86::X86,
        Isa::Gba => &arch_gba::Gba,
        Isa::MipsO32 => &arch_mips::Vr4300,
    }
}

/// Reconstruct the architecture and lift policy committed to by this snapshot.
pub fn trusted_lifter_for(snapshot: &CodeSnapshot) -> Box<dyn Lifter> {
    let policy = snapshot.policy();
    match snapshot.placement().target().profile().isa() {
        Isa::X86_64 => {
            let mut view = if policy.include_exceptions {
                arch_x86::AnalysisView::LOSSLESS
            } else {
                arch_x86::assume_canonical_memory_and_control_targets()
            };
            if policy.default_mxcsr {
                view = view.and_default_mxcsr();
            }
            Box::new(view)
        }
        Isa::Gba => Box::new(arch_gba::Gba),
        Isa::MipsO32 => Box::new(MipsSnapshotLifter {
            aligned_loads: policy.aligned_loads,
        }),
    }
}

struct MipsSnapshotLifter {
    aligned_loads: bool,
}

impl Lifter for MipsSnapshotLifter {
    fn specialized(&self) -> bool {
        self.aligned_loads
    }

    fn register(&self, id: ir_core::ast::RegId) -> Option<arch_common::RegDesc> {
        arch_mips::Vr4300.register(id)
    }

    fn format_instruction(&self, w: arch_common::Window<'_>) -> Option<(usize, String)> {
        arch_mips::Vr4300.format_instruction(w)
    }

    fn lift(&self, w: arch_common::Window<'_>) -> Result<arch_common::Lifted, String> {
        arch_mips::Vr4300.lift_with_load_contract(w, self.aligned_loads.into())
    }
}

/// Sealed proof subject binding a trusted workbench-discovered snapshot, its
/// [`SnapshotOrigin`], and its explicit [`AssumesFrozenFetchWindow`] premise.
///
/// Discovery is always performed internally with the target- and policy-selected
/// lifter so callers cannot substitute a dishonest or guard-stripping lifter.
pub struct FrozenSubject {
    discovery: SnapshotDiscovery,
    origin: SnapshotOrigin,
    premise: AssumesFrozenFetchWindow,
    options: FrozenSubjectOptions,
    address_guard_policy: AddressGuardPolicy,
}

impl FrozenSubject {
    /// Discover `entry` inside `snapshot` using the workbench-selected lifter
    /// for `snapshot.policy()`, then validate and bind its origin and premise.
    pub fn from_snapshot(
        snapshot: &CodeSnapshot,
        entry: Address,
        origin: SnapshotOrigin,
        options: FrozenSubjectOptions,
    ) -> Result<Self, String> {
        let placement = snapshot.placement();
        let policy = snapshot.policy();
        origin.verify_against(snapshot)?;
        if entry.context != placement.arch_context()
            || !placement.extent().contains_range(entry.pc, 1)
        {
            return Err("frozen snapshot entry lies outside its placement extent".into());
        }
        let isa = placement.target().profile().isa();
        if options.default_mxcsr && isa != Isa::X86_64 {
            return Err("default_mxcsr applies only to x86-64 frozen snapshots".into());
        }
        if options.aligned_loads && isa != Isa::MipsO32 {
            return Err("aligned_loads applies only to N64 MIPS frozen snapshots".into());
        }
        if options.default_mxcsr != policy.default_mxcsr {
            return Err(
                "frozen subject default_mxcsr option disagrees with snapshot lift policy".into(),
            );
        }
        if options.aligned_loads != policy.aligned_loads {
            return Err(
                "frozen subject aligned_loads option disagrees with snapshot lift policy".into(),
            );
        }
        let lifter = trusted_lifter_for(snapshot);
        let discovery = discover_snapshot(snapshot, entry, DiscoveryLimits::default(), lifter.as_ref())
            .map_err(|e| e.to_string())?;
        if !discovery.readonly().is_empty() {
            return Err("frozen snapshot subject requires an empty immutable-data view".into());
        }
        let address_guard_policy = match isa {
            Isa::X86_64 if policy.include_exceptions => AddressGuardPolicy::Retained,
            Isa::X86_64 => AddressGuardPolicy::AssumeCanonicalMemoryAndControlTargets,
            Isa::Gba | Isa::MipsO32 => AddressGuardPolicy::NotApplicable,
        };
        Ok(Self {
            discovery,
            origin,
            premise: AssumesFrozenFetchWindow::from_snapshot(snapshot),
            options,
            address_guard_policy,
        })
    }

    pub const fn discovery(&self) -> &SnapshotDiscovery {
        &self.discovery
    }

    pub const fn snapshot(&self) -> &CodeSnapshot {
        self.discovery.snapshot()
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.premise
    }

    pub fn target(&self) -> MachineTarget {
        self.discovery.snapshot().placement().target()
    }

    pub const fn options(&self) -> FrozenSubjectOptions {
        self.options
    }

    pub const fn address_guard_policy(&self) -> AddressGuardPolicy {
        self.address_guard_policy
    }
}

/// Property statement bound to a frozen snapshot proof or witness.
#[derive(Clone, Debug)]
pub struct FrozenStatement {
    entry: Address,
    query: String,
    sites: Vec<Site>,
    observation: Property,
    domain: DomainSummary,
}

impl FrozenStatement {
    pub const fn entry(&self) -> Address {
        self.entry
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn sites(&self) -> &[Site] {
        &self.sites
    }

    pub const fn observation(&self) -> Property {
        self.observation
    }

    pub const fn domain(&self) -> &DomainSummary {
        &self.domain
    }
}

/// Local lifted-CFG proof recorded before checking snapshot control closure.
pub struct FrozenLocalProof {
    statement: FrozenStatement,
    method: &'static str,
    facts: Value,
}

impl FrozenLocalProof {
    pub const fn statement(&self) -> &FrozenStatement {
        &self.statement
    }

    pub const fn method(&self) -> &'static str {
        self.method
    }

    pub const fn facts(&self) -> &Value {
        &self.facts
    }
}

/// Sealed conditional property claim over a frozen snapshot.
/// Cannot be converted into `ProvedOnMachine` or deserialized.
pub struct FrozenConditionalClaim {
    local: FrozenLocalProof,
    premise: AssumesFrozenFetchWindow,
    origin: SnapshotOrigin,
}

impl FrozenConditionalClaim {
    pub const fn local(&self) -> &FrozenLocalProof {
        &self.local
    }

    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.premise
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }
}

/// Sealed concrete replay witness over a frozen snapshot.
pub struct FrozenWitnessClaim {
    statement: FrozenStatement,
    premise: AssumesFrozenFetchWindow,
    origin: SnapshotOrigin,
    replay: Vec<Witness>,
}

impl FrozenWitnessClaim {
    pub const fn statement(&self) -> &FrozenStatement {
        &self.statement
    }

    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.premise
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    pub fn witnesses(&self) -> &[Witness] {
        &self.replay
    }
}

/// Sealed inconclusive outcome over a frozen snapshot.
pub struct FrozenInconclusive {
    premise: AssumesFrozenFetchWindow,
    origin: SnapshotOrigin,
    domain: DomainSummary,
    reason: Failure,
    local: Option<FrozenLocalProof>,
}

impl FrozenInconclusive {
    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.premise
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    pub const fn domain(&self) -> &DomainSummary {
        &self.domain
    }

    pub const fn reason(&self) -> &Failure {
        &self.reason
    }

    pub const fn local(&self) -> Option<&FrozenLocalProof> {
        self.local.as_ref()
    }
}

fn bound_premises(premise: &AssumesFrozenFetchWindow, domain: &DomainSummary) -> Vec<PremiseSummary> {
    let mut out = vec![premise.to_premise_summary()];
    if domain.default_mxcsr {
        out.push(PremiseSummary {
            kind: "default_mxcsr",
            id: Some(arch_common::hex_bytes(
                ir_sat::receipt::PremiseId::default_mxcsr().key().bytes(),
            )),
            detail: None,
        });
    }
    if domain.aligned_loads {
        out.push(PremiseSummary {
            kind: "aligned_loads",
            id: None,
            detail: None,
        });
    }
    out
}

fn bound_premises_json(premise: &AssumesFrozenFetchWindow, domain: &DomainSummary) -> Vec<Value> {
    let mut out = vec![premise.to_json()];
    if domain.default_mxcsr {
        out.push(json!({
            "kind": "default_mxcsr",
            "id": arch_common::hex_bytes(
                ir_sat::receipt::PremiseId::default_mxcsr().key().bytes(),
            ),
        }));
    }
    if domain.aligned_loads {
        out.push(json!({
            "kind": "aligned_loads",
        }));
    }
    out
}

/// Sealed verdict returned by [`check_snapshot`].
///
/// Distinct from `Decision` and `ProvedOnMachine`: a frozen snapshot check
/// always yields a conditional claim, a witness, or unknown.
pub enum FrozenDecision {
    Conditional(FrozenConditionalClaim),
    Witnessed(FrozenWitnessClaim),
    Unknown(FrozenInconclusive),
}

impl FrozenDecision {
    pub const fn status(&self) -> &'static str {
        match self {
            Self::Conditional(_) => "conditional",
            Self::Witnessed(_) => "witnessed",
            Self::Unknown(_) => "unknown",
        }
    }

    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        match self {
            Self::Conditional(c) => c.premise(),
            Self::Witnessed(w) => w.premise(),
            Self::Unknown(u) => u.premise(),
        }
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        match self {
            Self::Conditional(c) => c.origin(),
            Self::Witnessed(w) => w.origin(),
            Self::Unknown(u) => u.origin(),
        }
    }

    pub const fn domain(&self) -> &DomainSummary {
        match self {
            Self::Conditional(c) => c.local().statement().domain(),
            Self::Witnessed(w) => w.statement().domain(),
            Self::Unknown(u) => u.domain(),
        }
    }

    pub const fn issue(&self) -> Option<ControlIssue> {
        if let Self::Unknown(u) = self
            && let Failure::Control(issue) = u.reason()
        {
            Some(*issue)
        } else {
            None
        }
    }

    pub const fn local(&self) -> Option<&FrozenLocalProof> {
        match self {
            Self::Conditional(c) => Some(c.local()),
            Self::Witnessed(_) => None,
            Self::Unknown(u) => u.local(),
        }
    }

    pub fn conclusion(&self, reachability: &ReachabilityResult) -> CheckedConclusion {
        let status = match self {
            Self::Conditional(_) => ConclusionStatus::Conditional,
            Self::Witnessed(_) => ConclusionStatus::Witnessed,
            Self::Unknown(_) => ConclusionStatus::Unknown,
        };
        let control_coverage = match self {
            Self::Conditional(_) => "conditional",
            Self::Witnessed(_) => "replay",
            Self::Unknown(u) if matches!(u.reason(), Failure::Control(_)) => "open",
            Self::Unknown(_) => "undetermined",
        };
        let domain = self.domain().clone();
        let premises = bound_premises(self.premise(), &domain);
        let local_proof = match self {
            Self::Unknown(u) => u.local().map(|l| LocalProofSummary {
                scope: ConclusionScope::FrozenSnapshot,
                proposition: l.statement().observation(),
                method: l.method(),
                query: l.statement().query().to_owned(),
                sites: l.statement().sites().to_vec(),
                domain: l.statement().domain().clone(),
                premises: bound_premises(u.premise(), l.statement().domain()),
            }),
            Self::Conditional(_) | Self::Witnessed(_) => None,
        };
        let statement = match self {
            Self::Conditional(c) => Some(c.local().statement()),
            Self::Witnessed(w) => Some(w.statement()),
            Self::Unknown(_) => None,
        };
        let (proposition, query, sites) = if let Some(stmt) = statement {
            (
                Some(stmt.observation()),
                stmt.query().to_owned(),
                stmt.sites().to_vec(),
            )
        } else {
            (None, String::new(), Vec::new())
        };
        let proof_method = match self {
            Self::Conditional(c) => Some(c.local().method()),
            Self::Witnessed(_) | Self::Unknown(_) => None,
        };
        let evidence_refs = match self {
            Self::Witnessed(w) => w
                .witnesses()
                .iter()
                .enumerate()
                .map(|(i, _)| format!("replay:{i}"))
                .collect(),
            Self::Unknown(u) => vec![format!("inconclusive:{}", u.reason())],
            Self::Conditional(_) => proof_method
                .map(|m| vec![format!("method:{m}")])
                .unwrap_or_default(),
        };
        CheckedConclusion {
            status,
            scope: ConclusionScope::FrozenSnapshot,
            proposition,
            query,
            sites,
            domain: Some(domain),
            premises,
            observation_policy: ConclusionScope::FrozenSnapshot,
            control_coverage,
            proof_method,
            local_proof,
            reachability: ReachabilitySummary {
                status: reachability.status().as_str(),
                requirement: reachability.requirement(),
                reason: reachability.reason().map(str::to_owned),
            },
            evidence_refs,
        }
    }
}

/// Complete sealed result of running one query via [`check_snapshot`].
pub struct FrozenCheckResult {
    entry: Address,
    decision: FrozenDecision,
    reachability: ReachabilityResult,
    telemetry: QueryTelemetry,
    outcome: Outcome,
    detail: String,
    record: Value,
}

impl FrozenCheckResult {
    pub const fn entry(&self) -> Address {
        self.entry
    }

    pub const fn decision(&self) -> &FrozenDecision {
        &self.decision
    }

    pub fn conclusion(&self) -> CheckedConclusion {
        self.decision.conclusion(&self.reachability)
    }

    pub const fn reachability(&self) -> &ReachabilityResult {
        &self.reachability
    }

    pub const fn telemetry(&self) -> &QueryTelemetry {
        &self.telemetry
    }

    pub const fn outcome(&self) -> Outcome {
        self.outcome
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub fn into_record(self) -> Value {
        self.record
    }
}

impl Serialize for FrozenCheckResult {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.record.serialize(s)
    }
}

fn assess_snapshot_control(subject: &FrozenSubject) -> Option<ControlIssue> {
    use OpenControlReason::{
        DirectReentry, FrameRecoveryFailed, IndirectCall, MissingMachineProvenance, OpaqueCall,
        SyntheticExit, UnresolvedJump,
    };
    let discovery = subject.discovery();
    let entry = discovery.entry();
    let body = discovery.body();
    let blocks = &body.function().blocks;
    let provenance = body.provenance();
    let make_issue = |kind,
                      block: Option<ir_core::ast::BlockId>,
                      call: Option<ir_analysis::discover::DirectCallSite>| {
        let source = call.map(|c| c.source).or_else(|| {
            let id = block?;
            provenance
                .get(&Site::Term(id))
                .and_then(|b| b.last())
                .or_else(|| {
                    let last = blocks.get(id.0 as usize)?.insts.len().checked_sub(1)?;
                    provenance.get(&Site::Inst(id, last)).and_then(|b| b.last())
                })
                .map(|inst| inst.address)
        });
        Some(ControlIssue {
            kind,
            block,
            source,
            call,
        })
    };
    if let Some(call) = discovery.discovery().reentry_call(entry) {
        return make_issue(DirectReentry(call), None, Some(call));
    }
    if provenance.is_empty() {
        return make_issue(MissingMachineProvenance, None, None);
    }
    for (n, b) in blocks.iter().enumerate() {
        let id = ir_core::ast::BlockId(n as u32);
        if ir_sat::prune::synthetic_exit(b) {
            return make_issue(SyntheticExit(id), Some(id), None);
        }
        if matches!(b.term, ir_core::ast::Term::Call { .. }) {
            let Some(target) = ir_analysis::extract::destination(&b.term) else {
                return make_issue(IndirectCall(id), Some(id), None);
            };
            let Some(source) = provenance
                .get(&Site::Term(id))
                .and_then(|bundle| bundle.first())
                .map(|inst| inst.address)
            else {
                return make_issue(MissingMachineProvenance, Some(id), None);
            };
            let call = ir_analysis::discover::DirectCallSite {
                source,
                original_target: target,
                linked_target: target,
            };
            return make_issue(OpaqueCall(call), Some(id), Some(call));
        }
    }
    let abi = subject.target().abi();
    let return_frame = blocks
        .iter()
        .any(|b| matches!(b.term, ir_core::ast::Term::IndirectJump { .. }))
        .then(|| {
            ir_analysis::frame::recover_at(
                body.function(),
                abi,
                FrameContract::StrictFlatMemory,
                entry.context,
            )
        });
    for (n, b) in blocks.iter().enumerate() {
        if !matches!(b.term, ir_core::ast::Term::IndirectJump { .. }) {
            continue;
        }
        let id = ir_core::ast::BlockId(n as u32);
        let Some(Ok(frame)) = return_frame.as_ref() else {
            return make_issue(FrameRecoveryFailed, Some(id), None);
        };
        if !machine_return(frame, id) {
            return make_issue(UnresolvedJump(id), Some(id), None);
        }
    }
    None
}

fn needs_returns(query: &CheckQuery<'_>) -> bool {
    match query {
        CheckQuery::Reach { block }
        | CheckQuery::Bounds { block, .. }
        | CheckQuery::Assert { block, .. }
        | CheckQuery::DependsOn { block, .. } => *block == "return",
        CheckQuery::Sink { selector } => matches!(*selector, "block:return" | "indirect"),
    }
}

/// Check a property query against a [`FrozenSubject`], returning a sealed
/// [`FrozenCheckResult`] whose verdict is always conditional, witnessed, or
/// unknown.
pub fn check_snapshot(
    subject: &FrozenSubject,
    query: &CheckQuery<'_>,
    limits: QueryLimits<'_>,
) -> Result<FrozenCheckResult, CheckError> {
    if !limits.ranges.is_empty() {
        return Err("frozen snapshot checks do not support caller ranges".into());
    }
    if query.observes_registers()
        && subject.snapshot().policy().commits == ir_core::observation::CommitPoint::Exit
    {
        return Err(
            "register proofs require snapshot discovery with terminator observation enabled".into(),
        );
    }
    let budget;
    let budget = match limits.budget {
        Some(existing) => existing,
        None => {
            budget = SolverBudget::new(limits.limits.max_calls, limits.limits.max_ticks);
            &budget
        }
    };
    let before = budget.work();
    let abi = subject.target().abi();
    let discovery = subject.discovery();
    let empty_readonly = ReadOnlyImage::new(&[])?;
    let prepared = ir_analysis::view::PreparedFunction::from_body(
        discovery.body().clone(),
        &empty_readonly,
        subject.options.private_stack.then_some(abi),
        subject.options.ordinary_ram,
    )?;
    let owner = super::SubjectOwner::new(&prepared);
    let ir_subject = IrSubject {
        owner,
        aligned: subject.options.aligned_loads,
        default_mxcsr: subject.options.default_mxcsr,
        address_guard_policy: subject.address_guard_policy,
        abi: Some(abi),
        arch: Some(static_lifter_for(subject.target())),
        body: SubjectData {
            label: format!(
                "frozen snapshot {} @ {:#x}/ctx{}",
                subject.snapshot().key(),
                discovery.entry().pc,
                discovery.entry().context.0
            ),
            entry: Some(discovery.entry()),
            admission: None,
            placement: Default::default(),
            boot_mapping: None,
            prepared,
            provenance: discovery.body().shared_provenance(),
            inlined: vec![],
            retained: vec![],
            calls: None,
            names: None,
            trampolines: Default::default(),
        },
    };
    let trace = ir_sat::check::Synthesis::default();
    let scope = limits.scope(&ir_subject.body)?.with_solver_budget(budget);
    let scope = if limits.synthesize {
        scope.with_synthesis(&trace)
    } else {
        scope
    };
    let strict_return_frame = needs_returns(query)
        .then(|| {
            ir_analysis::frame::recover_at(
                ir_subject.body.prepared.function(),
                abi,
                FrameContract::StrictFlatMemory,
                discovery.entry().context,
            )
            .ok()
        })
        .flatten();
    let returns = scope.frame().or(strict_return_frame.as_ref());
    let ctx = QueryContext {
        limits,
        subject: Subject::Ir(&ir_subject),
        returns,
    };
    let mut obs = Observation {
        sites: Vec::new(),
        bounds: None,
        facts: json!({}),
        data: Some(json!({})),
        labels: ("unknown", "inconclusive"),
        reachability: ir_sat::check::SiteReachability::Undetermined,
        reachability_unknown: None,
    };
    let (mut line, outcome, evidence) = match query {
        CheckQuery::Reach { block } => reach::run(&ctx, &scope, block, &mut obs)?,
        CheckQuery::Assert { block, clauses } => {
            if clauses.is_empty() || clauses.iter().any(Vec::is_empty) {
                return Err("empty assertion".into());
            }
            assertion::run(&ctx, &scope, block, clauses, &mut obs)?
        }
        CheckQuery::Bounds { block, operand } => {
            bounds::run(&ctx, &scope, block, operand, &mut obs)?
        }
        CheckQuery::DependsOn {
            block,
            operand,
            input,
        } => dependency::run(&ctx, &scope, block, operand, input, &mut obs)?,
        CheckQuery::Sink { selector } => sinks::run(&ctx, &scope, selector, &mut obs)?,
    };
    let require_reachable = if matches!(query, CheckQuery::Sink { .. }) {
        false
    } else {
        limits.require_reachable
    };
    let control_issue = assess_snapshot_control(subject);
    let property = match &evidence {
        super::Evidence::Universal(p) | super::Evidence::Replayed(p, _) => *p,
        super::Evidence::Incomplete(_) => Property::Assertion,
    };
    let entry = discovery.entry();
    let domain = DomainSummary {
        ordinary_ram: subject.options.ordinary_ram,
        private_stack: subject.options.private_stack,
        aligned_loads: subject.options.aligned_loads,
        default_mxcsr: subject.options.default_mxcsr,
        address_guard_policy: subject.address_guard_policy,
    };
    let statement = FrozenStatement {
        entry,
        query: format!("{query:?}"),
        sites: obs.sites,
        observation: property,
        domain: domain.clone(),
    };
    let premise = subject.premise.clone();
    let origin = subject.origin.clone();
    let decision = match evidence {
        super::Evidence::Incomplete(reason) => FrozenDecision::Unknown(FrozenInconclusive {
            premise,
            origin,
            domain: domain.clone(),
            reason,
            local: None,
        }),
        super::Evidence::Replayed(_, replay) => {
            if replay.is_empty() {
                return Err("missing replay evidence".into());
            }
            FrozenDecision::Witnessed(FrozenWitnessClaim {
                statement,
                premise,
                origin,
                replay,
            })
        }
        super::Evidence::Universal(_) => {
            let local = FrozenLocalProof {
                statement,
                method: obs.labels.1,
                facts: obs.facts,
            };
            if let Some(issue) = control_issue {
                FrozenDecision::Unknown(FrozenInconclusive {
                    premise,
                    origin,
                    domain: domain.clone(),
                    reason: Failure::Control(issue),
                    local: Some(local),
                })
            } else {
                FrozenDecision::Conditional(FrozenConditionalClaim {
                    local,
                    premise,
                    origin,
                })
            }
        }
    };
    let control_assessment = match control_issue {
        Some(issue) => super::ControlAssessment::Open(issue),
        None => super::ControlAssessment::Standalone,
    };
    let reachability = ReachabilityResult::new(
        obs.reachability,
        require_reachable,
        obs.reachability_unknown.map(|e| e.to_string()),
        &control_assessment,
    );
    let premises = bound_premises_json(decision.premise(), &domain);
    let mut row = json!({
        "status": decision.status(),
        "scope": "frozen_snapshot",
        "entry": Pc::from(entry),
        "domain": &domain,
        "origin": decision.origin(),
        "premises": premises,
        "reasons": [],
        "lifted_cfg": null,
        "reachability": {
            "status": reachability.status().as_str(),
            "requirement": reachability.requirement(),
            "reason": reachability.reason(),
        },
    });
    match &decision {
        FrozenDecision::Unknown(u) => {
            row["reasons"] = json!([u.reason().record()]);
            row["reason"] = json!(u.reason().to_string());
            if let Some(local) = u.local() {
                let mut prop = local.facts().clone();
                prop["kind"] = json!(local.statement().observation());
                row["lifted_cfg"] = json!({
                    "status": "proved",
                    "property": prop,
                    "method": local.method(),
                    "address_guard_policy": json!(local.statement().domain().address_guard_policy),
                });
            }
        }
        FrozenDecision::Conditional(c) => {
            let local = c.local();
            if let Some(facts) = local.facts().as_object() {
                row.as_object_mut().expect("object").extend(facts.clone());
            }
            let mut prop = local.facts().clone();
            prop["kind"] = json!(local.statement().observation());
            row["property"] = prop;
            row["address_guard_policy"] = json!(local.statement().domain().address_guard_policy);
        }
        FrozenDecision::Witnessed(w) => {
            row["address_guard_policy"] = json!(w.statement().domain().address_guard_policy);
        }
    }
    if let Some(Value::Object(data)) = obs.data {
        row.as_object_mut().expect("object").extend(data);
    }
    let (verdict, method, outcome) = if let Some(issue) = decision.issue() {
        line = format!("UNKNOWN ({issue}); frozen snapshot CFG only: {line}");
        ("unknown", "inconclusive_open_cfg", Outcome::Unknown)
    } else {
        (obs.labels.0, obs.labels.1, outcome)
    };
    let outcome = reachability.apply(outcome);
    if !matches!(property, Property::SinkInventory | Property::SinkAbsence) {
        line += &reach_text(&reachability, line.contains('\n'));
    }
    row["site_reachability"] = reachability.status().as_str().into();
    if let Some(requirement) = reachability.requirement() {
        row["reachability_requirement"] = requirement.into();
    }
    if let Some(why) = reachability.reason() {
        row["reachability_reason"] = why.into();
    }
    let steps = if limits.synthesize {
        let steps = super::tactic_steps(&trace, decision.issue().is_some());
        line += &super::explain_steps(&steps);
        row["tactics"] = json!(steps);
        steps
    } else {
        vec![]
    };
    row["verdict"] = verdict.into();
    row["evidence_kind"] = method.into();
    row["detail"] = json!(line);
    let after = budget.work();
    let telemetry = QueryTelemetry {
        steps,
        work: (after.0 - before.0, after.1 - before.1),
    };
    Ok(FrozenCheckResult {
        entry,
        decision,
        reachability,
        telemetry,
        outcome,
        detail: line,
        record: row,
    })
}

/// Reference side supplied to [`compare_snapshot`].
pub enum SnapshotCompareTarget<'a, 'i> {
    /// Another frozen code snapshot (both sides use empty immutable-data views).
    Snapshot(&'a FrozenSubject),
    /// A static admitted machine subject (keeps its validated readonly image).
    Machine(&'a MachineSubject<'i>),
    /// Standalone verified IR paired with an explicit immutable-data view.
    Ir(&'a ir_core::ast::Function, &'a ReadOnlyImage<'i>),
}

/// Sealed divergence record retaining snapshot fetch-window premises, origins,
/// and entries alongside the concretely replayed difference.
#[derive(Debug)]
pub struct FrozenDivergence {
    left_premise: AssumesFrozenFetchWindow,
    right_premise: Option<AssumesFrozenFetchWindow>,
    left_origin: SnapshotOrigin,
    right_origin: Option<SnapshotOrigin>,
    left_entry: Address,
    right_entry: Option<Address>,
    difference: ReplayedDifference,
}

impl FrozenDivergence {
    pub const fn left_premise(&self) -> &AssumesFrozenFetchWindow {
        &self.left_premise
    }

    pub const fn right_premise(&self) -> Option<&AssumesFrozenFetchWindow> {
        self.right_premise.as_ref()
    }

    pub const fn left_origin(&self) -> &SnapshotOrigin {
        &self.left_origin
    }

    pub const fn right_origin(&self) -> Option<&SnapshotOrigin> {
        self.right_origin.as_ref()
    }

    pub const fn left_entry(&self) -> Address {
        self.left_entry
    }

    pub const fn right_entry(&self) -> Option<Address> {
        self.right_entry
    }

    pub const fn difference(&self) -> &ReplayedDifference {
        &self.difference
    }
}

/// Sealed equivalence token conditioned on at least one frozen fetch window.
///
/// Cannot be constructed outside this module, cannot be deserialized, and
/// cannot be converted into `ClosedEquivalence` or `ProvedOnMachine`.
#[derive(Debug)]
pub struct FrozenConditionalEquivalence {
    left_premise: AssumesFrozenFetchWindow,
    right_premise: Option<AssumesFrozenFetchWindow>,
    left_origin: SnapshotOrigin,
    right_origin: Option<SnapshotOrigin>,
    left_entry: Address,
    right_entry: Option<Address>,
    left_address_guard_policy: AddressGuardPolicy,
    right_address_guard_policy: AddressGuardPolicy,
    inner_contract: ComparisonContract,
    inner_premises: Vec<ComparisonPremise>,
    proof: RelationalProofKind,
}

impl FrozenConditionalEquivalence {
    pub const fn left_premise(&self) -> &AssumesFrozenFetchWindow {
        &self.left_premise
    }

    pub const fn right_premise(&self) -> Option<&AssumesFrozenFetchWindow> {
        self.right_premise.as_ref()
    }

    pub const fn left_origin(&self) -> &SnapshotOrigin {
        &self.left_origin
    }

    pub const fn right_origin(&self) -> Option<&SnapshotOrigin> {
        self.right_origin.as_ref()
    }

    pub const fn left_entry(&self) -> Address {
        self.left_entry
    }

    pub const fn right_entry(&self) -> Option<Address> {
        self.right_entry
    }

    pub const fn left_address_guard_policy(&self) -> AddressGuardPolicy {
        self.left_address_guard_policy
    }

    pub const fn right_address_guard_policy(&self) -> AddressGuardPolicy {
        self.right_address_guard_policy
    }

    pub const fn contract(&self) -> &ComparisonContract {
        &self.inner_contract
    }

    pub fn premises(&self) -> &[ComparisonPremise] {
        &self.inner_premises
    }

    pub const fn proof(&self) -> &RelationalProofKind {
        &self.proof
    }
}

/// Sealed verdict returned by [`compare_snapshot`].
///
/// Never exposes a `ClosedEquivalence` variant: even when the underlying IR
/// comparison requires no extra assumptions, equality of a frozen snapshot
/// remains conditioned on [`AssumesFrozenFetchWindow`].
#[must_use]
#[derive(Debug)]
pub enum FrozenCompareVerdict {
    Conditional(Box<FrozenConditionalEquivalence>),
    Divergent(Box<FrozenDivergence>),
    Inconclusive(CompareBlocker),
}

/// Comparison parameters passed to [`compare_snapshot`].
#[derive(Clone, Debug)]
pub struct SnapshotCompareOptions {
    pub registers: BTreeSet<ir_core::ast::RegId>,
    pub observe: Observe,
    pub private_stack: Option<ir_sat::equiv::PrivateStack>,
    pub entry_stack_residue: u64,
    pub zero_extend: std::collections::BTreeMap<ir_core::ast::RegId, u16>,
    pub limits: ir_sat::equiv::RamLimits,
}

impl Default for SnapshotCompareOptions {
    fn default() -> Self {
        Self {
            registers: BTreeSet::new(),
            observe: Observe::Return,
            private_stack: None,
            entry_stack_residue: 0,
            zero_extend: std::collections::BTreeMap::new(),
            limits: ir_sat::equiv::RamLimits::default(),
        }
    }
}

/// Compare a frozen code snapshot against another frozen snapshot, a static
/// machine subject, or standalone IR.
///
/// Frozen snapshots always supply an explicitly empty immutable-data view to
/// `compare_sealed` so data loads targeting the frozen code buffer remain
/// dynamic rather than folding to frozen bytes.
pub fn compare_snapshot(
    left: &FrozenSubject,
    right: SnapshotCompareTarget<'_, '_>,
    options: SnapshotCompareOptions,
) -> Result<(FrozenCompareVerdict, compare::CompareStats), String> {
    let SnapshotCompareOptions {
        mut registers,
        observe,
        private_stack,
        entry_stack_residue,
        zero_extend,
        limits,
    } = options;
    let target = left.target();
    let isa = target.profile().isa();
    let abi = target.abi();
    let side_policy = SnapshotSidePolicy {
        default_mxcsr: left.options().default_mxcsr,
        aligned_loads: left.options().aligned_loads,
        include_exceptions: left.snapshot().policy().include_exceptions,
        is_x86: isa == Isa::X86_64,
    };
    let right_address_guard_policy = match right {
        SnapshotCompareTarget::Snapshot(r) => {
            if abi.name != r.target().abi().name {
                return Err("compared frozen snapshots must share the same ABI".into());
            }
            if side_policy.default_mxcsr != r.options().default_mxcsr {
                return Err(
                    "left and right frozen snapshots have mismatched default_mxcsr policies".into(),
                );
            }
            if side_policy.aligned_loads != r.options().aligned_loads {
                return Err(
                    "left and right frozen snapshots have mismatched aligned_loads policies".into(),
                );
            }
            if side_policy.is_x86
                && side_policy.include_exceptions != r.snapshot().policy().include_exceptions
            {
                return Err(
                    "left and right frozen snapshots have mismatched include_exceptions policies"
                        .into(),
                );
            }
            r.address_guard_policy()
        }
        SnapshotCompareTarget::Machine(m) => {
            if abi.name != m.image().abi().name {
                return Err("compared snapshot and machine subject must share the same ABI".into());
            }
            if side_policy.default_mxcsr != m.mxcsr {
                return Err(
                    "frozen snapshot and machine subject have mismatched default_mxcsr policies"
                        .into(),
                );
            }
            if side_policy.aligned_loads != m.aligned {
                return Err(
                    "frozen snapshot and machine subject have mismatched aligned_loads policies"
                        .into(),
                );
            }
            if side_policy.is_x86 && side_policy.include_exceptions != !m.canonical_inputs {
                return Err(
                    "frozen snapshot and machine subject have mismatched include_exceptions policies"
                        .into(),
                );
            }
            m.address_guard_policy
        }
        SnapshotCompareTarget::Ir(..) => AddressGuardPolicy::NotApplicable,
    };
    if let Some(issue) = assess_snapshot_control(left) {
        return Ok((
            FrozenCompareVerdict::Inconclusive(CompareBlocker::OpenControl(issue.to_string())),
            compare::CompareStats::default(),
        ));
    }
    if let SnapshotCompareTarget::Snapshot(r) = right
        && let Some(issue) = assess_snapshot_control(r)
    {
        return Ok((
            FrozenCompareVerdict::Inconclusive(CompareBlocker::OpenControl(issue.to_string())),
            compare::CompareStats::default(),
        ));
    }
    if registers.is_empty() {
        registers.extend(abi.results.first().copied());
    }
    let bank = target.bank();
    let entry_widths = registers
        .iter()
        .chain(zero_extend.keys())
        .copied()
        .chain(private_stack.map(|ps| ps.sp))
        .filter_map(|id| bank.width(id).map(|w| (id, w)))
        .collect();
    let left_entry = left.discovery().entry();
    let (right_body, right_side, right_premise, right_origin, right_entry) = match right {
        SnapshotCompareTarget::Snapshot(r) => (
            ComparisonBody::Ir(r.discovery().body().function()),
            Side::default(),
            Some(r.premise().clone()),
            Some(r.origin().clone()),
            Some(r.discovery().entry()),
        ),
        SnapshotCompareTarget::Machine(m) => (
            ComparisonBody::Machine(m),
            Side {
                table: None,
                image: m.prepared.readonly().into(),
            },
            None,
            None,
            m.entry,
        ),
        SnapshotCompareTarget::Ir(func, ro) => (
            ComparisonBody::Ir(func),
            Side {
                table: None,
                image: ro.into(),
            },
            None,
            None,
            None,
        ),
    };
    let mut contract = CompareContract {
        registers,
        observe,
        private_stack,
        entry_stack_residue,
        entry_widths,
        zero_extend,
        canonical_48: side_policy.is_x86 && !side_policy.include_exceptions,
        canonical_stack: target != MachineTarget::GBA,
        assume_default_mxcsr: side_policy.default_mxcsr,
        sides: [Side::default(), right_side],
        ..CompareContract::default()
    };
    let (verdict, stats) = compare_frozen_sealed(
        ComparisonBody::Ir(left.discovery().body().function()),
        right_body,
        &mut contract,
        limits,
        side_policy,
    )?;
    let left_address_guard_policy = left.address_guard_policy();
    let frozen_verdict = match verdict {
        RelationalVerdict::Equivalent(closed) => {
            FrozenCompareVerdict::Conditional(Box::new(FrozenConditionalEquivalence {
                left_premise: left.premise().clone(),
                right_premise,
                left_origin: left.origin().clone(),
                right_origin,
                left_entry,
                right_entry,
                left_address_guard_policy,
                right_address_guard_policy,
                inner_contract: closed.contract().clone(),
                inner_premises: Vec::new(),
                proof: closed.proof().clone(),
            }))
        }
        RelationalVerdict::Conditional(cond) => {
            FrozenCompareVerdict::Conditional(Box::new(FrozenConditionalEquivalence {
                left_premise: left.premise().clone(),
                right_premise,
                left_origin: left.origin().clone(),
                right_origin,
                left_entry,
                right_entry,
                left_address_guard_policy,
                right_address_guard_policy,
                inner_contract: cond.contract().clone(),
                inner_premises: cond.premises().to_vec(),
                proof: cond.proof().clone(),
            }))
        }
        RelationalVerdict::Divergent(difference) => {
            FrozenCompareVerdict::Divergent(Box::new(FrozenDivergence {
                left_premise: left.premise().clone(),
                right_premise,
                left_origin: left.origin().clone(),
                right_origin,
                left_entry,
                right_entry,
                difference,
            }))
        }
        RelationalVerdict::Inconclusive(blocker) => FrozenCompareVerdict::Inconclusive(blocker),
    };
    Ok((frozen_verdict, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::snapshot::{PlacementBinding, SnapshotError, SnapshotLiftPolicy};
    use ir_core::ast::{ContextId, Op, TrapReason};

    #[test]
    fn mips_specialization_tracks_the_dynamic_load_address_guard() -> Result<(), SnapshotError> {
        let target = MachineTarget::MIPS_O32;
        let bytes = 0x8c82_0000u32.to_be_bytes(); // lw $v0, 0($a0)
        let placement =
            PlacementBinding::new(0xffff_ffff_8010_0000, bytes.len(), ContextId(0), target)?;
        for aligned in [false, true] {
            let policy = SnapshotLiftPolicy::default_for(target).with_aligned_loads(aligned);
            let code = CodeSnapshot::new(placement, bytes, policy)?;
            let lifter = trusted_lifter_for(&code);
            let unit = code.decode_at(placement.start_address(), lifter.as_ref())?;
            let address_error = unit
                .function
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.op, Op::Trap(TrapReason::Arch(4))));
            assert_eq!((lifter.specialized(), address_error), (aligned, !aligned));
        }
        Ok(())
    }

    #[test]
    fn from_snapshot_uses_trusted_policy_selected_lifter_with_x86_guards() {
        // mov eax, dword ptr [rdi]; ret
        let bytes = [0x8bu8, 0x07, 0xc3];
        let placement =
            PlacementBinding::new(0x50_0000, bytes.len(), ContextId(0), MachineTarget::X86_SYSV)
                .expect("placement");
        let policy = SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV);
        let snap = CodeSnapshot::new(placement, bytes.as_slice(), policy).expect("snapshot");
        let origin = SnapshotOrigin::detached_bytes(&snap);
        let subj = FrozenSubject::from_snapshot(
            &snap,
            placement.start_address(),
            origin,
            FrozenSubjectOptions::default(),
        )
        .expect("subject");
        assert_eq!(subj.address_guard_policy(), AddressGuardPolicy::Retained);
        let has_trap = subj
            .discovery()
            .body()
            .function()
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|inst| matches!(inst.op, Op::Trap(_)));
        assert!(
            has_trap,
            "trusted lossless x86 lifter must retain canonical-address guards: {}",
            subj.discovery().body().function()
        );
    }
}
