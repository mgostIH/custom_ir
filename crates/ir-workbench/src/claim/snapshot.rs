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

use arch_common::{Isa, MachineTarget, sha256::Sha256};
use ir_analysis::{
    Pc,
    snapshot::{CodeSnapshot, SnapshotDiscovery, SnapshotKey},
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

fn sha256_hex(bytes: &[u8]) -> String {
    let mut sha = Sha256::new();
    sha.update(bytes);
    super::format::digest_hex(&sha.finish())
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
    },
}

/// Provenance record for a frozen code snapshot.
///
/// The inner representation is private and does not implement `Deserialize`,
/// preventing JSON or struct-literal forgery, and [`FrozenSubject::new`] checks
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
        })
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
            SnapshotOriginKind::DetachedBytes { digest } => Self(SnapshotOriginKind::DetachedBytes {
                digest: digest.clone(),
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
            SnapshotOriginKind::DetachedBytes { digest } => {
                SnapshotOriginView::DetachedBytes { digest }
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
            SnapshotOriginKind::DetachedBytes { digest } => {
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

/// Sealed proof subject binding a [`SnapshotDiscovery`], its [`SnapshotOrigin`],
/// and its explicit [`AssumesFrozenFetchWindow`] premise.
pub struct FrozenSubject<'a> {
    discovery: &'a SnapshotDiscovery,
    origin: SnapshotOrigin,
    premise: AssumesFrozenFetchWindow,
    options: FrozenSubjectOptions,
    address_guard_policy: AddressGuardPolicy,
}

impl<'a> FrozenSubject<'a> {
    /// Validate and bind a discovered snapshot together with its origin and premise.
    pub fn new(
        discovery: &'a SnapshotDiscovery,
        origin: SnapshotOrigin,
        options: FrozenSubjectOptions,
    ) -> Result<Self, String> {
        let snapshot = discovery.snapshot();
        let placement = snapshot.placement();
        let policy = snapshot.policy();
        origin.verify_against(snapshot)?;
        if !discovery.readonly().is_empty() {
            return Err("frozen snapshot subject requires an empty immutable-data view".into());
        }
        let entry = discovery.entry();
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

    pub const fn discovery(&self) -> &'a SnapshotDiscovery {
        self.discovery
    }

    pub const fn snapshot(&self) -> &'a CodeSnapshot {
        self.discovery.snapshot()
    }

    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    pub const fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.premise
    }

    pub const fn target(&self) -> MachineTarget {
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
    query: String,
    sites: Vec<Site>,
    observation: Property,
    domain: DomainSummary,
}

impl FrozenStatement {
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

    pub const fn reason(&self) -> &Failure {
        &self.reason
    }

    pub const fn local(&self) -> Option<&FrozenLocalProof> {
        self.local.as_ref()
    }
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
        let premise_summary = self.premise().to_premise_summary();
        let build_premises = |domain: Option<&DomainSummary>| {
            let mut out = vec![premise_summary.clone()];
            if let Some(d) = domain {
                if d.default_mxcsr {
                    out.push(PremiseSummary {
                        kind: "default_mxcsr",
                        id: Some(super::format::digest_hex(
                            ir_sat::receipt::PremiseId::default_mxcsr().key().bytes(),
                        )),
                        detail: None,
                    });
                }
                if d.aligned_loads {
                    out.push(PremiseSummary {
                        kind: "aligned_loads",
                        id: None,
                        detail: None,
                    });
                }
            }
            out
        };
        let local_proof = match self {
            Self::Unknown(u) => u.local().map(|l| LocalProofSummary {
                scope: ConclusionScope::FrozenSnapshot,
                proposition: l.statement().observation(),
                method: l.method(),
                query: l.statement().query().to_owned(),
                sites: l.statement().sites().to_vec(),
                domain: l.statement().domain().clone(),
                premises: build_premises(Some(l.statement().domain())),
            }),
            Self::Conditional(_) | Self::Witnessed(_) => None,
        };
        let statement = match self {
            Self::Conditional(c) => Some(c.local().statement()),
            Self::Witnessed(w) => Some(w.statement()),
            Self::Unknown(_) => None,
        };
        let (proposition, query, sites, domain) = if let Some(stmt) = statement {
            (
                Some(stmt.observation()),
                stmt.query().to_owned(),
                stmt.sites().to_vec(),
                Some(stmt.domain().clone()),
            )
        } else {
            (None, String::new(), Vec::new(), None)
        };
        let premises = build_premises(
            domain
                .as_ref()
                .or_else(|| local_proof.as_ref().map(|l| &l.domain)),
        );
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
            domain,
            premises,
            observation_policy: "frozen_snapshot",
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
    decision: FrozenDecision,
    reachability: ReachabilityResult,
    telemetry: QueryTelemetry,
    outcome: Outcome,
    detail: String,
    record: Value,
}

impl FrozenCheckResult {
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

fn assess_snapshot_control(subject: &FrozenSubject<'_>) -> Option<ControlIssue> {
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
    subject: &FrozenSubject<'_>,
    query: &CheckQuery<'_>,
    limits: QueryLimits<'_>,
) -> Result<FrozenCheckResult, CheckError> {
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
    let domain = DomainSummary {
        ordinary_ram: subject.options.ordinary_ram,
        private_stack: subject.options.private_stack,
        aligned_loads: subject.options.aligned_loads,
        default_mxcsr: subject.options.default_mxcsr,
        address_guard_policy: subject.address_guard_policy,
    };
    let statement = FrozenStatement {
        query: format!("{query:?}"),
        sites: obs.sites,
        observation: property,
        domain,
    };
    let premise = subject.premise.clone();
    let origin = subject.origin.clone();
    let decision = match evidence {
        super::Evidence::Incomplete(reason) => FrozenDecision::Unknown(FrozenInconclusive {
            premise,
            origin,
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
    let mut premises = vec![decision.premise().to_json()];
    if subject.options.default_mxcsr {
        premises.push(json!({
            "kind": "default_mxcsr",
            "id": super::format::digest_hex(ir_sat::receipt::PremiseId::default_mxcsr().key().bytes()),
        }));
    }
    if subject.options.aligned_loads {
        premises.push(json!({
            "kind": "aligned_loads",
        }));
    }
    let mut row = json!({
        "status": decision.status(),
        "scope": "frozen_snapshot",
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
    row["verdict"] = verdict.into();
    row["evidence_kind"] = method.into();
    row["detail"] = json!(line);
    let after = budget.work();
    let telemetry = QueryTelemetry {
        steps: Vec::new(),
        work: (after.0 - before.0, after.1 - before.1),
    };
    Ok(FrozenCheckResult {
        decision,
        reachability,
        telemetry,
        outcome,
        detail: line,
        record: row,
    })
}

/// Reference side supplied to [`compare_snapshot`].
pub enum SnapshotCompareTarget<'a, 'b, 'i> {
    /// Another frozen code snapshot (both sides use empty immutable-data views).
    Snapshot(&'a FrozenSubject<'b>),
    /// A static admitted machine subject (keeps its validated readonly image).
    Machine(&'a MachineSubject<'i>),
    /// Standalone verified IR paired with an explicit immutable-data view.
    Ir(&'a ir_core::ast::Function, &'a ReadOnlyImage<'i>),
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
    Divergent(ReplayedDifference),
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
    left: &FrozenSubject<'_>,
    right: SnapshotCompareTarget<'_, '_, '_>,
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
            m.address_guard_policy
        }
        SnapshotCompareTarget::Ir(..) => AddressGuardPolicy::NotApplicable,
    };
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
    let (right_body, right_side, right_premise, right_origin) = match right {
        SnapshotCompareTarget::Snapshot(r) => (
            ComparisonBody::Ir(r.discovery().body().function()),
            Side::default(),
            Some(r.premise().clone()),
            Some(r.origin().clone()),
        ),
        SnapshotCompareTarget::Machine(m) => (
            ComparisonBody::Machine(m),
            Side {
                table: None,
                image: m.prepared.readonly().into(),
            },
            None,
            None,
        ),
        SnapshotCompareTarget::Ir(func, ro) => (
            ComparisonBody::Ir(func),
            Side {
                table: None,
                image: ro.into(),
            },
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
                left_address_guard_policy,
                right_address_guard_policy,
                inner_contract: cond.contract().clone(),
                inner_premises: cond.premises().to_vec(),
                proof: cond.proof().clone(),
            }))
        }
        RelationalVerdict::Divergent(diff) => FrozenCompareVerdict::Divergent(diff),
        RelationalVerdict::Inconclusive(blocker) => FrozenCompareVerdict::Inconclusive(blocker),
    };
    Ok((frozen_verdict, stats))
}
