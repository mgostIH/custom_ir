//! Bounded discovery of independent analysis CFGs from caller-approved machine windows.
//! Code and immutable data are separate inputs: bytes in the image are never executed
//! unless the decode callback independently accepts their address.
mod dispatch;
mod targets;
mod thunk;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, Lifted};
use ir_core::{ast::*, provenance::{Address, Provenance, Site}};
use ir_passes::{ReadOnlyImage, cfg};

use crate::{frame, project::{TargetHint, TargetKind, TargetOrigin}, value, view::{self, Linked, Location, Observation}};
use dispatch::{Dispatch, GUARD_BLOCKS, ValueIds};
use targets::Definitions;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_functions: usize,
    /// Per-function linked blocks, including machine guards and synthetic dispatch blocks.
    pub max_blocks_per_function: usize,
    /// Distinct candidate targets attempted per indirect machine exit.
    pub max_indirect_targets: usize,
}

/// Distinct targets per indirect exit before discovery stops with `IndirectLimit`.
/// Real switch tables (Emerald's `GetBoxMonData2`, 69 destinations; `SetBoxMonData`, 65)
/// close below it; block and function budgets still bound each body.
pub const DEFAULT_INDIRECT_TARGETS: usize = 128;

impl Default for Limits {
    fn default() -> Self {
        Self { max_functions: 256, max_blocks_per_function: 4096, max_indirect_targets: DEFAULT_INDIRECT_TARGETS }
    }
}

/// The exact verified analysis view and its still-indirect terminator. On a later
/// invocation the view can contain guards for previously recovered targets.
pub struct IndirectRequest<'a> {
    pub function: &'a Function,
    pub block: BlockId,
    pub source: Address,
    pub context: &'a Operand,
    pub target: &'a Operand,
    pub readonly: &'a [(u64, &'a [u8])],
    pub max_targets: usize,
}

#[derive(Clone, Debug, Default)]
pub struct IndirectTargets {
    pub targets: Vec<Address>,
    /// A sound overapproximation of *all* transfers reaching the requested site.
    /// A bounded search, timeout, model sample, or unchecked memory read is not proof.
    pub exhaustive: bool,
    /// Why the resolver could not finish; never a completeness claim.
    pub stopped: Option<ResolverStop>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ResolverStop {
    Unsupported,
    BudgetExhausted,
    TargetLimit,
}

impl ResolverStop {
    pub fn reason(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported projection",
            Self::BudgetExhausted => "solver work budget exhausted",
            Self::TargetLimit => "target limit exceeded",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResolverProofKind {
    /// Completeness, if asserted, is an arbitrary resolver's soundness contract.
    ExternalContract,
    /// A complete reply exhausts the SAT path projection of the requested residual.
    /// The projection may overapproximate concrete executions.
    SatProjection,
}

pub trait IndirectResolver {
    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String>;

    fn proof_kind(&self) -> ResolverProofKind {
        ResolverProofKind::ExternalContract
    }
}

impl<F> IndirectResolver for F
where
    F: for<'a> FnMut(IndirectRequest<'a>) -> Result<IndirectTargets, String>,
{
    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
        self(request)
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DiagnosticKind {
    Unavailable,
    DecodeFailed(String),
    InvalidLift(String),
    UnsupportedInstruction,
    MxcsrControlGuard,
    InvalidTarget,
    FunctionLimit,
    BlockLimit,
    IndirectLimit,
    IndirectAnalysisLimit,
    ReadOnlyBytesUnavailable,
    ValueAnalysisFailed(String),
    ResolverFailed(String),
    ResolverStopped(ResolverStop),
    /// Proven transfer to the entry return address under the selected ABI.
    MachineReturn,
    ResidualIndirect,
    ObservedGuard,
    ObservedExternalEntry,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Diagnostic {
    pub function: Address,
    pub source: Address,
    pub target: Option<Address>,
    pub kind: DiagnosticKind,
}

/// An observation is a witness for one transfer, not for completeness.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ObservedTargetKind {
    /// Allow a guarded jump to a local destination, with the original fallback.
    SameFunction,
    /// The caller has independently identified the target as a function entry.
    /// Discover it separately without reinterpreting the transfer as a call.
    ExternalEntry,
}

/// Observed machine transfers, keyed by complete source and target addresses.
#[derive(Default)]
pub struct ObservedTargets {
    targets: BTreeMap<Address, BTreeMap<Address, ObservedTargetKind>>,
    witnesses: BTreeMap<Address, BTreeSet<Address>>,
}

impl ObservedTargets {
    /// An independent entry witness takes precedence over local guard permission.
    pub fn insert(&mut self, source: Address, target: Address, kind: ObservedTargetKind) {
        let targets = self.targets.entry(source).or_default();
        match kind {
            ObservedTargetKind::SameFunction => { targets.entry(target).or_insert(kind); }
            ObservedTargetKind::ExternalEntry => { targets.insert(target, kind); }
        }
    }

    pub fn targets(&self, source: Address) -> impl Iterator<Item = (Address, ObservedTargetKind)> + '_ {
        self.targets.get(&source).into_iter().flatten().map(|(&target, &kind)| (target, kind))
    }

    /// Keep a sample for a proved return without permitting any form of exploration.
    pub fn insert_witness(&mut self, source: Address, target: Address) {
        self.witnesses.entry(source).or_default().insert(target);
    }

    fn return_witnesses(&self, source: Address) -> impl Iterator<Item = Address> + '_ {
        self.targets(source).map(|(target, _)| target)
            .chain(self.witnesses.get(&source).into_iter().flatten().copied())
    }

    fn is_external(&self, source: Address, target: Address) -> bool {
        self.targets.get(&source).and_then(|targets| targets.get(&target))
            == Some(&ObservedTargetKind::ExternalEntry)
    }
}

/// How a target was obtained. Completeness here is scoped to the analyzed
/// residual when the target was proposed, not to the stabilized function.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EdgeEvidence {
    Direct,
    /// Interval and immutable-ROM analysis; even a complete set may overapproximate.
    RomStatic { exhaustive: bool },
    /// Exhaustive context/PC projection of a supported residual SAT query.
    /// Individual targets in an overapproximating projection are not witnesses.
    SatExhaustive,
    ExternallyResolved { exhaustive: bool },
    Dynamic(ObservedTargetKind),
    /// One observed machine return; it does not admit a guard or a function entry.
    ObservedReturn,
    /// Project candidate, including externally reported samples that were not independently witnessed.
    ProjectHint { origin: TargetOrigin, kind: TargetKind },
}

impl EdgeEvidence {
    pub fn is_observed(self) -> bool {
        matches!(self, Self::Dynamic(_) | Self::ObservedReturn)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DiscoveredEdge {
    pub function: Address,
    pub source: Address,
    pub window: Address,
    /// Original terminator site in the lifted window, stable across CFG rewrites.
    pub site: Site,
    /// The representation of that terminator in the returned analysis CFG, if it survived.
    pub analysis_site: Option<Site>,
    pub target: Address,
    pub evidence: EdgeEvidence,
}

/// Provenance of the target expression, before canonicalization erases it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TransferProof {
    pub immutable_read: bool,
    pub load: Option<crate::Pc>,
    /// Half-open loader interval for any independent table enumeration.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub table_section: Option<(u64, u64)>,
}

/// One original computed jump, independent of how many CFG guards discovery installed.
pub struct DiscoveredJump {
    pub window: Address,
    pub site: Site,
    pub source: Option<Address>,
    /// Canonical origin block, if it survived (otherwise the residual block, if any).
    pub block: Option<BlockId>,
    /// Canonical fallback for a jump discovery did not close.
    pub residual: Option<BlockId>,
    /// All guarded destinations when discovery completely resolved the transfer.
    /// An empty set can prove the transfer unreachable under discovery's contract.
    pub exhaustive_targets: Option<BTreeSet<Address>>,
    pub proof: TransferProof,
    /// Zero-index address of a recognized dense switch load, not an extent.
    pub table: Option<u64>,
    /// The original computed transfer was constant before dispatch recovery.
    pub constant: bool,
}

/// Encoded and linked destinations at the machine call's starting address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DirectCallSite {
    pub source: Address,
    pub original_target: Address,
    pub linked_target: Address,
}

#[derive(Default)]
pub struct Discovery {
    pub functions: BTreeMap<Address, Function>,
    /// At least one successful substitution in this discovery (including
    /// earlier recovery rounds) used a word outside the numeric image.
    pub static_only_reads: bool,
    /// Direct read-to-write provenance for the final canonical view.
    pub folded_writes: BTreeMap<Address, BTreeMap<Site, ValueId>>,
    /// Time spent linking and canonicalizing all recovery rounds. Not serialized
    /// in reproducible artifacts and not a property of the guest program.
    pub canonical_time: std::time::Duration,
    /// Exact surviving analysis sites only, never raw window block/instruction indices.
    pub provenance: BTreeMap<Address, Provenance>,
    pub diagnostics: Vec<Diagnostic>,
    /// Residual indirect transfers `(function, canonical terminator block)` that a
    /// SAT projection proved have no feasible target: under the projection's
    /// contract the terminator is unreachable, so it is resolved, not residual.
    pub dead_transfers: BTreeSet<(Address, BlockId)>,
    /// Canonical transfers whose blocks are unreachable in the stabilized
    /// local analysis, independently of any reusable component summary.
    pub inactive_transfers: BTreeSet<(Address, BlockId)>,
    indirect_jumps: BTreeMap<Address, Vec<DiscoveredJump>>,
    folded_calls: BTreeMap<Address, Vec<(BlockId, Address)>>,
    call_proofs: BTreeMap<Address, BTreeMap<BlockId, TransferProof>>,
    reentry_calls: BTreeMap<Address, DirectCallSite>,
    admitted_windows: BTreeMap<Address, Vec<(Address, u64)>>,
    redirected_calls: BTreeMap<Address, Vec<DirectCallSite>>,
    edges: BTreeSet<DiscoveredEdge>,
    /// Entries admitted as a declared body, never decoded.
    declared: BTreeSet<Address>,
}

impl Discovery {
    /// Machine edges can have multiple, independent evidence kinds.
    pub fn edges(&self) -> &BTreeSet<DiscoveredEdge> {
        &self.edges
    }

    pub fn indirect_jumps(&self, function: Address) -> &[DiscoveredJump] {
        self.indirect_jumps.get(&function).map_or(&[], Vec::as_slice)
    }

    pub fn call_proofs(&self, function: Address) -> Option<&BTreeMap<BlockId, TransferProof>> {
        self.call_proofs.get(&function)
    }

    /// Canonical call blocks whose original transfer used a computed operand.
    pub fn folded_computed_calls(&self, function: Address) -> &[(BlockId, Address)] {
        self.folded_calls.get(&function).map_or(&[], Vec::as_slice)
    }

    /// First direct call into an admitted window of its own function. Window
    /// membership includes machine instructions removed by canonicalization.
    /// Absence rules out only this direct case: callees may still visit any
    /// retained window transitively before resuming the normal continuation.
    pub fn reentry_call(&self, function: Address) -> Option<DirectCallSite> {
        self.reentry_calls.get(&function).copied()
    }

    /// Sorted, disjoint local machine windows (inclusive last PC). These
    /// include fallthroughs and windows erased during canonicalization,
    /// unlike the surviving instruction and terminator provenance.
    pub fn take_admitted_windows(&mut self, function: Address) -> Vec<(Address, u64)> {
        self.admitted_windows.remove(&function).unwrap_or_default()
    }

    pub fn take_redirected_calls(&mut self, function: Address) -> Vec<DirectCallSite> {
        self.redirected_calls.remove(&function).unwrap_or_default()
    }

    /// Whether `entry`'s function is a body the project declares, admitted
    /// in place of what the image holds there.
    pub fn is_declared(&self, entry: Address) -> bool {
        self.declared.contains(&entry)
    }
}

#[derive(Clone, Copy)]
struct EntryRequest {
    function: Address,
    source: Address,
    target: Address,
    observed: Option<DiscoveredEdge>,
}

impl EntryRequest {
    fn direct(function: Address, source: Address, target: Address) -> Self {
        Self { function, source, target, observed: None }
    }

    fn observed(edge: DiscoveredEdge) -> Self {
        Self {
            function: edge.function, source: edge.source, target: edge.target, observed: Some(edge),
        }
    }
}

struct Inputs<'a, 'i, 'r, 'o, D> {
    abi: Abi<'a>,
    limits: Limits,
    image: ReadOnlyImage<'i>,
    decode: D,
    thunk_leaves: BTreeMap<Address, thunk::Probe>,
    resolver: Option<&'r mut dyn IndirectResolver>,
    observed: &'o ObservedTargets,
    hints: &'o [TargetHint],
    declared: Declared<'o>,
    tails: Tails<'o>,
    observation: Observation,
}

/// Where a constant transfer may be a tail call (see [`discover`]): the
/// image's other function entries, and the frame contract under which the
/// transfer must leave the return address where entry put it.
#[derive(Clone, Copy)]
pub struct Tails<'a> {
    pub starts: &'a dyn Fn(Address) -> bool,
    pub contract: frame::FrameContract,
    /// Permit tail rewrites, including transfers to refused decode addresses.
    pub enabled: bool,
    /// Optional image bounds for corroborating dense local jump tables without an index bound.
    pub local_tables: Option<LocalTables<'a>>,
    /// If distinct from the static image, track substitutions outside this
    /// verified subset and give only this subset to the SAT resolver.
    pub numeric_readonly: Option<&'a [(u64, &'a [u8])]>,
    /// Optional authenticated symbol-extent check `(entry, target)`: true only
    /// when `target` lies strictly inside `entry`'s known symbol extent.
    /// Never enabled on raw ROMs without symbol extents.
    pub same_function: Option<&'a (dyn Fn(Address, Address) -> bool + Sync)>,
}

#[derive(Clone, Copy)]
pub struct LocalTables<'a> {
    /// Sorted instruction starts independently decoded from this function's entry.
    /// `None` if the function extent is unknown.
    pub instruction_starts: &'a (dyn Fn(Address) -> Option<Vec<u64>> + Sync),
    /// Half-open section containing the table base, capped at any
    /// intervening relocations or other image-owned table boundary.
    /// With the second argument true, additionally stop at the first relocation.
    pub data_range: &'a (dyn Fn(u64, bool) -> Option<(u64, u64)> + Sync),
}

/// A resolver must not regain bytes the structural projection refused. A
/// separate proof independent of table bytes can still close the transfer.
fn resolver_ranges<'a>(ranges: &'a [(u64, &'a [u8])], extent: Option<(u64, u64)>)
    -> std::borrow::Cow<'a, [(u64, &'a [u8])]> {
    let Some((lo, hi)) = extent else { return std::borrow::Cow::Borrowed(ranges) };
    let first = ranges.partition_point(|&(base, bytes)| base.saturating_add(bytes.len() as u64) <= lo);
    let portions = ranges[first..].iter().take_while(|&&(base, _)| base < hi).filter_map(|&(base, bytes)| {
        let start = base.max(lo);
        let end = hi.min(base.saturating_add(bytes.len() as u64));
        (start < end).then(|| (start, &bytes[(start - base) as usize..(end - base) as usize]))
    });
    std::borrow::Cow::Owned(portions.collect())
}

impl Tails<'_> {
    /// Only transfers to an address the decoder refuses, under the ABI-private frame contract.
    pub const REFUSED: Tails<'static> = Tails {
        starts: &|_| false, contract: frame::FrameContract::AbiPrivateLocals, enabled: true, local_tables: None, numeric_readonly: None, same_function: None,
    };
}

/// The entries a project declares a body for.
#[derive(Clone, Copy)]
pub(crate) struct Declared<'a> {
    /// A call to one is never expanded into its caller: whatever analyzes
    /// that entry analyzes a declared body, so no caller may see the bytes
    /// it replaces.
    pub entry: &'a dyn Fn(Address) -> bool,
    /// Bodies admitted in place of decoding, where the caller built them:
    /// such an entry is never lifted, and has no provenance.
    pub bodies: Option<&'a BTreeMap<Address, Function>>,
}

impl Declared<'_> {
    const NONE: Declared<'static> = Declared { entry: &|_| false, bodies: None };
}

/// Decode only reachable, explicitly targeted windows. `None` means that the
/// address lies outside the caller's permitted code; `Err` is a decode diagnostic.
/// The callback must bound instruction fetch to the permitted code and is also
/// responsible for any mode or executable-range restrictions. Supply only genuinely
/// immutable data ranges, under the contract of [`ir_passes::fold_readonly_memory`].
/// Machine returns, traps and unresolved transfers never imply a next window.
/// Return diagnostics use [`frame::FrameContract::AbiPrivateLocals`] and do not rewrite the IR.
///
/// Under the same contract, a constant transfer to another function's entry
/// (one the decoder refuses, or one of [`Tails::starts`]) that leaves the
/// stack pointer at its entry value and the return address where entry put it
/// is a tail call: it becomes a call of that entry whose continuation returns
/// from this function. It is checked again until the function's graph stops
/// growing. Any other such transfer to a refused address stays unresolved,
/// and one to an entry the decoder admits is followed as before.
pub fn discover(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
) -> Result<Discovery, String> {
    discover_with_observed(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default())
}

/// Discover under the same decoder and resource bounds as [`discover`], allowing
/// witnessed indirect destinations to be guarded or explored as independent roots.
/// A witness never serves as a proof that a residual transfer is unreachable.
/// Witnesses for proved returns remain evidence without admitting an edge into the CFG.
pub fn discover_with_observed(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    mut decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    observed: &ObservedTargets,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, |_, address| decode(address), resolver, observed, &[], Declared::NONE, Tails::REFUSED, Observation::None)
}

pub(crate) fn discover_for_check(
    entry: Address,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    observation: Observation,
) -> Result<Discovery, String> {
    // Proof preparation can select strict flat memory after discovery.
    let tails = Tails { contract: frame::FrameContract::StrictFlatMemory, ..Tails::REFUSED };
    discover_inner(&[entry], abi, readonly, limits, decode, resolver,
        &ObservedTargets::default(), &[], Declared::NONE, tails, observation)
}

/// Like [`discover`], but the decoder receives the function entry whose code
/// extent it must respect. A bounded leaf probe uses its own callee entry;
/// the caller's recovered destinations still use the caller's extent.
/// `tails` supplies both the frame contract for recognizing returns and the
/// image's other function entries for recognizing constant tail transfers.
pub fn discover_scoped(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    tails: Tails<'_>,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), &[], Declared::NONE, tails, Observation::None)
}

/// Like [`discover_scoped`], committing registers before faulting operations.
pub fn discover_scoped_precise(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    tails: Tails<'_>,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), &[], Declared::NONE, tails, Observation::Faults)
}

/// As [`discover_scoped`], without register promotion and with exact effect provenance.
pub fn discover_scoped_phase(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    tails: Tails<'_>,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), &[], Declared::NONE, tails, Observation::Instruction)
}

/// Like [`discover_scoped`], admitting each of `bodies` in place of what the
/// image holds at its entry (see [`Declared`]): such an entry is never lifted,
/// has no provenance, and no call to it is expanded. Only refused transfers
/// can become tail calls; no other function entries are supplied.
pub fn discover_with_declared(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    bodies: &BTreeMap<Address, Function>,
) -> Result<Discovery, String> {
    let declared = Declared { entry: &|entry| bodies.contains_key(&entry), bodies: Some(bodies) };
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), &[], declared, Tails::REFUSED, Observation::None)
}

/// Discovery with project hints and the entries the project declares
/// bodies for (see [`Declared`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn discover_with_hints(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    hints: &[TargetHint],
    declared: Declared<'_>,
    tails: Tails<'_>,
    observation: Observation,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), hints, declared, tails, observation)
}

fn hints_at(hints: &[TargetHint], source: Address) -> &[TargetHint] {
    let start = hints.partition_point(|hint| hint.source < source);
    let count = hints[start..].partition_point(|hint| hint.source == source);
    &hints[start..start + count]
}

#[allow(clippy::too_many_arguments)]
fn discover_inner(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    observed: &ObservedTargets,
    hints: &[TargetHint],
    declared: Declared<'_>,
    tails: Tails<'_>,
    observation: Observation,
) -> Result<Discovery, String> {
    let mut image = ReadOnlyImage::new(readonly)?;
    if tails.numeric_readonly.is_some() { image = image.track_folded_writes(); }
    let static_only = std::sync::atomic::AtomicBool::new(false);
    let admits;
    if tails.local_tables.is_some() || tails.numeric_readonly.is_some() {
        let local = tails.local_tables;
        let numeric = tails.numeric_readonly;
        let static_only = &static_only;
        admits = move |addr: u64, bytes: u64| {
            if local.is_some_and(|policy| !(policy.data_range)(addr, false)
                .is_some_and(|(lo,hi)| lo <= addr && addr.checked_add(bytes).is_some_and(|end| end <= hi))) {
                return false;
            }
            // ReadOnlyImage invokes the filter only for an available word.
            // Track the whole read, not merely its first byte or the loads
            // still visible after constant folding and branch pruning.
            if let Some(spans) = numeric {
                let i = spans.partition_point(|&(base, _)| base <= addr);
                if i == 0 || bytes > (spans[i-1].1.len() as u64).saturating_sub(addr - spans[i-1].0) {
                    static_only.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            }
            true
        };
        image = image.restrict_reads(&admits);
    }
    let mut input = Inputs {
        abi: *abi, limits, image, decode,
        thunk_leaves: BTreeMap::new(), resolver, observed, hints, declared, tails, observation,
    };
    let mut result = Discovery::default();
    let mut pending = VecDeque::new();
    pending.extend(entries.iter().copied().map(|addr| EntryRequest::direct(addr, addr, addr)));
    let mut failed = BTreeMap::<Address, DiagnosticKind>::new();
    let mut diagnostics = BTreeSet::new();
    while let Some(EntryRequest { function, source, target: entry, observed }) = pending.pop_front() {
        let site = |kind| Diagnostic { function, source, target: Some(entry), kind };
        // A witness exists independently of whether we can admit the target body.
        if let Some(edge) = observed {
            result.edges.insert(edge);
        }
        if result.functions.contains_key(&entry) {
            if observed.is_some() {
                diagnostics.insert(site(DiagnosticKind::ObservedExternalEntry));
            }
            continue;
        }
        if let Some(kind) = failed.get(&entry) {
            diagnostics.insert(site(kind.clone()));
            continue;
        }
        if result.functions.len() >= limits.max_functions {
            diagnostics.insert(site(DiagnosticKind::FunctionLimit));
            continue;
        }
        if let Some(body) = declared.bodies.and_then(|bodies| bodies.get(&entry)) {
            result.functions.insert(entry, body.clone());
            result.provenance.insert(entry, Provenance::default());
            result.declared.insert(entry);
            continue;
        }
        let mut refused_interior = BTreeSet::new();
        let Some((mut local, Recovered { linked, mut analysis })) = ('attempt: loop {
            let mut local = Local::new(entry);
            local.refused_interior.clone_from(&refused_interior);
            let exits = match local.admit(&mut input, entry, 0) {
                Ok(exits) => exits,
                Err(kind) => {
                    diagnostics.insert(site(kind.clone()));
                    failed.insert(entry, kind);
                    break 'attempt None;
                }
            };
            local.follow(&mut input, exits);
            match local.recover(&mut input)? {
                RecoverOutcome::Done(recovered) => break 'attempt Some((local, *recovered)),
                RecoverOutcome::RetryWithoutInterior(bad) => {
                    let prev = refused_interior.len();
                    refused_interior.extend(bad);
                    assert!(refused_interior.len() > prev, "interior retry must grow refused set");
                }
            }
        }) else {
            continue;
        };
        if limits.max_functions > 1 && !input.image.is_empty() {
            input.thunk_leaves.entry(entry).or_insert_with(|| thunk::from_admitted(&local.units, entry, &input.abi));
        }
        result.canonical_time += local.canonical_time;
        let mut definitions = None;
        let mut windows: Vec<(Address, u64)> = Vec::new();
        for (&at, unit) in &local.units {
            let last = at.pc.saturating_add(unit.len.saturating_sub(1) as u64);
            if let Some((start, end)) = windows.last_mut()
                && start.context == at.context && at.pc <= end.saturating_add(1) {
                *end = (*end).max(last);
            } else {
                windows.push((at, last));
            }
        }
        let admits = |target: Address| {
            let n = windows.partition_point(|&(start, _)| start <= target);
            n != 0 && windows[n-1].0.context == target.context && target.pc <= windows[n-1].1
        };
        let mut reentry = None;
        for (index, block) in linked.function.blocks.iter().enumerate() {
            if let Term::Call { context, target, .. } = &block.term {
                let location = linked.terminators[index];
                let site = Site::Term(BlockId(index as u32));
                let source = view::source_address(&linked.provenance, site, location.0);
                let direct = immediate_address(context, target);
                if let Some(target) = direct {
                    let unit = &local.units[&location.0];
                    let original_target = local.redirects.get(&location).copied().unwrap_or(target);
                    let call_source = linked.provenance.get(&site).and_then(|bundle| bundle.first()).map_or(location.0, |inst| inst.address);
                    let call = DirectCallSite { source: call_source, original_target, linked_target: target };
                    if original_target != target {
                        result.redirected_calls.entry(entry).or_default().push(call);
                    }
                    if reentry.is_none() && (admits(target) || original_target != target && admits(original_target)) {
                        reentry = Some(call);
                    }
                    let original = &unit.function.blocks[location.1.0 as usize].term;
                    if matches!(original, Term::Call { context: Operand::Value(_), .. }
                        | Term::Call { target: Operand::Value(_), .. })
                    {
                        result.folded_calls.entry(entry).or_default().push((BlockId(index as u32), target));
                        if linked.readonly_transfers.contains(&BlockId(index as u32)) {
                            result.call_proofs.entry(entry).or_default().insert(BlockId(index as u32),
                                TransferProof { immutable_read: true, ..Default::default() });
                        }
                    }
                    local.record(location, source, target, EdgeEvidence::Direct);
                    pending.push_back(EntryRequest::direct(entry, source, target));
                    if input.observed.is_external(source, target) {
                        local.record(location, source, target, EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry));
                    }
                }
                // One deduplicated target budget per computed call, shared by static
                // recovery and project hints, as for an indirect jump. Candidates must fit
                // both the ABI and the call's own target operand.
                let mut counted = BTreeSet::new();
                let width = direct.is_none()
                    .then(|| definitions.get_or_insert_with(|| Definitions::new(&linked.function)).width(target));
                let fits = |pc: u64| view::fits(abi.pointer_width, pc) && width.is_none_or(|width| view::fits(width, pc));
                if direct.is_none() {
                    // A computed call's statically recovered targets (a constant, or words
                    // of a read-only table the value analysis bounds) are independent
                    // callees, discovered as entries, never local branches.
                    let facts = analysis.get_or_insert_with(|| value::analyze_verified(&linked.function));
                    let defs = definitions.get_or_insert_with(|| Definitions::new(&linked.function));
                    let sections = defs.sections(input.tails.local_tables, context, target, defs.local_table(context, target, abi.pointer_width).as_ref());
                    let found = match facts {
                        Ok(facts) => Some(defs.targets(facts, BlockId(index as u32), &input.image, context, target, &sections)),
                        Err(message) => {
                            local.report(source, None, DiagnosticKind::ValueAnalysisFailed(message.clone()));
                            None
                        }
                    };
                    let block = BlockId(index as u32);
                    let proof = TransferProof { immutable_read: found.as_ref().is_some_and(|f| f.immutable_read)
                        || linked.readonly_transfers.contains(&block), table_section: sections.common(),
                        load: defs.transfer_load(target, &linked.provenance) };
                    if proof != TransferProof::default() {
                        result.call_proofs.entry(entry).or_default().insert(block, proof);
                    }
                    let mut complete = false;
                    if let Some(found) = found {
                        if found.missing_memory {
                            local.report(source, None, DiagnosticKind::ReadOnlyBytesUnavailable);
                        }
                        if found.truncated {
                            local.report(source, None, DiagnosticKind::IndirectAnalysisLimit);
                        }
                        complete = found.exhaustive && found.targets.len() <= limits.max_indirect_targets
                            && found.targets.iter().all(|t| view::fits(abi.pointer_width, t.pc));
                        for target in found.targets {
                            if counted.len() >= limits.max_indirect_targets {
                                local.report(source, None, DiagnosticKind::IndirectLimit);
                                break;
                            }
                            if !view::fits(abi.pointer_width, target.pc) {
                                local.report(source, Some(target), DiagnosticKind::InvalidTarget);
                                continue;
                            }
                            counted.insert(target);
                            local.record(location, source, target, EdgeEvidence::RomStatic { exhaustive: complete });
                            pending.push_back(EntryRequest::direct(entry, source, target));
                        }
                    }
                    if !complete {
                        local.report(source, None, DiagnosticKind::ResidualIndirect);
                    }
                    // A witnessed runtime callee is separate evidence, explored as an entry.
                    // Excess new targets are skipped, so evidence for counted ones survives.
                    for (target, kind) in input.observed.targets(source) {
                        if kind != ObservedTargetKind::ExternalEntry { continue; }
                        if !fits(target.pc) {
                            local.report(source, Some(target), DiagnosticKind::InvalidTarget);
                            continue;
                        }
                        if !counted.contains(&target) {
                            if counted.len() >= limits.max_indirect_targets {
                                local.report(source, None, DiagnosticKind::IndirectLimit);
                                continue;
                            }
                            counted.insert(target);
                        }
                        local.record(location, source, target, EdgeEvidence::Dynamic(kind));
                    }
                }
                for hint in hints_at(input.hints, source).iter().filter(|hint| hint.kind != TargetKind::Branch) {
                    if direct.is_some_and(|target| target != hint.target) { continue; }
                    if !fits(hint.target.pc) {
                        local.report(source, Some(hint.target), DiagnosticKind::InvalidTarget);
                        continue;
                    }
                    if direct.is_none() && !counted.contains(&hint.target) {
                        if counted.len() >= limits.max_indirect_targets {
                            local.report(source, None, DiagnosticKind::IndirectLimit);
                            continue;
                        }
                        counted.insert(hint.target);
                    }
                    local.record(location, source, hint.target, EdgeEvidence::ProjectHint { origin: hint.origin, kind: hint.kind });
                }
            }
        }
        result.admitted_windows.insert(entry, windows);
        if let Some(call) = reentry { result.reentry_calls.insert(entry, call); }
        let sites = linked.terminators.iter().enumerate()
            .map(|(index, &location)| (location, Site::Term(BlockId(index as u32))))
            .collect::<BTreeMap<_, _>>();
        let jumps = local.take_jumps(&sites);
        // The serialized activity mask is an input to replay, never an
        // analysis output trusted to suppress freshly discovered transfers.
        for block in jumps.iter().filter_map(|j| j.residual)
            .chain(result.folded_calls.get(&entry).into_iter().flatten().map(|&(b, _)| b))
        {
            if analysis.get_or_insert_with(|| value::analyze_verified(&linked.function)).as_ref()
                .is_ok_and(|facts| !facts.reachable(block)) {
                result.inactive_transfers.insert((entry, block));
            }
        }
        let mut provenance = linked.provenance;
        if !jumps.is_empty() {
            preserve_jump_sources(&mut provenance, &jumps);
            result.indirect_jumps.insert(entry, jumps);
        }
        for ((location, source, target), evidence) in local.edges {
            if !evidence.contains(&EdgeEvidence::Direct) && evidence.iter().any(|evidence| {
                matches!(evidence, EdgeEvidence::ProjectHint { kind: TargetKind::Call | TargetKind::Entry, .. })
            }) {
                pending.push_back(EntryRequest::direct(entry, source, target));
            }
            for evidence in evidence {
                let edge = DiscoveredEdge {
                    function: entry, source, window: location.0, site: Site::Term(location.1),
                    analysis_site: sites.get(&location).copied(), target, evidence,
                };
                if evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) {
                    pending.push_back(EntryRequest::observed(edge));
                } else {
                    result.edges.insert(edge);
                }
            }
        }
        diagnostics.extend(local.diagnostics);
        result.dead_transfers.extend(local.dead.iter().filter_map(|location| match sites.get(location)? {
            &Site::Term(block) => Some((entry, block)),
            Site::Inst(..) => None,
        }));
        if !linked.folded_writes.is_empty() { result.folded_writes.insert(entry,linked.folded_writes); }
        result.functions.insert(entry, linked.function);
        result.provenance.insert(entry, provenance);
        if observed.is_some() {
            diagnostics.insert(site(DiagnosticKind::ObservedExternalEntry));
        }
    }
    result.diagnostics.extend(diagnostics);
    result.static_only_reads = static_only.load(std::sync::atomic::Ordering::Relaxed);
    Ok(result)
}

/// Keep computed jumps distinct from other terminators of the same
/// machine instruction, including across views that renumber blocks.
fn preserve_jump_sources(provenance: &mut Provenance, jumps: &[DiscoveredJump]) {
    let computed: BTreeSet<_> = jumps.iter().flat_map(|jump| jump.block.into_iter().chain(jump.residual)).collect();
    let other: BTreeSet<_> = provenance.iter().filter_map(|(&site, bundle)| {
        let Site::Term(block) = site else { return None };
        (!computed.contains(&block)).then(|| bundle.as_ptr())
    }).collect();
    for block in computed {
        if let Some(bundle) = provenance.get_mut(&Site::Term(block))
            && other.contains(&bundle.as_ptr())
        {
            *bundle = bundle.as_ref().into();
        }
    }
}

fn immediate_address(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(context), Operand::Imm(target)) = (context, target) else { return None };
    Some(Address { context: ContextId(context.low_u64() as u32), pc: target.low_u64() })
}

type StaticExits = Vec<(Location, Address)>;

struct DecodedWindow {
    unit: Lifted,
    count: usize,
    exits: StaticExits,
    /// The block `attach_call` synthesized as the call's resume, if any.
    resume: Option<BlockId>,
    /// Encoded target of a loader-redirected call that survived thunk expansion.
    redirect: Option<(BlockId, Address)>,
    /// Tentative intra-function long-branch epilogue PCs awaiting `MachineReturn` proof.
    interior: Option<(BlockId, BTreeSet<Address>)>,
}

const MAX_INTERIOR_PROBE_WINDOWS: usize = 32;

/// Bounded BFS proving that every path from an intra-function Thumb `bl`
/// target cannot observe the incoming link register and positively reaches a
/// `pop {rN}; bx rN` epilogue (returned in the set so `Local::recover` verifies
/// every one as `MachineReturn` on the grown graph).
///
/// An arbitrary `WriteReg(lr, _)` (e.g. `mov lr, r3; b wrapper`) does NOT
/// terminate the probe. Only a direct `bl` (which unconditionally overwrites
/// `lr` with its own constant resume address) permits its own internal `lr`
/// read, and the probe continues along `call.resume` to require a verified
/// enclosing-function exit there too.
fn probe_interior_branch<D>(
    input: &mut Inputs<'_, '_, '_, '_, D>,
    entry: Address,
    target: Address,
    lr: RegId,
) -> Option<BTreeSet<Address>>
where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
{
    let same_function = input.tails.same_function?;
    let sp = input.abi.stack_pointer;
    let pc_reg = input.abi.program_counter;
    let mut epilogues = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::new();
    queue.push_back((target, None::<RegId>));
    while let Some((at, popped)) = queue.pop_front() {
        if !seen.insert((at, popped)) {
            continue;
        }
        if seen.len() > MAX_INTERIOR_PROBE_WINDOWS {
            return None;
        }
        if at == entry
            || at.context != target.context
            || (input.tails.starts)(at)
            || (input.declared.entry)(at)
            || !same_function(entry, at)
        {
            return None;
        }
        let unit = decode_raw(&mut input.decode, input.abi.pointer_width, entry, at).ok()?;
        if unit.function.blocks.is_empty() || !unit.function.params.is_empty() {
            return None;
        }
        if unit.function.blocks.len() == 1
            && let Some(reg) = popped
            && matches!(unit.exits.transfer, arch_common::Transfer::Jump)
            && matches!(unit.function.blocks[0].term, Term::IndirectJump { .. })
            && is_bare_bx(&unit.function.blocks[0], reg, lr, sp, pc_reg)
        {
            epilogues.insert(at);
            continue;
        }
        let direct_call = unit.exits.direct_call();
        if let Some(call) = direct_call {
            // A Thumb BL pair writes its own constant prefix into LR before reading
            // LR to form the target, then writes `call.resume | 1` into LR. Follow
            // `call.resume` rather than trusting the overwrite alone.
            if call.original_target.is_some()
                || unit.function.blocks.len() != 1
                || !unit.function.blocks[0].insts.iter().all(|inst| !matches!(
                    inst.op,
                    Op::Barrier(_) | Op::Trap(_) | Op::DeviceRead(..)
                        | Op::DeviceWrite(..) | Op::ReadInput(..) | Op::Havoc(_)
                ))
            {
                return None;
            }
            let mut bl_lr_written = false;
            for inst in &unit.function.blocks[0].insts {
                match inst.op {
                    Op::ReadReg(reg, _) if reg == lr && !bl_lr_written => return None,
                    Op::WriteReg(reg, _) if reg == lr => bl_lr_written = true,
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_)
                    | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
                    | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_)
                    | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
                    | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
                }
            }
            if !bl_lr_written {
                return None;
            }
            queue.push_back((call.resume, None));
            continue;
        }
        let (_, exits) = cfg::window_exits(at, &unit).ok()?;
        let sequential = Address { pc: at.pc.checked_add(unit.len as u64)?, ..at };
        let mut local_seen = BTreeSet::new();
        let mut local_q = VecDeque::new();
        let mut sp_vals = BTreeSet::new();
        let mut sp_loaded = BTreeSet::new();
        local_q.push_back(BlockId(0));
        while let Some(bid) = local_q.pop_front() {
            if !local_seen.insert(bid) {
                continue;
            }
            let block = unit.function.blocks.get(bid.0 as usize)?;
            let mut pop_count = 0usize;
            let mut pop_reg = None;
            let mut bad_pop = false;
            for inst in &block.insts {
                match inst.op {
                    Op::ReadReg(reg, _) => {
                        if reg == lr {
                            return None;
                        }
                        if reg == sp && let Some(res) = inst.results.first() {
                            sp_vals.insert(res.id);
                        }
                    }
                    Op::ReadMem(access) => {
                        if access.width == input.abi.pointer_width
                            && let Some(Operand::Value(addr)) = inst.args.first()
                            && sp_vals.contains(addr)
                            && let Some(res) = inst.results.first()
                        {
                            sp_loaded.insert(res.id);
                        }
                    }
                    Op::WriteReg(reg, _) => {
                        if reg != lr && reg != sp && Some(reg) != pc_reg {
                            if let Some(Operand::Value(val)) = inst.args.first()
                                && sp_loaded.contains(val)
                            {
                                pop_count += 1;
                                pop_reg = Some(reg);
                            } else {
                                bad_pop = true;
                            }
                        }
                    }
                    Op::WriteMem(_) => {
                        bad_pop = true;
                    }
                    Op::Barrier(_)
                    | Op::Trap(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..)
                    | Op::ReadInput(..)
                    | Op::Havoc(_) => return None,
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_)
                    | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
                    | Op::Fp(_) => {}
                }
            }
            match &block.term {
                Term::Jump(edge) => {
                    local_q.push_back(edge.block);
                }
                Term::BranchIf { yes, no, .. } => {
                    local_q.push_back(yes.block);
                    local_q.push_back(no.block);
                }
                Term::IndirectJump { .. } => {
                    let mut found_exit = false;
                    let next_pop = (unit.function.blocks.len() == 1 && !bad_pop && pop_count == 1 && !unit.exits.is_jump())
                        .then_some(pop_reg)
                        .flatten();
                    for &(exit_bid, next) in &exits {
                        if exit_bid == bid {
                            found_exit = true;
                            let carried = (next == sequential).then_some(next_pop).flatten();
                            queue.push_back((next, carried));
                        }
                    }
                    if !found_exit {
                        return None;
                    }
                }
                Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => return None,
            }
        }
    }
    (!epilogues.is_empty()).then_some(epilogues)
}

/// True iff `block` is a bare interworking `bx reg` (no memory, traps, calls,
/// or reads of any register other than `reg`).
fn is_bare_bx(block: &Block, reg: RegId, lr: RegId, sp: RegId, pc_reg: Option<RegId>) -> bool {
    let mut read_target = false;
    for inst in &block.insts {
        match inst.op {
            Op::ReadReg(r, _) if r == reg => read_target = true,
            Op::WriteReg(r, _) if Some(r) == pc_reg => {}
            Op::WriteReg(r, w) if r != reg && r != lr && r != sp && w == Width::B1 => {}
            Op::Extract { .. } | Op::Select | Op::Binary(_) | Op::ZExt(_) | Op::Const(_) => {}
            Op::Unary(_) | Op::Adc | Op::Sbb | Op::Concat | Op::SExt(_) | Op::Trunc(_)
            | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
            | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
            | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => return false,
        }
    }
    read_target
}

fn decode_raw(
    decode: &mut impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    pointer_width: Width,
    entry: Address,
    address: Address,
) -> Result<Lifted, DiagnosticKind> {
    if !view::fits(pointer_width, address.pc) {
        return Err(DiagnosticKind::InvalidTarget);
    }
    let unit = decode(entry, address).map_err(DiagnosticKind::DecodeFailed)?.ok_or(DiagnosticKind::Unavailable)?;
    let end = u64::try_from(unit.len).ok().and_then(|n| n.checked_sub(1)).and_then(|last| address.pc.checked_add(last));
    if end.is_none_or(|end| !view::fits(pointer_width, end)) {
        return Err(DiagnosticKind::InvalidLift("empty or wrapping instruction window".into()));
    }
    if address != entry && !unit.function.params.is_empty() {
        return Err(DiagnosticKind::InvalidLift("local destination declares function parameters".into()));
    }
    Ok(unit)
}

/// Pre-bind only a load used exclusively as a computed machine call target.
/// The caller must certify an immutable slot naming an unmodeled external:
/// the ABI transfer then remains open. Keep the original SSA use so the
/// canonical call still carries its computed-transfer witness. A jump (even
/// if later recognized as a tail), guard, or second use cannot qualify.
pub fn bind_external_call(unit: &mut Lifted, abi: &Abi<'_>, image: &ReadOnlyImage<'_>, external: impl FnOnce(u64, u64) -> bool) {
    let arch_common::Transfer::ComputedCall(call) = unit.exits.transfer else { return };
    let [block] = unit.function.blocks.as_mut_slice() else { return };
    let Term::IndirectJump { context: Operand::Imm(_), target: Operand::Value(id) } = &block.term else { return };
    // The final architectural PC commit duplicates the transfer operand;
    // no argument, memory write or other instruction may observe it.
    let Some((commit, before)) = block.insts.split_last() else { return };
    if call.block != BlockId(0) || !matches!(commit.op, Op::WriteReg(reg, Width::B64) if Some(reg) == abi.program_counter)
        || commit.args != [Operand::Value(*id)] || before.iter().any(|i| i.args.contains(&Operand::Value(*id))) { return; }
    let Some(load) = block.insts.iter_mut().find(|i| matches!(i.results.as_slice(), [b] if b.id == *id)) else { return };
    let (Op::ReadMem(access), [Operand::Imm(slot)]) = (&load.op, load.args.as_slice()) else { return };
    if access.width != Width::B64 || slot.width() != Width::B64 { return; }
    let Some(value) = image.read(slot.low_u64(), *access) else { return };
    if external(slot.low_u64(), value.low_u64()) {
        load.op = Op::Const(value);
        load.args.clear();
    }
}

/// `probed` is a raw window this scope already decoded (see `Local::probed`).
fn decode_window<D>(
    input: &mut Inputs<'_, '_, '_, '_, D>,
    entry: Address,
    address: Address,
    remaining: usize,
    probed: Option<Lifted>,
    refused_interior: &BTreeSet<Address>,
) -> Result<DecodedWindow, DiagnosticKind>
where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
{
    let mut unit = match probed.map(Ok).or_else(|| input.thunk_leaves.get_mut(&entry).and_then(|probe| probe.take(address))) {
        Some(staged) => staged?,
        None => decode_raw(&mut input.decode, input.abi.pointer_width, entry, address)?,
    };
    let call = unit.exits.direct_call();
    let mut interior = None;
    if let Some(call) = call
        && call.original_target.is_none()
        && input.abi.name == "aapcs"
        && address.context.0 == 1
        && call.target.context == address.context
        && let arch_common::ReturnAddress::Interwork { reg: lr } = input.abi.return_address
        && let Some(same_function) = input.tails.same_function
        && !refused_interior.contains(&address)
        && call.target != entry
        && !(input.tails.starts)(call.target)
        && !(input.declared.entry)(call.target)
        && same_function(entry, call.target)
        && let source = view::source_address(&unit.provenance, Site::Term(call.block), address)
        && input.observed.targets(source).next().is_none()
        && hints_at(input.hints, source).is_empty()
        && let Some(epilogues) = probe_interior_branch(input, entry, call.target, lr)
        && view::fits(input.abi.pointer_width, call.target.pc)
        && view::fits(input.abi.pointer_width, call.resume.pc)
        && unit.function.blocks.get(call.block.0 as usize)
            .is_some_and(|b| matches!(b.term, Term::IndirectJump { .. }))
    {
        let (ctx_op, pc_op) = view::address_operands(input.abi.pointer_width, call.target);
        unit.function.blocks[call.block.0 as usize].term = Term::IndirectJump { context: ctx_op, target: pc_op };
        unit.exits.transfer = arch_common::Transfer::Jump;
        interior = Some((call.block, epilogues));
    }
    let rewritten_interior = unit.exits.direct_call().is_none() && call.is_some();
    let call = if rewritten_interior { None } else { call };
    let mut resume = view::attach_call(&mut unit, input.abi.pointer_width).map_err(DiagnosticKind::InvalidLift)?;
    if unit.function.blocks.len() > remaining {
        return Err(DiagnosticKind::BlockLimit);
    }
    if let Some(call) = call
        && call.target != entry
        && !(input.declared.entry)(call.target)
        && thunk::can_probe(&input.abi, &input.image, call.resume)
    {
        let source = view::source_address(&unit.provenance, Site::Term(call.block), address);
        // A runtime observation or hint at the original call belongs to the
        // callee transfer, not the contextual jump that would replace it.
        if input.observed.targets(source).next().is_none() && hints_at(input.hints, source).is_empty() {
            let probe = input.thunk_leaves.entry(call.target).or_insert_with(|| {
                thunk::probe(&mut input.decode, &input.abi, input.limits.max_blocks_per_function, call.target)
            });
            if probe.leaf.as_ref().is_some_and(|leaf| leaf.expand(&mut unit, call.block, remaining)) {
                resume = None;
                // This containing scope has a real machine call, even though
                // the admitted IR no longer contains a call terminator.
                input.thunk_leaves.entry(entry).or_default();
            }
        }
    }
    let (count, exits) = cfg::window_exits(address, &unit).map_err(DiagnosticKind::InvalidLift)?;
    let exits = exits.into_iter().map(|(block, target)| ((address, block), target)).collect();
    let redirect = call.filter(|_| resume.is_some())
        .and_then(|call| call.original_target.map(|target| (call.block, target)));
    Ok(DecodedWindow { unit, count, exits, resume, redirect, interior })
}

struct Recovered {
    linked: Linked,
    analysis: Option<Result<value::ValueAnalysis, String>>,
}

enum RecoverOutcome {
    Done(Box<Recovered>),
    RetryWithoutInterior(Vec<Address>),
}

struct Local {
    entry: Address,
    units: BTreeMap<Address, Lifted>,
    refuted: BTreeMap<Address, DiagnosticKind>,
    blocked_static: BTreeMap<Location, (Address, DiagnosticKind)>,
    external_static: BTreeSet<Location>,
    dispatch: BTreeMap<Location, Dispatch>,
    ids: BTreeMap<Address, ValueIds>,
    blocks: usize,
    canonical_time: std::time::Duration,
    diagnostics: BTreeSet<Diagnostic>,
    /// Final-round residual transfers with an exhaustive, empty SAT target set.
    dead: BTreeSet<Location>,
    edges: BTreeMap<(Location, Address, Address), BTreeSet<EdgeEvidence>>,
    /// Proven local dispatch closures, including computed constants linked before recovery.
    closed_jumps: BTreeMap<Location, (bool, BTreeSet<Address>)>,
    tables: BTreeMap<Location, u64>,
    proofs: BTreeMap<Location, TransferProof>,
    /// (original location, remaining transfer) in the stabilized linked function.
    residual_jumps: Vec<(Location, Location)>,
    /// Synthesized call resumes: they share the call's source PC, so an observation
    /// there names the callee and never the resume.
    resumes: BTreeSet<Location>,
    redirects: BTreeMap<Location, Address>,
    /// Static exits to another function's entry, held back from the body
    /// until [`Self::recover`] decides whether each is a tail call.
    deferred: BTreeMap<Location, Address>,
    /// Raw windows decoded only to learn whether the decoder refuses them.
    probed: BTreeMap<Address, Lifted>,
    /// Transfers made tail calls, with what undoes each ([`Self::untail`]):
    /// every round checks them again on the grown graph.
    tails: BTreeMap<Location, Untail>,
    /// Transfers found no tail call once the graph grew: never again one.
    not_tails: BTreeSet<Location>,
    /// Tentative intra-function Thumb `bl` rewrites awaiting epilogue `MachineReturn` proof.
    interior_branches: BTreeMap<Location, BTreeSet<Address>>,
    /// Window addresses whose tentative intra-function `bl` rewrite was undone.
    refused_interior: BTreeSet<Address>,
}

/// A tail call's original transfer and the decision it replaced.
struct Untail {
    term: Term,
    deferred: Option<Address>,
    blocked: Option<(Address, DiagnosticKind)>,
}

impl Local {
    fn new(entry: Address) -> Self {
        Self {
            entry,
            canonical_time: std::time::Duration::ZERO,
            units: BTreeMap::new(), refuted: BTreeMap::new(), blocked_static: BTreeMap::new(),
            external_static: BTreeSet::new(),
            dispatch: BTreeMap::new(), ids: BTreeMap::new(), blocks: 0, diagnostics: BTreeSet::new(),
            dead: BTreeSet::new(),
            redirects: BTreeMap::new(),
            edges: BTreeMap::new(), resumes: BTreeSet::new(), deferred: BTreeMap::new(), probed: BTreeMap::new(),
            tails: BTreeMap::new(), not_tails: BTreeSet::new(),
            interior_branches: BTreeMap::new(), refused_interior: BTreeSet::new(),
            closed_jumps: BTreeMap::new(), residual_jumps: Vec::new(), tables: BTreeMap::new(),
            proofs: BTreeMap::new(),
        }
    }

    /// Make the window's transfer at `site` a call of its own target whose
    /// continuation returns from the function: a tail call. The transfer's
    /// operands stay as lifted; canonical cleanup folds them as it did.
    fn tail_call(&mut self, (window, block): Location) -> bool {
        let Some(unit) = self.units.get_mut(&window) else { return false };
        let f = &mut unit.function;
        let resume = BlockId(f.blocks.len() as u32);
        let term = &f.blocks[block.0 as usize].term;
        let Term::IndirectJump { context, target } = term else { return false };
        let call = Term::Call { context: context.clone(), target: target.clone(), continuation: Edge { block: resume, args: Vec::new() } };
        let original = std::mem::replace(&mut f.blocks[block.0 as usize].term, call);
        f.blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::Return(Vec::new()) });
        if let Some(bundle) = unit.provenance.get(&Site::Term(block)).cloned() {
            unit.provenance.insert(Site::Term(resume), bundle);
        }
        self.blocks += 1;
        let site = (window, block);
        let untail = Untail { term: original, deferred: self.deferred.remove(&site), blocked: self.blocked_static.remove(&site) };
        self.tails.insert(site, untail);
        true
    }

    /// Restore a tail call's transfer, and what was decided for it before:
    /// the grown graph reaches it off the entry contract. Its continuation
    /// block stays behind, unreachable and uncounted.
    fn untail<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>, site: Location)
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let Some(Untail { term, deferred, blocked }) = self.tails.remove(&site) else { return };
        let Some(unit) = self.units.get_mut(&site.0) else { return };
        unit.function.blocks[site.1.0 as usize].term = term;
        // The unreachable continuation is never linked: it takes no budget,
        // and what the budget turned away meanwhile is tried again.
        self.blocks -= 1;
        if let Some(callee) = deferred { self.deferred.insert(site, callee); }
        if let Some(blocked) = blocked { self.blocked_static.insert(site, blocked); }
        self.not_tails.insert(site);
        let refused: Vec<_> = self.blocked_static.iter().filter(|&(&at, (_, kind))| at != site && *kind == DiagnosticKind::BlockLimit)
            .map(|(&at, &(target, _))| (at, target)).collect();
        for (at, _) in &refused { self.blocked_static.remove(at); }
        self.follow(input, refused);
    }

    /// Whether the decoder refuses `address` in this scope, decoding it at
    /// most once: a window it returns waits in `probed` for admission.
    fn refused<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>, address: Address) -> bool
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        if let Some(kind) = self.refuted.get(&address) {
            return *kind == DiagnosticKind::Unavailable;
        }
        if self.probed.contains_key(&address) {
            return false;
        }
        match decode_raw(&mut input.decode, input.abi.pointer_width, self.entry, address) {
            Ok(unit) => {
                self.probed.insert(address, unit);
                false
            }
            Err(kind) => {
                let refused = kind == DiagnosticKind::Unavailable;
                self.refuted.insert(address, kind);
                refused
            }
        }
    }

    fn computed_jump(&self, (window, block): Location) -> bool {
        matches!(&self.units[&window].function.blocks[block.0 as usize].term,
            Term::IndirectJump { context: Operand::Value(_), .. }
            | Term::IndirectJump { target: Operand::Value(_), .. })
    }

    fn take_jumps(&mut self, blocks: &BTreeMap<Location, Site>) -> Vec<DiscoveredJump> {
        let canonical = |at| match blocks.get(&at)? {
            Site::Term(block) => Some(*block),
            Site::Inst(..) => None,
        };
        let make = |(window, block), residual, exhaustive_targets, constant| {
            let site = Site::Term(block);
            let source = self.units[&window].provenance.get(&site)
                .and_then(|bundle| bundle.first()).map(|inst| inst.address);
            DiscoveredJump {
                window, site, source, residual, exhaustive_targets, constant,
                table: self.tables.get(&(window, block)).copied(),
                proof: self.proofs.get(&(window, block)).copied().unwrap_or_default(),
                block: canonical((window, block)).or(residual),
            }
        };
        std::mem::take(&mut self.closed_jumps).into_iter()
            .map(|(origin, (constant, targets))| make(origin, None, Some(targets), constant))
            .chain(std::mem::take(&mut self.residual_jumps).into_iter()
                .map(|(origin, at)| make(origin, canonical(at), None, false)))
            .collect()
    }

    fn report(&mut self, source: Address, target: Option<Address>, kind: DiagnosticKind) {
        self.diagnostics.insert(Diagnostic { function: self.entry, source, target, kind });
    }

    fn record(&mut self, origin: Location, source: Address, target: Address, evidence: EdgeEvidence) {
        let kinds = self.edges.entry((origin, source, target)).or_default();
        let (weak, strong) = match evidence {
            EdgeEvidence::RomStatic { .. } => (
                EdgeEvidence::RomStatic { exhaustive: false }, EdgeEvidence::RomStatic { exhaustive: true },
            ),
            EdgeEvidence::ExternallyResolved { .. } => (
                EdgeEvidence::ExternallyResolved { exhaustive: false }, EdgeEvidence::ExternallyResolved { exhaustive: true },
            ),
            EdgeEvidence::Direct | EdgeEvidence::SatExhaustive | EdgeEvidence::Dynamic(_)
            | EdgeEvidence::ObservedReturn | EdgeEvidence::ProjectHint { .. } => {
                kinds.insert(evidence);
                return;
            }
        };
        if evidence == strong {
            kinds.remove(&weak);
        } else if kinds.contains(&strong) {
            return;
        }
        kinds.insert(evidence);
    }

    fn insert_window(&mut self, address: Address, window: DecodedWindow) -> StaticExits {
        let DecodedWindow { unit, count, exits, resume, redirect, interior } = window;
        self.blocks += count;
        self.resumes.extend(resume.map(|block| (address, block)));
        if let Some((block, target)) = redirect {
            self.redirects.insert((address, block), target);
        }
        if let Some((block, epilogues)) = interior {
            self.interior_branches.insert((address, block), epilogues);
        }
        self.units.insert(address, unit);
        exits
    }

    fn admit<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, '_, D>,
        address: Address,
        reserve: usize,
    ) -> Result<StaticExits, DiagnosticKind>
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let remaining = input.limits.max_blocks_per_function.saturating_sub(self.blocks);
        if let Some(kind) = self.refuted.get(&address) { return Err(kind.clone()); }
        if self.units.contains_key(&address) {
            return if reserve <= remaining { Ok(Vec::new()) } else { Err(DiagnosticKind::BlockLimit) };
        }
        if reserve >= remaining { return Err(DiagnosticKind::BlockLimit); }
        let probed = self.probed.remove(&address);
        let window = match decode_window(input, self.entry, address, remaining, probed, &self.refused_interior) {
            Ok(window) => window,
            // The budget is no property of the address: undoing a tail call
            // frees a block, and the window may fit then.
            Err(DiagnosticKind::BlockLimit) => return Err(DiagnosticKind::BlockLimit),
            Err(kind) => {
                self.refuted.insert(address, kind.clone());
                return Err(kind);
            }
        };
        if window.count > remaining - reserve {
            return Err(DiagnosticKind::BlockLimit);
        }
        Ok(self.insert_window(address, window))
    }

    fn follow<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>, exits: StaticExits)
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let mut pending = VecDeque::from(exits);
        while let Some((site, target)) = pending.pop_front() {
            let unit = &self.units[&site.0];
            let source = view::source_address(&unit.provenance, Site::Term(site.1), site.0);
            // A call's synthesized resume shares the call's source PC: an observation
            // there names the callee, never the resume, which always links locally.
            if !self.resumes.contains(&site) && input.observed.is_external(source, target) {
                // Exclude the edge, not the target window: a different site can
                // still admit the same address locally.
                self.external_static.insert(site);
                continue;
            }
            // Another function's entry waits for the tail-call check in `recover`.
            if target != self.entry && !self.resumes.contains(&site) && !self.units.contains_key(&target)
                && unit.exits.is_jump() && input.tails.enabled && (input.tails.starts)(target)
            {
                self.deferred.insert(site, target);
                continue;
            }
            match self.admit(input, target, 0) {
                Ok(exits) => {
                    if self.computed_jump(site) {
                        self.closed_jumps.insert(site, (true, BTreeSet::from([target])));
                    }
                    pending.extend(exits);
                }
                Err(kind) => { self.blocked_static.insert(site, (target, kind)); }
            }
        }
    }

    fn link(&mut self, image: &ReadOnlyImage<'_>, observation: Observation) -> Result<Linked,String> {
        let start = std::time::Instant::now();
        let linked = view::with_sources(self.entry, &self.units, image, |window, block| {
            !self.external_static.contains(&(window, block))
        }, observation);
        self.canonical_time += start.elapsed();
        linked
    }

    fn recover<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>) -> Result<RecoverOutcome, String>
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let mut instruction_starts = None;
        loop {
            let linked = self.link(&input.image, input.observation)?;
            let mut round = Round::default();
            let mut analysis = None;
            let mut definitions = None;
            let mut returns = None;
            // Tail calls are judged under the frame contract the caller analyzes with.
            let mut tail_frame = None;
            let (abi, contract, mode, enabled) = (input.abi, input.tails.contract, self.entry.context, input.tails.enabled);
            let mut tail_ready = |linked: &Linked, id: BlockId| enabled && abi.return_address != arch_common::ReturnAddress::None
                && tail_frame.get_or_insert_with(|| frame::recover_verified(&linked.function, &abi, contract, Some(mode)).ok())
                    .as_ref().is_some_and(|frame| frame.tail_ready.contains(&id));
            // Tail calls made in earlier rounds must still be ones in this graph:
            // undo those that are not before anything else is admitted.
            let stale: Vec<_> = linked.function.blocks.iter().enumerate().filter(|(index, block)| {
                matches!(block.term, Term::Call { .. }) && self.tails.contains_key(&linked.terminators[*index])
                    && !tail_ready(&linked, BlockId(*index as u32))
            }).map(|(index, _)| linked.terminators[index]).collect();
            if !stale.is_empty() {
                for site in stale { self.untail(input, site); }
                continue;
            }
            if !self.interior_branches.is_empty() {
                let frame = (abi.return_address != arch_common::ReturnAddress::None)
                    .then(|| returns.get_or_insert_with(|| frame::recover_verified(&linked.function, &abi, contract, Some(mode)).ok()).as_ref())
                    .flatten();
                let proved_returns: BTreeSet<Address> = frame.map(|frame| {
                    frame.machine_returns.keys()
                        .filter_map(|&id| {
                            let site = linked.terminators.get(id.0 as usize)?;
                            Some(view::source_address(&linked.provenance, Site::Term(id), site.0))
                        })
                        .collect()
                }).unwrap_or_default();
                let bad_interior: Vec<_> = self.interior_branches.iter()
                    .filter(|(_, epilogues)| !epilogues.iter().all(|pc| proved_returns.contains(pc)))
                    .map(|(&site, _)| site.0)
                    .collect();
                if !bad_interior.is_empty() {
                    return Ok(RecoverOutcome::RetryWithoutInterior(bad_interior));
                }
            }
            let mut table_bases = None;
            for (index, block) in linked.function.blocks.iter().enumerate() {
                let site = linked.terminators[index];
                let id = BlockId(index as u32);
                let source = view::source_address(&linked.provenance, Site::Term(id), site.0);
                let (context, target) = match &block.term {
                    Term::IndirectJump { context, target } => (context, target),
                    Term::TrapExit(TrapReason::Unimplemented) => {
                        round.issues.push((source, None, DiagnosticKind::UnsupportedInstruction));
                        continue;
                    }
                    Term::TrapExit(TrapReason::FpControlState) => {
                        round.issues.push((source, None, DiagnosticKind::MxcsrControlGuard));
                        continue;
                    }
                    Term::Jump(_)
                    | Term::BranchIf { .. }
                    | Term::Call { .. }
                    | Term::Return(_)
                    | Term::TrapExit(
                        TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::Arch(_),
                    ) => continue,
                };
                let (origin, computed) = self.dispatch.get(&site).map_or_else(
                    || (site, self.computed_jump(site)),
                    |dispatch| ((site.0, dispatch.origin), dispatch.computed),
                );
                if linked.readonly_transfers.contains(&id) {
                    self.proofs.entry(origin).or_default().immutable_read = true;
                }
                if let Some(callee) = immediate_address(context, target).filter(|&callee| callee != self.entry) {
                    let deferred = self.deferred.contains_key(&site);
                    let refused = match self.blocked_static.get(&site) {
                        Some((_, kind)) => *kind == DiagnosticKind::Unavailable,
                        // A constant only cleanup established (a load from an
                        // immutable slot): a callee entry, or one the decoder refuses.
                        None => !deferred && computed && !self.dispatch.contains_key(&site) && !self.units.contains_key(&callee)
                            && ((input.tails.starts)(callee) || self.refused(input, callee)),
                    };
                    // The call's continuation takes a block of the budget.
                    let ready = self.units[&site.0].exits.is_jump() && (deferred || refused) && !self.not_tails.contains(&site)
                        && self.blocks < input.limits.max_blocks_per_function && tail_ready(&linked, id);
                    if ready && self.tail_call(site) {
                        round.grew = true;
                        continue;
                    }
                    if let Some(callee) = self.deferred.remove(&site) {
                        // Not a tail call: the entry's code joins this body, as any local target.
                        match self.admit(input, callee, 0) {
                            Ok(exits) => self.follow(input, std::iter::once((site, callee)).chain(exits).collect()),
                            Err(kind) => { self.blocked_static.insert(site, (callee, kind)); }
                        }
                        round.grew = true;
                        continue;
                    }
                }
                if let Some((target, kind)) = self.blocked_static.get(&site) {
                    round.issues.push((source, Some(*target), kind.clone()));
                    if computed { round.residual_jumps.push((origin, site)); }
                    continue;
                }
                if input.abi.return_address != arch_common::ReturnAddress::None
                    && returns.get_or_insert_with(|| frame::recover_verified(
                        &linked.function, &input.abi, input.tails.contract, Some(self.entry.context),
                    ).ok()).as_ref().is_some_and(|frame| frame.machine_returns.contains_key(&id))
                {
                    round.issues.push((source, None, DiagnosticKind::MachineReturn));
                    round.returns.push((site, source));
                    continue;
                }
                let facts = analysis.get_or_insert_with(|| value::analyze_verified(&linked.function));
                let defs = definitions.get_or_insert_with(|| Definitions::new(&linked.function));
                let mut exit = Exit {
                    location: site,
                    source,
                    width: defs.width(target),
                    dispatch: self.dispatch.remove(&site).unwrap_or_else(|| Dispatch::new(site.1, computed)),
                };
                let mut exhaustive = false;
                let table = defs.local_table(context, target, input.abi.pointer_width);
                let sections = defs.sections(input.tails.local_tables, context, target, table.as_ref());
                match facts {
                    Ok(facts) if facts.operand(id, target).is_none() => exhaustive = true,
                    Ok(facts) => {
                        if let Some(table) = &table {
                            self.tables.insert(origin, table.base);
                        }
                        let table = input.tails.local_tables.zip(table);
                        let mut found = defs.targets(facts, id, &input.image, context, target, &sections);
                        let proof = self.proofs.entry(origin).or_default();
                        proof.immutable_read |= found.immutable_read;
                        proof.load = proof.load.or_else(|| defs.transfer_load(target, &linked.provenance));
                        if found.missing_memory {
                            self.report(source, None, DiagnosticKind::ReadOnlyBytesUnavailable);
                        }
                        if found.truncated {
                            self.report(source, None, DiagnosticKind::IndirectAnalysisLimit);
                        }
                        let scan = table.and_then(|(policy, table)| {
                            let starts = instruction_starts.get_or_insert_with(|| (policy.instruction_starts)(self.entry)).as_ref()?;
                            let (_, end) = (policy.data_range)(table.base, true)?;
                            let is_local = |at: Address| at.context == self.entry.context
                                && starts.binary_search(&at.pc).is_ok()
                                && (at == self.entry || !(input.tails.starts)(at));
                            // A proved projection can also dispatch to sibling functions.
                            // The instruction-start whitelist constrains speculative scanning,
                            // not a checked table of frame-valid tail destinations.
                            if found.exhaustive && found.targets.iter().copied().all(|at| is_local(at)
                                || input.tails.enabled && (input.tails.starts)(at)) { return None; }
                            found.targets.retain(|&at| is_local(at));
                            Some((starts, end, table))
                        });
                        if let Some((starts, end, table)) = scan {
                            // Independent in-section cells need not be a contiguous prefix.
                            self.proofs.entry(origin).or_default().immutable_read = true;
                            self.candidates(input, &mut round, &mut exit, found.targets, false,
                                EdgeEvidence::RomStatic { exhaustive: false })?;
                            let others = table_bases.get_or_insert_with(|| {
                                linked.function.blocks.iter().filter_map(|block| {
                                    let Term::IndirectJump { context, target } = &block.term else { return None };
                                    Some(defs.local_table(context, target, input.abi.pointer_width)?.base)
                                }).collect::<BTreeSet<_>>()
                            });
                            use std::ops::Bound::{Excluded, Unbounded};
                            let end = others.range((Excluded(table.base), Unbounded)).next().map_or(end, |&next| end.min(next));
                            // Keep the original computed transfer for every value not guarded.
                            // Never infer a bound from where the physical prefix stops.
                            for slot in table.slots(&input.image, end) {
                                let Some(target) = table.target(&input.image, slot).filter(|at| {
                                    at.context == self.entry.context && starts.binary_search(&at.pc).is_ok()
                                        && (*at == self.entry || !(input.tails.starts)(*at))
                                        && !input.observed.is_external(source, *at)
                                }) else { break };
                                if !self.candidate(input, &mut round, &mut exit, target, EdgeEvidence::RomStatic { exhaustive: false })? {
                                    break;
                                }
                            }
                        } else {
                            exhaustive = self.candidates(
                                input, &mut round, &mut exit, found.targets, found.exhaustive,
                                EdgeEvidence::RomStatic { exhaustive: found.exhaustive },
                            )?;
                        }
                    }
                    Err(message) => {
                        round.issues.push((source, None, DiagnosticKind::ValueAnalysisFailed(message.clone())));
                    }
                }
                if !exhaustive && let Some(resolver) = input.resolver.as_deref_mut() {
                    let proof_kind = resolver.proof_kind();
                    let readonly = resolver_ranges(input.tails.numeric_readonly.unwrap_or(input.image.ranges()), sections.common());
                    match resolver.resolve(IndirectRequest {
                        function: &linked.function, block: id, source, context, target,
                        readonly: &readonly, max_targets: input.limits.max_indirect_targets,
                    }) {
                        Ok(mut found) => {
                            found.targets.sort_unstable();
                            found.targets.dedup();
                            if found.targets.len() > input.limits.max_indirect_targets {
                                found.targets.truncate(input.limits.max_indirect_targets);
                                self.report(source, None, DiagnosticKind::IndirectLimit);
                                found.exhaustive = false;
                            }
                            if !found.exhaustive && let Some(stop) = found.stopped {
                                round.issues.push((source, None, DiagnosticKind::ResolverStopped(stop)));
                            }
                            exhaustive = match (proof_kind, found.exhaustive) {
                                (ResolverProofKind::SatProjection, true) => {
                                    self.sat_candidates(input, &mut round, &mut exit, found.targets)?
                                }
                                (ResolverProofKind::SatProjection, false) => false,
                                (ResolverProofKind::ExternalContract, exhaustive) => self.candidates(
                                    input, &mut round, &mut exit, found.targets, exhaustive,
                                    EdgeEvidence::ExternallyResolved { exhaustive },
                                )?,
                            };
                        }
                        Err(error) => self.report(source, None, DiagnosticKind::ResolverFailed(error)),
                    }
                }
                // Static and solver proofs take priority for the target budget,
                // but an observed edge is still separate evidence for an admitted target.
                let observations = input.observed;
                for (target, kind) in observations.targets(source) {
                    self.candidate(input, &mut round, &mut exit, target, EdgeEvidence::Dynamic(kind))?;
                }
                let hints = input.hints;
                // Try local guards first so independent entry hints do not block
                // them, even if a different origin reports the same address.
                let hints = hints_at(hints, source);
                for hint in hints.iter().filter(|hint| hint.kind == TargetKind::Branch)
                    .chain(hints.iter().filter(|hint| hint.kind != TargetKind::Branch))
                {
                    if exhaustive && !exit.dispatch.accepted.contains(&hint.target) { continue; }
                    let evidence = EdgeEvidence::ProjectHint { origin: hint.origin, kind: hint.kind };
                    self.candidate(input, &mut round, &mut exit, hint.target, evidence)?;
                }
                let closed = exhaustive && (exit.dispatch.last_guard.is_some() || exit.dispatch.sat_proved);
                if computed {
                    if closed {
                        round.closed_jumps.push((origin, site));
                    } else {
                        round.residual_jumps.push((origin, site));
                    }
                }
                if exhaustive {
                    if let Some(last) = exit.dispatch.last_guard {
                        round.close.push(((site.0, last), exit.dispatch.sat_proved.then_some(source)));
                    } else if exit.dispatch.sat_proved {
                        // Nothing is guarded, so the exhaustive SAT target set was empty.
                        round.dead.push((site, source));
                    }
                } else {
                    round.issues.push((source, None, DiagnosticKind::ResidualIndirect));
                }
                if !exit.dispatch.attempted.is_empty() || !exit.dispatch.project_entries.is_empty() {
                    self.dispatch.insert(exit.location, exit.dispatch);
                }
            }
            if round.grew { continue; }
            for (origin, site) in round.closed_jumps {
                let targets = self.dispatch.get(&site).map(|d| d.accepted.clone()).unwrap_or_default();
                self.closed_jumps.insert(origin, (false, targets));
            }
            // Only the stabilized graph's proofs hold: growth can add new paths.
            for &(_, source) in &round.dead {
                // As for a SAT-backed closure: the failed fast query is not an incomplete edge.
                for kind in [DiagnosticKind::ReadOnlyBytesUnavailable, DiagnosticKind::IndirectAnalysisLimit] {
                    self.diagnostics.remove(&Diagnostic { function: self.entry, source, target: None, kind });
                }
            }
            self.dead = round.dead.into_iter().map(|(site, _)| site).collect();
            for (site, source) in round.returns {
                for target in input.observed.return_witnesses(source) {
                    self.record(site, source, target, EdgeEvidence::ObservedReturn);
                }
            }
            for (source, target, kind) in round.issues { self.report(source, target, kind); }
            if round.close.is_empty() {
                self.residual_jumps = round.residual_jumps;
                return Ok(RecoverOutcome::Done(Box::new(Recovered { linked, analysis })));
            }
            for ((window, guard), sat_source) in round.close {
                dispatch::close(self.units.get_mut(&window).ok_or("missing dispatch window")?, guard)?;
                // A failed fast value/table query is not an incomplete edge
                // once the stabilized residual has a SAT-backed closure.
                if let Some(source) = sat_source
                    && !self.diagnostics.contains(&Diagnostic {
                        function: self.entry, source, target: None, kind: DiagnosticKind::ResidualIndirect,
                    })
                {
                    for kind in [DiagnosticKind::ReadOnlyBytesUnavailable, DiagnosticKind::IndirectAnalysisLimit] {
                        self.diagnostics.remove(&Diagnostic { function: self.entry, source, target: None, kind });
                    }
                }
            }
            // Remove proven-dead residual arms only after the explored graph has
            // stabilized. New local backedges can otherwise invalidate earlier facts.
            return Ok(RecoverOutcome::Done(Box::new(Recovered { linked: self.link(&input.image, input.observation)?, analysis: None })));
        }
    }

    /// Do not admit any SAT edges when an overapproximating set includes a
    /// destination outside the caller's code contract, or the set will not fit.
    fn sat_candidates<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, '_, D>,
        round: &mut Round,
        exit: &mut Exit,
        targets: Vec<Address>,
    ) -> Result<bool, String>
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let dispatch = &exit.dispatch;
        let additional = targets.iter().filter(|target| {
            !dispatch.attempted.contains(target) && !dispatch.project_entries.contains(target)
        }).count();
        if dispatch.attempted.len() + dispatch.project_entries.len() + additional > input.limits.max_indirect_targets {
            self.report(exit.source, None, DiagnosticKind::IndirectLimit);
            return Ok(false);
        }
        // A partial static lookup may have admitted a target that SAT admission
        // refuses. A SAT-backed closure covers every guarded target, so none of
        // them (nor any target the solver returns) may be an unsupported entry.
        let unsupported = dispatch.accepted.iter().chain(&targets).copied()
            .find(|target| self.units.get(target).is_some_and(unimplemented_entry));
        if let Some(target) = unsupported {
            self.report(exit.source, Some(target), DiagnosticKind::UnsupportedInstruction);
            return Ok(false);
        }
        let mut remaining = input.limits.max_blocks_per_function.saturating_sub(self.blocks);
        let mut staged = Vec::new();
        for &target in &targets {
            if input.observed.is_external(exit.source, target) {
                return Ok(false);
            }
            if dispatch.accepted.contains(&target) {
                continue;
            }
            if dispatch.attempted.contains(&target) {
                return Ok(false);
            }
            let prepared = (|| {
                if !view::fits(exit.width, target.pc) {
                    return Err(DiagnosticKind::InvalidTarget);
                }
                remaining = remaining.checked_sub(GUARD_BLOCKS).ok_or(DiagnosticKind::BlockLimit)?;
                if self.units.contains_key(&target) {
                    return Ok(None);
                }
                if let Some(kind) = self.refuted.get(&target) {
                    return Err(kind.clone());
                }
                let window = decode_window(input, self.entry, target, remaining, self.probed.remove(&target), &self.refused_interior)?;
                if unimplemented_entry(&window.unit) {
                    return Err(DiagnosticKind::UnsupportedInstruction);
                }
                remaining = remaining.checked_sub(window.count).ok_or(DiagnosticKind::BlockLimit)?;
                Ok(Some(window))
            })();
            match prepared {
                Ok(window) => staged.push((target, window)),
                Err(kind) => {
                    self.report(exit.source, Some(target), kind);
                    return Ok(false);
                }
            }
        }

        let origin = (exit.location.0, exit.dispatch.origin);
        let mut pending = Vec::new();
        for (target, window) in staged {
            if let Some(window) = window {
                pending.extend(self.insert_window(target, window));
            }
            exit.dispatch.project_entries.remove(&target);
            exit.dispatch.attempted.insert(target);
            self.add_guard(round, exit, target)?;
        }
        for target in targets {
            self.record(origin, exit.source, target, EdgeEvidence::SatExhaustive);
        }
        exit.dispatch.sat_proved = true;
        self.follow(input, pending);
        Ok(true)
    }

    fn candidates<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, '_, D>,
        round: &mut Round,
        exit: &mut Exit,
        candidates: impl IntoIterator<Item = Address>,
        mut exhaustive: bool,
        evidence: EdgeEvidence,
    ) -> Result<bool, String>
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        for target in candidates {
            if input.observed.is_external(exit.source, target) {
                exhaustive = false;
                continue;
            }
            if !self.candidate(input, round, exit, target, evidence)? {
                exhaustive = false;
            }
        }
        Ok(exhaustive)
    }

    fn candidate<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, '_, D>,
        round: &mut Round,
        exit: &mut Exit,
        target: Address,
        evidence: EdgeEvidence,
    ) -> Result<bool, String>
    where D: FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    {
        let origin = (exit.location.0, exit.dispatch.origin);
        if exit.dispatch.accepted.contains(&target) {
            self.record(origin, exit.source, target, evidence);
            if evidence == EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) {
                self.report(exit.source, Some(target), DiagnosticKind::ObservedGuard);
            }
            return Ok(true);
        }
        if matches!(evidence, EdgeEvidence::ProjectHint { kind: TargetKind::Call | TargetKind::Entry, .. }) {
            // Some ISAs preserve register calls as machine jumps. The hint may
            // nominate an independently analyzed root but never invents a call.
            if !view::fits(exit.width, target.pc) {
                self.report(exit.source, Some(target), DiagnosticKind::InvalidTarget);
            } else if exit.dispatch.under_target_limit(target, input.limits.max_indirect_targets) {
                if !exit.dispatch.attempted.contains(&target) { exit.dispatch.project_entries.insert(target); }
                self.record(origin, exit.source, target, evidence);
            } else {
                self.report(exit.source, None, DiagnosticKind::IndirectLimit);
            }
            return Ok(false);
        }
        if exit.dispatch.attempted.contains(&target) {
            return Ok(false);
        }
        if !exit.dispatch.under_target_limit(target, input.limits.max_indirect_targets) {
            self.report(exit.source, None, DiagnosticKind::IndirectLimit);
            return Ok(false);
        }
        exit.dispatch.project_entries.remove(&target);
        exit.dispatch.attempted.insert(target);
        if !view::fits(exit.width, target.pc) {
            self.report(exit.source, Some(target), DiagnosticKind::InvalidTarget);
            return Ok(false);
        }
        if evidence == EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) {
            self.record(origin, exit.source, target, evidence);
            return Ok(false);
        }
        // Guard first, then subject the taken constant exit to exactly the same
        // frame check (including revalidation after CFG growth) as a direct jmp.
        if evidence == (EdgeEvidence::RomStatic { exhaustive: true })
            && input.tails.enabled && target != self.entry && (input.tails.starts)(target)
            && !self.units.contains_key(&target) && self.units[&exit.location.0].exits.is_jump()
            && self.blocks + GUARD_BLOCKS < input.limits.max_blocks_per_function
        {
            self.add_guard(round, exit, target)?;
            let taken = (exit.location.0, BlockId(exit.location.1.0 - 1));
            self.deferred.insert(taken, target);
            self.record(origin, exit.source, target, evidence);
            return Ok(true);
        }
        let exits = match self.admit(input, target, GUARD_BLOCKS) {
            Ok(exits) => exits,
            Err(kind) => {
                self.report(exit.source, Some(target), kind);
                return Ok(false);
            }
        };
        self.add_guard(round, exit, target)?;
        self.follow(input, exits);
        self.record(origin, exit.source, target, evidence);
        if evidence == EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) {
            self.report(exit.source, Some(target), DiagnosticKind::ObservedGuard);
        }
        Ok(true)
    }

    fn add_guard(&mut self, round: &mut Round, exit: &mut Exit, target: Address) -> Result<(), String> {
        let (window, old) = exit.location;
        let unit = self.units.get_mut(&window).ok_or("missing indirect source window")?;
        let ids = self.ids.entry(window).or_insert_with(|| ValueIds::new(&unit.function));
        exit.location.1 = dispatch::guard(unit, old, target, exit.width, ids)?;
        exit.dispatch.last_guard = Some(old);
        exit.dispatch.accepted.insert(target);
        self.blocks += GUARD_BLOCKS;
        round.grew = true;
        Ok(())
    }
}

fn unimplemented_entry(unit: &Lifted) -> bool {
    unit.function.blocks.first().is_some_and(|block| matches!(block.term, Term::TrapExit(TrapReason::Unimplemented)))
}

struct Exit {
    location: Location,
    source: Address,
    width: Width,
    dispatch: Dispatch,
}

#[derive(Default)]
struct Round {
    grew: bool,
    close: Vec<(Location, Option<Address>)>,
    closed_jumps: Vec<(Location, Location)>,
    residual_jumps: Vec<(Location, Location)>,
    /// Residual transfers whose exhaustive SAT target set was empty.
    dead: Vec<(Location, Address)>,
    returns: Vec<(Location, Address)>,
    issues: Vec<(Address, Option<Address>, DiagnosticKind)>,
}

#[cfg(test)]
#[test]
fn strict_discovery_keeps_a_clobberable_home_space_return_residual() -> Result<(), String> {
    let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
    // mov rax,[rsp]; mov [rsp+8],rax; mov [rcx],rdx;
    // mov rax,[rsp+8]; add rsp,8; jmp rax.
    let bytes = [0x48, 0x8b, 0x04, 0x24, 0x48, 0x89, 0x44, 0x24, 8, 0x48, 0x89, 0x11,
        0x48, 0x8b, 0x44, 0x24, 8, 0x48, 0x83, 0xc4, 8, 0xff, 0xe0];
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    for (contract, private) in [(frame::FrameContract::AbiPrivateLocals, true),
        (frame::FrameContract::StrictFlatMemory, false)] {
        let found = discover_scoped(&[entry], &arch_x86::WIN64, &[], Limits::default(), |_, address| {
            use arch_common::Lifter;
            let Some(slice) = address.pc.checked_sub(entry.pc).and_then(|off| bytes.get(off as usize..))
                .filter(|slice| !slice.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes: slice }).map(Some)
        }, None, Tails { contract, ..Tails::REFUSED })?;
        assert_eq!(found.indirect_jumps(entry).iter().any(|jump| jump.residual.is_some()), !private);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn absolute_guarded_switch_can_tail_to_other_entries_but_requires_every_word() -> Result<(), String> {
    use arch_common::Lifter;
    let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
    // mov eax,[rip+disp]; cmp eax,4; ja default; jmp [rax*8+0x2000]; default: ret
    let bytes = [0x8b, 5, 0, 0x20, 0, 0, 0x83, 0xf8, 4, 0x77, 7, 0xff, 0x24, 0xc5, 0, 0x20, 0, 0, 0xc3];
    let targets: BTreeSet<_> = (0..5).map(|i| Address { pc: 0x4000 + 16 * i, ..entry }).collect();
    let words: Vec<_> = targets.iter().flat_map(|t| t.pc.to_le_bytes()).collect();
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    for (len, admitted) in [(0, true), (39, true), (40, false), (40, true)] {
        let found = discover_scoped(&[entry], &arch_x86::SYSV, &[(0x2000, &words[..len])], Limits::default(), |_, address| {
            let Some(slice) = address.pc.checked_sub(entry.pc).and_then(|i| bytes.get(i as usize..))
                .filter(|s| !s.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes: slice }).map(Some)
        }, None, Tails {
            starts: &|at| admitted && targets.contains(&at),
            local_tables: Some(LocalTables { instruction_starts: &|_| Some(vec![entry.pc]), data_range: &|_, _| Some((0x2000, 0x2028)) }),
            ..Tails::REFUSED
        })?;
        let jump = found.indirect_jumps(entry).iter().find(|j| j.table == Some(0x2000)).ok_or("missing switch")?;
        let closed = len == 40 && admitted;
        assert_eq!(jump.exhaustive_targets.as_ref(), closed.then_some(&targets));
        assert_eq!(jump.residual.is_some(), !closed);
        if closed {
            assert_eq!(found.functions[&entry].blocks.iter().filter(|b| matches!(b.term, Term::Call { .. })).count(), 5);
        }
    }
    // call [rip + 0xffa] reads one aligned word from the same contiguous
    // mapping. A section boundary halfway through must precede folding.
    for size in [4,8] {
        let code = [0xff,0x15,0xfa,0x0f,0,0,0xc3];
        let found = discover_scoped(&[entry], &arch_x86::SYSV, &[(0x2000, &words)], Limits::default(), |_, address| {
            let Some(bytes) = address.pc.checked_sub(entry.pc).and_then(|i| code.get(i as usize..))
                .filter(|s| !s.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes }).map(Some)
        }, None, Tails {
            local_tables: Some(LocalTables { instruction_starts: &|_| None,
                data_range: &|_,_| Some((0x2000,0x2000+size)) }), ..Tails::REFUSED
        })?;
        assert_eq!(found.edges().iter().any(|e| e.target.pc == 0x4000), size == 8);
        assert_eq!(found.folded_computed_calls(entry).is_empty(), size == 4);
    }
    // The image extends beyond the section. Exercise both a dense table and
    // an unscaled masked byte displacement (and edi,8; jmp/call [rdi+0x2000]).
    let masked = [0x83, 0xe7, 8, 0xff, 0x24, 0x3d, 0, 0x20, 0, 0, 0xc3];
    let forms = [(bytes.as_slice(), 32), (masked.as_slice(), 8)];
    for (template, size, opcode) in forms.into_iter().flat_map(|(code, size)| [0x24, 0x14].map(|op| (code, size, op))) {
        let mut code = template.to_vec();
        code[template.len() - 7] = opcode;
        let mut invoked = false;
        let mut fallback = |req: IndirectRequest<'_>| {
            invoked = true;
            assert_eq!(req.readonly, &[(0x2000, &words[..size])]);
            Ok(IndirectTargets::default())
        };
        let found = discover_scoped(&[entry], &arch_x86::SYSV, &[(0x2000, &words)], Limits::default(), |_, address| {
            let Some(slice) = address.pc.checked_sub(entry.pc).and_then(|i| code.get(i as usize..))
                .filter(|s| !s.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes: slice }).map(Some)
        }, Some(&mut fallback), Tails {
            starts: &|at| targets.contains(&at),
            local_tables: Some(LocalTables { instruction_starts: &|_| Some(vec![entry.pc]), data_range: &|_, _| Some((0x2000, 0x2000 + size as u64)) }),
            ..Tails::REFUSED
        })?;
        assert!(!found.edges().iter().any(|e| e.target.pc == 0x4000 + 2 * size as u64));
        if opcode == 0x24 {
            assert!(invoked && found.indirect_jumps(entry).iter().any(|j| j.residual.is_some()));
        } else {
            assert_eq!(found.edges().iter().filter(|e| targets.contains(&e.target)).count(), size / 8);
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn unchecked_local_table_stops_at_first_untrusted_word_without_closing_jump() -> Result<(), String> {
    use arch_common::Lifter;
    let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
    // jmp [rax*8+0x2000]; mov eax,1; ret; mov eax,2; ret.
    let bytes = [0xff, 0x24, 0xc5, 0, 0x20, 0, 0, 0xb8, 1, 0, 0, 0, 0xc3, 0xb8, 2, 0, 0, 0, 0xc3];
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    let starts = |_| Some(arch_x86::instruction_starts(&bytes, entry.pc).collect());
    for (barrier, end, other) in [
        (0x2000u64, 0x2020, 0), // Non-code address.
        (0x1008, 0x2020, 0), // Inside the first arm's instruction.
        (0x1013, 0x2020, 0), // Past the function and code section end.
        (0x100d, 0x2020, 0x100d), // Another function start.
        (0x100d, 0x2008, 0), // Competing data boundary before the second word.
    ] {
        let data: Vec<_> = [0x1007u64, barrier, 0x100d].into_iter().flat_map(u64::to_le_bytes).collect();
        let found = discover_scoped(&[entry], &arch_x86::SYSV, &[(0x2000, &data)], Limits::default(), |_, address| {
            let Some(slice) = address.pc.checked_sub(entry.pc).and_then(|off| bytes.get(off as usize..))
                .filter(|slice| !slice.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes: slice }).map(Some)
        }, None, Tails {
            starts: &|at| at.pc == other,
            local_tables: Some(LocalTables { instruction_starts: &starts, data_range: &|_, _| Some((0x2000, end)) }),
            ..Tails::REFUSED
        })?;
        assert!(found.indirect_jumps(entry).iter().any(|jump| jump.residual.is_some() && jump.exhaustive_targets.is_none()));
        let targets: Vec<_> = found.edges().iter().filter_map(|edge| {
            let EdgeEvidence::RomStatic { exhaustive } = edge.evidence else { return None };
            Some((edge.target.pc, exhaustive))
        }).collect();
        assert_eq!(targets, [(0x1007, false)], "barrier {barrier:#x} end {end:#x}");
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn signed_relative_table_requires_a_selector_bound_for_exhaustive_evidence() -> Result<(), String> {
    use arch_common::Lifter;
    let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    for (bounded, extent_known, hole, negative) in [
        (false, true, false, false), (true, true, false, false), (true, false, false, false),
        (true, true, true, false), (true, true, false, true),
    ] {
        let mut bytes = vec![0x48, 0x8d, 0x15, if negative { 0xfd } else { 0xf9 }, 0x0f, 0, 0];
        if bounded { bytes.extend([0x83, 0xe0, 1]); }
        if negative { bytes.extend([0x48, 0x83, 0xe8, 1]); }
        bytes.extend([0x48, 0x63, 0x04, 0x82, 0x48, 0x01, 0xd0, 0xff, 0xe0]); // signed load, add, jmp
        let first = entry.pc + bytes.len() as u64;
        bytes.extend([0xb8, 1, 0, 0, 0, 0xc3, 0xb8, 2, 0, 0, 0, 0xc3]);
        let data: Vec<_> = [first, first + 6].into_iter()
            .flat_map(|pc| ((pc as i32) - if negative { 0x2004 } else { 0x2000 }).to_le_bytes()).collect();
        let readonly = if hole { [(0x2004, &data[4..])] } else { [(0x2000, data.as_slice())] };
        let found = discover_scoped(&[entry], &arch_x86::SYSV, &readonly, Limits::default(), |_, address| {
            let Some(slice) = address.pc.checked_sub(entry.pc).and_then(|off| bytes.get(off as usize..))
                .filter(|slice| !slice.is_empty()) else { return Ok(None) };
            lifter.lift(arch_common::Window { address, bytes: slice }).map(Some)
        }, None, Tails {
            local_tables: Some(LocalTables {
                instruction_starts: &|_| extent_known.then(|| arch_x86::instruction_starts(&bytes, entry.pc).collect()),
                data_range: &|_, scan| Some((0x2000, if hole && scan { 0x2000 } else { 0x2008 })),
            }),
            ..Tails::REFUSED
        })?;
        let jump = found.indirect_jumps(entry).iter().find(|j| j.source.is_some_and(|at| at.pc == first - 2))
            .expect("computed jump");
        assert_eq!(jump.exhaustive_targets.is_some(), bounded && !hole);
        assert_eq!(jump.residual.is_some(), !bounded || hole);
        let arms: BTreeSet<_> = found.edges().iter().filter(|edge| Some(edge.source) == jump.source)
            .map(|edge| edge.target.pc).collect();
        assert_eq!(arms, if hole { BTreeSet::from([first + 6]) } else { BTreeSet::from([first, first + 6]) });
    }
    Ok(())
}

#[cfg(test)]
mod interior_thumb_bl_tests {
    use super::*;
    use arch_common::Lifter;

    fn emit_u16(out: &mut Vec<u8>, v: u16) {
        out.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_bl(out: &mut Vec<u8>, base: u64, target: u64) {
        let pc = base + out.len() as u64;
        let off = (target as i32) - ((pc as i32) + 4);
        assert!(off % 2 == 0);
        emit_u16(out, 0xf000 | (((off >> 12) as u16) & 0x07ff));
        emit_u16(out, 0xf800 | (((off >> 1) as u16) & 0x07ff));
    }

    fn run_thumb(entry: Address, code: &[u8], end: u64, ext_callee: Option<Address>, same_fn: bool) -> Result<Discovery, String> {
        let lifter = arch_gba::Gba;
        discover_scoped(
            &[entry],
            &arch_gba::AAPCS,
            &[],
            Limits::default(),
            |_, at| {
                if at.context != entry.context { return Ok(None); }
                let Some(off) = at.pc.checked_sub(entry.pc) else { return Ok(None) };
                let Some(slice) = code.get(off as usize..).filter(|s| !s.is_empty()) else { return Ok(None) };
                lifter.lift(arch_common::Window { address: at, bytes: slice }).map(Some)
            },
            None,
            Tails {
                starts: &|at| ext_callee == Some(at),
                same_function: same_fn.then_some(&|root, at| root == entry && at.context == entry.context && (entry.pc..end).contains(&at.pc)),
                ..Tails::REFUSED
            },
        )
    }

    #[test]
    fn conditional_interior_bl_to_call_and_epilogue_rewrites_to_jump() -> Result<(), String> {
        let entry = Address { context: arch_gba::THUMB, pc: 0x0800_1000 };
        let callee = Address { context: arch_gba::THUMB, pc: 0x0800_2000 };
        // 0x1000: push {r4, lr}
        // 0x1002: bl 0x1008  (interior target: cmp r0, #0; beq.n 0x1010; bl callee; 0x1010: pop {r4}; pop {r0}; bx r0)
        // 0x1006: movs r0, #1
        // 0x1008: cmp r0, #0
        // 0x100a: beq.n 0x1010
        // 0x100c: bl 0x2000
        // 0x1010: pop {r4}
        // 0x1012: pop {r0}
        // 0x1014: bx r0
        let mut code = Vec::new();
        emit_u16(&mut code, 0xb510); // push {r4, lr}
        emit_bl(&mut code, entry.pc, entry.pc + 8);
        emit_u16(&mut code, 0x2001); // movs r0, #1
        emit_u16(&mut code, 0x2800); // cmp r0, #0
        emit_u16(&mut code, 0xd001); // beq.n +2 -> 0x1010 (pc=0x100a, pc+4+2=0x1010)
        emit_bl(&mut code, entry.pc, callee.pc);
        emit_u16(&mut code, 0xbc10); // pop {r4}
        emit_u16(&mut code, 0xbc01); // pop {r0}
        emit_u16(&mut code, 0x4700); // bx r0
        let end = entry.pc + code.len() as u64;

        // With symbol extent: interior bl is rewritten to a jump, and epilogue proves MachineReturn.
        let found = run_thumb(entry, &code, end, Some(callee), true)?;
        let f = found.functions.get(&entry).expect("discovered function");
        assert!(!f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 8)));
        assert!(f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == callee.pc)));
        assert!(found.diagnostics.iter().any(|d| d.source.pc == entry.pc + 0x14 && d.kind == DiagnosticKind::MachineReturn));

        // Without symbol extent (raw ROM): must stay a direct call.
        let raw = run_thumb(entry, &code, end, Some(callee), false)?;
        let f_raw = raw.functions.get(&entry).expect("raw discovered function");
        assert!(f_raw.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 8)));
        Ok(())
    }

    #[test]
    fn interior_bl_to_bx_lr_helper_or_unproved_pop_bx_stays_call() -> Result<(), String> {
        let entry = Address { context: arch_gba::THUMB, pc: 0x0800_1000 };
        // Case 1: real interior helper returning via `bx lr` (reads lr!).
        let mut bx_lr = Vec::new();
        emit_u16(&mut bx_lr, 0xb510); // push {r4, lr}
        emit_bl(&mut bx_lr, entry.pc, entry.pc + 8);
        emit_u16(&mut bx_lr, 0xbc10); // pop {r4}
        emit_u16(&mut bx_lr, 0x4770); // bx lr
        let end = entry.pc + bx_lr.len() as u64;
        let found = run_thumb(entry, &bx_lr, end, None, true)?;
        let f = found.functions.get(&entry).expect("bx lr helper");
        assert!(f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 8)));

        // Case 2: sneaky `pop {r0}; bx r0` NOT restoring entry SP / entry LR!
        // `push {r4, lr}; bl 0x1008; pop {r4}; pop {r0}; bx r0; 0x100c: ...`
        // At 0x1008, `pop {r0}; bx r0` pops `r4`, NOT `entry_lr`, so frame.rs refuses MachineReturn -> undo!
        let mut sneaky = Vec::new();
        emit_u16(&mut sneaky, 0xb510); // push {r4, lr}
        emit_bl(&mut sneaky, entry.pc, entry.pc + 8);
        emit_u16(&mut sneaky, 0x2001); // movs r0, #1
        emit_u16(&mut sneaky, 0xbc01); // pop {r0}  (wrong slot: saved r4, not entry_lr!)
        emit_u16(&mut sneaky, 0x4700); // bx r0
        let end = entry.pc + sneaky.len() as u64;
        let found = run_thumb(entry, &sneaky, end, None, true)?;
        let f = found.functions.get(&entry).expect("sneaky pop bx");
        assert!(f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 8)));
        assert!(!found.diagnostics.iter().any(|d| d.source.pc == entry.pc + 0x0a && d.kind == DiagnosticKind::MachineReturn));
        Ok(())
    }

    #[test]
    fn interior_bl_with_mov_lr_does_not_drop_call_or_resume() -> Result<(), String> {
        let entry = Address { context: arch_gba::THUMB, pc: 0x0800_1000 };
        let wrapper = Address { context: arch_gba::THUMB, pc: 0x0800_2000 };
        // 0x1000: push {r4, lr}
        // 0x1002: bl 0x1008  (interior target: mov lr, r3; b.n out-of-extent? simulate with bl -> mov lr, r3; bl external? No, b.n to external wrapper!)
        // 0x1006: movs r0, #1
        // 0x1008: mov lr, r3  (0x469e)
        // 0x100a: b.n +0x10   (jumps past end of symbol extent!)
        let mut code = Vec::new();
        emit_u16(&mut code, 0xb510); // push {r4, lr}
        emit_bl(&mut code, entry.pc, entry.pc + 8);
        emit_u16(&mut code, 0x2001); // movs r0, #1
        emit_u16(&mut code, 0x469e); // mov lr, r3
        // b.n to 0x1010 (past end = 0x100c)
        emit_u16(&mut code, 0xe001); // pc=0x100a, pc+4+2=0x1010
        let end = entry.pc + code.len() as u64;
        let found = run_thumb(entry, &code, end, Some(wrapper), true)?;
        let f = found.functions.get(&entry).expect("mov lr helper");
        assert!(f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 8)));
        Ok(())
    }

    #[test]
    fn interior_bl_rollback_frees_speculative_blocks_for_real_resume() -> Result<(), String> {
        let entry = Address { context: arch_gba::THUMB, pc: 0x0800_1000 };
        let lifter = arch_gba::Gba;
        // 0x1000: bl 0x1006 (speculatively probed: 0x1006 pop {r0}; 0x1008 bx r0)
        // 0x1004: movs r0, #1 (resume block!)
        // 0x1006: pop {r0}
        // 0x1008: bx r0
        // With max_blocks_per_function == 3:
        //   Speculative graph uses 0x1000 (1) + 0x1006 (1) + 0x1008 (1) = 3 blocks, fails MachineReturn.
        //   Clean rebuild without interior rewrite uses 0x1000 + resume (2) + 0x1004 (1) = 3 blocks, NO BlockLimit!
        let mut code = Vec::new();
        emit_bl(&mut code, entry.pc, entry.pc + 6);
        emit_u16(&mut code, 0x4770); // 0x1004: bx lr (returns immediately, 3 blocks total)
        emit_u16(&mut code, 0xbc01); // 0x1006: pop {r0}
        emit_u16(&mut code, 0x4700); // 0x1008: bx r0
        let end = entry.pc + code.len() as u64;
        let found = discover_scoped(
            &[entry],
            &arch_gba::AAPCS,
            &[],
            Limits { max_blocks_per_function: 3, ..Limits::default() },
            |_, at| {
                if at.context != entry.context { return Ok(None); }
                let Some(off) = at.pc.checked_sub(entry.pc) else { return Ok(None) };
                let Some(slice) = code.get(off as usize..).filter(|s| !s.is_empty()) else { return Ok(None) };
                lifter.lift(arch_common::Window { address: at, bytes: slice }).map(Some)
            },
            None,
            Tails {
                same_function: Some(&|root, at| root == entry && at.context == entry.context && (entry.pc..end).contains(&at.pc)),
                ..Tails::REFUSED
            },
        )?;
        let f = found.functions.get(&entry).expect("rebuilt function");
        assert!(f.blocks.iter().any(|b| matches!(&b.term, Term::Call { target: Operand::Imm(bits), .. } if bits.low_u64() == entry.pc + 6)));
        assert!(!found.diagnostics.iter().any(|d| d.kind == DiagnosticKind::BlockLimit));
        Ok(())
    }
}
