//! Bounded discovery of independent analysis CFGs from caller-approved machine windows.
//! Code and immutable data are separate inputs: bytes in the image are never executed
//! unless the decode callback independently accepts their address.
mod dispatch;
mod targets;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, Lifted};
use ir_core::{ast::*, provenance::{Address, Provenance, Site}};
use ir_passes::{ReadOnlyImage, cfg};

use crate::{frame, project::{TargetHint, TargetKind, TargetOrigin}, value, view::{self, Linked, Location}};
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
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResolverProofKind {
    /// Completeness, if asserted, is an arbitrary resolver's soundness contract.
    ExternalContract,
    /// A complete reply is the exact SAT projection of the requested residual.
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
    InvalidTarget,
    FunctionLimit,
    BlockLimit,
    IndirectLimit,
    IndirectAnalysisLimit,
    ReadOnlyBytesUnavailable,
    ValueAnalysisFailed(String),
    ResolverFailed(String),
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
    /// Exact context/PC projection of a supported residual path query.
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

#[derive(Default)]
pub struct Discovery {
    pub functions: BTreeMap<Address, Function>,
    /// Time spent linking and canonicalizing all recovery rounds. Not serialized
    /// in reproducible artifacts and not a property of the guest program.
    pub canonical_time: std::time::Duration,
    /// Exact surviving analysis sites only, never raw window block/instruction indices.
    pub provenance: BTreeMap<Address, Provenance>,
    pub diagnostics: Vec<Diagnostic>,
    edges: BTreeSet<DiscoveredEdge>,
}

impl Discovery {
    /// Machine edges can have multiple, independent evidence kinds.
    pub fn edges(&self) -> &BTreeSet<DiscoveredEdge> {
        &self.edges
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
    readonly: &'i [(u64, &'i [u8])],
    decode: D,
    resolver: Option<&'r mut dyn IndirectResolver>,
    observed: &'o ObservedTargets,
    hints: &'o [TargetHint],
}

/// Decode only reachable, explicitly targeted windows. `None` means that the
/// address lies outside the caller's permitted code; `Err` is a decode diagnostic.
/// The callback must bound instruction fetch to the permitted code and is also
/// responsible for any mode or executable-range restrictions. Supply only genuinely
/// immutable data ranges, under the contract of [`ir_passes::fold_readonly_memory`].
/// Machine returns, traps and unresolved transfers never imply a next window.
/// Return diagnostics use [`frame::FrameContract::AbiPrivateLocals`] and do not rewrite the IR.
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
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    observed: &ObservedTargets,
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, observed, &[])
}

pub(crate) fn discover_with_hints(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    hints: &[TargetHint],
) -> Result<Discovery, String> {
    discover_inner(entries, abi, readonly, limits, decode, resolver, &ObservedTargets::default(), hints)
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
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
    observed: &ObservedTargets,
    hints: &[TargetHint],
) -> Result<Discovery, String> {
    let mut input = Inputs { abi: *abi, limits, image: ReadOnlyImage::new(readonly)?, readonly, decode, resolver, observed, hints };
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
        let mut local = Local::new(entry);
        let exits = match local.admit(&mut input, entry, 0) {
            Ok(exits) => exits,
            Err(kind) => {
                diagnostics.insert(site(kind.clone()));
                failed.insert(entry, kind);
                continue;
            }
        };
        local.follow(&mut input, exits);
        let linked = local.recover(&mut input)?;
        result.canonical_time += local.canonical_time;
        for (index, block) in linked.function.blocks.iter().enumerate() {
            if let Term::Call { context, target, .. } = &block.term {
                let location = linked.terminators[index];
                let site = Site::Term(BlockId(index as u32));
                let source = view::source_address(&linked.provenance, site, location.0);
                let direct = immediate_address(context, target);
                if let Some(target) = direct {
                    local.record(location, source, target, EdgeEvidence::Direct);
                    pending.push_back(EntryRequest::direct(entry, source, target));
                    if input.observed.is_external(source, target) {
                        local.record(location, source, target, EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry));
                    }
                } else {
                    local.report(source, None, DiagnosticKind::ResidualIndirect);
                }
                let mut count = 0;
                let mut last = None;
                for hint in hints_at(input.hints, source).iter().filter(|hint| hint.kind != TargetKind::Branch) {
                    if direct.is_some_and(|target| target != hint.target) { continue; }
                    if !view::fits(abi.pointer_width, hint.target.pc) {
                        local.report(source, Some(hint.target), DiagnosticKind::InvalidTarget);
                        continue;
                    }
                    if direct.is_none() && last != Some(hint.target) {
                        if count >= limits.max_indirect_targets {
                            local.report(source, None, DiagnosticKind::IndirectLimit);
                            break;
                        }
                        count += 1;
                        last = Some(hint.target);
                    }
                    local.record(location, source, hint.target, EdgeEvidence::ProjectHint { origin: hint.origin, kind: hint.kind });
                }
            }
        }
        let sites = linked.terminators.iter().enumerate()
            .map(|(index, &location)| (location, Site::Term(BlockId(index as u32))))
            .collect::<BTreeMap<_, _>>();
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
        result.functions.insert(entry, linked.function);
        result.provenance.insert(entry, linked.provenance);
        if observed.is_some() {
            diagnostics.insert(site(DiagnosticKind::ObservedExternalEntry));
        }
    }
    result.diagnostics.extend(diagnostics);
    Ok(result)
}

fn immediate_address(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(context), Operand::Imm(target)) = (context, target) else { return None };
    Some(Address { context: ContextId(context.low_u64() as u32), pc: target.low_u64() })
}

type StaticExits = Vec<(Location, Address)>;

struct Local {
    entry: Address,
    units: BTreeMap<Address, Lifted>,
    refuted: BTreeMap<Address, DiagnosticKind>,
    blocked_static: BTreeMap<Location, (Address, DiagnosticKind)>,
    dispatch: BTreeMap<Location, Dispatch>,
    ids: BTreeMap<Address, ValueIds>,
    blocks: usize,
    canonical_time: std::time::Duration,
    diagnostics: BTreeSet<Diagnostic>,
    edges: BTreeMap<(Location, Address, Address), BTreeSet<EdgeEvidence>>,
}

impl Local {
    fn new(entry: Address) -> Self {
        Self {
            entry,
            canonical_time: std::time::Duration::ZERO,
            units: BTreeMap::new(), refuted: BTreeMap::new(), blocked_static: BTreeMap::new(),
            dispatch: BTreeMap::new(), ids: BTreeMap::new(), blocks: 0, diagnostics: BTreeSet::new(),
            edges: BTreeMap::new(),
        }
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

    fn admit<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, '_, D>,
        address: Address,
        reserve: usize,
    ) -> Result<StaticExits, DiagnosticKind>
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        let remaining = input.limits.max_blocks_per_function.saturating_sub(self.blocks);
        if let Some(kind) = self.refuted.get(&address) { return Err(kind.clone()); }
        if self.units.contains_key(&address) {
            return if reserve <= remaining { Ok(Vec::new()) } else { Err(DiagnosticKind::BlockLimit) };
        }
        if reserve >= remaining { return Err(DiagnosticKind::BlockLimit); }
        let lifted = (|| {
            if !view::fits(input.abi.pointer_width, address.pc) {
                return Err(DiagnosticKind::InvalidTarget);
            }
            let mut unit = (input.decode)(address).map_err(DiagnosticKind::DecodeFailed)?.ok_or(DiagnosticKind::Unavailable)?;
            let end = u64::try_from(unit.len).ok().and_then(|n| n.checked_sub(1)).and_then(|last| address.pc.checked_add(last));
            if end.is_none_or(|end| !view::fits(input.abi.pointer_width, end)) {
                return Err(DiagnosticKind::InvalidLift("empty or wrapping instruction window".into()));
            }
            if address != self.entry && !unit.function.params.is_empty() {
                return Err(DiagnosticKind::InvalidLift("local destination declares function parameters".into()));
            }
            view::attach_call(&mut unit, &input.abi).map_err(DiagnosticKind::InvalidLift)?;
            if unit.function.blocks.len() > remaining {
                return Err(DiagnosticKind::BlockLimit);
            }
            let (count, exits) = cfg::window_exits(address, &unit).map_err(DiagnosticKind::InvalidLift)?;
            Ok((unit, count, exits))
        })();
        let (unit, count, exits) = match lifted {
            Ok(unit) => unit,
            Err(kind) => {
                self.refuted.insert(address, kind.clone());
                return Err(kind);
            }
        };
        if count > remaining - reserve { return Err(DiagnosticKind::BlockLimit); }
        self.blocks += count;
        self.units.insert(address, unit);
        Ok(exits.into_iter().map(|(block, target)| ((address, block), target)).collect())
    }

    fn follow<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>, exits: StaticExits)
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        let mut pending = VecDeque::from(exits);
        while let Some((site, target)) = pending.pop_front() {
            let unit = &self.units[&site.0];
            let source = view::source_address(&unit.provenance, Site::Term(site.1), site.0);
            if input.observed.is_external(source, target) {
                // Keep a machine transfer to this independently witnessed entry,
                // rather than requiring it to decode as a parameter-free local.
                continue;
            }
            match self.admit(input, target, 0) {
                Ok(exits) => pending.extend(exits),
                Err(kind) => { self.blocked_static.insert(site, (target, kind)); }
            }
        }
    }

    fn link(&mut self, image: &ReadOnlyImage<'_>) -> Result<Linked,String> {
        let start = std::time::Instant::now();
        let linked = view::with_sources(self.entry, &self.units, image);
        self.canonical_time += start.elapsed();
        linked
    }

    fn recover<D>(&mut self, input: &mut Inputs<'_, '_, '_, '_, D>) -> Result<Linked, String>
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        loop {
            let linked = self.link(&input.image)?;
            let mut round = Round::default();
            let mut analysis = None;
            let mut definitions = None;
            let mut returns = None;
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
                    Term::Jump(_)
                    | Term::BranchIf { .. }
                    | Term::Call { .. }
                    | Term::Return(_)
                    | Term::TrapExit(
                        TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::Arch(_),
                    ) => continue,
                };
                if let Some((target, kind)) = self.blocked_static.get(&site) {
                    round.issues.push((source, Some(*target), kind.clone()));
                    continue;
                }
                if input.abi.return_address != arch_common::ReturnAddress::None
                    && returns.get_or_insert_with(|| frame::recover_verified(
                        &linked.function, &input.abi, frame::FrameContract::default(), Some(self.entry.context),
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
                    dispatch: self.dispatch.remove(&site).unwrap_or_else(|| Dispatch::new(site.1)),
                };
                let mut exhaustive = false;
                match facts {
                    Ok(facts) if facts.operand(id, target).is_none() => exhaustive = true,
                    Ok(facts) => {
                        let found = defs.targets(facts, id, &input.image, context, target);
                        if found.missing_memory {
                            self.report(source, None, DiagnosticKind::ReadOnlyBytesUnavailable);
                        }
                        if found.truncated {
                            self.report(source, None, DiagnosticKind::IndirectAnalysisLimit);
                        }
                        exhaustive = self.candidates(
                            input, &mut round, &mut exit, found.targets, found.exhaustive,
                            EdgeEvidence::RomStatic { exhaustive: found.exhaustive },
                        )?;
                    }
                    Err(message) => {
                        round.issues.push((source, None, DiagnosticKind::ValueAnalysisFailed(message.clone())));
                    }
                }
                if !exhaustive && let Some(resolver) = input.resolver.as_deref_mut() {
                    let proof_kind = resolver.proof_kind();
                    match resolver.resolve(IndirectRequest {
                        function: &linked.function, block: id, source, context, target,
                        readonly: input.readonly, max_targets: input.limits.max_indirect_targets,
                    }) {
                        Ok(mut found) => {
                            found.targets.sort_unstable();
                            found.targets.dedup();
                            if found.targets.len() > input.limits.max_indirect_targets {
                                found.targets.truncate(input.limits.max_indirect_targets);
                                self.report(source, None, DiagnosticKind::IndirectLimit);
                                found.exhaustive = false;
                            }
                            let evidence = match (proof_kind, found.exhaustive) {
                                (ResolverProofKind::SatProjection, true) => EdgeEvidence::SatExhaustive,
                                (ResolverProofKind::ExternalContract, exhaustive)
                                | (ResolverProofKind::SatProjection, exhaustive) => EdgeEvidence::ExternallyResolved { exhaustive },
                            };
                            exhaustive = self.candidates(
                                input, &mut round, &mut exit, found.targets, found.exhaustive, evidence,
                            )?;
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
                if exhaustive {
                    if let Some(last) = exit.dispatch.last_guard {
                        round.close.push((site.0, last));
                    }
                } else {
                    round.issues.push((source, None, DiagnosticKind::ResidualIndirect));
                }
                if !exit.dispatch.attempted.is_empty() || !exit.dispatch.project_entries.is_empty() {
                    self.dispatch.insert(exit.location, exit.dispatch);
                }
            }
            if round.grew { continue; }
            for (site, source) in round.returns {
                for target in input.observed.return_witnesses(source) {
                    self.record(site, source, target, EdgeEvidence::ObservedReturn);
                }
            }
            for (source, target, kind) in round.issues { self.report(source, target, kind); }
            if round.close.is_empty() { return Ok(linked); }
            for (window, guard) in round.close {
                dispatch::close(self.units.get_mut(&window).ok_or("missing dispatch window")?, guard)?;
            }
            // Remove proven-dead residual arms only after the explored graph has
            // stabilized. New local backedges can otherwise invalidate earlier facts.
            return self.link(&input.image);
        }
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
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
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
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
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
        let exits = match self.admit(input, target, GUARD_BLOCKS) {
            Ok(exits) => exits,
            Err(kind) => {
                self.report(exit.source, Some(target), kind);
                return Ok(false);
            }
        };
        let (window, old) = exit.location;
        let unit = self.units.get_mut(&window).ok_or("missing indirect source window")?;
        let ids = self.ids.entry(window).or_insert_with(|| ValueIds::new(&unit.function));
        exit.location.1 = dispatch::guard(unit, old, target, exit.width, ids)?;
        exit.dispatch.last_guard = Some(old);
        exit.dispatch.accepted.insert(target);
        self.blocks += GUARD_BLOCKS;
        round.grew = true;
        self.follow(input, exits);
        self.record(origin, exit.source, target, evidence);
        if evidence == EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) {
            self.report(exit.source, Some(target), DiagnosticKind::ObservedGuard);
        }
        Ok(true)
    }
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
    close: Vec<Location>,
    returns: Vec<(Location, Address)>,
    issues: Vec<(Address, Option<Address>, DiagnosticKind)>,
}
