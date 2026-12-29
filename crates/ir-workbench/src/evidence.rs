//! Selection is over a clipped path, not over the append order of a session.
//! A proposal carries observations, never a proof or authority to close a claim.
//! ```compile_fail
//! use ir_workbench::{claim::ProvedOnMachine, evidence::UntrustedProposal};
//! fn promote(p: UntrustedProposal) -> ProvedOnMachine { p.into() }
//! ```
//! A replay seed is the journal's query-bound capture, not detached state.
//! ```compile_fail
//! use ir_protocol::PartialState;
//! use ir_runtime::journal::CapturedSnapshot as ReplaySeed;
//! fn detach(s: PartialState) -> ReplaySeed { s.into() }
//! ```
pub mod challenge;
pub mod discovery;
pub mod learn;
pub mod proof;

use std::{collections::{BTreeMap, BTreeSet}, fmt};

use arch_common::{Rva, Transfer};
use ir_image::AdmittedImage;
use ir_protocol::{
    CodeGeneration, Completeness, ContextId, Coord, EventPayload, EvidenceLevel, ImageContract,
    ProbeId, TargetAddr, TransferKind,
};
use ir_runtime::journal::{
    Branch, BranchCause, BranchId, CapturedSnapshot, Cursor, EventJournal, RecordingSegment,
    Sequence, SnapshotId,
};

#[derive(Debug, PartialEq, Eq)]
pub enum EvidenceError {
    UnknownBranch,
    InvalidInterval,
    IneligibleSeed,
    ImageMismatch,
    UnverifiedEvidence(EvidenceLevel),
    MutatedLineage,
    CodeGenerationMutated(CodeGeneration),
}
impl fmt::Display for EvidenceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "runtime evidence: {self:?}") }
}
impl std::error::Error for EvidenceError {}

#[derive(Default)]
pub struct SelectionRequest {
    pub branch: Option<BranchId>,
    /// Both bounds must be segment boundaries on the selected path.
    pub after: Option<Sequence>,
    pub through: Option<Sequence>,
    pub seed: Option<(SnapshotId, Coord)>,
}

#[derive(Clone, Copy, Debug)]
pub struct ExecutionInterval { pub after: Cursor, pub through: Cursor }

pub struct SelectedLineage<'j> {
    pub interval: ExecutionInterval,
    /// Branch metadata paired with the last included cursor, root first.
    pub ancestry: Box<[(&'j Branch, Cursor)]>,
    pub segments: Box<[&'j RecordingSegment]>,
}

pub struct EvidenceSelection<'j> {
    journal: &'j EventJournal,
    lineage: SelectedLineage<'j>,
    seed: Option<&'j CapturedSnapshot>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OwnerSource {
    AdapterSupplied,
    StaticallyAttributed,
}

#[derive(Debug)]
pub struct ObservedDispatch {
    pub branch: BranchId,
    pub owner: Coord,
    pub owner_source: OwnerSource,
    pub site: Coord,
    pub targets: Box<[Coord]>,
    pub occurrences: Box<[Cursor]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Exclusion {
    DirectCall, IndirectJump, CallSample, MissingOwner, AmbiguousOwner, UnauthenticatedSource,
    ExternalDestination, InvalidDestination, MixedDomain, ConflictingProjection,
}

#[derive(Debug)]
pub struct ExcludedOccurrence {
    pub cursor: Cursor,
    pub probe: ProbeId,
    pub owner: Option<Coord>,
    pub site: Coord,
    pub destination: TargetAddr,
    pub kind: Option<TransferKind>,
    pub reason: Exclusion,
}

pub struct UntrustedProposal<'j> {
    image: &'j ImageContract,
    lineage: SelectedLineage<'j>,
    dispatches: Box<[ObservedDispatch]>,
    excluded: Box<[ExcludedOccurrence]>,
    seed: Option<&'j CapturedSnapshot>,
}

impl UntrustedProposal<'_> {
    pub fn image(&self) -> &ImageContract { self.image }
    pub fn lineage(&self) -> &SelectedLineage<'_> { &self.lineage }
    pub fn dispatches(&self) -> &[ObservedDispatch] { &self.dispatches }
    pub fn excluded(&self) -> &[ExcludedOccurrence] { &self.excluded }
    pub fn seed(&self) -> Option<&CapturedSnapshot> { self.seed }
    pub fn complete(&self) -> bool {
        self.lineage.segments.iter().all(|s| s.completeness == Completeness::Complete && s.gap.is_none() && s.omitted_projections == 0)
    }
}

pub fn select(journal: &EventJournal, request: SelectionRequest) -> Result<EvidenceSelection<'_>, EvidenceError> {
    let branch = request.branch.unwrap_or(journal.cursor().branch);
    let mut path = journal.ancestry(branch).map_err(|_| EvidenceError::UnknownBranch)?;
    let head = path.last_mut().expect("nonempty ancestry");
    if let Some(end) = request.through {
        if end > head.sequence || end < journal.branches()[&branch].start.sequence { return Err(EvidenceError::InvalidInterval); }
        head.sequence = end;
    }
    let through = *head;
    let after_seq = request.after.unwrap_or(Sequence::FIRST);
    let mut after = path.iter().map(|limit| journal.branches()[&limit.branch].start).find(|at| at.sequence == after_seq);
    let mut valid_end = through == journal.branches()[&branch].start;
    let mut segments = Vec::new();
    for segment in journal.segments() {
        let at = segment.through;
        let Ok(i) = path.binary_search_by_key(&at.branch, |c| c.branch) else { continue };
        if at.sequence > path[i].sequence { continue; }
        if at.sequence == after_seq { after = Some(at); }
        if at == through { valid_end = true; }
        if at.sequence > after_seq { segments.push(segment); }
    }
    let after = after.ok_or(EvidenceError::InvalidInterval)?;
    if !valid_end || after.sequence > through.sequence { return Err(EvidenceError::InvalidInterval); }
    let seed = request.seed.map(|(id, entry)| journal.entry_seed(id, entry, after, through)
        .ok_or(EvidenceError::IneligibleSeed)).transpose()?;
    let ancestry = path.into_iter().map(|at| (&journal.branches()[&at.branch], at)).collect();
    let lineage = SelectedLineage { interval: ExecutionInterval { after, through }, ancestry, segments: segments.into() };
    Ok(EvidenceSelection { journal, lineage, seed })
}

fn matches_image(contract: &ImageContract, image: &AdmittedImage) -> bool {
    let p = &contract.placement;
    let checked = image.mapping().coordinates();
    if image.target() != contract.target || image.digest() != contract.sha1.to_string()
        || checked.rva_to_static(Rva(0)).is_none_or(|a| a.get() != p.static_base) { return false; }
    matches_mapping(p, checked)
}

/// Compare the full mapping geometry by RVA, independently of ASLR or the
/// analysis load base. The original placement remains part of the evidence.
pub fn matches_mapping(p: &ir_protocol::Placement, checked: &arch_common::ImagePlacement) -> bool {
    let Some(base) = checked.rva_to_static(Rva(0)) else { return false };
    let mut normalized = p.clone();
    normalized.static_base = base.get();
    normalized.runtime_base = base.get();
    for span in &mut normalized.mapping_spans {
        let Some(start) = p.runtime_to_rva(span.start).and_then(|rva| base.get().checked_add(rva)) else { return false };
        span.start = start;
    }
    normalized.to_image_placement().is_ok_and(|value| &value == checked)
}

fn executable(image: &AdmittedImage, coord: Coord) -> bool {
    image.target().pc(ContextId(coord.context), coord.addr).is_ok_and(|at| at.address() == coord.into())
        && image.executable().ranges().iter().any(|r| r.context == coord.context && (r.start..r.end).contains(&coord.addr))
}

/// Derive the unique verified owning function for `site` from the admitted
/// static image's executable function extents without mutating any journal.
/// Fails closed with `MissingOwner` (0 owners or unmapped/non-executable site)
/// or `AmbiguousOwner` (>= 2 distinct overlapping owners).
pub fn attribute_owner(image: &AdmittedImage, site: Coord) -> Result<Coord, Exclusion> {
    if !executable(image, site) {
        return Err(Exclusion::MissingOwner);
    }
    let mut scope = None;
    for &(ir_analysis::Pc(context, addr), start, end) in image.executable().scopes() {
        if context == site.context && (start..end).contains(&site.addr) {
            let root = Coord { context, addr };
            if scope.replace(root).is_some_and(|prior| prior != root) {
                return Err(Exclusion::AmbiguousOwner);
            }
        }
    }
    if let ir_image::ImageBytes::N64(boot) = image.bytes()
        && boot.entry == site.into()
        && scope.replace(boot.entry.into()).is_some_and(|prior| prior != boot.entry.into())
    {
        return Err(Exclusion::AmbiguousOwner);
    }
    scope.ok_or(Exclusion::MissingOwner)
}

fn authenticate(image: &AdmittedImage, owner: Coord, site: Coord) -> Result<(), Exclusion> {
    if !executable(image, owner) || !executable(image, site) { return Err(Exclusion::UnauthenticatedSource); }
    let mut scope: Option<(Coord, Option<(u64, u64)>)> = None;
    for &(ir_analysis::Pc(context, addr), start, end) in image.executable().scopes() {
        if context == site.context && (start..end).contains(&site.addr) {
            let root = Coord { context, addr };
            if scope.replace((root, Some((start, end)))).is_some_and(|(prior, _)| prior != root) {
                return Err(Exclusion::AmbiguousOwner);
            }
        }
    }
    // A symbol-less cartridge still has an independently admitted boot entry,
    // but that authenticates only the entry instruction, not a guessed extent.
    if let ir_image::ImageBytes::N64(boot) = image.bytes()
        && boot.entry == site.into()
        && scope.replace((boot.entry.into(), None)).is_some_and(|(prior, _)| prior != boot.entry.into())
    {
        return Err(Exclusion::AmbiguousOwner);
    }
    let at = image.target().pc(ContextId(site.context), site.addr).map_err(|_| Exclusion::UnauthenticatedSource)?;
    let Some(lifted) = image.decode(at).ok().flatten() else { return Err(Exclusion::UnauthenticatedSource); };
    if !matches!(lifted.exits.transfer, Transfer::ComputedCall(_)) { return Err(Exclusion::UnauthenticatedSource); }
    let (resolved, extent) = scope.ok_or(Exclusion::MissingOwner)?;
    if resolved != owner { return Err(Exclusion::UnauthenticatedSource); }
    // Ensure the entire decoded instruction lies inside the owning symbol extent
    // (skipping only the N64 entry-only boot exception where extent is None).
    if let Some((start, end)) = extent {
        let insn_end = site.addr.checked_add(lifted.len as u64).ok_or(Exclusion::UnauthenticatedSource)?;
        if lifted.len == 0 || site.addr < start || insn_end > end {
            return Err(Exclusion::UnauthenticatedSource);
        }
    }
    Ok(())
}

#[derive(Default)]
struct SiteFacts {
    owners: BTreeSet<Option<Coord>>,
    external: bool,
    invalid: bool,
    conflict: bool,
    last: Option<(Cursor, TargetAddr)>,
    call_samples: BTreeMap<Cursor, BTreeSet<TargetAddr>>,
    indirect_dests: BTreeMap<Cursor, BTreeSet<TargetAddr>>,
}

pub fn propose<'j>(selection: EvidenceSelection<'j>, image: &AdmittedImage) -> Result<UntrustedProposal<'j>, EvidenceError> {
    propose_inner(selection, image, false)
}

/// Like [`propose`], but derives owners for live-adapter observations whose
/// adapter-emitted `owner` is `None` via [`attribute_owner`] against the bound
/// static image. Raw journal events remain untouched and derived ownership is
/// labeled [`OwnerSource::StaticallyAttributed`]. Ambiguous or unmapped sites
/// fail closed as `AmbiguousOwner` / `MissingOwner`.
pub fn propose_attributed<'j>(selection: EvidenceSelection<'j>, image: &AdmittedImage) -> Result<UntrustedProposal<'j>, EvidenceError> {
    propose_inner(selection, image, true)
}

fn propose_inner<'j>(
    selection: EvidenceSelection<'j>,
    image: &AdmittedImage,
    attribute_missing_owners: bool,
) -> Result<UntrustedProposal<'j>, EvidenceError> {
    let EvidenceSelection { journal, lineage, seed } = selection;
    if !matches_image(journal.contract(), image) { return Err(EvidenceError::ImageMismatch); }
    for (branch, _) in &lineage.ancestry {
        if matches!(branch.cause, BranchCause::Mutation { .. }) {
            return Err(EvidenceError::MutatedLineage);
        }
    }
    let mut saw_evidence = false;
    for s in &lineage.segments {
        saw_evidence = true;
        if !s.evidence.allows_attribution() {
            return Err(EvidenceError::UnverifiedEvidence(s.evidence));
        }
        if !s.code_generation.is_initial() {
            return Err(EvidenceError::CodeGenerationMutated(s.code_generation));
        }
    }
    if let Some(s) = seed {
        if !s.evidence.allows_attribution() {
            return Err(EvidenceError::UnverifiedEvidence(s.evidence));
        }
        if !s.code_generation.is_initial() {
            return Err(EvidenceError::CodeGenerationMutated(s.code_generation));
        }
        if !s.state.module_coord().is_ok_and(|at| executable(image, at)) {
            return Err(EvidenceError::IneligibleSeed);
        }
    }
    let mut attr_cache = BTreeMap::<Coord, Result<Coord, Exclusion>>::new();
    let mut rows = Vec::new();
    for o in journal.occurrences() {
        let c = o.cursor;
        if !(c.sequence > lineage.interval.after.sequence && lineage.ancestry.binary_search_by_key(&c.branch, |(_, tip)| tip.branch)
            .is_ok_and(|i| c.sequence <= lineage.ancestry[i].1.sequence))
        {
            continue;
        }
        saw_evidence = true;
        if !o.evidence.allows_attribution() {
            return Err(EvidenceError::UnverifiedEvidence(o.evidence));
        }
        if !o.code_generation.is_initial() {
            return Err(EvidenceError::CodeGenerationMutated(o.code_generation));
        }
        for e in &o.projections {
            let (site, dst, raw_owner, kind) = match e.payload {
                EventPayload::Transfer { src, dst, owner, kind, .. } => (src, dst, owner, Some(kind)),
                EventPayload::CallSample { site, callee, owner, .. } => (site, callee, owner, None),
                EventPayload::Hit { .. }
                | EventPayload::RegCapture { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::WatchHit { .. }
                | EventPayload::VptrSample { .. }
                | EventPayload::Snapshot { .. }
                | EventPayload::Stop { .. }
                | EventPayload::ProjectionOmitted { .. }
                | EventPayload::ObjectMapped { .. } => continue,
            };
            let (owner, owner_source, attr_err) = match raw_owner {
                Some(o) => (Some(o), Some(OwnerSource::AdapterSupplied), None),
                None if attribute_missing_owners
                    && kind == Some(TransferKind::IndirectCall)
                    && matches!(dst, TargetAddr::Module(_)) =>
                {
                    match *attr_cache.entry(site).or_insert_with(|| attribute_owner(image, site)) {
                        Ok(o) => (Some(o), Some(OwnerSource::StaticallyAttributed), None),
                        Err(reason) => (None, None, Some(reason)),
                    }
                }
                None => (None, None, None),
            };
            rows.push((o.cursor, e.probe_id, site, dst, raw_owner, owner, owner_source, attr_err, kind));
        }
    }
    if !saw_evidence {
        let att = journal.attestation();
        if !att.evidence_level.allows_attribution() {
            return Err(EvidenceError::UnverifiedEvidence(att.evidence_level));
        }
        if !att.code_generation.is_initial() {
            return Err(EvidenceError::CodeGenerationMutated(att.code_generation));
        }
    }
    // Check negative evidence before admitting any subset, including an
    // external sample or contradictory CallSample at an otherwise authenticated call site.
    let mut sites = BTreeMap::<Coord, SiteFacts>::new();
    for &(cursor, _, site, dst, _, owner, _, _, kind) in &rows {
        let facts = sites.entry(site).or_default();
        if let TargetAddr::External { .. } = dst { facts.external = true; }
        if kind != Some(TransferKind::IndirectCall) {
            if kind.is_none() {
                facts.call_samples.entry(cursor).or_default().insert(dst);
                if facts.indirect_dests.get(&cursor).is_some_and(|ds| ds.iter().any(|d| *d != dst)) {
                    facts.conflict = true;
                }
            }
            continue;
        }
        facts.indirect_dests.entry(cursor).or_default().insert(dst);
        if facts.call_samples.get(&cursor).is_some_and(|ds| ds.iter().any(|d| *d != dst)) {
            facts.conflict = true;
        }
        facts.owners.insert(owner);
        if let TargetAddr::Module(target) = dst {
            // Membership does not imply a liftable binary body. In particular
            // MIPS FR=0 and FR=1 share a mapping but are different destinations.
            facts.invalid |= journal.contract().placement.module_rva(target.addr).is_none()
                || image.target().pc(ContextId(target.context), target.addr).is_err();
        }
        facts.conflict |= facts.last.replace((cursor, dst)).is_some_and(|(c, d)| c == cursor && d != dst);
    }
    let mut checked = BTreeMap::new();
    let mut groups = BTreeMap::<(BranchId, Coord, Coord), (BTreeSet<Coord>, BTreeSet<Cursor>, bool)>::new();
    let mut excluded = Vec::new();
    for (cursor, probe, site, destination, raw_owner, owner, owner_source, attr_err, kind) in rows {
        let facts = &sites[&site];
        let reason = match (kind, destination, owner) {
            (None, ..) => Exclusion::CallSample,
            (Some(TransferKind::DirectCall), ..) => Exclusion::DirectCall,
            (Some(TransferKind::IndirectJump), ..) => Exclusion::IndirectJump,
            (_, TargetAddr::External { .. }, _) => Exclusion::ExternalDestination,
            (_, _, None) => attr_err.unwrap_or(Exclusion::MissingOwner),
            (_, TargetAddr::Module(target), Some(owner)) => {
                if facts.external { Exclusion::MixedDomain }
                else if facts.owners.len() > 1 { Exclusion::AmbiguousOwner }
                else if facts.invalid { Exclusion::InvalidDestination }
                else if facts.conflict { Exclusion::ConflictingProjection }
                else if let Err(reason) = *checked.entry((owner, site)).or_insert_with(|| authenticate(image, owner, site)) { reason }
                else {
                    let (targets, occurrences, any_static) = groups.entry((cursor.branch, owner, site)).or_default();
                    targets.insert(target);
                    occurrences.insert(cursor);
                    *any_static |= owner_source == Some(OwnerSource::StaticallyAttributed);
                    continue;
                }
            }
        };
        // Preserve original adapter owner on rejected rows (never leak derived candidates).
        excluded.push(ExcludedOccurrence { cursor, probe, owner: raw_owner, site, destination, kind, reason });
    }
    let dispatches = groups.into_iter().map(|((branch, owner, site), (targets, occurrences, any_static))| ObservedDispatch {
        branch,
        owner,
        owner_source: if any_static { OwnerSource::StaticallyAttributed } else { OwnerSource::AdapterSupplied },
        site,
        targets: targets.into_iter().collect(),
        occurrences: occurrences.into_iter().collect(),
    }).collect();
    Ok(UntrustedProposal { image: journal.contract(), lineage, dispatches, excluded: excluded.into(), seed })
}

#[cfg(test)]
mod tests;
