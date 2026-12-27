//! Patch validation, overlay rebinding, and honest patch-impact analysis.
//!
//! [`PatchImpact`] separates index-bounded impact reports whose transfer probe
//! stayed closed ([`PatchImpact::ExactUnderIndex`]) from reports that were
//! conservatively widened ([`PatchImpact::Widened`]). Callers cannot forge an
//! exact result or construct an empty widening list outside this module.

use std::{
    collections::BTreeSet,
    ops::Deref,
    path::Path,
};

use ir_analysis::{
    Pc,
    discover::{self, DiagnosticKind},
    extract::destination,
};
use ir_core::{
    ast::{Op, Term, TrapReason},
    provenance::Address,
};
use ir_image::{AdmittedImage, ImageBytes, ImageRevision};
pub use ir_image::{PatchEdit, PatchSet};
use ir_index::{ImpactProbe, ImpactWidening};
use ir_workbench::workspace::{
    Identity,
    patches::{ReboundOverlay, read_patch_file, rebind_overlay_for_revision},
};

use crate::{
    error::{Result, SdkError},
    program::Revision,
    target::Target,
};

/// Maximum number of instruction decodes performed by the bounded post-edit probe.
const DEFAULT_PROBE_BUDGET: usize = 32_768;

/// Maximum number of affected function names retained in [`AffectedSymbols::shown`].
const MAX_SHOWN_AFFECTED_SYMBOLS: usize = 64;

/// Witness wrapper for an [`ir_index::PatchImpact`] with zero conservative widenings.
///
/// The inner field is private so external code cannot forge an exact claim for a
/// widened impact report.
pub struct ExactPatchImpact<'i>(ir_index::PatchImpact<'i>);

impl<'i> ExactPatchImpact<'i> {
    /// Borrow the underlying index impact report.
    pub fn report(&self) -> &ir_index::PatchImpact<'i> {
        &self.0
    }

    /// Consume this wrapper and return the underlying report.
    pub fn into_inner(self) -> ir_index::PatchImpact<'i> {
        self.0
    }
}

impl<'i> Deref for ExactPatchImpact<'i> {
    type Target = ir_index::PatchImpact<'i>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Owned summary of one function entry carried by [`WideningReasons`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct OwnedImpactFunction {
    /// Entry coordinate `(context, pc)`.
    pub entry: Pc,
    /// Function display name.
    pub name: String,
}

/// Owned summary of one conservative widening reason on [`PatchImpact`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnedImpactWidening {
    /// Stable reason label emitted by the index or probe.
    pub reason: &'static str,
    /// True when the widening invalidates all components in the index.
    pub all_components: bool,
    /// Specific affected functions when known.
    pub functions: Vec<OwnedImpactFunction>,
    /// Edit addresses associated with this widening reason.
    pub edit_addrs: Vec<u64>,
}

impl From<ImpactWidening<'_>> for OwnedImpactWidening {
    fn from(w: ImpactWidening<'_>) -> Self {
        Self {
            reason: w.reason,
            all_components: w.all_components,
            functions: w
                .functions
                .into_iter()
                .map(|f| OwnedImpactFunction {
                    entry: f.entry,
                    name: f.name.to_owned(),
                })
                .collect(),
            edit_addrs: w.edit_addrs,
        }
    }
}

/// Non-empty list of conservative widening reasons recorded on a [`PatchImpact`].
///
/// Construction is private to `ir-sdk::patch`, guaranteeing `len() >= 1` and
/// `!is_empty()` without self-referential borrows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WideningReasons(Vec<OwnedImpactWidening>);

impl WideningReasons {
    /// Borrow all recorded widening reasons.
    pub fn as_slice(&self) -> &[OwnedImpactWidening] {
        &self.0
    }

    /// Borrow the first widening reason (always present).
    pub fn first(&self) -> &OwnedImpactWidening {
        &self.0[0]
    }

    /// Number of widening reasons (always at least one).
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Always returns `false` because widening lists are non-empty by construction.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Consume this wrapper and return the owned reason vector.
    pub fn into_vec(self) -> Vec<OwnedImpactWidening> {
        self.0
    }
}

impl Deref for WideningReasons {
    type Target = [OwnedImpactWidening];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl IntoIterator for WideningReasons {
    type Item = OwnedImpactWidening;
    type IntoIter = std::vec::IntoIter<OwnedImpactWidening>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// Sealed payload for a [`PatchImpact::Widened`] report.
///
/// Both fields are private with read-only accessors so external callers cannot
/// pair genuine widening reasons with an unrelated exact report.
pub struct WidenedPatchImpact<'i> {
    report: ir_index::PatchImpact<'i>,
    reasons: WideningReasons,
}

impl<'i> WidenedPatchImpact<'i> {
    /// Borrow the underlying widened index impact report.
    pub fn report(&self) -> &ir_index::PatchImpact<'i> {
        &self.report
    }

    /// Borrow all recorded conservative widening reasons (guaranteed non-empty).
    pub fn reasons(&self) -> &[OwnedImpactWidening] {
        self.reasons.as_slice()
    }

    /// Borrow the first recorded conservative widening reason (always present).
    pub fn first_reason(&self) -> &OwnedImpactWidening {
        self.reasons.first()
    }

    /// Consume this wrapper and return the underlying report and reasons.
    pub fn into_parts(self) -> (ir_index::PatchImpact<'i>, WideningReasons) {
        (self.report, self.reasons)
    }

    /// Consume this wrapper and return the underlying report.
    pub fn into_inner(self) -> ir_index::PatchImpact<'i> {
        self.report
    }
}

impl<'i> Deref for WidenedPatchImpact<'i> {
    type Target = ir_index::PatchImpact<'i>;

    fn deref(&self) -> &Self::Target {
        &self.report
    }
}

/// Sealed outcome of analyzing a patch set against a matching base index.
///
/// Pattern-match directly to inspect exactness versus conservative widening;
/// callers cannot construct [`Self::ExactUnderIndex`] when widening occurred,
/// construct [`Self::Widened`] with an empty reason list, or pair genuine
/// widening reasons with an unrelated exact report.
#[must_use]
pub enum PatchImpact<'i> {
    /// All post-edit transfers and admission checks stayed closed under the index.
    ExactUnderIndex(ExactPatchImpact<'i>),
    /// One or more probe gaps, admission mismatches, or root crossings forced
    /// conservative widening.
    Widened(WidenedPatchImpact<'i>),
}

impl<'i> PatchImpact<'i> {
    /// Wrap an [`ir_index::PatchImpact`] honestly according to its recorded widenings.
    ///
    /// Returns an error instead of manufacturing a fallback reason if the
    /// underlying report violates `is_exact_under_index() == widening().is_empty()`.
    pub(crate) fn from_index(report: ir_index::PatchImpact<'i>) -> Result<Self> {
        let exact = report.is_exact_under_index();
        let reasons: Vec<OwnedImpactWidening> = report
            .widening()
            .into_iter()
            .map(OwnedImpactWidening::from)
            .collect();
        if exact != reasons.is_empty() {
            return Err(SdkError::analysis(format!(
                "patch impact invariant violation: is_exact_under_index={exact} with {} widening reason(s)",
                reasons.len()
            )));
        }
        if exact {
            Ok(Self::ExactUnderIndex(ExactPatchImpact(report)))
        } else {
            Ok(Self::Widened(WidenedPatchImpact {
                report,
                reasons: WideningReasons(reasons),
            }))
        }
    }

    /// True only when no widening reason was recorded under the index and probe.
    pub fn is_exact_under_index(&self) -> bool {
        match self {
            Self::ExactUnderIndex(_) => true,
            Self::Widened(_) => false,
        }
    }

    /// Borrow the underlying [`ir_index::PatchImpact`] report.
    pub fn report(&self) -> &ir_index::PatchImpact<'i> {
        match self {
            Self::ExactUnderIndex(exact) => exact.report(),
            Self::Widened(widened) => widened.report(),
        }
    }

    /// Recorded conservative widening reasons (empty iff [`Self::is_exact_under_index`]).
    pub fn widening(&self) -> &[OwnedImpactWidening] {
        match self {
            Self::ExactUnderIndex(_) => &[],
            Self::Widened(widened) => widened.reasons(),
        }
    }

    /// Consume this wrapper and return the underlying [`ir_index::PatchImpact`].
    pub fn into_inner(self) -> ir_index::PatchImpact<'i> {
        match self {
            Self::ExactUnderIndex(exact) => exact.into_inner(),
            Self::Widened(widened) => widened.into_inner(),
        }
    }
}

/// Summary of base function symbols overlapping a [`PatchSet`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AffectedSymbols {
    /// Up to 64 lexicographically sorted overlapping symbol names.
    pub shown: Vec<String>,
    /// Total count of distinct overlapping function symbols.
    pub total: usize,
    /// Number of overlapping symbol names omitted beyond [`Self::shown`].
    pub omitted: usize,
}

/// Collect a bounded sorted summary of base function symbols overlapped by `patches`.
pub fn affected_symbols_summary(base: &AdmittedImage, patches: &PatchSet) -> AffectedSymbols {
    let mut names = BTreeSet::new();
    for (addr, (name, size)) in base.symbols().functions() {
        if patches.overlaps(addr.pc, (*size).max(1)) {
            names.insert(name.clone());
        }
    }
    let total = names.len();
    let shown: Vec<String> = names.into_iter().take(MAX_SHOWN_AFFECTED_SYMBOLS).collect();
    let omitted = total.saturating_sub(shown.len());
    AffectedSymbols { shown, total, omitted }
}

/// Read a `patch_set` v1 JSON file, verify its identity against `base`, and apply it in memory.
pub fn load_and_bind(patch_path: &Path, base: &AdmittedImage) -> Result<ImageRevision> {
    let file = read_patch_file(patch_path).map_err(SdkError::analysis)?;
    file.bind_and_apply(base).map_err(SdkError::analysis)
}

/// Rebind presentation overlay metadata for a patched revision without promoting annotations.
pub fn rebind_overlay(
    overlay: &ir_index::overlay::Overlay,
    base: &AdmittedImage,
    patches: &PatchSet,
    func_bounds: Option<std::ops::Range<u64>>,
) -> Result<ReboundOverlay> {
    let rev = base.with_patch_set(patches.clone())?;
    Ok(rebind_overlay_for_revision(
        overlay,
        base,
        &rev,
        func_bounds.map(|r| (r.start, r.end)),
        &BTreeSet::new(),
    ))
}

/// Analyze how a typed patched [`Revision<T>`] impacts a matching base [`ir_index::Index`].
///
/// Runs the bounded local rediscovery probe (`ImpactProbe`) over the changed
/// functions, enforcing scope admission, `locally_admitted_root` widening, and
/// PE `patched_decode_scope_mismatch` precedence.
pub fn analyze_patch_impact<'i, T: Target>(
    index: &'i ir_index::Index,
    revision: &'i Revision<T>,
) -> Result<PatchImpact<'i>> {
    analyze_patch_impact_images(
        revision.base.admitted(),
        revision.image(),
        revision.patches(),
        index,
    )
}

/// Analyze how `patches` applied from `base` to `effective` impact a matching base `index`.
///
/// Prefer [`analyze_patch_impact`] when working with typed [`Revision<T>`] handles;
/// this entry point supports front-ends that hold raw [`AdmittedImage`] references.
pub fn analyze_patch_impact_images<'i>(
    base: &'i AdmittedImage,
    effective: &'i AdmittedImage,
    patches: &PatchSet,
    index: &'i ir_index::Index,
) -> Result<PatchImpact<'i>> {
    Identity::image(base)
        .check_index(&index.header.semantic_contract)
        .map_err(SdkError::analysis)?;
    if effective.target() != base.target()
        || effective.mapping().placement() != base.mapping().placement()
        || effective.identity().matched_symbols() != base.identity().matched_symbols()
        || effective.executable().ranges() != base.executable().ranges()
        || effective.executable().scopes() != base.executable().scopes()
    {
        return Err(SdkError::invalid_argument(
            "effective image target, placement, matched-symbol status, or executable extents do not match base image",
        ));
    }
    if patches.is_empty() {
        if !effective.revision_id().is_base()
            || effective.digest() != base.digest()
            || effective.static_dispatch().into_spans() != base.static_dispatch().into_spans()
            || effective.numeric().into_spans() != base.numeric().into_spans()
        {
            return Err(SdkError::invalid_argument(
                "empty patch set requires effective image and read-only spans to match the unpatched base revision",
            ));
        }
    } else {
        let expected = base.with_patch_set(patches.clone())?;
        let expected_img = expected.admitted_image();
        if effective.revision_id() != expected.revision_id()
            || effective.digest() != expected.effective_sha1()
            || effective.static_dispatch().into_spans()
                != expected_img.static_dispatch().into_spans()
            || effective.numeric().into_spans() != expected_img.numeric().into_spans()
        {
            return Err(SdkError::invalid_argument(format!(
                "effective image (revision={}, digest={}) or its read-only spans do not match base + PatchSet (revision={}, digest={})",
                effective.revision_id().short(),
                effective.digest(),
                expected.revision_id().short(),
                expected.effective_sha1(),
            )));
        }
    }
    let mut initial_only = Vec::new();
    let edits: Vec<_> = patches
        .edits()
        .iter()
        .map(|edit| {
            if !base.immutable_bytes(edit.addr(), edit.len()) {
                initial_only.push(edit.addr());
            }
            let executable = base
                .executable()
                .ranges()
                .iter()
                .any(|r| r.start < edit.end() && edit.addr() < r.end);
            (edit.addr(), edit.end(), executable)
        })
        .collect();
    // Selected, project, and discovered entries need not be loader symbols.
    // They block local admission without authorizing a tail-call rewrite.
    let mut extra_roots = BTreeSet::new();
    if !edits.is_empty() {
        let mut remember = |at| {
            if !probe_start(effective, at) {
                extra_roots.insert(at);
            }
        };
        for row in &index.functions {
            remember(row.entry.into());
        }
        // `inspect` also admits executable dynamic exports independently of
        // the ordinary symbol list, even for a restricted root selection.
        if let ImageBytes::Elf(elf) = effective.bytes() {
            for &pc in elf.exports.values().flatten() {
                remember(Address {
                    context: arch_common::registers::x86::LONG,
                    pc,
                });
            }
        }
    }
    let mut budget = DEFAULT_PROBE_BUDGET;
    let mut discover = |pc| {
        patched_calls(
            effective,
            pc,
            index.header.semantic_contract.assumptions,
            &extra_roots,
            &mut budget,
        )
    };
    // ELF root metadata is protected from patching. The loader gate is stable;
    // the indexer's all-row eligibility tests are not. Treat every potentially
    // exhaustive load as such even for a restricted base index.
    let loader_root = |pc: Pc| {
        matches!(
            base.bytes(),
            ImageBytes::Elf(elf) if crate::inspect::elf_start(elf, pc.into())
        )
    };
    let probe = (!edits.is_empty()).then(|| ImpactProbe {
        admission: probe_admission(base, index),
        loader_root: matches!(base.bytes(), ImageBytes::Elf(elf) if elf.entry_coverage)
            .then_some(&loader_root),
        initial_bytes: [base, effective].map(|image: &AdmittedImage| {
            image
                .mapped_spans(ir_image::SpanScope::InitialMapped)
                .into_iter()
                .map(|s| (s.start, s.bytes))
                .collect()
        }),
        discover: &mut discover,
    });
    let raw = index
        .patch_impact_with_probe(&edits, base.executable().scopes(), &initial_only, probe)
        .map_err(SdkError::analysis)?;
    PatchImpact::from_index(raw)
}

fn probe_start(image: &AdmittedImage, at: Address) -> bool {
    match image.bytes() {
        ImageBytes::Elf(elf) => crate::inspect::elf_start(elf, at),
        ImageBytes::Pe(pe) => pe.roots.contains(&at),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => image.symbols().functions().contains_key(&at),
    }
}

/// Rediscover one changed function under the same discovery pipeline as the index.
///
/// Enforces:
/// - ELF/PE decode-scope admission (`patched_decode_scope_mismatch` takes
///   precedence over in-body semantic blockers),
/// - `locally_admitted_root` widening when a branch crosses another root,
/// - `patched_unmodeled`, `patched_unresolved_indirect`,
///   `unbounded_store_projection`, and `patched_decode_budget_hit`.
pub fn probe_patched_calls(
    image: &AdmittedImage,
    pc: Pc,
    assumptions: ir_index::AnalysisAssumptions,
    extra_roots: &BTreeSet<Address>,
    budget: &mut usize,
) -> std::result::Result<Vec<Pc>, &'static str> {
    patched_calls(image, pc, assumptions, extra_roots, budget)
}

fn patched_calls(
    image: &AdmittedImage,
    pc: Pc,
    assumptions: ir_index::AnalysisAssumptions,
    extra_roots: &BTreeSet<Address>,
    budget: &mut usize,
) -> std::result::Result<Vec<Pc>, &'static str> {
    let entry = pc.into();
    // In-memory patches may extend a body into padding. Export preserves loader
    // metadata, so a branch inlined here can become a tail call there, even
    // when a larger overlapping symbol covers the entire edit.
    if let ImageBytes::Elf(elf) = image.bytes()
        && elf.decode_extent(entry) != elf.extent(entry)
    {
        return Err("patched_decode_scope_mismatch");
    }
    // PE can extend any chained fragment, not just the primary range.
    let pdata = matches!(image.bytes(), ImageBytes::Pe(pe) if pe.owner_of(entry).is_some());
    let mut scope_mismatch = false;
    let mxcsr = assumptions.assume_default_mxcsr == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
    let mut blocker = None;
    // A project may have excluded bytes from folding. Discover with no extra
    // constants, even for the explanatory probe on an admission mismatch.
    let discovery = discover::discover_scoped(
        &[entry],
        image.abi(),
        &[],
        discover::Limits {
            max_functions: 1,
            ..Default::default()
        },
        |root, at| {
            if root != entry {
                return Ok(None);
            }
            if *budget == 0 {
                blocker.get_or_insert("patched_decode_budget_hit");
                return Ok(None);
            }
            *budget -= 1;
            let unit = match image.bytes() {
                ImageBytes::Elf(elf) => crate::inspect::admitted_elf_decode(
                    elf,
                    root,
                    at,
                    &ir_image::elf::analysis_lifter(mxcsr),
                ),
                ImageBytes::Pe(pe) => {
                    let unit = pe.decode_admitted(root, at, &ir_image::pe::analysis_lifter(mxcsr))?;
                    if pdata
                        && let Some(u) = &unit
                        && pe.range_of(at).is_none_or(|(_, end, _)| u.len as u64 > end - at.pc)
                    {
                        scope_mismatch = true;
                        return Ok(None);
                    }
                    Ok(unit)
                }
                ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                    let pc = image
                        .target()
                        .pc(at.context, at.pc)
                        .map_err(|_| "invalid patched instruction PC")?;
                    image.decode(pc).map_err(|e| e.to_string())
                }
            }?;
            if let Some(unit) = &unit {
                // Pruning a stack-changing arm can prove entry SP and turn this
                // local window into a tail call in the cold index.
                if at != entry && (probe_start(image, at) || extra_roots.contains(&at)) {
                    blocker.get_or_insert("locally_admitted_root");
                }
                if unit.function.blocks.iter().any(|b| {
                    matches!(b.term, Term::TrapExit(TrapReason::Unimplemented))
                        || b.insts
                            .iter()
                            .any(|i| matches!(i.op, Op::Trap(TrapReason::Unimplemented)))
                }) {
                    blocker.get_or_insert("patched_unmodeled");
                }
                if matches!(unit.exits.transfer, arch_common::Transfer::ComputedCall(_))
                    || unit
                        .function
                        .blocks
                        .iter()
                        .any(|b| matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none())
                {
                    blocker.get_or_insert("patched_unresolved_indirect");
                }
                // V34 omits rejected stores (including too-short table prefixes).
                // A direct x86 CALL's only store pushes its return address.
                if unit.exits.direct_call().is_none()
                    && unit
                        .function
                        .blocks
                        .iter()
                        .flat_map(|b| &b.insts)
                        .any(|i| matches!(i.op, Op::WriteMem(_)))
                {
                    blocker.get_or_insert("unbounded_store_projection");
                }
            }
            Ok(unit)
        },
        None,
        discover::Tails {
            starts: &|at| probe_start(image, at),
            contract: assumptions.frame,
            ..discover::Tails::REFUSED
        },
    );
    // Scope admission precedes any semantic blocker observed in the body.
    if scope_mismatch {
        return Err("patched_decode_scope_mismatch");
    }
    if let Some(reason) = blocker {
        return Err(reason);
    }
    let discovery = discovery.map_err(|_| "patched_decode_failure")?;
    for diagnostic in &discovery.graph.diagnostics {
        match diagnostic.kind {
            // Callee summaries are checked in the impact graph instead.
            DiagnosticKind::MachineReturn | DiagnosticKind::FunctionLimit => {}
            DiagnosticKind::UnsupportedInstruction => return Err("patched_unmodeled"),
            DiagnosticKind::ResidualIndirect
            | DiagnosticKind::IndirectLimit
            | DiagnosticKind::IndirectAnalysisLimit => return Err("patched_unresolved_indirect"),
            DiagnosticKind::Unavailable
            | DiagnosticKind::DecodeFailed(_)
            | DiagnosticKind::InvalidLift(_)
            | DiagnosticKind::InvalidTarget
            | DiagnosticKind::BlockLimit
            | DiagnosticKind::MxcsrControlGuard
            | DiagnosticKind::ReadOnlyBytesUnavailable
            | DiagnosticKind::ValueBudgetExceeded
            | DiagnosticKind::ValueAnalysisFailed(_)
            | DiagnosticKind::ResolverFailed(_)
            | DiagnosticKind::ResolverStopped(_)
            | DiagnosticKind::ObservedGuard
            | DiagnosticKind::ObservedExternalEntry => return Err("patched_decode_failure"),
        }
    }
    if !discovery.folded_computed_calls(entry).is_empty()
        || !discovery.indirect_jumps(entry).is_empty()
    {
        return Err("patched_unresolved_indirect");
    }
    let body = discovery.function(&entry).ok_or("patched_decode_failure")?;
    body.blocks
        .iter()
        .filter(|b| matches!(b.term, Term::Call { .. }))
        .map(|b| destination(&b.term).map(Pc::from).ok_or("patched_unresolved_indirect"))
        .collect()
}

fn probe_admission(base: &AdmittedImage, index: &ir_index::Index) -> std::result::Result<(), &'static str> {
    let contract = &index.header.semantic_contract;
    // Only the scoped executable decoders above enforce a root boundary.
    // Other profiles can also inline computed-link leaves across roots.
    let loaded = match base.bytes() {
        ImageBytes::Elf(elf) => ir_image::LoadedExecutable::Elf(elf),
        ImageBytes::Pe(pe) => ir_image::LoadedExecutable::Pe(pe),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => return Err("uncertified_decode_scopes"),
    };
    let code = base.executable();
    let mut admission = ir_index::ImageAdmission::from_scoped_ranges(
        code.ranges(),
        code.scopes(),
        base.static_dispatch().spans(),
    );
    if loaded.split_readonly() {
        admission = admission.with_eval_readonly(base.numeric().spans());
    }
    if admission.code_sha256 != contract.admission.code_sha256 {
        return Err("code_admission_mismatch");
    }
    if admission != contract.admission {
        return Err("readonly_admission_mismatch");
    }
    // A full PE build enables the structural leaf pass even if the image has
    // no table fixups. In that case neither revision can admit *any* word
    // through `table_word`. Checking only the published leaves would be
    // unsound: an edit could make a previously rejected table admissible.
    let structural_leaves = contract.assumptions.leaf_vtables
        && !matches!(loaded, ir_image::LoadedExecutable::Pe(pe) if !pe.has_table_fixups());
    if !contract.declared.is_empty()
        || !contract.proved.is_empty()
        || !contract.linked_exports.is_empty()
        || contract.assumptions.seed_parameter_tables
        || structural_leaves
        || contract.assumptions.sat_indirect
        || contract.assumptions.observed_vptr_stability
        || index.header.contracts.iter().any(|c| c == ir_index::whole::registrations::CONTRACT)
    {
        return Err("unbounded_discovery_projection");
    }
    Ok(())
}

/// Persistent edits are checked under the same file lock as publication.
pub use ir_workbench::workspace::patches::{self,PatchSetFile,PatchEditFile,PatchEditDiff,export_patched_bytes,diff_patch_sets,write_patch_file_exclusive};

pub fn add_edit(path:&Path,base:&AdmittedImage,edit:PatchEdit)->Result<ImageRevision>{
    patches::with_patch_file_lock(path,|lock|{
        let before=lock.read()?;
        let current=before.bind_and_apply(base)?;
        let mut edits=current.patches().edits().to_vec();
        edits.push(edit);
        let next=base.with_patch_set(PatchSet::from_edits(edits).map_err(|e|e.to_string())?).map_err(|e|e.to_string())?;
        lock.write(&PatchSetFile::from_revision(before.name,&next))?;
        Ok(next)
    }).map_err(SdkError::workspace)
}

/// Bind revision metadata to exactly the impact report it describes.
#[derive(serde::Serialize)]
pub struct ImpactReport<'a>{
    pub revision_id:String,
    pub base_sha1:&'a str,
    pub effective_sha1:&'a str,
    pub edit_count:usize,
    #[serde(flatten)]
    pub impact:ir_index::PatchImpact<'a>,
}
impl<'a> ImpactReport<'a>{
    pub fn new(base:&'a AdmittedImage,revision:&'a ImageRevision,index:&'a ir_index::Index)->Result<Self>{
        let image=revision.admitted_image();
        let impact=analyze_patch_impact_images(base,image,revision.patches(),index)?.into_inner();
        Ok(Self{revision_id:revision.revision_id().to_id_string(),base_sha1:base.digest(),effective_sha1:image.digest(),edit_count:revision.patches().edits().len(),impact})
    }
    pub fn write_json(&self,mut out:impl std::io::Write)->Result<()>{
        ir_index::display::write_address_json(&mut out,self).map_err(|e|SdkError::analysis(e.to_string()))?;
        writeln!(out).map_err(|e|SdkError::io("impact report",e))
    }
}
