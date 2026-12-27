//! Whole-program index building, archive opening, typed queries, and N64 boot
//! range verification.
//!
//! Ordinary index construction works directly on [`Program<T>`] across ELF64,
//! PE32+, GBA, and N64 images. Existing `.index` / `.qidx` archives open via
//! [`WorkspaceSession`] (standalone or pinned inside [`crate::workspace::Workspace`]). Presentation
//! overlays loaded through this module remain display-only metadata.

use ir_analysis::{Pc, project::Project};
use ir_core::provenance::Address;
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{
    BootMemory, Header, ImagePlacement, Index, WorkspaceSession, overlay::Overlay,
    scorecard::Scorecard,
};
pub use ir_index::{XrefKind, XrefReport, XrefRow, XrefStrideGeometry};
use ir_workbench::{
    claim::audit_boot_ranges,
    workspace::{Identity, presentation_overlay},
};
use std::path::{Path, PathBuf};

use crate::{
    error::{Result, SdkError},
    options::OverlayIdentityPolicy,
    program::Program,
    target::{N64, Target},
};

use ir_workbench::index_build::{self, BuildRequest, IndexSource, OriginFile};
pub use ir_workbench::index_build::{
    ArchiveFormat, BootSpans, EmbeddedFixture, GbaLoadPolicy, IndexArtifact, IndexBuildOptions,
    IndexBuildResult, IndexDiagnostic, IndexOutput, IndexProfile, PublishedArchive, Replay,
    ReplayStats,
};
pub mod audit;
pub mod binding;
pub use crate::options::ReportFormat;
pub use ir_image::PlacementRequest;
pub use ir_index::scorecard;
pub use ir_analysis::frame::FrameContract;
pub use ir_index::diff;
pub mod n64;
pub mod overlay;
pub mod query;
pub mod trace;
pub mod why;

/// The authoritative SDK builder. An in-memory build still returns the complete
/// per-function profile and replay accounting. Set `output` for atomic publication.
pub struct IndexBuildRequest<'a> {
    source: IndexSource<'a>,
    origin_sources: &'a [OriginFile],
    pub options: IndexBuildOptions,
    pub links: Vec<(String, PathBuf)>,
    pub project: Option<PathBuf>,
    pub output: Option<IndexOutput>,
}

impl<'a> IndexBuildRequest<'a> {
    pub fn new<T: Target>(program: &'a Program<T>) -> Self {
        Self::from_source(source(program), program.origin_files())
    }

    pub fn fixture(fixture: EmbeddedFixture) -> Self {
        Self::from_source(IndexSource::Fixture(fixture), &[])
    }

    fn from_source(source: IndexSource<'a>, origin_sources: &'a [OriginFile]) -> Self {
        Self {
            source,
            origin_sources,
            options: IndexBuildOptions::default(),
            links: Vec::new(),
            project: None,
            output: None,
        }
    }

    /// Add a concrete PE export to the explicit root selection. A forwarder
    /// belongs to another image and never grants local decode authority.
    pub fn add_pe_export(&mut self, ordinal: u32) -> Result<Address> {
        let IndexSource::Image { image, .. } = self.source else {
            return Err(SdkError::invalid_argument("expected PE image"));
        };
        let ImageBytes::Pe(pe) = image.bytes() else {
            return Err(SdkError::invalid_argument("expected PE image"));
        };
        let at = pe
            .exports
            .iter()
            .find(|e| e.ordinal == ordinal)
            .and_then(|e| crate::inspect::pe_entry(pe, e))
            .ok_or_else(|| {
                SdkError::invalid_argument(format!(
                    "PE ordinal {ordinal} is not a local executable export"
                ))
            })?;
        self.options.roots.push(at);
        Ok(at)
    }

    pub fn build(&self) -> Result<IndexBuildResult> {
        execute(BuildRequest {
            source: self.source,
            origin_sources: self.origin_sources,
            options: &self.options,
            links: &self.links,
            project: self.project.as_deref(),
            output: self.output.as_ref(),
        })
    }
}

fn source<T: Target>(program: &Program<T>) -> IndexSource<'_> {
    IndexSource::Image {
        image: program.image(),
        source: program.source_bytes(),
    }
}

fn execute(request: BuildRequest<'_>) -> Result<IndexBuildResult> {
    index_build::build(&request).map_err(SdkError::analysis)
}

/// Typed symbol lookup hit returned by [`find_symbols`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolHit {
    /// Function entry coordinate `(context, pc)`.
    pub entry: Pc,
    /// Matched symbol name.
    pub name: String,
    /// Count of L1 blocks recorded in the index.
    pub blocks: u32,
    /// Count of L1 instructions recorded in the index.
    pub ops: u32,
}

/// Summary row for a function stored inside an [`Index`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionSummaryRow {
    /// Function entry coordinate `(context, pc)`.
    pub entry: Pc,
    /// Function display name stored in the index.
    pub name: String,
    /// Count of L1 blocks in the discovered body.
    pub blocks: u32,
    /// Count of L1 instructions in the discovered body.
    pub ops: u32,
    /// True when the function contains unmodeled instructions locally.
    pub unmodeled_here: bool,
}

/// Direct or indirect call-edge summary row for caller/callee queries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallEdgeSummary {
    /// Caller function entry coordinate.
    pub caller: Pc,
    /// Caller function display name.
    pub caller_name: String,
    /// Callee target coordinate.
    pub target: Pc,
    /// Call-site instruction PC inside the caller.
    pub source: Pc,
    /// Recorded edge classification from the index.
    pub kind: ir_index::EdgeKind,
}

/// Open a standalone `.index` archive file.
pub fn open_index(path: impl AsRef<Path>) -> Result<WorkspaceSession> {
    WorkspaceSession::open(path).map_err(SdkError::analysis)
}

/// Open an `.index` archive paired with a seekable `.qidx` query cache.
pub fn open_index_with_cache(
    source: impl AsRef<Path>,
    cache: impl AsRef<Path>,
) -> Result<WorkspaceSession> {
    WorkspaceSession::open_with_cache(source, cache).map_err(SdkError::analysis)
}

/// Open an `.index` archive, using `cache` when provided.
pub fn open_index_optional_cache(
    source: impl AsRef<Path>,
    cache: Option<&Path>,
) -> Result<WorkspaceSession> {
    match cache {
        Some(cache) => open_index_with_cache(source, cache),
        None => open_index(source),
    }
}

/// Write a seekable `.qidx` query cache derived from an existing `.index` archive.
pub fn write_query_cache(source: impl AsRef<Path>, output: impl AsRef<Path>) -> Result<()> {
    WorkspaceSession::write_query_cache(source, output).map_err(SdkError::analysis)
}

/// Verify that an admitted image matches the digest, ISA, ABI, and placement of `header`.
pub fn check_index_binding(image: &AdmittedImage, header: &Header) -> Result<()> {
    Identity::image(image)
        .check_index(&header.semantic_contract)
        .map_err(SdkError::analysis)
}

/// Return the presentation overlay relocation bias recorded in an index header.
pub fn index_overlay_base(header: &Header) -> Option<u64> {
    Identity::index(header).overlay_base()
}

/// Load a presentation-only overlay sidecar validated against an optional identity.
///
/// Foreign sidecars are only accepted when `policy` is
/// [`OverlayIdentityPolicy::AllowMismatchForDisplay`] and remain display-only metadata.
pub fn load_presentation_overlay(
    identity: Option<Identity<'_>>,
    explicit: Option<&Path>,
    project: Option<&Path>,
    policy: OverlayIdentityPolicy,
) -> Result<Option<Overlay>> {
    let allow_sha1_mismatch = policy == OverlayIdentityPolicy::AllowMismatchForDisplay;
    presentation_overlay(identity, explicit, project, allow_sha1_mismatch)
        .map_err(SdkError::workspace)
}

/// Build an ordinary whole-program [`Index`] directly from a [`Program<T>`].
///
/// Uses the image's own loader metadata, scoped decoders, and read-only views
/// without invoking the CLI. On N64 images, boot RAM remains mutable unless
/// `opts.n64_immutable_rodata` explicitly opts in disjoint payload subranges.
pub fn build_index<T: Target>(program: &Program<T>, opts: &IndexBuildOptions) -> Result<Index> {
    build_linked_index(program, &[], opts)
}

/// Build an ordinary whole-program [`Index`] from a [`Program<T>`], optionally
/// binding imports to linked library `.index` archives via [`ir_index::link::link`].
///
/// Each entry in `links` is `(library_name, index_archive_path)`. Library
/// archives must have been built with export summaries (`index_exports: true`).
pub fn build_linked_index<T: Target>(
    program: &Program<T>,
    links: &[(String, PathBuf)],
    opts: &IndexBuildOptions,
) -> Result<Index> {
    Ok(execute(BuildRequest {
        source: source(program),
        origin_sources: program.origin_files(),
        options: opts,
        links,
        project: None,
        output: None,
    })?
    .artifact)
}

/// Look up matching function symbols inside an [`Index`] (exact name, trailing
/// C++ scope path, or substring).
pub fn find_symbols(index: &Index, query: &str) -> Vec<SymbolHit> {
    let matches = crate::inspect::symbol_matches(
        query,
        None,
        index
            .functions
            .iter()
            .map(|row| (row.name.as_str(), row.entry.into())),
    );
    let mut out = Vec::new();
    for (addr, names) in matches {
        let entry = Pc::from(addr);
        let (blocks, ops) = index
            .functions
            .iter()
            .find(|r| r.entry == entry)
            .map_or((0, 0), |r| (r.blocks, r.ops));
        for name in names {
            out.push(SymbolHit {
                entry,
                name: name.to_owned(),
                blocks,
                ops,
            });
        }
    }
    out
}

/// List every function row recorded in an [`Index`], sorted by `(pc, context)`.
pub fn list_functions(index: &Index) -> Vec<FunctionSummaryRow> {
    let mut rows: Vec<FunctionSummaryRow> = index
        .functions
        .iter()
        .map(|f| FunctionSummaryRow {
            entry: f.entry,
            name: f.name.clone(),
            blocks: f.blocks,
            ops: f.ops,
            unmodeled_here: f.local().unmodeled_here,
        })
        .collect();
    rows.sort_unstable_by_key(|f| (f.entry.1, f.entry.0));
    rows
}

/// List functions containing local unmodeled instructions in an [`Index`],
/// sorted by `(pc, context)`.
pub fn unmodeled_functions(index: &Index) -> Vec<FunctionSummaryRow> {
    let mut rows: Vec<FunctionSummaryRow> = index
        .functions
        .iter()
        .filter(|f| f.local().unmodeled_here)
        .map(|f| FunctionSummaryRow {
            entry: f.entry,
            name: f.name.clone(),
            blocks: f.blocks,
            ops: f.ops,
            unmodeled_here: true,
        })
        .collect();
    rows.sort_unstable_by_key(|f| (f.entry.1, f.entry.0));
    rows
}

/// Return direct and resolved call edges leaving `caller` inside an [`Index`].
pub fn callees_of(index: &Index, caller: Pc) -> Vec<CallEdgeSummary> {
    let Some(row) = index.functions.iter().find(|f| f.entry == caller) else {
        return Vec::new();
    };
    row.joined()
        .calls
        .iter()
        .map(|edge| CallEdgeSummary {
            caller: row.entry,
            caller_name: row.name.clone(),
            target: edge.target,
            source: edge.source,
            kind: edge.kind,
        })
        .collect()
}

/// Return all recorded call sites in `index` whose resolved target equals `callee`.
pub fn callers_of(index: &Index, callee: Pc) -> Vec<CallEdgeSummary> {
    let mut out = Vec::new();
    for row in &index.functions {
        for edge in &row.joined().calls {
            if edge.target == callee {
                out.push(CallEdgeSummary {
                    caller: row.entry,
                    caller_name: row.name.clone(),
                    target: edge.target,
                    source: edge.source,
                    kind: edge.kind,
                });
            }
        }
    }
    out
}

/// Compute the versioned [`Scorecard`] summary for an opened index session.
pub fn index_scorecard(session: &mut WorkspaceSession) -> Result<Scorecard<'_>> {
    session.scorecard().map_err(SdkError::analysis)
}

/// Include per-function metrics in address/context order while preserving aggregate totals.
pub fn index_function_scorecard(session: &mut WorkspaceSession) -> Result<Scorecard<'_>> {
    Ok(Scorecard::from_index(session.report_snapshot()?, true))
}

/// Resolve a function selector string using an index session and optional
/// presentation overlay (never promoting overlay names to semantic premises).
pub fn resolve_entry_with_overlay(
    session: &mut WorkspaceSession,
    selector: &str,
    overlay: Option<&Overlay>,
) -> Result<Pc> {
    session
        .select_entry(selector, overlay)
        .map_err(SdkError::analysis)
}

/// Execute an index xref query (`--xrefs`) against an opened session and return a typed [`XrefReport`]
/// (including omission and truncation counters).
///
/// Formatted single-line output remains available via [`XrefRow::display_line`]
/// or through `WorkspaceSession::query_with_overlay`.
pub fn query_xrefs(
    session: &mut WorkspaceSession,
    target: &str,
    overlay: Option<&Overlay>,
) -> Result<XrefReport> {
    session
        .xref_report(target, overlay, None, None, Default::default())
        .map_err(SdkError::analysis)
}

/// Metadata extracted from a normalized N64 ROM header and CIC check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct N64BootInfo {
    /// Original byte-order encoding detected on load (`.z64`, `.v64`, `.n64`).
    pub byte_order: ir_image::n64::ByteOrder,
    /// Detected CIC chip from the IPL3 CRC32.
    pub cic: ir_image::n64::CicChip,
    /// Normalized big-endian `.z64` SHA-1 digest.
    pub normalized_sha1: String,
    /// Raw sign-extended entry address from ROM header bytes `0x08..0x0c`.
    pub header_entry: Address,
    /// CIC-adjusted effective runtime entry PC.
    pub effective_entry: Address,
    /// Mapped boot payload virtual address range `[start, end)`.
    pub kernel_start: u64,
    /// Exclusive upper bound of the mapped boot payload virtual address range.
    pub kernel_end: u64,
    /// ASCII title trimmed from ROM header bytes `0x20..0x34`.
    pub title: String,
}

/// Extract normalized N64 boot metadata from an admitted [`Program<N64>`].
pub fn n64_boot_info(program: &Program<N64>) -> N64BootInfo {
    let ImageBytes::N64(rom) = program.image().bytes() else {
        unreachable!("Program<N64> always wraps ImageBytes::N64");
    };
    let range = rom.kernel_range();
    N64BootInfo {
        byte_order: rom.order,
        cic: rom.cic,
        normalized_sha1: program.digest().to_owned(),
        header_entry: rom.header_entry,
        effective_entry: rom.entry,
        kernel_start: range.start,
        kernel_end: range.end,
        title: rom.title.clone(),
    }
}

/// Verified N64 immutable boot subranges checked against the live ROM payload
/// and the index header's admission digest.
///
/// The inner span vector is private so callers cannot forge verified boot ranges.
#[derive(Debug)]
pub struct VerifiedBootRanges<'i> {
    spans: Vec<(u64, &'i [u8])>,
}

impl<'i> VerifiedBootRanges<'i> {
    /// Borrow the verified `(guest_start, bytes)` boot subranges.
    pub fn spans(&self) -> &[(u64, &'i [u8])] {
        &self.spans
    }

    /// Number of verified immutable boot subranges.
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    /// True when the index leaves the entire boot payload mutable.
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }
}

/// Verify N64 boot ranges declared in `header` against the admitted ROM payload
/// via [`ir_workbench::claim::audit_boot_ranges`], after verifying image binding
/// and the full `BootMemory` policy invariants.
pub fn verify_boot_ranges<'i>(
    program: &'i Program<N64>,
    header: &Header,
) -> Result<VerifiedBootRanges<'i>> {
    check_index_binding(program.image(), header)?;
    let contract = &header.semantic_contract;
    if contract
        .boot_rodata
        .iter()
        .any(|&(start, end)| start >= end)
        || contract
            .boot_rodata
            .windows(2)
            .any(|pair| pair[0].1 > pair[1].0)
    {
        return Err(SdkError::analysis(
            "invalid, unsorted, or overlapping boot_rodata ranges in index header",
        ));
    }
    match contract.placement {
        ImagePlacement::MappedBoot {
            entry,
            memory: BootMemory::ImmutableRanges { ranges_sha1 },
        } => {
            if contract.boot_rodata.is_empty() {
                return Err(SdkError::analysis(
                    "ImmutableRanges boot memory contract requires non-empty boot_rodata",
                ));
            }
            let [payload] = contract.memory_regions.as_slice() else {
                return Err(SdkError::analysis(
                    "missing unique mapped boot payload in index header",
                ));
            };
            if payload.start != entry
                || contract
                    .boot_rodata
                    .iter()
                    .any(|&(start, end)| start < payload.start || end > payload.end)
            {
                return Err(SdkError::analysis(
                    "boot ranges disagree with mapped memory contract",
                ));
            }
            let geometry: Vec<u8> = contract
                .boot_rodata
                .iter()
                .flat_map(|&(start, end)| {
                    start
                        .to_le_bytes()
                        .into_iter()
                        .chain((end - start).to_le_bytes())
                })
                .collect();
            if ranges_sha1 != arch_common::image_sha1(&geometry) {
                return Err(SdkError::analysis(
                    "boot memory ranges_sha1 disagrees with header boot_rodata geometry",
                ));
            }
        }
        ImagePlacement::MappedBoot {
            memory: BootMemory::Mutable,
            ..
        } => {
            if !contract.boot_rodata.is_empty() {
                return Err(SdkError::analysis(
                    "mutable boot memory contract cannot declare boot_rodata ranges",
                ));
            }
        }
        ImagePlacement::MappedBoot {
            entry,
            memory: BootMemory::ImmutablePayload,
        } => {
            let [payload] = contract.memory_regions.as_slice() else {
                return Err(SdkError::analysis(
                    "missing unique mapped boot payload in index header",
                ));
            };
            if payload.start != entry || contract.boot_rodata != [(entry, payload.end)] {
                return Err(SdkError::analysis(
                    "invalid immutable boot payload coverage in index header",
                ));
            }
        }
        ImagePlacement::Unmapped
        | ImagePlacement::Elf64 { .. }
        | ImagePlacement::Pe32Plus { .. }
        | ImagePlacement::Cartridge { .. } => {
            return Err(SdkError::target(
                "expected N64 MappedBoot placement in index header",
            ));
        }
    }
    let spans = audit_boot_ranges(program.image(), header)
        .map_err(SdkError::analysis)?
        .ok_or_else(|| SdkError::target("expected N64 boot image"))?;
    Ok(VerifiedBootRanges { spans })
}

/// Verify that an N64 index's boot-memory placement contract matches the live view.
pub fn check_n64_index_contracts(indexed: ImagePlacement, live: ImagePlacement) -> Result<()> {
    let immutable = |placement| {
        matches!(
            placement,
            ImagePlacement::MappedBoot {
                memory: BootMemory::ImmutablePayload,
                ..
            }
        )
    };
    if immutable(indexed) != immutable(live) {
        return Err(SdkError::analysis(
            "snapshot immutable boot payload contract differs from the live view; select an index built with the same boot memory assumptions",
        ));
    }
    if indexed != live {
        return Err(SdkError::analysis(
            "snapshot immutable boot ranges differ from the live view; check the boot mapping and the ranges used to build the index",
        ));
    }
    Ok(())
}

/// Extract opt-in immutable boot subranges declared by an N64 project manifest.
///
/// Returns `Ok(None)` when the project does not enable `immutable-boot-ranges`.
pub fn n64_boot_subranges<'a>(
    project: Option<&Project>,
    rom: Option<&'a ir_image::n64::Image>,
) -> Result<Option<BootSpans<'a>>> {
    index_build::n64_boot_subranges(project, rom).map_err(SdkError::invalid_argument)
}
