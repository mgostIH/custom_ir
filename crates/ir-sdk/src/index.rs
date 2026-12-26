//! Whole-program index building, archive opening, typed queries, and N64 boot
//! range verification.
//!
//! Ordinary index construction works directly on [`Program<T>`] across ELF64,
//! PE32+, GBA, and N64 images. Existing `.index` / `.qidx` archives open via
//! [`WorkspaceSession`] (standalone or pinned inside [`Workspace`]). Presentation
//! overlays loaded through this module remain display-only metadata.

use std::{
    collections::BTreeMap,
    path::Path,
};

use ir_analysis::{
    Pc,
    discover::{self, Limits},
    frame::FrameContract,
    project::{MemoryKind, Project},
};
use ir_core::provenance::Address;
use ir_image::{AdmittedImage, ImageBytes, LoadedExecutable};
use ir_index::{
    AnalysisAssumptions, BootMemory, GlobalRegion, Header, ImageAdmission, ImagePlacement, Index,
    MxcsrAssumption, SemanticContract, WorkspaceSession,
    overlay::Overlay,
    scorecard::Scorecard,
    whole::{self, BuildOptions},
};
use ir_workbench::{
    claim::{audit_boot_ranges, index_placement},
    workspace::{Identity, presentation_overlay},
};

use crate::{
    error::{Result, SdkError},
    program::Program,
    target::{N64, Target},
};

/// Options controlling whole-program index construction via [`build_index`].
#[derive(Clone, Debug)]
pub struct IndexBuildOptions {
    /// Analysis frame contract applied during discovery and summary solving.
    pub frame: FrameContract,
    /// Assume default MXCSR rounding/exception bits on x86-64 images.
    pub assume_default_mxcsr: bool,
    /// Assume naturally aligned loads on targets that support it (GBA/N64).
    pub assume_aligned_loads: bool,
    /// Optional upper bound on discovered functions (`None` indexes all reachable roots).
    pub max_functions: Option<usize>,
    /// Optional explicit root entries to index in addition to or instead of catalog defaults.
    pub roots: Vec<Address>,
    /// Optional worker thread count (`0` or `1` runs deterministically on one thread).
    pub jobs: usize,
    /// Optional opt-in immutable boot ranges for N64 ROMs (empty leaves boot RAM mutable).
    pub n64_immutable_rodata: Vec<(u64, u64)>,
}

impl Default for IndexBuildOptions {
    fn default() -> Self {
        Self {
            frame: FrameContract::AbiPrivateLocals,
            assume_default_mxcsr: false,
            assume_aligned_loads: false,
            max_functions: None,
            roots: Vec::new(),
            jobs: 1,
            n64_immutable_rodata: Vec::new(),
        }
    }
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
/// Foreign sidecars are only accepted when `allow_sha1_mismatch` is explicitly `true`
/// and remain display-only metadata.
pub fn load_presentation_overlay(
    identity: Option<Identity<'_>>,
    explicit: Option<&Path>,
    project: Option<&Path>,
    allow_sha1_mismatch: bool,
) -> Result<Option<Overlay>> {
    presentation_overlay(identity, explicit, project, allow_sha1_mismatch).map_err(SdkError::workspace)
}

/// Build an ordinary whole-program [`Index`] directly from a [`Program<T>`].
///
/// Uses the image's own loader metadata, scoped decoders, and read-only views
/// without invoking the CLI. On N64 images, boot RAM remains mutable unless
/// `opts.n64_immutable_rodata` explicitly opts in disjoint payload subranges.
pub fn build_index<T: Target>(program: &Program<T>, opts: &IndexBuildOptions) -> Result<Index> {
    let image = program.image();
    let abi = image.abi();
    let (isa, abi_name) = image.target().identity();
    let mxcsr = if opts.assume_default_mxcsr {
        MxcsrAssumption::DefaultControlsAtOpSites
    } else {
        MxcsrAssumption::Checked
    };

    let mut roots = BTreeMap::<Address, String>::new();
    let unrestricted_catalog;
    let all_image_roots;
    let data_ranges: Vec<(u64, u64)>;
    let memory_regions: Vec<GlobalRegion>;
    let mut boot_rodata = Vec::new();
    let mut boot_spans: Vec<(u64, &[u8])> = Vec::new();
    let mut placement = index_placement(image.mapping().placement());
    let mut boot_memory = None;

    match image.bytes() {
        ImageBytes::Elf(elf) => {
            if opts.roots.is_empty() {
                for (&at, (name, _)) in image.symbols().functions() {
                    if elf.code_end(at.pc).is_some() {
                        roots.insert(at, name.clone());
                    }
                }
                if elf.code_end(elf.entry.pc).is_some() {
                    roots
                        .entry(elf.entry)
                        .or_insert_with(|| format!("{:#x}", elf.entry.pc));
                }
                for &pc in elf.exports.values().flatten() {
                    let at = Address {
                        context: arch_common::registers::x86::LONG,
                        pc,
                    };
                    if elf.code_end(at.pc).is_some() {
                        roots.entry(at).or_insert_with(|| format!("{:#x}", at.pc));
                    }
                }
                for &pc in elf.constructors.iter().chain(elf.unwind.keys()) {
                    let at = Address {
                        context: arch_common::registers::x86::LONG,
                        pc,
                    };
                    if elf.code_end(at.pc).is_some() {
                        roots.entry(at).or_insert_with(|| format!("{:#x}", at.pc));
                    }
                }
                unrestricted_catalog = true;
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
                unrestricted_catalog = false;
            }
            all_image_roots = Some(elf.entry_coverage && unrestricted_catalog);
            data_ranges = elf.data_ranges().to_vec();
            memory_regions = data_ranges
                .iter()
                .map(|&(start, end)| GlobalRegion { start, end })
                .collect();
        }
        ImageBytes::Pe(pe) => {
            if opts.roots.is_empty() {
                for (&at, (name, _)) in image.symbols().functions() {
                    roots.insert(at, name.clone());
                }
                if let Some(entry) = pe.entry {
                    roots
                        .entry(entry)
                        .or_insert_with(|| format!("{:#x}", entry.pc));
                }
                for &at in &pe.roots {
                    roots.entry(at).or_insert_with(|| format!("{:#x}", at.pc));
                }
                unrestricted_catalog = true;
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
                unrestricted_catalog = false;
            }
            // PE TLS and exception callbacks are not an exhaustive entry inventory.
            all_image_roots = Some(false);
            data_ranges = pe.data_ranges();
            memory_regions = data_ranges
                .iter()
                .map(|&(start, end)| GlobalRegion { start, end })
                .collect();
        }
        ImageBytes::Gba { .. } => {
            if opts.assume_aligned_loads {
                return Err(SdkError::invalid_argument(
                    "assume_aligned_loads is not supported for GBA index builds in ir-sdk (GBA lifting remains unaligned)",
                ));
            }
            if opts.roots.is_empty() {
                for (&at, (name, _)) in image.symbols().functions() {
                    roots.insert(at, name.clone());
                }
                unrestricted_catalog = false;
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
                unrestricted_catalog = false;
            }
            all_image_roots = None;
            data_ranges = Vec::new();
            memory_regions = GlobalRegion::gba().to_vec();
        }
        ImageBytes::N64(n64) => {
            let payload = n64.kernel_range();
            if opts.roots.is_empty() {
                roots.insert(n64.entry, "boot_entry".to_owned());
                unrestricted_catalog = false;
            } else {
                for &at in &opts.roots {
                    if at.context == arch_common::registers::mips::MIPS_FR1 {
                        return Err(SdkError::target(
                            "N64 FR1 (context 1) lifting/indexing is not yet supported",
                        ));
                    }
                    roots.insert(at, format!("sub_{:#x}", at.pc));
                }
                unrestricted_catalog = false;
            }
            if !opts.n64_immutable_rodata.is_empty() {
                let mut sorted = opts.n64_immutable_rodata.clone();
                sorted.sort_unstable();
                let mut prev_end: Option<u64> = None;
                for (start, end) in sorted {
                    if let Some(pe) = prev_end
                        && start < pe
                    {
                        return Err(SdkError::invalid_argument(format!(
                            "overlapping N64 immutable boot ranges ending at {pe:#x} and starting at {start:#x}"
                        )));
                    }
                    let slice = n64.payload_slice(start..end).ok_or_else(|| {
                        SdkError::invalid_argument(format!(
                            "N64 immutable boot range [{start:#x}, {end:#x}) outside mapped payload [{:#x}, {:#x})",
                            payload.start, payload.end
                        ))
                    })?;
                    boot_rodata.push((start, end));
                    boot_spans.push((start, slice));
                    prev_end = Some(end);
                }
                let geometry: Vec<u8> = boot_spans
                    .iter()
                    .flat_map(|&(start, bytes)| {
                        start
                            .to_le_bytes()
                            .into_iter()
                            .chain((bytes.len() as u64).to_le_bytes())
                    })
                    .collect();
                let memory = BootMemory::ImmutableRanges {
                    ranges_sha1: arch_common::image_sha1(&geometry),
                };
                boot_memory = Some(memory);
                placement = ImagePlacement::MappedBoot {
                    entry: n64.entry.pc,
                    memory,
                };
            } else {
                boot_memory = Some(BootMemory::Mutable);
                placement = ImagePlacement::MappedBoot {
                    entry: n64.entry.pc,
                    memory: BootMemory::Mutable,
                };
            }
            all_image_roots = Some(false);
            data_ranges = vec![(payload.start, payload.end)];
            memory_regions = vec![GlobalRegion {
                start: payload.start,
                end: payload.end,
            }];
        }
    }

    if roots.is_empty() {
        return Err(SdkError::invalid_argument(
            "no admitted function roots found for index construction; supply explicit roots in IndexBuildOptions",
        ));
    }

    let code = image.executable();
    let static_view = image.static_dispatch();
    let static_ro = static_view.spans();
    let active_ro: &[(u64, &[u8])] = if matches!(image.bytes(), ImageBytes::N64(_)) {
        &boot_spans
    } else {
        static_ro
    };
    let mut admission = ImageAdmission::from_scoped_ranges(code.ranges(), code.scopes(), active_ro);
    let numeric_view = image.numeric();
    let numeric_ro = match image.bytes() {
        ImageBytes::Elf(elf) if LoadedExecutable::Elf(elf).split_readonly() => {
            let spans = numeric_view.spans();
            admission = admission.with_eval_readonly(spans);
            Some(spans)
        }
        ImageBytes::Pe(pe) if LoadedExecutable::Pe(pe).split_readonly() => {
            let spans = numeric_view.spans();
            admission = admission.with_eval_readonly(spans);
            Some(spans)
        }
        ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
    };

    // Absent authenticated code partitions, leave N64 `code_ranges` empty so
    // mutable boot payload data is never marked non-writable.
    let code_ranges: Vec<(u64, u64)> = if matches!(image.bytes(), ImageBytes::N64(_)) {
        Vec::new()
    } else {
        let mut ranges: Vec<(u64, u64)> = code.ranges().iter().map(|r| (r.start, r.end)).collect();
        ranges.sort_unstable();
        ranges.dedup_by(|next, prior| {
            if next.0 > prior.1 {
                return false;
            }
            prior.1 = prior.1.max(next.1);
            true
        });
        ranges
    };

    let mut semantic = SemanticContract::new(image.digest(), isa, abi_name, placement);
    semantic.admission = admission;
    semantic.code_ranges = code_ranges;
    semantic.memory_regions = memory_regions;
    semantic.boot_rodata = boot_rodata;
    semantic.assumptions = AnalysisAssumptions {
        frame: opts.frame,
        assume_aligned_loads: opts.assume_aligned_loads
            && matches!(image.bytes(), ImageBytes::N64(_)),
        assume_default_mxcsr: mxcsr,
        ..AnalysisAssumptions::default()
    };

    let limits = Limits {
        max_functions: opts.max_functions.unwrap_or(usize::MAX),
        ..Limits::default()
    };
    let one = Limits {
        max_functions: 1,
        ..limits
    };
    let contracts = vec![
        "ir-sdk index build".to_owned(),
        format!("frame={:?}; memory=Normal", opts.frame),
        ir_index::CALL_FACT_SCOPE.to_owned(),
    ];
    let pe_loader = match placement {
        ImagePlacement::Pe32Plus { loader, .. } => Some(loader),
        ImagePlacement::Unmapped
        | ImagePlacement::Elf64 { .. }
        | ImagePlacement::Cartridge { .. }
        | ImagePlacement::MappedBoot { .. } => None,
    };
    let build_opts = BuildOptions {
        frame_contract: opts.frame,
        numeric_readonly: numeric_ro,
        pe_loader,
        all_image_roots,
        unrestricted_catalog,
        data_ranges: &data_ranges,
        memory_regions: &semantic.memory_regions,
        boot_memory,
        jobs: opts.jobs,
        ..BuildOptions::default()
    };

    let use_mxcsr = opts.assume_default_mxcsr;
    let use_aligned = opts.assume_aligned_loads;
    let (functions, _profile) = whole::build_with_options(
        &roots,
        abi,
        active_ro,
        limits,
        build_opts,
        |root| {
            let starts = |at: Address| match image.bytes() {
                ImageBytes::Elf(elf) => crate::inspect::elf_start(elf, at),
                ImageBytes::Pe(pe) => pe.roots.contains(&at),
                ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                    image.symbols().functions().contains_key(&at)
                }
            };
            discover::discover_scoped(
                &[root],
                abi,
                active_ro,
                one,
                |r, at| match image.bytes() {
                    ImageBytes::Elf(elf) => crate::inspect::admitted_elf_decode(
                        elf,
                        r,
                        at,
                        &ir_image::elf::analysis_lifter(use_mxcsr),
                    ),
                    ImageBytes::Pe(pe) => {
                        pe.decode_admitted(r, at, &ir_image::pe::analysis_lifter(use_mxcsr))
                    }
                    ImageBytes::Gba { .. } => {
                        let pc = image
                            .target()
                            .pc(at.context, at.pc)
                            .map_err(|e| e.to_string())?;
                        image.decode(pc).map_err(|e| e.to_string())
                    }
                    ImageBytes::N64(n64) => {
                        if at.context == arch_common::registers::mips::MIPS_FR1 {
                            return Err("N64 FR1 (context 1) lifting/indexing is not yet supported".into());
                        }
                        let span = n64.kernel_range();
                        if at.context != arch_common::registers::mips::MIPS
                            || !at.pc.is_multiple_of(4)
                            || !span.contains(&at.pc)
                        {
                            return Ok(None);
                        }
                        n64.decode_with_contract(at, Some(span.end), use_aligned)
                    }
                },
                None,
                discover::Tails {
                    starts: &starts,
                    contract: opts.frame,
                    numeric_readonly: numeric_ro,
                    ..discover::Tails::REFUSED
                },
            )
            .map_err(|e| e.to_string())
        },
    )
    .map_err(SdkError::analysis)?;

    Ok(Index {
        header: Header {
            semantic_contract: semantic,
            contracts,
        },
        functions,
        ..Index::default()
    })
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

/// Execute an index xref query (`--xrefs`) against an opened session and return text or JSON.
pub fn query_xrefs(
    session: &mut WorkspaceSession,
    target: &str,
    overlay: Option<&Overlay>,
    json: bool,
) -> Result<String> {
    let mut buf = Vec::new();
    session
        .query_with_overlay("--xrefs", Some(target), &mut buf, json, overlay)
        .map_err(SdkError::analysis)?;
    String::from_utf8(buf).map_err(|e| SdkError::analysis(e.to_string()))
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
            return Err(SdkError::target("expected N64 MappedBoot placement in index header"));
        }
    }
    let spans = audit_boot_ranges(program.image(), header)
        .map_err(SdkError::analysis)?
        .ok_or_else(|| SdkError::target("expected N64 boot image"))?;
    Ok(VerifiedBootRanges { spans })
}

/// Verify that an N64 index's boot-memory placement contract matches the live view.
pub fn check_n64_index_contracts(
    indexed: ImagePlacement,
    live: ImagePlacement,
) -> Result<()> {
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

/// Borrowed `(guest_start, bytes)` N64 boot payload subranges.
pub type BootSpans<'a> = Vec<(u64, &'a [u8])>;

/// Extract opt-in immutable boot subranges declared by an N64 project manifest.
///
/// Returns `Ok(None)` when the project does not enable `immutable-boot-ranges`.
pub fn n64_boot_subranges<'a>(
    project: Option<&Project>,
    rom: Option<&'a ir_image::n64::Image>,
) -> Result<Option<BootSpans<'a>>> {
    let Some(project) = project.filter(|p| {
        p.manifest
            .contracts
            .iter()
            .any(|c| c == "immutable-boot-ranges")
    }) else {
        return Ok(None);
    };
    let rom = rom.ok_or_else(|| SdkError::invalid_argument("immutable-boot-ranges requires a boot ROM"))?;
    let mut admitted = Vec::new();
    for r in project
        .manifest
        .memory
        .iter()
        .filter(|r| r.kind == MemoryKind::Immutable)
    {
        let bytes = rom.payload_slice(r.start..r.end).ok_or_else(|| {
            SdkError::invalid_argument(format!(
                "immutable range [{:#x}, {:#x}) outside mapped boot payload",
                r.start, r.end
            ))
        })?;
        admitted.push((r.start, bytes));
    }
    if admitted.is_empty() {
        return Err(SdkError::invalid_argument(
            "immutable-boot-ranges needs at least one immutable memory range",
        ));
    }
    Ok(Some(admitted))
}
