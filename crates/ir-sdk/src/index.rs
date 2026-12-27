//! Whole-program index building, archive opening, typed queries, and N64 boot
//! range verification.
//!
//! Ordinary index construction works directly on [`Program<T>`] across ELF64,
//! PE32+, GBA, and N64 images. Existing `.index` / `.qidx` archives open via
//! [`WorkspaceSession`] (standalone or pinned inside [`crate::workspace::Workspace`]). Presentation
//! overlays loaded through this module remain display-only metadata.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use arch_common::registers::x86::LONG;
use ir_analysis::{
    Pc,
    discover::{self, Limits},
    frame::FrameContract,
    project::{MemoryKind, Project},
};
use ir_core::provenance::Address;
use ir_image::{AdmittedImage, ImageBytes, LoadedExecutable, pe};
use ir_index::{
    AnalysisAssumptions, BootMemory, Export, ExportTable, GlobalRegion, Header, ImageAdmission,
    ImagePlacement, Index, MxcsrAssumption, ObjectName, ObjectProvenance, SemanticContract,
    WorkspaceSession,
    link::{self, ImportRef},
    overlay::Overlay,
    scorecard::Scorecard,
    whole::{self, BuildOptions},
};
pub use ir_index::{XrefKind, XrefReport, XrefRow, XrefStrideGeometry};
use ir_workbench::{
    claim::{audit_boot_ranges, index_placement},
    workspace::{Identity, presentation_overlay},
};

use crate::{
    error::{Result, SdkError},
    options::OverlayIdentityPolicy,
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
    /// Assume naturally aligned loads on targets that support it (N64 only).
    pub assume_aligned_loads: bool,
    /// Optional upper bound on discovered functions (`None` indexes all reachable roots).
    pub max_functions: Option<usize>,
    /// Optional explicit root entries to index in addition to or instead of catalog defaults.
    pub roots: Vec<Address>,
    /// Optional worker thread count (`0` or `1` runs deterministically on one thread).
    pub jobs: usize,
    /// Compute and attach export summaries for linking downstream consumers via [`build_linked_index`].
    pub index_exports: bool,
    /// Optional opt-in immutable boot ranges for N64 ROMs (empty leaves boot RAM mutable).
    pub n64_immutable_rodata: Vec<std::ops::Range<u64>>,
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
            index_exports: false,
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
/// Foreign sidecars are only accepted when `policy` is
/// [`OverlayIdentityPolicy::AllowMismatchForDisplay`] and remain display-only metadata.
pub fn load_presentation_overlay(
    identity: Option<Identity<'_>>,
    explicit: Option<&Path>,
    project: Option<&Path>,
    policy: OverlayIdentityPolicy,
) -> Result<Option<Overlay>> {
    let allow_sha1_mismatch = policy == OverlayIdentityPolicy::AllowMismatchForDisplay;
    presentation_overlay(identity, explicit, project, allow_sha1_mismatch).map_err(SdkError::workspace)
}

/// Compute `(unrestricted_catalog, all_image_roots)` matching
/// `ir-cli`'s `all_image_roots_allowed`: an explicit root list or `max_functions`
/// cap prevents certifying exhaustive image-root coverage.
pub(crate) fn root_coverage(
    isa: arch_common::Isa,
    entry_coverage: bool,
    has_explicit_roots: bool,
    max_functions: Option<usize>,
) -> (bool, Option<bool>) {
    match isa {
        arch_common::Isa::Gba => (false, None),
        arch_common::Isa::MipsO32 => (false, Some(false)),
        arch_common::Isa::X86_64 => {
            let unrestricted = !has_explicit_roots && max_functions.is_none();
            (unrestricted, Some(entry_coverage && unrestricted))
        }
    }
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
    let image = program.image();
    let abi = image.abi();
    let (isa, abi_name) = image.target().identity();
    if !links.is_empty() && !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
        return Err(SdkError::invalid_argument(
            "build_linked_index requires an ELF64 or PE32+ image when linking libraries",
        ));
    }
    match image.bytes() {
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => {
            if opts.assume_aligned_loads {
                return Err(SdkError::invalid_argument(
                    "assume_aligned_loads is only supported on N64 index builds",
                ));
            }
            if !opts.n64_immutable_rodata.is_empty() {
                return Err(SdkError::invalid_argument(
                    "n64_immutable_rodata is only supported on N64 index builds",
                ));
            }
        }
        ImageBytes::Gba { .. } => {
            if opts.assume_default_mxcsr {
                return Err(SdkError::invalid_argument(
                    "assume_default_mxcsr is only supported on ELF64 and PE32+ index builds",
                ));
            }
            if opts.assume_aligned_loads {
                return Err(SdkError::invalid_argument(
                    "assume_aligned_loads is not supported for GBA index builds in ir-sdk (GBA lifting remains unaligned)",
                ));
            }
            if !opts.n64_immutable_rodata.is_empty() {
                return Err(SdkError::invalid_argument(
                    "n64_immutable_rodata is only supported on N64 index builds",
                ));
            }
            if opts.index_exports {
                return Err(SdkError::invalid_argument(
                    "index_exports is only supported on ELF64 and PE32+ index builds",
                ));
            }
        }
        ImageBytes::N64(_) => {
            if opts.assume_default_mxcsr {
                return Err(SdkError::invalid_argument(
                    "assume_default_mxcsr is only supported on ELF64 and PE32+ index builds",
                ));
            }
            if opts.index_exports {
                return Err(SdkError::invalid_argument(
                    "index_exports is only supported on ELF64 and PE32+ index builds",
                ));
            }
        }
    }
    let mxcsr = if opts.assume_default_mxcsr {
        MxcsrAssumption::DefaultControlsAtOpSites
    } else {
        MxcsrAssumption::Checked
    };

    let mut roots = BTreeMap::<Address, String>::new();
    let has_explicit_roots = !opts.roots.is_empty();
    let (unrestricted_catalog, all_image_roots);
    let data_ranges: Vec<(u64, u64)>;
    let memory_regions: Vec<GlobalRegion>;
    let mut boot_rodata = Vec::new();
    let mut boot_spans: Vec<(u64, &[u8])> = Vec::new();
    let mut placement = index_placement(image.mapping().placement());
    let mut boot_memory = None;
    let mut objects = Vec::new();
    let mut exports = Vec::new();
    let mut import_refs = Vec::new();
    let mut extent = (0_u64, 0_u64);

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
                        context: LONG,
                        pc,
                    };
                    if elf.code_end(at.pc).is_some() {
                        roots.entry(at).or_insert_with(|| format!("{:#x}", at.pc));
                    }
                }
                for &pc in elf.constructors.iter().chain(elf.unwind.keys()) {
                    let at = Address {
                        context: LONG,
                        pc,
                    };
                    if elf.code_end(at.pc).is_some() {
                        roots.entry(at).or_insert_with(|| format!("{:#x}", at.pc));
                    }
                }
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
            }
            (unrestricted_catalog, all_image_roots) = root_coverage(
                arch_common::Isa::X86_64,
                elf.entry_coverage,
                has_explicit_roots,
                opts.max_functions,
            );
            data_ranges = elf.data_ranges().to_vec();
            memory_regions = data_ranges
                .iter()
                .map(|&(start, end)| GlobalRegion { start, end })
                .collect();
            extent = elf.image();
            if opts.index_exports {
                exports = elf
                    .exports
                    .iter()
                    .map(|(name, &pc)| Export {
                        name: Some(name.clone()),
                        ordinal: None,
                        entry: pc.map(|pc| Address { context: LONG, pc }.into()),
                        forward: None,
                        summary: None,
                    })
                    .collect();
            }
            import_refs = elf
                .imports
                .iter()
                .map(|(&pc, name)| ImportRef {
                    at: Address { context: LONG, pc },
                    library: None,
                    name: Some(name.clone()),
                    ordinal: None,
                })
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
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
            }
            // PE TLS and exception callbacks are not an exhaustive entry inventory.
            (unrestricted_catalog, all_image_roots) = root_coverage(
                arch_common::Isa::X86_64,
                false,
                has_explicit_roots,
                opts.max_functions,
            );
            data_ranges = pe.data_ranges();
            memory_regions = data_ranges
                .iter()
                .map(|&(start, end)| GlobalRegion { start, end })
                .collect();
            extent = pe.image();
            if opts.index_exports {
                exports = pe
                    .exports
                    .iter()
                    .map(|export| Export {
                        name: export.name.clone(),
                        ordinal: Some(export.ordinal),
                        entry: crate::inspect::pe_entry(pe, export).map(Into::into),
                        forward: match &export.target {
                            pe::ExportTarget::Forwarder(to) => Some(to.clone()),
                            pe::ExportTarget::Address(_) => None,
                        },
                        summary: None,
                    })
                    .collect();
            }
            import_refs = pe
                .import_table()
                .iter()
                .map(|import| ImportRef {
                    at: Address {
                        context: LONG,
                        pc: import.address,
                    },
                    library: Some(import.dll.clone()),
                    name: match &import.name {
                        pe::ImportName::Name(name) => Some(name.clone()),
                        pe::ImportName::Ordinal(_) => None,
                    },
                    ordinal: match import.name {
                        pe::ImportName::Ordinal(n) => Some(u32::from(n)),
                        pe::ImportName::Name(_) => None,
                    },
                })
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
            } else {
                for &at in &opts.roots {
                    let name = image
                        .symbols()
                        .functions()
                        .get(&at)
                        .map_or_else(|| format!("sub_{:#x}", at.pc), |(n, _)| n.clone());
                    roots.insert(at, name);
                }
            }
            (unrestricted_catalog, all_image_roots) = root_coverage(
                arch_common::Isa::Gba,
                false,
                has_explicit_roots,
                opts.max_functions,
            );
            data_ranges = Vec::new();
            memory_regions = GlobalRegion::gba().to_vec();
        }
        ImageBytes::N64(n64) => {
            let payload = n64.kernel_range();
            if opts.roots.is_empty() {
                roots.insert(n64.entry, "boot_entry".to_owned());
            } else {
                for &at in &opts.roots {
                    if at.context == arch_common::registers::mips::MIPS_FR1 {
                        return Err(SdkError::target(
                            "N64 FR1 (context 1) lifting/indexing is not yet supported",
                        ));
                    }
                    roots.insert(at, format!("sub_{:#x}", at.pc));
                }
            }
            if !opts.n64_immutable_rodata.is_empty() {
                let mut sorted = opts.n64_immutable_rodata.clone();
                sorted.sort_unstable_by_key(|r| (r.start, r.end));
                let mut prev_end: Option<u64> = None;
                for range in sorted {
                    let (start, end) = (range.start, range.end);
                    if start >= end {
                        return Err(SdkError::invalid_argument(format!(
                            "empty or inverted N64 immutable boot range [{start:#x}, {end:#x})"
                        )));
                    }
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
            (unrestricted_catalog, all_image_roots) = root_coverage(
                arch_common::Isa::MipsO32,
                false,
                has_explicit_roots,
                opts.max_functions,
            );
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
    let mut contracts = vec![
        "ir-sdk index build".to_owned(),
        format!("frame={:?}; memory=Normal", opts.frame),
        ir_index::CALL_FACT_SCOPE.to_owned(),
    ];
    let low = import_refs.iter().map(|i| i.at.pc).min().unwrap_or(u64::MAX);
    let high = import_refs
        .iter()
        .map(|i| i.at.pc.saturating_add(1))
        .max()
        .unwrap_or(0);
    let extent = (extent.0.min(low), extent.1.max(high));
    let mut linking =
        link::link(links, &semantic, extent, &import_refs, opts.jobs.max(1)).map_err(SdkError::analysis)?;
    if !linking.libraries.is_empty() {
        contracts.push(whole::LINKED_LIBRARY_CONTRACT.into());
        if linking.libraries.iter().any(|library| library.declared)
            && !contracts.iter().any(|c| c == whole::DECLARED_BODY_CONTRACT)
        {
            contracts.push(whole::DECLARED_BODY_CONTRACT.into());
        }
        contracts.extend(
            linking
                .libraries
                .iter()
                .map(|library| format!("{}{}", whole::LINKED_LIBRARY_PREFIX, library.line())),
        );
        objects.extend(linking.libraries.iter().map(|library| ObjectName {
            base: library.placement.window,
            size: library.placement.end - library.placement.start,
            name: library.name.clone(),
            provenance: Some(ObjectProvenance::Export),
        }));
    }
    linking.admit_factories(&mut semantic, abi);
    semantic.linked_exports = linking.libraries;
    let exported_entries: Option<BTreeSet<Address>> = opts
        .index_exports
        .then(|| exports.iter().filter_map(|e| e.entry.map(Address::from)).collect());
    let elf_imports = match image.bytes() {
        ImageBytes::Elf(elf) => Some(&elf.import_words),
        ImageBytes::Pe(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
    };
    let pe_dispatch = match image.bytes() {
        ImageBytes::Pe(pe) if !pe.import_table().is_empty() => {
            let ro = ir_passes::ReadOnlyImage::new(active_ro).map_err(SdkError::analysis)?;
            Some((pe, ro))
        }
        ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
    };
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
        elf_imports,
        linked: (!linking.imports.is_empty()).then_some(&linking.imports),
        linked_sources: Some(&linking.sources),
        linked_entries: Some(&linking.entries),
        linked_methods: &linking.methods,
        linked_tables: Some(&linking.tables),
        exports: exported_entries.as_ref(),
        ..BuildOptions::default()
    };

    let use_mxcsr = opts.assume_default_mxcsr;
    let use_aligned = opts.assume_aligned_loads;
    let (mut functions, _profile, products) = whole::build_exporting(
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
            let mut d = discover::discover_scoped(
                &[root],
                abi,
                active_ro,
                one,
                |r, at| {
                    let mut unit = match image.bytes() {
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
                                return Err(
                                    "N64 FR1 (context 1) lifting/indexing is not yet supported"
                                        .into(),
                                );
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
                    };
                    if let Some((pe, dispatch)) = &pe_dispatch
                        && let Ok(Some(unit)) = &mut unit
                        && matches!(unit.exits.transfer, arch_common::Transfer::ComputedCall(_))
                    {
                        ir_analysis::discover::bind_external_call(unit, abi, dispatch, |slot, pc| {
                            pe.eager_binding(slot) == Some(pc)
                                && !linking.imports.contains_key(&Address { context: LONG, pc })
                        });
                    }
                    unit
                },
                None,
                discover::Tails {
                    starts: &starts,
                    contract: opts.frame,
                    numeric_readonly: numeric_ro,
                    ..discover::Tails::REFUSED
                },
            )
            .map_err(|e| e.to_string())?;
            if !d.graph.static_only_reads
                && let Some((pe, _)) = &pe_dispatch
                && let Some(body) = d.function(&root)
            {
                d.graph.static_only_reads = body
                    .blocks
                    .iter()
                    .filter_map(|b| ir_analysis::extract::destination(&b.term))
                    .any(|target| {
                        pe.synthetic_import(target.pc) && linking.imports.contains_key(&target)
                    });
            }
            Ok(d)
        },
    )
    .map_err(SdkError::analysis)?;

    for f in &mut functions {
        if let Some(ImageBytes::Elf(elf)) = Some(image.bytes()) {
            f.set_linkage_stub(elf.linkage_stub(f.entry.1));
        }
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| image.symbols().functions().get(&f.entry.into()).map(|(n, _)| n))
        {
            f.set_name(name);
        }
    }
    for row in &mut functions {
        if let Some(flow) = products
            .exports
            .get(&Address::from(row.entry))
            .and_then(|s| s.flow.as_deref())
            && flow.installed.is_some()
        {
            row.bind_installed_prefix(flow, &products.dispatch_tables);
        }
    }
    let exports_table = (opts.index_exports || !exports.is_empty()).then(|| {
        let mut symbols = exports;
        if opts.index_exports {
            for symbol in &mut symbols {
                symbol.summary = symbol
                    .entry
                    .and_then(|entry| products.exports.get(&Address::from(entry)).cloned());
            }
        }
        symbols.sort_unstable_by(|a, b| (&a.name, a.ordinal).cmp(&(&b.name, b.ordinal)));
        symbols.dedup_by(|a, b| (&a.name, a.ordinal) == (&b.name, b.ordinal));
        ExportTable {
            image: extent,
            summaries_included: opts.index_exports,
            symbols,
            tables: products.dispatch_tables,
        }
    });
    let linked_bases: BTreeSet<_> = functions
        .iter()
        .flat_map(|row| row.joined().indirect_sites.iter().flatten())
        .flat_map(|site| {
            site.evidence
                .linked_table
                .into_iter()
                .chain(site.evidence.linked_exports.iter().map(|e| e.stamp.table))
        })
        .chain(
            exports_table
                .iter()
                .flat_map(|table| table.tables.iter())
                .map(|table| table.base),
        )
        .chain(
            semantic
                .linked_installations
                .iter()
                .flat_map(|(_, p)| p.stamps.iter().map(|s| s.table)),
        )
        .collect();
    let linked_dispatch: Vec<_> = linking
        .tables
        .into_values()
        .filter(|table| linked_bases.contains(&table.base))
        .collect();
    let needed: BTreeSet<_> = linked_dispatch
        .iter()
        .flat_map(|table| table.targets.iter().copied())
        .collect();
    let linked_dispatch_entries = linking
        .code_entries
        .into_iter()
        .filter(|entry| needed.contains(entry))
        .collect();

    Ok(Index {
        header: Header {
            semantic_contract: semantic,
            contracts,
        },
        functions,
        objects,
        exports: exports_table,
        linked_dispatch,
        linked_dispatch_entries,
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

#[cfg(test)]
mod tests {
    use super::root_coverage;
    use arch_common::Isa;

    #[test]
    fn root_coverage_refuses_all_image_roots_when_capped() {
        assert_eq!(root_coverage(Isa::X86_64, true, false, None), (true, Some(true)));
        assert_eq!(root_coverage(Isa::X86_64, true, false, Some(1)), (false, Some(false)));
        assert_eq!(root_coverage(Isa::X86_64, true, false, Some(10_000)), (false, Some(false)));
        assert_eq!(root_coverage(Isa::X86_64, true, true, None), (false, Some(false)));
        assert_eq!(root_coverage(Isa::X86_64, false, false, None), (true, Some(false)));
        assert_eq!(root_coverage(Isa::X86_64, false, false, Some(5)), (false, Some(false)));
        assert_eq!(root_coverage(Isa::Gba, true, false, None), (false, None));
        assert_eq!(root_coverage(Isa::MipsO32, true, false, None), (false, Some(false)));
    }
}
