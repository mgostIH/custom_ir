//! Image-bound, whole-program discovery and publication. Inputs are admitted
//! images or scoped fixture modules, never command-line arguments. All formats
//! use the same declaration, linking, partition, replay and archive pipeline.
mod discovery;
mod executable;
pub use executable::{PeDecoder, admitted_elf_decode, initial_for_index};
mod cartridge;
mod publish;

use crate::workspace::Identity;
use arch_common::{Isa, Lifted, MachineTarget};
pub use cartridge::{BootSpans, BootView, n64_boot_subranges, code_end as n64_code_end};
use ir_analysis::{Pc, discover::Limits, frame::FrameContract, project::Project};
use ir_core::provenance::Address;
pub use ir_image::fixture::EmbeddedFixture;
use ir_image::{AdmittedImage, ImageBytes, LoadedExecutable};
use ir_index::link::ImportRef;
use ir_index::{
    AnalysisAssumptions, DispatchTable, Export, ExportTable, Header, Index, ObjectName, ReuseTable,
    SemanticContract, driver::DriverTiming, link, whole,
};
use ir_index::{BootMemory, ImagePlacement, MxcsrAssumption, driver::BuildSettings};
pub use ir_index::{
    Index as IndexArtifact,
    driver::{ArchiveFormat, Replay},
    whole::RunProfile as IndexProfile,
};
pub use publish::{IndexOutput, PublishedArchive};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};

/// The ordinary GBA decoder permits unaligned loads. An aligned lift is an
/// explicit, target-specific contract, not the N64 alignment switch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum GbaLoadPolicy {
    #[default]
    Architectural,
    AssumeAligned,
}

/// Options controlling whole-program index construction via [`build`].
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
    /// Compute and attach export summaries for linking downstream consumers.
    pub index_exports: bool,
    /// Optional opt-in immutable boot ranges for N64 ROMs (empty leaves boot RAM mutable).
    pub n64_immutable_rodata: Vec<std::ops::Range<u64>>,
    pub n64_immutable_payload: bool,
    pub n64_seed_parameter_tables: bool,
    pub gba_loads: GbaLoadPolicy,
    pub private_stack_values: bool,
    pub sat_indirect: bool,
    pub import_callbacks: bool,
    pub observed_vptr_stability: bool,
    pub replay: Replay,
    /// Include RSS sampling. Per-function analysis counters are always recorded.
    pub sample_memory: bool,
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
            n64_immutable_payload: false,
            n64_seed_parameter_tables: false,
            gba_loads: GbaLoadPolicy::default(),
            private_stack_values: false,
            sat_indirect: false,
            import_callbacks: false,
            observed_vptr_stability: false,
            replay: Replay::Disabled,
            sample_memory: false,
        }
    }
}

#[derive(Clone, Copy)]
pub enum IndexSource<'a> {
    /// `source` is used only for the optional, digest-checked raw import certificates.
    Image {
        image: &'a AdmittedImage,
        source: &'a [u8],
    },
    Fixture(EmbeddedFixture),
}

/// Identity of an input file captured from the opened descriptor at admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OriginFile {
    pub path: PathBuf,
    #[cfg(unix)]
    file_id: Option<(u64, u64)>,
}

impl OriginFile {
    /// Record the canonical path and (on Unix) `(dev, ino)` from the opened handle.
    pub fn from_metadata(path: PathBuf, meta: &std::fs::Metadata) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Self {
                path,
                file_id: Some((meta.dev(), meta.ino())),
            }
        }
        #[cfg(not(unix))]
        {
            let _ = meta;
            Self { path }
        }
    }

    /// True if `target` resolves to the same file identity (even after rename)
    /// or aliases the recorded path.
    pub fn matches_existing(&self, target: &Path) -> bool {
        #[cfg(unix)]
        if let Some((dev, ino)) = self.file_id {
            use std::os::unix::fs::MetadataExt;
            if std::fs::metadata(target)
                .is_ok_and(|meta| meta.dev() == dev && meta.ino() == ino)
                || std::fs::symlink_metadata(target)
                    .is_ok_and(|meta| meta.dev() == dev && meta.ino() == ino)
            {
                return true;
            }
        }
        ir_core::io::paths_alias(&self.path, target)
    }
}

/// Borrowed orchestration inputs; explicitly supplied library archives are
/// resolved together with the checked project's declared links.
pub struct BuildRequest<'a> {
    pub source: IndexSource<'a>,
    /// Original binary, ROM and symbol file identities captured at admission.
    pub origin_sources: &'a [OriginFile],
    pub options: &'a IndexBuildOptions,
    pub links: &'a [(String, PathBuf)],
    pub project: Option<&'a Path>,
    pub output: Option<&'a IndexOutput>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub struct ReplayStats {
    pub reused_sccs: usize,
    pub reanalyzed_sccs: usize,
    pub misses: whole::ReuseMisses,
    pub fallback: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum IndexDiagnostic {
    FailedFunction { entry: Pc, reason: String },
    CallbackPartition(String),
    RttiTruncated,
    IgnoredEntry(Pc),
    IgnoredTarget { source: Pc, target: Pc },
}

pub struct IndexBuildResult {
    pub artifact: IndexArtifact,
    pub profile: IndexProfile,
    pub timing: DriverTiming,
    pub replay: ReplayStats,
    pub diagnostics: Vec<IndexDiagnostic>,
    pub publication: Option<PublishedArchive>,
}

struct Context<'a> {
    request: &'a BuildRequest<'a>,
    project: Option<&'a Project>,
    mxcsr: bool,
    start: Instant,
}

/// Admit the project and snapshot workspace premises before any lifting.
pub fn build(request: &BuildRequest<'_>) -> Result<IndexBuildResult, String> {
    let start = Instant::now();
    match request.source {
        IndexSource::Image { image, .. } => {
            if image.is_patched() {
                return Err(
                    "a persistent index requires a base image, not a patch revision".into(),
                );
            }
            run(
                request,
                Identity::image(image),
                image.target(),
                start,
                |ctx| match image.bytes() {
                    ImageBytes::Elf(_) | ImageBytes::Pe(_) => executable::build(ctx, image),
                    ImageBytes::Gba { rom, symbols } => {
                        cartridge::gba(ctx, image, rom, symbols.as_deref())
                    }
                    ImageBytes::N64(rom) => cartridge::n64(ctx, image, rom),
                },
            )
        }
        IndexSource::Fixture(mode) => mode.visit(|fixture| {
            let (identity, boot) = fixture_binding(&fixture, request.options)?;
            run(request, identity, fixture.target, start, |ctx| {
                cartridge::fixture(ctx, &fixture, boot)
            })
        }),
    }
}

/// Bind project coordinates using the same linked-image view as the decoder.
/// A project may later narrow the admitted immutable spans, never widen them.
fn fixture_binding<'a>(
    fixture: &'a ir_image::fixture::Fixture<'_>,
    options: &IndexBuildOptions,
) -> Result<(Identity<'a>, Option<BootView<'a>>), String> {
    let boot = (fixture.target == MachineTarget::MIPS_O32)
        .then(|| BootView::linked_fixture(fixture.readonly[0].1, None, options))
        .transpose()?;
    let placement = boot.as_ref().map_or(ImagePlacement::Unmapped, |view| view.placement);
    Ok((Identity::target(&fixture.digest, fixture.target, placement), boot))
}

fn run(
    request: &BuildRequest<'_>,
    identity: Identity<'_>,
    target: MachineTarget,
    start: Instant,
    analyze: impl FnOnce(&Context<'_>) -> Result<IndexBuildResult, String>,
) -> Result<IndexBuildResult, String> {
    let options = request.options;
    let isa = target.profile().isa();
    let x86 = isa == Isa::X86_64 && matches!(request.source, IndexSource::Image { .. });
    if options.max_functions == Some(0) {
        return Err("max_functions must be positive".into());
    }
    if !x86 {
        for (requested, option) in [
            (options.assume_default_mxcsr, "assume_default_mxcsr"),
            (options.index_exports, "index_exports"),
            (options.import_callbacks, "import_callbacks"),
            (options.observed_vptr_stability, "observed_vptr_stability"),
            (!request.links.is_empty(), "linking"),
        ] {
            if requested {
                return Err(format!(
                    "{option} is only supported on ELF64 and PE32+ index builds"
                ));
            }
        }
    }
    if isa != Isa::MipsO32 {
        if options.assume_aligned_loads {
            return Err("assume_aligned_loads is only supported on N64 index builds".into());
        }
        if !options.n64_immutable_rodata.is_empty()
            || options.n64_immutable_payload
            || options.n64_seed_parameter_tables
        {
            return Err("n64_immutable_rodata and boot memory policies require N64".into());
        }
    }
    if isa != Isa::Gba && options.gba_loads != GbaLoadPolicy::Architectural {
        return Err("gba_loads requires GBA".into());
    }
    let mut project = publish::ProjectInput::load(request.project, identity)?;
    if !x86
        && project
            .data
            .as_ref()
            .is_some_and(|p| !p.linked_libraries.is_empty())
    {
        return Err("project linked libraries require ELF64 or PE32+".into());
    }
    let mut diagnostics = Vec::new();
    if let IndexSource::Image { image, .. } = request.source
        && isa == Isa::MipsO32
    {
        cartridge::restrict_project(image, project.data.as_mut(), &mut diagnostics);
    }
    let output = request
        .output
        .map(|o| publish::Destination::prepare(o, request, &project))
        .transpose()?;
    let mxcsr = options.assume_default_mxcsr
        || x86
            && output
                .as_ref()
                .is_some_and(publish::Destination::default_mxcsr);
    let mut result = analyze(&Context {
        request,
        project: project.data.as_ref(),
        mxcsr,
        start,
    })?;
    result.diagnostics.extend(diagnostics);
    if let Some(output) = output {
        result.publication = Some(output.publish(&result, &project, options.jobs.max(1))?);
    }
    Ok(result)
}

/// Code admitted by the loader, separately from file-to-address mappings.
#[derive(Clone, Copy, Default)]
struct DecodeAdmission<'a> {
    ranges: &'a [ir_analysis::project::CodeRange],
    scopes: &'a [(ir_analysis::Pc, u64, u64)],
    numeric_readonly: Option<&'a [(u64, &'a [u8])]>,
    executable: Option<LoadedExecutable<'a>>,
    guard_dispatch: Option<u64>,
    initial_thunk: Option<ir_index::whole::InitialThunk<'a>>,
}

impl<'a> DecodeAdmission<'a> {
    fn code(
        self,
        project: Option<&Project>,
    ) -> std::borrow::Cow<'a, [ir_analysis::project::CodeRange]> {
        match project.filter(|p| !p.manifest.code.is_empty()) {
            Some(p) => std::borrow::Cow::Owned(p.intersect_code(self.ranges)),
            None => std::borrow::Cow::Borrowed(self.ranges),
        }
    }

    /// Recording the archive's actual inputs does not grant permission to
    /// consume them. In particular an empty concrete view has a real digest
    /// representation but cannot certify indexed register dataflow.
    fn capture(
        self,
        readonly: &[(u64, &[u8])],
        code: &[ir_analysis::project::CodeRange],
    ) -> ir_index::ImageAdmission {
        let admission = ir_index::ImageAdmission::from_scoped_ranges(code, self.scopes, readonly);
        self.numeric_readonly
            .map_or(admission, |spans| admission.with_eval_readonly(spans))
    }
}
pub fn scopes_contain(
    scopes: &[(ir_analysis::Pc, u64, u64)],
    entry: Address,
    target: Address,
) -> bool {
    entry.context == target.context
        && scopes
            .binary_search_by_key(&ir_analysis::Pc::from(entry), |&(pc, _, _)| pc)
            .is_ok_and(|i| {
                let (_, lo, hi) = scopes[i];
                lo <= target.pc && target.pc < hi
            })
}

struct Image<'a> {
    origin: &'a str,
    digest: &'a str,
    placement: ImagePlacement,
    readonly: &'a [(u64, &'a [u8])],
}

struct Input<'a> {
    target: MachineTarget,
    image: Image<'a>,
    decode_admission: DecodeAdmission<'a>,
    roots: BTreeMap<Address, String>,
    entry_coverage: bool,
    verified_entry: &'a (dyn Fn(Address) -> bool + Sync),
    names: &'a BTreeMap<Address, String>,
    objects: Vec<ObjectName>,
    /// The image's own addresses `[start, end)`.
    extent: (u64, u64),
    /// Genuine loader exports; only `--index-exports` requests summary analysis.
    exports: Vec<Export>,
    /// Its imports (`--link`).
    imports: Vec<ImportRef>,
    dispatch_data: &'a [(u64, u64)],
    data_ranges: &'a [(u64, u64)],
    initial_data: &'a [(u64, &'a [u8])],
    leaf_vtables: Option<(whole::LeafVtables<'a>, bool)>,
    rtti_truncated: bool,
    local_tables: Option<ir_analysis::discover::LocalTables<'a>>,
}

type Lift<'a> = dyn Fn(Address, Address) -> Result<Option<Lifted>, String> + Sync + 'a;

fn analyze(
    ctx: &Context<'_>,
    input: Input<'_>,
    lift: &Lift<'_>,
) -> Result<IndexBuildResult, String> {
    let request = ctx.request;
    let options = request.options;
    let project = ctx.project;
    let concurrent = !matches!(request.source, IndexSource::Image { image, .. } if matches!(image.bytes(), ImageBytes::Gba { symbols: None, .. }));
    let Input {
        target,
        image,
        decode_admission,
        mut roots,
        entry_coverage,
        verified_entry,
        names,
        mut objects,
        extent,
        exports,
        imports,
        dispatch_data,
        data_ranges,
        initial_data,
        leaf_vtables,
        rtti_truncated,
        local_tables,
    } = input;

    let abi = target.abi();
    let isa_kind = target.profile().isa();
    let is_boot = isa_kind == Isa::MipsO32;
    let sha1 = image.digest;
    let (isa, abi_name) = target.identity();
    let layout_loader = leaf_vtables.map(|(loader, _)| loader);
    let leaf_vtables = leaf_vtables.and_then(|(loader, discover)| discover.then_some(loader));
    let binding = Identity::target(sha1, target, image.placement).bind(project)?;
    let frame = binding.frame(options.frame);
    let clipped = binding.readonly(image.readonly);
    let readonly = clipped.as_ref();
    if let Some(p) = project {
        roots.extend(p.entries.iter().map(|(&at, name)| (at, name.clone())));
    }
    if roots.is_empty() {
        return Err("no admitted function roots for index; select an executable entry or supply a matching project with code entries".into());
    }

    let mut limits = Limits {
        max_functions: options.max_functions.unwrap_or(usize::MAX),
        ..Limits::default()
    };
    if is_boot && readonly.is_empty() {
        limits.max_indirect_targets = 32;
    }
    let one = Limits {
        max_functions: 1,
        ..limits
    };

    let mut contracts = if is_boot {
        let origin = image.origin;
        let seed_parameter_tables = options.n64_seed_parameter_tables;
        let frame_name = match frame {
            FrameContract::AbiPrivateLocals => "abi-private-locals",
            FrameContract::StrictFlatMemory => "strict-flat-memory",
        };
        let mut contracts = vec![
            "normal".to_owned(),
            frame_name.to_owned(),
            origin.to_owned(),
            ir_index::CALL_FACT_SCOPE.to_owned(),
        ];
        if matches!(request.source,IndexSource::Image{..}){contracts.push("reachable_mapped_boot_only_no_rom_scan".to_owned());}
        if let Some(project) = project {
            contracts.extend(
                project
                    .manifest
                    .contracts
                    .iter()
                    .map(|name| format!("project:{name}")),
            );
        }
        if seed_parameter_tables {
            contracts.push("parameter_table_candidate_roots".to_owned());
        }

        contracts
    } else {
        let mut contracts=vec![image.origin.to_owned(),format!("frame={frame:?}; memory=Normal; discovery machine-return recognition is ABI-conditional"),
        "tail calls: a constant transfer to another root or to an address the decoder refuses, with the entry stack pointer and return address in place (the same frame contract), is a call whose continuation returns".into(),
        "canonical L1 outside explicitly listed body replacements; no egglog packs, entry-SP specialization or private-stack promotion; indirect closure only where statically established".into(),
        ir_index::CALL_FACT_SCOPE.into()];
        if rtti_truncated {
            contracts.push(whole::rtti::TRUNCATED_NOTE.into());
        }
        if leaf_vtables.is_some() {
            contracts.push("PE leaf-vtable rows: bounded Win64 bodies at receiver-corroborated relocated entries; structural roots are analyzed separately and receiver matches are not exhaustive".into());
        }
        if options.import_callbacks {
            contracts.push(whole::registrations::CONTRACT.into());
        }
        if options.observed_vptr_stability {
            contracts.push(ir_index::InstalledLoad::PREMISE.into());
        }
        if options.sat_indirect {
            contracts.push("sat_local: bounded exhaustive SAT projection of unresolved local transfers; targets may overapproximate execution".into());
        }
        if let Some(p) = project {
            contracts.extend(
                p.manifest
                    .contracts
                    .iter()
                    .map(|c| format!("project declaration: {c}")),
            );
        }

        contracts
    };
    let mut build = BuildSettings {
        jobs: options.jobs.max(1),
        sample_memory: options.sample_memory || request.output.is_some_and(|o| o.profile.is_some()),
        private_stack_values: options.private_stack_values,
    }
    .build_options(frame, &mut contracts)?;
    (build.unrestricted_catalog, build.all_image_roots) =
        root_coverage(isa_kind, entry_coverage, options, project, rtti_truncated);
    let declared = ir_index::driver::declared_bodies(
        project,
        abi,
        &|reg| target.bank().register(reg).map(|r| r.width),
        &mut contracts,
    )?;
    let allocators = ir_index::driver::declared_allocators(project);

    let combined;
    let links = if let Some(p) = project.filter(|p| !p.linked_libraries.is_empty()) {
        combined = request
            .links
            .iter()
            .chain(&p.linked_libraries)
            .cloned()
            .collect::<Vec<_>>();
        combined.as_slice()
    } else {
        request.links
    };
    // The addresses imports are bound to are this image's own too: a value
    // naming one moves, and so is dropped, with the image.
    let low = imports
        .iter()
        .map(|import| import.at.pc)
        .min()
        .unwrap_or(u64::MAX);
    let high = imports
        .iter()
        .map(|import| import.at.pc.saturating_add(1))
        .max()
        .unwrap_or(0);
    let extent = (extent.0.min(low), extent.1.max(high));
    let mut semantic = SemanticContract::new(sha1, isa, abi_name, image.placement);

    let admitted = binding.code(decode_admission.ranges);
    semantic.admission = decode_admission.capture(readonly, &admitted);
    let classified_code = if is_boot {
        if matches!(request.source,IndexSource::Fixture(_))||project.is_some_and(|p| !p.manifest.code.is_empty()) {
            admitted.as_ref()
        } else {
            &[]
        }
    } else {
        decode_admission.ranges
    };
    semantic.code_ranges = classified_code.iter().map(|r| (r.start, r.end)).collect();
    semantic.code_ranges.sort_unstable();
    // ARM and Thumb can admit the same bytes. This union is only for
    // classifying pointer values, not for admitting instruction fetches.
    semantic.code_ranges.dedup_by(|next, prior| {
        if next.0 > prior.1 {
            return false;
        }
        prior.1 = prior.1.max(next.1);
        true
    });

    semantic.memory_regions = if is_boot {
        semantic.boot_rodata = readonly
            .iter()
            .map(|&(start, bytes)| (start, start + bytes.len() as u64))
            .collect();
        if let ImagePlacement::MappedBoot { memory, .. } = image.placement {
            build.boot_memory = (memory != BootMemory::Mutable).then_some(memory);
        }
        vec![ir_index::GlobalRegion {
            start: extent.0,
            end: extent.1,
        }]
    } else if isa_kind == Isa::Gba {
        ir_index::GlobalRegion::gba().to_vec()
    } else {
        data_ranges
            .iter()
            .map(|&(start, end)| ir_index::GlobalRegion { start, end })
            .collect()
    };
    semantic.assumptions = AnalysisAssumptions {
        frame,
        assume_aligned_loads: options.assume_aligned_loads
            || options.gba_loads == GbaLoadPolicy::AssumeAligned,
        assume_default_mxcsr: if ctx.mxcsr {
            MxcsrAssumption::DefaultControlsAtOpSites
        } else {
            MxcsrAssumption::Checked
        },
        private_stack_values: build.private_stack_values,
        seed_parameter_tables: options.n64_seed_parameter_tables,
        sat_indirect: options.sat_indirect,
        leaf_vtables: leaf_vtables.is_some(),
        observed_vptr_stability: options.observed_vptr_stability,
        rtti_catalog_truncated: rtti_truncated,
        ..Default::default()
    };
    semantic.declared = ir_index::driver::declaration_identities(&declared, &allocators);
    semantic.allocators = allocators
        .iter()
        .map(|(&entry, &op)| (entry.into(), op))
        .collect();
    let mut linking = link::link(links, &semantic, extent, &imports, build.jobs)?;
    if declared.is_empty() && linking.libraries.iter().any(|library| library.declared) {
        contracts.push(whole::DECLARED_BODY_CONTRACT.into());
    }
    if !linking.libraries.is_empty() {
        contracts.push(whole::LINKED_LIBRARY_CONTRACT.into());
        contracts.extend(
            linking
                .libraries
                .iter()
                .map(|library| format!("{}{}", whole::LINKED_LIBRARY_PREFIX, library.line())),
        );
        // A window's addresses read as the library's own, from its start.
        objects.extend(linking.libraries.iter().map(|library| ObjectName {
            base: library.placement.window,
            size: library.placement.end - library.placement.start,
            name: library.name.clone(),
            provenance: Some(ir_index::ObjectProvenance::Export),
        }));
    }
    linking.admit_factories(&mut semantic, abi);
    semantic.linked_exports = linking.libraries;
    let mut header = Header {
        semantic_contract: semantic,
        contracts,
    };
    ir_index::driver::header_preflight(&header, project)?;
    let reuse = options.replay.prepare(&header)?;
    build.reusable = reuse.fingerprint.as_deref();
    build.replay_input = reuse.old.as_ref();
    build.declared = (!declared.is_empty()).then_some(&declared);
    build.declared_allocators = (!allocators.is_empty()).then_some(&allocators);
    build.linked = (!linking.imports.is_empty()).then_some(&linking.imports);
    build.linked_sources = Some(&linking.sources);
    build.linked_entries = Some(&linking.entries);
    build.linked_methods = &linking.methods;
    build.linked_tables = Some(&linking.tables);
    let import_bindings = options
        .observed_vptr_stability
        .then(|| imports.iter().map(|i| i.at).collect());
    build.observed_vptr_stability = import_bindings.as_ref();
    let pe_calls = match decode_admission.executable {
        Some(LoadedExecutable::Elf(elf)) => {
            build.elf_imports = Some(&elf.import_words);
            None
        }
        Some(LoadedExecutable::Pe(pe)) if !pe.import_table().is_empty() => {
            Some((pe, ir_passes::ReadOnlyImage::new(readonly)?))
        }
        _ => None,
    };
    let prepared_callbacks = options
        .import_callbacks
        .then(|| -> Result<_, String> {
            let max_roots = if options.max_functions.is_some() {
                limits
                    .max_functions
                    .min(whole::registrations::MAX_CALLBACK_ROOTS)
            } else {
                whole::registrations::MAX_CALLBACK_ROOTS
            };

            let IndexSource::Image { image, source } = request.source else {
                unreachable!("checked executable")
            };
            let mut linked_overrides = linking.linked_overrides.clone();
            linked_overrides.extend(linking.imports.keys().copied());
            linked_overrides.extend(linking.entries.keys().copied());
            linked_overrides.extend(linking.sources.keys().copied());

            discovery::prepare_import_callbacks(
                image,
                source,
                readonly,
                &declared,
                &linked_overrides,
                max_roots,
            )
        })
        .transpose()?;
    build.import_callbacks = prepared_callbacks.as_ref().map(|p| &p.replay_input);
    build.guard_dispatch = decode_admission.guard_dispatch;
    build.initial_thunk = decode_admission.initial_thunk;
    build.dispatch_data = dispatch_data;
    build.numeric_readonly = decode_admission.numeric_readonly;
    if let ir_index::ImagePlacement::Pe32Plus { loader, .. } = image.placement {
        build.pe_loader = Some(loader);
    }
    let object_bases: BTreeSet<_> = objects
        .iter()
        .map(|o| o.base)
        .filter(|&addr| {
            // A cartridge ELF can name layout-only offsets. Preserve those names
            // for inspection, but do not use them to promote integers to addresses.
            target.profile().isa() != arch_common::Isa::Gba
                || data_ranges
                    .partition_point(|&(start, _)| start <= addr)
                    .checked_sub(1)
                    .is_some_and(|i| addr < data_ranges[i].1)
        })
        .collect();
    build.object_bases = Some(&object_bases);
    build.data_ranges = data_ranges;
    build.memory_regions = &header.semantic_contract.memory_regions;
    build.initial_data = initial_data;
    build.leaf_vtables = leaf_vtables;
    build.layout_loader = layout_loader;
    let exported_entries = options.index_exports.then(|| {
        exports
            .iter()
            .filter_map(|export| export.entry.map(Address::from))
            .collect()
    });
    build.exports = exported_entries.as_ref();
    let load_us = ctx.start.elapsed().as_micros() as u64;
    let discovery_ctx = discovery::DiscoveryContext {
        abi,
        readonly,
        decode_admission,
        project,
        verified_entry,
        local_tables,
        frame,
        one,
        sat_indirect: options.sat_indirect,
        pe_calls,
        linking_imports: &linking.imports,
        declared: &declared,
        decode_time: AtomicU64::new(0),
        canonical_time: AtomicU64::new(0),
        lift,
    };
    let discover = |root| discovery_ctx.discover_scoped_root(root, None);
    build.discover = concurrent.then_some(whole::Discoverer(&discover));

    let in_code = |at| cartridge::code_end(&admitted, at).is_some();
    let seeds = options
        .n64_seed_parameter_tables
        .then_some(&in_code as &dyn Fn(Address) -> bool);
    let (mut functions, mut profile, mut products) =
        whole::build_products(&roots, abi, readonly, limits, build, seeds, &discover)?;
    let mut diagnostics = Vec::new();
    if rtti_truncated {
        diagnostics.push(IndexDiagnostic::RttiTruncated);
    }
    for f in &mut functions {
        if let Some(LoadedExecutable::Elf(elf)) = decode_admission.executable {
            f.set_linkage_stub(elf.linkage_stub(f.entry.1));
        }
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.set_name(name);
        }
    }
    let primary_len = functions.len();
    let partition_args = discovery::PartitionArgs {
        limits,
        max_functions_explicit: options.max_functions.is_some(),
        build: &build,
        object_bases: &object_bases,
        initial_data,
        layout_loader,
        concurrent,
    };
    let mut leaf_reuse = None;
    if !products.leaf_vtables.is_empty() {
        leaf_reuse = discovery_ctx.run_leaf_partition(
            &mut functions,
            &mut profile,
            &mut products,
            &partition_args,
            reuse.old.as_ref(),
        )?;
    }
    if let Some(prepared) = &prepared_callbacks {
        let notes = discovery_ctx.run_import_callback_partition(
            prepared,
            &mut functions,
            primary_len,
            &mut profile,
            &partition_args,
        )?;
        if !notes.is_empty() {
            diagnostics.extend(
                notes
                    .iter()
                    .cloned()
                    .map(IndexDiagnostic::CallbackPartition),
            );
            header.contracts.extend(notes);
            ir_index::driver::header_preflight(&header, project)?;
        }
    }
    for f in &mut profile.functions {
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.name.clone_from(name);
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
    let function_aliases = match decode_admission.executable {
        Some(LoadedExecutable::Elf(elf)) => elf
            .function_aliases
            .iter()
            .filter(|(name, at)| elf.exports.get(name) != Some(&Some(at.pc)))
            .map(|(name, at)| (name.clone(), (*at).into()))
            .collect(),
        Some(LoadedExecutable::Pe(_)) | None => Vec::new(),
    };
    let exports = (options.index_exports || !exports.is_empty()).then(|| {
        let mut symbols = exports;
        if options.index_exports {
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
            summaries_included: options.index_exports,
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
            exports
                .iter()
                .flat_map(|exports| exports.tables.iter())
                .map(|table| table.base),
        )
        .chain(
            header
                .semantic_contract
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
    let index = Index {
        header,
        functions,
        objects,
        annotations: ir_index::driver::annotations(project),
        version: 0,
        function_aliases,
        exports,
        linked_dispatch,
        linked_dispatch_entries,
        reuse: reuse.fingerprint.map(|fingerprint| ReuseTable {
            fingerprint,
            schedule: products.schedule,
            evicted: products.evicted,
            evaluations_refused: products.evaluations_refused,
            components: products.components,
            leaf: leaf_reuse,
        }),
    };
    let timing = DriverTiming {
        load_us,
        decode_us: discovery_ctx.decode_time.load(Ordering::Relaxed) / 1000,
        canonical_us: discovery_ctx.canonical_time.load(Ordering::Relaxed) / 1000,
    };

    diagnostics.extend(index.functions.iter().filter_map(|row| {
        row.failure().map(|reason| IndexDiagnostic::FailedFunction {
            entry: row.entry,
            reason: reason.to_owned(),
        })
    }));
    let replay = ReplayStats {
        reused_sccs: profile.reused_sccs,
        reanalyzed_sccs: profile.reanalyzed_sccs,
        misses: profile.reuse_misses,
        fallback: profile.reuse_fallback,
    };
    Ok(IndexBuildResult {
        artifact: index,
        profile,
        timing,
        replay,
        diagnostics,
        publication: None,
    })
}

fn root_coverage(
    isa: Isa,
    entry_coverage: bool,
    options: &IndexBuildOptions,
    project: Option<&Project>,
    rtti_truncated: bool,
) -> (bool, Option<bool>) {
    let unrestricted = isa == Isa::X86_64
        && !rtti_truncated
        && options.roots.is_empty()
        && options.max_functions.is_none()
        && project.is_none_or(|p| p.manifest.code.is_empty() && p.manifest.memory.is_empty());
    (
        unrestricted,
        all_image_roots_allowed(isa, entry_coverage, unrestricted, project),
    )
}

// Structural roots are tentative until the separate leaf pass succeeds.
// Truncate rather than compact: every later slot has a fixed byte offset.
fn reconcile_leaves<'a>(
    tables: &mut Vec<DispatchTable>,
    flows: impl Iterator<Item = &'a mut ir_analysis::codeptr::flow::ExportFlow>,
    admitted: impl Fn(ir_analysis::Pc) -> bool,
) {
    tables.retain_mut(|table| {
        if let Some(i) = table.targets.iter().position(|&pc| !admitted(pc)) {
            table.targets.truncate(i);
        }
        !table.targets.is_empty()
    });
    for flow in flows {
        flow.stamps.retain(|stamp| {
            tables
                .binary_search_by_key(&stamp.table, |t| t.base)
                .is_ok()
        });
        if flow.stamps.is_empty() {
            flow.installed = None;
        }
        flow.sync_preserved_slots();
    }
}

#[test]
fn linked_fixture_identity_matches_the_published_boot_contract() -> Result<(), String> {
    let options = IndexBuildOptions::default();
    let request = BuildRequest {
        source: IndexSource::Fixture(EmbeddedFixture::N64),
        origin_sources: &[],
        options: &options,
        links: &[],
        project: None,
        output: None,
    };
    let mut contract = build(&request)?.artifact.header.semantic_contract;
    EmbeddedFixture::N64.visit(|fixture| {
        let (identity, _) = fixture_binding(&fixture, &options)?;
        let mxcsr = contract.assumptions.assume_default_mxcsr;
        identity.check_executable(&contract, mxcsr)?;
        let ImagePlacement::MappedBoot { memory, .. } = &mut contract.placement else {
            panic!("the linked image must have mapped boot coordinates")
        };
        assert!(matches!(memory, BootMemory::ImmutableRanges { .. }));
        *memory = BootMemory::Mutable;
        assert!(identity.check_executable(&contract, mxcsr).is_err());
        Ok(())
    })
}

#[test]
fn failed_leaf_truncates_slots_and_invalidates_empty_stamps() {
    use ir_analysis::{
        Pc,
        codeptr::flow::{ExportFlow, Stamp},
    };
    let (first, failed, later) = (Pc(0, 1), Pc(0, 2), Pc(0, 3));
    let layout = |base, targets| DispatchTable {
        base,
        targets,
        bits: 64,
        big_endian: false,
    };
    let mut tables = vec![
        layout(0x1000, vec![first, failed, later]),
        layout(0x2000, vec![failed, later]),
    ];
    let stamp = |table| Stamp {
        register: 0,
        returned: true,
        offset: 0,
        writer: first,
        store: first,
        table,
        stack_frame: false,
        open_call_preservation: false,
    };
    let mut flow = ExportFlow {
        entry: first,
        stamps: vec![stamp(0x1000), stamp(0x2000)],
        extents: vec![],
        fresh: None,
        installed: None,
    };
    reconcile_leaves(&mut tables, [&mut flow].into_iter(), |pc| pc != failed);
    assert_eq!(tables, [layout(0x1000, vec![first])]);
    assert_eq!(flow.stamps, [stamp(0x1000)]);
}

fn all_image_roots_allowed(
    isa: arch_common::Isa,
    entry_coverage: bool,
    unrestricted_catalog: bool,
    project: Option<&ir_analysis::project::Project>,
) -> Option<bool> {
    if isa == arch_common::Isa::Gba {
        return None;
    }
    let unrestricted_roots = project.is_none_or(|p| {
        p.manifest.code.is_empty()
            && p.manifest.memory.is_empty()
            && p.entries.is_empty()
            && p.targets.is_empty()
            && p.contracts.is_empty()
            && p.linked_libraries.is_empty()
            && p.manifest.contracts.is_empty()
    });
    Some(entry_coverage && unrestricted_catalog && unrestricted_roots)
}

#[test]
fn trap_a_all_image_roots_separates_annotations_from_restrictions() {
    use arch_common::Isa;
    use ir_analysis::project::{CodeRange, Project};
    let dir =
        std::env::temp_dir().join(format!("ir-workbench-root-coverage-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("facts")).expect("facts dir");
    let sha = "a".repeat(40);
    std::fs::write(
        dir.join("manifest.json"),
        serde_json::json!({"version": 1, "sha1": sha, "isa": "x86", "abi": "sysv", "load_base": 0})
            .to_string(),
    )
    .expect("manifest");
    std::fs::write(
        dir.join("facts/annotations.jsonl"),
        serde_json::json!({"type": "global", "base": 0x402000, "name": "g_demo"}).to_string()
            + "\n",
    )
    .expect("annotations");
    let ann_project = Project::load(&dir).expect("load project");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, true, true, None),
        Some(true)
    );
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, true, true, Some(&ann_project)),
        Some(true)
    );
    assert_eq!(
        all_image_roots_allowed(Isa::Gba, true, true, Some(&ann_project)),
        None
    );
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, false, true, Some(&ann_project)),
        Some(false)
    );
    let mut restricted = ann_project.clone();
    restricted.manifest.code.push(CodeRange {
        context: 0,
        start: 0x401000,
        end: 0x401010,
    });
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, true, true, Some(&restricted)),
        Some(false)
    );
    let mut contracted = ann_project.clone();
    contracted
        .manifest
        .contracts
        .push("strict-flat-memory".into());
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, true, true, Some(&contracted)),
        Some(false)
    );
    let mut entry_scoped = ann_project;
    entry_scoped.entries.insert(
        ir_core::provenance::Address {
            context: ir_core::ast::ContextId(0),
            pc: 0x401000,
        },
        "f".into(),
    );
    assert_eq!(
        all_image_roots_allowed(Isa::X86_64, true, true, Some(&entry_scoped)),
        Some(false)
    );
}

#[test]
fn root_coverage_refuses_all_image_roots_when_capped() {
    let coverage = |isa, entry, max_functions| {
        root_coverage(
            isa,
            entry,
            &IndexBuildOptions {
                max_functions,
                ..Default::default()
            },
            None,
            false,
        )
    };
    assert_eq!(coverage(Isa::X86_64, true, None), (true, Some(true)));
    assert_eq!(coverage(Isa::X86_64, true, Some(1)), (false, Some(false)));
    assert_eq!(
        coverage(Isa::X86_64, true, Some(10_000)),
        (false, Some(false))
    );
    assert_eq!(
        root_coverage(
            Isa::X86_64,
            true,
            &IndexBuildOptions {
                roots: vec![Address {
                    context: arch_common::registers::x86::LONG,
                    pc: 0x1000
                }],
                ..Default::default()
            },
            None,
            false
        ),
        (false, Some(false))
    );
    assert_eq!(coverage(Isa::X86_64, false, None), (true, Some(false)));
    assert_eq!(coverage(Isa::Gba, true, None), (false, None));
    assert_eq!(coverage(Isa::MipsO32, true, None), (false, Some(false)));
}
