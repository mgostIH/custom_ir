//! One admitted-image analysis pipeline. Text, structured reports and live ASTs
//! share the very same decode scopes, contracts and prepared module.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
};

use self::{InspectionFormat as Format, InspectionOptions as Options, InspectionView as View};
use super::{dossier, prune, report, slice, specialize, target};
use crate::eval::{Guest, cartridge_elf};
use arch_common::MachineTarget;
use arch_common::{Abi, Lifted};
use ir_analysis::discover::{Limits, LocalTables};
use ir_analysis::{
    discover::discover_scoped, frame::FrameContract, project::Project, view::IrView,
    view::prepare_module,
};
use ir_core::{ast::Function, provenance::Address};
use ir_image::LoadedExecutable;
use ir_image::{AdmittedImage, ImageBytes, fixture::EmbeddedFixture};
use ir_index::overlay::Overlay;
use ir_passes::MemoryContract;
use ir_report::{
    brief::CalleeIndex,
    dossier::{Image, Input, Supplements},
};
use ir_report::{
    dossier::ImageMapping,
    pseudo::{DecompFunc, TracePresentation},
};
use ir_sat::resolve::PathSatResolver;
use ir_workbench::index_build::{PeDecoder, scopes_contain};
use ir_workbench::workspace::Identity;
use std::cell::OnceCell;
mod executable;
use executable::Kind;
mod cartridge;
#[cfg(feature = "gba-replay")]
mod hybrid;
#[cfg(feature = "gba-replay")]
pub use hybrid::inspect_captures;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InspectionFormat {
    #[default]
    Text,
    Brief,
    Dossier,
    Ir,
    IrJson,
    Pseudo,
    PseudoJson,
    SliceJson,
}
impl InspectionFormat {
    fn is_pseudo_family(self) -> bool {
        matches!(self, Self::Pseudo | Self::PseudoJson)
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum InspectionView {
    #[default]
    Canonical,
    Guided,
    Clean {
        private_stack: bool,
    },
}
#[derive(Clone, Copy, Default)]
pub struct InspectionResources<'a> {
    pub index: Option<&'a CalleeIndex>,
    pub project: Option<&'a Project>,
    pub overlay: Option<&'a Overlay>,
    pub trace: Option<TracePresentation<'a>>,
    pub receipts: Option<&'a ir_workbench::claim::receipts::Session<'a>>,
}

#[derive(Default)]
pub struct InspectionOptions<'a> {
    pub format: InspectionFormat,
    pub view: InspectionView,
    pub limits: Limits,
    pub pseudo_strict: bool,
    pub smt_prune: bool,
    pub assume_default_mxcsr: bool,
    pub assume_aligned_loads: bool,
    /// Treat the N64 kernel payload copied to RAM at boot as immutable. This
    /// never covers IPL3, an unmapped ROM tail, or bytes excluded by a project.
    pub n64_immutable_payload: bool,
    pub root_only: bool,
    pub verbose: bool,
    pub slices: Vec<String>,
    pub slice_only: bool,
    pub summary_only: bool,
    pub emit_ir: bool,
    pub direction_slice: Option<slice::Query>,
    pub specialize: Option<specialize::Query>,
    pub window_radius: Option<usize>,
    pub window_limit: Option<usize>,
    pub window_blocks: Option<BTreeSet<usize>>,
    pub around_pc: Option<ir_index::overlay::PcSelector>,
    pub resources: InspectionResources<'a>,
}
impl Options<'_> {
    fn directional_or_specialized(&self) -> bool {
        self.direction_slice.is_some() || self.specialize.is_some()
    }
    fn validate(&self) -> Result<(), String> {
        if self.pseudo_strict
            && (self.smt_prune
                || matches!(
                    self.view,
                    View::Clean {
                        private_stack: true
                    }
                ))
        {
            return Err("strict L1 cannot suppress sites by SMT or promote stack slots".into());
        }
        if self.smt_prune && !self.format.is_pseudo_family() {
            return Err("SMT pruning requires pseudo output".into());
        }
        if self.direction_slice.is_some() && self.specialize.is_some() {
            return Err("choose slicing or specialization, not both".into());
        }
        if self.format == Format::SliceJson && self.direction_slice.is_none() {
            return Err("slice JSON requires a directional query".into());
        }
        if self.specialize.is_some()
            && (!matches!(
                self.format,
                Format::Text | Format::Ir | Format::IrJson | Format::Pseudo
            ) || self.view != View::Canonical)
        {
            return Err("specialization requires canonical IR, IR JSON or pseudo output".into());
        }
        if self.direction_slice.is_some()
            && !matches!(
                self.format,
                Format::Text | Format::SliceJson | Format::Pseudo
            )
        {
            return Err("directional slicing requires text, slice JSON or pseudo output".into());
        }
        if self.directional_or_specialized()
            && (self.resources.receipts.is_some()
                || self.resources.overlay.is_some()
                || self.resources.trace.is_some())
        {
            return Err(
                "slicing and specialization cannot rely on trace, overlay or receipt joins".into(),
            );
        }
        if self.limits.max_functions == 0 || self.limits.max_blocks_per_function == 0 {
            return Err("discovery limits must be positive".into());
        }
        if self.slice_only && (self.slices.is_empty() || self.format != Format::Brief) {
            return Err("slice-only requires a focus and brief output".into());
        }
        let has_window = self.around_pc.is_some()
            || self.window_blocks.is_some()
            || self.window_limit.is_some();
        if self.around_pc.is_some() && self.window_blocks.is_some() {
            return Err("--around-pc and --blocks are mutually exclusive".into());
        }
        if (has_window || self.window_radius.is_some()) && self.format != Format::Pseudo {
            return Err(
                "--around-pc, --blocks, --radius-blocks, and --limit-blocks require --format pseudo"
                    .into(),
            );
        }
        if has_window && self.specialize.is_some() {
            return Err(
                "--around-pc, --blocks, and --limit-blocks cannot be combined with --specialize"
                    .into(),
            );
        }
        if (self.around_pc.is_some() || self.window_blocks.is_some())
            && self.direction_slice.is_some()
        {
            return Err(
                "--around-pc and --blocks cannot be combined with directional slicing".into(),
            );
        }
        if self.window_radius.is_some()
            && self.around_pc.is_none()
            && self.direction_slice.is_none()
        {
            return Err("--radius-blocks requires --around-pc or directional slicing".into());
        }
        if self.resources.index.is_some()
            && self.format != Format::Brief
            && self.format != Format::IrJson
            && !self.format.is_pseudo_family()
            && !self.directional_or_specialized()
        {
            return Err("indexed inspection requires brief, ir-json, or pseudo output".into());
        }
        Ok(())
    }
}

/// Bind an archive to the exact program digest, placement, ABI and FP contract.
pub fn read_index(
    image: &AdmittedImage,
    path: &std::path::Path,
    options: &InspectionOptions<'_>,
) -> Result<CalleeIndex, String> {
    let target = image.target();
    let (isa, abi) = target.identity();
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let index = CalleeIndex::read(std::io::BufReader::new(file), image.digest(), isa, abi)?;
    check_index(image, &index, options)?;
    Ok(index)
}
fn check_receipts(
    image: &AdmittedImage,
    receipts: &ir_workbench::claim::receipts::Session<'_>,
    options: &Options<'_>,
) -> Result<(), String> {
    receipts
        .check_binding(
            image,
            options.resources.project,
            options.assume_default_mxcsr,
            FrameContract::AbiPrivateLocals,
        )
        .map_err(|e| e.to_string())
}

fn check_index(
    image: &AdmittedImage,
    index: &CalleeIndex,
    options: &Options<'_>,
) -> Result<(), String> {
    let identity = Identity::image(image);
    if matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
        identity.check_executable(
            index.contract(),
            executable::mxcsr(options.assume_default_mxcsr),
        )?;
    } else {
        identity.check_index(index.contract())?;
        if let ImageBytes::N64(boot) = image.bytes() {
            crate::index::check_n64_index_contracts(
                index.contract().placement,
                BootView::new(boot, options)?.placement,
            )
            .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

struct BootView<'a> {
    origin: std::borrow::Cow<'static, str>,
    placement: ir_index::ImagePlacement,
    readonly: ir_workbench::index_build::BootSpans<'a>,
}

impl<'a> BootView<'a> {
    fn new(boot: &'a ir_image::n64::Image, options: &Options<'_>) -> Result<Self, String> {
        use ir_index::BootMemory;
        use std::fmt::Write as _;
        let project = options.resources.project;
        let payload = (boot.entry.pc, boot.payload());
        let declared = ir_workbench::index_build::n64_boot_subranges(project, Some(boot))?;
        let readonly=match (options.n64_immutable_payload,declared) {
            (true,Some(_))=>return Err("immutable boot payload conflicts with the project's immutable-boot-ranges contract".into()),
            (true,None)=>project.filter(|p|!p.manifest.memory.is_empty())
                .map_or_else(||vec![payload],|p|p.readonly(&[payload])),
            (false,ranges)=>ranges.unwrap_or_default(),
        };
        let (origin, memory) = if readonly.is_empty() {
            (
                "n64_rom_normalized_z64_boot_decode_only".into(),
                BootMemory::Mutable,
            )
        } else if options.n64_immutable_payload && readonly.as_slice() == [payload] {
            (
                "immutable_boot_payload".into(),
                BootMemory::ImmutablePayload,
            )
        } else {
            // The archive identifies an immutable subset by guest geometry;
            // it is never interchangeable with the whole payload opt-in.
            let mut key = String::from("immutable_boot_ranges:");
            let mut geometry = Vec::with_capacity(readonly.len() * 16);
            for &(start, bytes) in &readonly {
                let len = bytes.len() as u64;
                write!(&mut key, "[{start:#x},{:#x})", start + len).expect("String write");
                geometry.extend_from_slice(&start.to_le_bytes());
                geometry.extend_from_slice(&len.to_le_bytes());
            }
            (
                key.into(),
                BootMemory::ImmutableRanges {
                    ranges_sha1: arch_common::image_sha1(&geometry),
                },
            )
        };
        Ok(Self {
            origin,
            readonly,
            placement: ir_index::ImagePlacement::MappedBoot {
                entry: boot.entry.pc,
                memory,
            },
        })
    }
}

/// Render a selected image root without exposing loader or solver internals.
pub fn inspect_image(
    image: &AdmittedImage,
    entry: Address,
    options: &InspectionOptions<'_>,
) -> Result<String, String> {
    let mut text = Vec::new();
    run(&mut text, image, entry, options, None)?;
    String::from_utf8(text).map_err(|e| e.to_string())
}
/// Build and verify an owned AST once. Zoom and live edits need only this result.
pub fn decompile_image(
    image: &AdmittedImage,
    entry: Address,
    options: &InspectionOptions<'_>,
) -> Result<DecompFunc, String> {
    if !options.format.is_pseudo_family()
        || options.directional_or_specialized()
        || options.around_pc.is_some()
        || options.window_blocks.is_some()
        || options.window_limit.is_some()
    {
        return Err("request an unwindowed pseudo report, then zoom the returned AST".into());
    }
    let result = OnceCell::new();
    run(&mut std::io::sink(), image, entry, options, Some(&result))?;
    result
        .into_inner()
        .ok_or_else(|| "selected root has no verified body".into())
}
/// Inspect one embedded fixture. The manifest supplies both executable windows
/// and immutable data, never inferred from neighboring bytes.
pub fn inspect_fixture(
    fixture: EmbeddedFixture,
    entry: Option<Address>,
    options: &InspectionOptions<'_>,
) -> Result<String, String> {
    options.validate()?;
    if options.assume_default_mxcsr
        || options.n64_immutable_payload
        || (options.assume_aligned_loads && fixture == EmbeddedFixture::X86)
        || options.resources.receipts.is_some()
    {
        return Err("unsupported fixture assumption: MXCSR and receipts require an executable, aligned loads require a GBA fixture".into());
    }
    let mut text = Vec::new();
    let label = match fixture {
        EmbeddedFixture::Arm => "fixture arm",
        EmbeddedFixture::Thumb => "fixture thumb",
        EmbeddedFixture::X86 => "fixture x86",
        EmbeddedFixture::N64 => "fixture n64",
    };
    fixture.visit(|fixture| {
        let roots = entry
            .as_ref()
            .map_or(fixture.roots.as_slice(), std::slice::from_ref);
        let ranges = fixture.decode_ranges();
        let mappings = fixture
            .mappings
            .iter()
            .map(|m| ImageMapping {
                guest: m.guest,
                file_offset: m.file_offset,
                len: m.len,
            })
            .collect::<Vec<_>>();
        let aligned = arch_gba::assume_aligned_loads();
        // The fixture uses a raw target profile, not the cartridge profile.
        let use_aligned = options.assume_aligned_loads;
        let lifter = if use_aligned && fixture.target != MachineTarget::MIPS_O32 {
            &aligned as &dyn arch_common::Lifter
        } else {
            fixture.lifter
        };
        let placement = if fixture.target == MachineTarget::MIPS_O32 {
            ir_workbench::index_build::BootView::linked_fixture(
                fixture.readonly[0].1,
                options.resources.project,
                &ir_workbench::index_build::IndexBuildOptions::default(),
            )?
            .placement
        } else {
            ir_index::ImagePlacement::Unmapped
        };
        let image = Image {
            origin: fixture.origin(),
            digest: Some(&fixture.digest),
            mappings: &mappings,
            readonly: &fixture.readonly,
            placement,
            readonly_contract: Default::default(),
        };
        if let Some(idx) = options.resources.index {
            Identity::target(&fixture.digest, fixture.target, image.placement)
                .check_index(idx.contract())?;
            if fixture.target == MachineTarget::MIPS_O32 {
                crate::index::check_n64_index_contracts(idx.contract().placement, image.placement)
                    .map_err(|e| e.to_string())?;
            }
        }
        if let Some(overlay) = options.resources.overlay {
            Identity::target(&fixture.digest, fixture.target, image.placement)
                .check_overlay(overlay)?;
        }
        if let Some(trace) = options.resources.trace {
            Identity::target(&fixture.digest, fixture.target, image.placement)
                .check_trace(trace.trace)?;
        }
        inspect_static(
            &mut text,
            options,
            Inspection {
                label,
                target: fixture.target,
                abi: fixture.target.abi(),
                names: &fixture.names,
                roots,
                image,
                decode_admission: Some(DecodeAdmission::ranges(&ranges)),
                initial_data: &[],
                frame: FrameContract::AbiPrivateLocals,
                index: options.resources.index,
                starts: &|at| fixture.roots.contains(&at),
                local_tables: None,
                same_function: None,
                ast: None,
            },
            |_, at| {
                if fixture.target == MachineTarget::MIPS_O32 {
                    ir_image::fixture::n64::decode_with_contract(
                        fixture.readonly[0].1,
                        at,
                        None,
                        ir_image::fixture::n64::Loads::from(use_aligned),
                    )
                } else {
                    fixture.decode(at, lifter)
                }
            },
            true,
            use_aligned,
        )
    })?;
    String::from_utf8(text).map_err(|e| e.to_string())
}
/// Combine the selected fixture IR reports into a single, ordered JSON document.
pub fn inspect_fixture_set(
    fixtures: &[EmbeddedFixture],
    options: &InspectionOptions<'_>,
) -> Result<String, String> {
    if fixtures.is_empty() || options.format != Format::IrJson {
        return Err("select at least one fixture and IR JSON output".into());
    }
    let mut document = format!(
        "{{\"ir_json_version\":{},\"fixtures\":[",
        ir_report::ir_json::VERSION
    );
    for (n, &fixture) in fixtures.iter().enumerate() {
        if n > 0 {
            document.push(',');
        }
        document.push_str(&inspect_fixture(fixture, None, options)?);
    }
    document.push_str("]}\n");
    Ok(document)
}

/// Code admitted by the loader, separately from file-to-address mappings.
#[derive(Clone, Copy, Default)]
struct DecodeAdmission<'a> {
    ranges: &'a [ir_analysis::project::CodeRange],
    scopes: &'a [(ir_analysis::Pc, u64, u64)],
    numeric_readonly: Option<&'a [(u64, &'a [u8])]>,
    executable: Option<LoadedExecutable<'a>>,
}

impl<'a> DecodeAdmission<'a> {
    fn ranges(ranges: &'a [ir_analysis::project::CodeRange]) -> Self {
        Self {
            ranges,
            ..Self::default()
        }
    }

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

    fn register_admission(
        self,
        readonly: &[(u64, &[u8])],
        project: Option<&Project>,
    ) -> Option<ir_index::ImageAdmission> {
        let code = self.code(project);
        if let Some(executable) = self.executable {
            let concrete = if executable.split_readonly() {
                self.numeric_readonly?
            } else {
                readonly
            };
            if !executable.admits_numeric(&code, concrete) {
                return None;
            }
        }
        Some(self.capture(readonly, &code))
    }
}

#[derive(Clone, Copy)]
struct Inspection<'a> {
    label: &'a str,
    target: MachineTarget,
    abi: &'a Abi<'a>,
    names: &'a BTreeMap<Address, String>,
    roots: &'a [Address],
    image: Image<'a>,
    decode_admission: Option<DecodeAdmission<'a>>,
    initial_data: &'a [(u64, &'a [u8])],
    frame: FrameContract,
    index: Option<&'a CalleeIndex>,
    /// The image's known function entries: a verified constant transfer to one
    /// is a tail call, as in the index (see `discover::discover_scoped`).
    starts: &'a dyn Fn(Address) -> bool,
    local_tables: Option<ir_analysis::discover::LocalTables<'a>>,
    same_function: Option<&'a (dyn Fn(Address, Address) -> bool + Sync)>,
    ast: Option<&'a OnceCell<DecompFunc>>,
}

impl<'a> Inspection<'a> {
    // Keep the dispatch view for matching the snapshot contract. Never
    // substitute its synthetic bindings into the compact listing itself.
    fn report_image(self, options: &Options) -> Image<'a> {
        let mut image = self.image;
        if executable::compact_pseudo(options)
            && let Some(DecodeAdmission {
                numeric_readonly,
                executable: Some(executable),
                ..
            }) = self.decode_admission
        {
            // With identical numeric and dispatch mappings there is no
            // separate subset. Both paths use the final project restriction.
            if let Some(concrete) = numeric_readonly {
                image.readonly = concrete;
            }
            let relro = matches!(executable, LoadedExecutable::Elf(elf) if elf.includes_eval_relro(image.readonly));
            image.readonly_contract = executable::eval_contract(options, relro);
        }
        image
    }
}
#[derive(Default)]
struct Declarations {
    bodies: BTreeMap<Address, Function>,
    contracts: Vec<String>,
    identities: Vec<ir_index::EntryIdentity>,
}

impl Declarations {
    fn new(
        project: Option<&Project>,
        abi: &Abi<'_>,
        target: MachineTarget,
    ) -> Result<Self, String> {
        let mut contracts = Vec::new();
        let bodies = ir_index::driver::declared_bodies(
            project,
            abi,
            &|reg| target.bank().register(reg).map(|r| r.width),
            &mut contracts,
        )?;
        if !bodies.is_empty() {
            // Declarations use IR returns and cannot model a machine stack pop.
            ir_analysis::frame::bare_return(abi)
                .map_err(|error| format!("declared bodies: {error}"))?;
        }
        let identities = ir_index::driver::declaration_identities(
            &bodies,
            &ir_index::driver::declared_allocators(project),
        );
        Ok(Self {
            bodies,
            contracts,
            identities,
        })
    }
}

fn run(
    out: &mut impl Write,
    image: &AdmittedImage,
    entry: Address,
    options: &Options<'_>,
    ast: Option<&OnceCell<DecompFunc>>,
) -> Result<(), String> {
    options.validate()?;
    image
        .target()
        .pc(entry.context, entry.pc)
        .map_err(|e| e.to_string())?;
    let resources = options.resources;
    if let Some(index) = resources.index {
        check_index(image, index, options)?;
    }
    if let Some(receipts) = resources.receipts {
        check_receipts(image, receipts, options)?;
    }
    if let Some(overlay) = resources.overlay {
        Identity::image(image).check_overlay(overlay)?;
    }
    if let Some(trace) = resources.trace {
        if image.is_patched() {
            return Err("base-image trace cannot be attached to a patched revision".into());
        }
        Identity::image(image).check_trace(trace.trace)?;
    }
    let placement = ir_workbench::claim::index_placement(image.mapping().placement());
    let mxcsr = options.assume_default_mxcsr;
    let aligned = options.assume_aligned_loads;
    let x86 = matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_));
    if options.n64_immutable_payload
        && (!matches!(image.bytes(), ImageBytes::N64(_)) || image.is_patched())
    {
        return Err("immutable boot payload requires an unpatched N64 ROM".into());
    }
    if x86 && aligned {
        return Err("aligned loads require GBA or N64".into());
    }
    if !x86
        && (mxcsr
            || options
                .specialize
                .as_ref()
                .is_some_and(|s| s.include_initial_data)
            || options.specialize.as_ref().is_some_and(|s| s.inline_leaves))
    {
        return Err("assume_default_mxcsr, inline_leaves and specialization include_initial_data require ELF or PE".into());
    }
    let origin = match image.bytes() {
        ImageBytes::Elf(image) if options.specialize.is_some() => Some(
            executable::specialization_origin(Kind::Elf, image.base, mxcsr),
        ),
        ImageBytes::Pe(image) if options.specialize.is_some() => Some(
            executable::specialization_origin(Kind::Pe, image.base(), mxcsr),
        ),
        ImageBytes::Elf(image) => Some(image.origin(mxcsr)),
        ImageBytes::Pe(image) => Some(image.origin(mxcsr)),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
    };
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let roots = [entry];
    let digest = Some(image.digest());
    let admitted = image;
    let frame = FrameContract::AbiPrivateLocals;
    match image.bytes() {
        ImageBytes::Elf(image) => {
            if image.code_end(entry.pc).is_none() {
                return Err(format!(
                    "entry {:#x} is outside executable code; use a loaded guest address, not a file offset",
                    entry.pc
                ));
            }
            let scoped = executable::compact_pseudo(options) && resources.index.is_some();
            let loaded = LoadedExecutable::Elf(image);
            let (readonly, readonly_contract) = executable::readonly(loaded, options, scoped);
            let mappings = super::report_mappings(admitted);
            let code = admitted.executable().ranges();
            let scopes = if scoped {
                admitted.executable().scopes()
            } else {
                &[]
            };
            let numeric = if scoped {
                loaded.numeric_subset(resources.project)
            } else {
                None
            };
            let origin = origin.as_deref().expect("ELF origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = if options.format.is_pseudo_family()
                && !options.pseudo_strict
                && resources.receipts.is_some()
            {
                ir_image::elf::proof_lifter(mxcsr)
            } else {
                ir_image::elf::analysis_lifter(mxcsr)
            };
            let initial_data = if options
                .specialize
                .as_ref()
                .is_some_and(|s| s.include_initial_data)
            {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else {
                Vec::new()
            };
            inspect_static(
                out,
                options,
                Inspection {
                    label: &executable::label(Kind::Elf, mxcsr),
                    target: MachineTarget::X86_SYSV,
                    abi: guest.abi,
                    names: &names,
                    roots: &roots,
                    image: Image {
                        origin,
                        digest,
                        placement,
                        mappings: &mappings,
                        readonly: &readonly,
                        readonly_contract,
                    },
                    decode_admission: Some(DecodeAdmission {
                        ranges: code,
                        scopes,
                        numeric_readonly: numeric.as_deref(),
                        executable: Some(loaded),
                    }),
                    initial_data: &initial_data,
                    frame,
                    index: resources.index,
                    starts: &|at| super::elf_start(image, at),
                    local_tables: Some(LocalTables {
                        instruction_starts: &|root| image.local_instruction_starts(root),
                        data_range: &|base, stop| image.table_data_range(base, stop),
                    }),
                    same_function: None,
                    ast,
                },
                executable::elf_listing_decoder(image, &lifter, options, scoped),
                true,
                false,
            )
        }
        ImageBytes::Pe(image) => {
            if image.code_end(entry.pc).is_none() {
                return Err(format!(
                    "entry {:#x} is outside executable code; use a loaded guest address, not a file offset",
                    entry.pc
                ));
            }
            let scoped = executable::compact_pseudo(options) && resources.index.is_some();
            let loaded = LoadedExecutable::Pe(image);
            let (readonly, readonly_contract) = executable::readonly(loaded, options, scoped);
            let numeric = if scoped {
                loaded.numeric_subset(resources.project)
            } else {
                None
            };
            let purpose = executable::pe_decode_purpose(options);
            let mappings = super::report_mappings(admitted);
            let code = admitted.executable().ranges();
            let scopes = admitted.executable().scopes();
            let origin = origin.as_deref().expect("PE origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = ir_image::pe::analysis_lifter(mxcsr);
            let restricted = resources.project.map(|project| project.readonly(&readonly));
            let decoder = PeDecoder::new(
                image,
                restricted.as_deref().unwrap_or(&readonly),
                &lifter,
                resources.project,
            )?;
            let initial_data = if options
                .specialize
                .as_ref()
                .is_some_and(|s| s.include_initial_data)
            {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else {
                Vec::new()
            };
            inspect_static(
                out,
                options,
                Inspection {
                    label: &executable::label(Kind::Pe, mxcsr),
                    target: MachineTarget::X86_WIN64,
                    abi: guest.abi,
                    names: &names,
                    roots: &roots,
                    image: Image {
                        origin,
                        digest,
                        placement,
                        mappings: &mappings,
                        readonly: &readonly,
                        readonly_contract,
                    },
                    decode_admission: Some(DecodeAdmission {
                        ranges: code,
                        scopes,
                        numeric_readonly: numeric.as_deref(),
                        executable: Some(loaded),
                    }),
                    initial_data: &initial_data,
                    frame,
                    index: resources.index,
                    starts: &|at| image.roots.contains(&at),
                    local_tables: None,
                    same_function: None,
                    ast,
                },
                |root, at| decoder.decode(root, at, purpose),
                true,
                false,
            )
        }
        ImageBytes::Gba { rom: bytes, .. } => {
            if !matches!(entry.pc, gba_image::ROM..gba_image::ROM_END)
                || entry.pc - gba_image::ROM >= bytes.len() as u64
            {
                return Err("select an absolute Game Pak address inside the ROM".into());
            }
            let aligned_lifter = arch_gba::assume_aligned_loads();
            let lifter = if aligned {
                &aligned_lifter
            } else {
                guest.lifter
            };
            if let Some(cartridge) = &guest.cartridge {
                let names = cartridge
                    .select(&[], &[entry.pc], Some(entry.context))?
                    .names;
                let catalog = cartridge.function_catalog();
                let mappings = cartridge::cartridge_mappings(cartridge);
                let code = cartridge::cartridge_code(cartridge);
                let scoped = resources.index.is_some() && executable::compact_pseudo(options);
                let map = cartridge::cartridge_map(cartridge, &catalog, scoped)?;
                let fn_scopes = cartridge::cartridge_scopes(&catalog);
                let same_function =
                    |entry: Address, target: Address| scopes_contain(&fn_scopes, entry, target);
                return inspect_static(
                    out,
                    options,
                    Inspection {
                        label: cartridge::QUERY_LABEL,
                        target: MachineTarget::GBA,
                        abi: guest.abi,
                        names: &names,
                        roots: &roots,
                        image: Image {
                            origin: cartridge::QUERY_ORIGIN,
                            digest,
                            placement,
                            mappings: &mappings,
                            readonly: cartridge.readonly(),
                            readonly_contract: Default::default(),
                        },
                        decode_admission: Some(DecodeAdmission {
                            ranges: &code,
                            scopes: map.scopes(),
                            ..Default::default()
                        }),
                        initial_data: &[],
                        frame,
                        index: resources.index,
                        starts: &|at| catalog.contains_key(&at),
                        local_tables: None,
                        same_function: Some(&same_function),
                        ast,
                    },
                    |root, at| map.decode_scoped(root, at, lifter),
                    true,
                    aligned,
                );
            }
            if image.is_patched() && image.identity().matched_symbols() {
                let readonly = image.static_dispatch().into_spans();
                let code = image.executable().ranges();
                let fn_scopes = image.executable().scopes();
                let catalog = image.symbols().functions();
                let mut names = BTreeMap::new();
                for (&addr, (name, _)) in catalog {
                    names.insert(addr, name.clone());
                }
                let mappings = super::report_mappings(admitted);
                let same_function =
                    |entry: Address, target: Address| scopes_contain(fn_scopes, entry, target);
                let _ = lifter;
                return inspect_static(
                    out,
                    options,
                    Inspection {
                        label: cartridge::QUERY_LABEL,
                        target: MachineTarget::GBA,
                        abi: guest.abi,
                        names: &names,
                        roots: &roots,
                        image: Image {
                            origin: cartridge::QUERY_ORIGIN,
                            digest,
                            placement,
                            mappings: &mappings,
                            readonly: &readonly,
                            readonly_contract: Default::default(),
                        },
                        decode_admission: Some(DecodeAdmission {
                            ranges: code,
                            scopes: fn_scopes,
                            ..Default::default()
                        }),
                        initial_data: &[],
                        frame,
                        index: None,
                        starts: &|at| catalog.contains_key(&at),
                        local_tables: None,
                        same_function: Some(&same_function),
                        ast,
                    },
                    |_, at| {
                        let pc = guest.execution_pc(at)?;
                        if aligned && let ImageBytes::Gba { rom, .. } = image.bytes() {
                            let ranges = image.executable().ranges();
                            let past = ranges.partition_point(|r| r.start <= at.pc);
                            let Some(range) = ranges[..past]
                                .last()
                                .filter(|r| at.pc < r.end && r.context == at.context.0)
                            else {
                                return Ok(None);
                            };
                            let slice = &rom[(at.pc - gba_image::ROM) as usize
                                ..(range.end - gba_image::ROM) as usize];
                            return lifter
                                .lift(arch_common::Window {
                                    address: at,
                                    bytes: slice,
                                })
                                .map(Some);
                        }
                        image.decode(pc).map_err(|e| e.to_string())
                    },
                    true,
                    aligned,
                );
            }
            let readonly = ir_image::foldable_rom(bytes);
            let mappings = [ImageMapping {
                guest: Address {
                    context: entry.context,
                    pc: gba_image::ROM,
                },
                file_offset: 0,
                len: bytes.len() as u64,
            }];
            let names = BTreeMap::from([(entry, cartridge::root_name(entry, resources.project))]);
            let mut decoder = cartridge::Decoder::for_root(bytes, entry, resources.project);
            let code = image.executable().ranges();
            inspect_static(
                out,
                options,
                Inspection {
                    label: "raw GBA ROM",
                    target: MachineTarget::GBA,
                    abi: guest.abi,
                    names: &names,
                    roots: &roots,
                    image: Image {
                        origin: cartridge::ORIGIN,
                        digest,
                        placement,
                        mappings: &mappings,
                        readonly: readonly.as_slice(),
                        readonly_contract: Default::default(),
                    },
                    decode_admission: resources
                        .project
                        .filter(|project| !project.manifest.code.is_empty())
                        .is_none()
                        .then(|| DecodeAdmission::ranges(code)),
                    initial_data: &[],
                    frame,
                    index: resources.index,
                    starts: &|at| at == entry,
                    local_tables: None,
                    same_function: None,
                    ast,
                },
                |_, at| decoder.decode(at, lifter),
                false,
                aligned,
            )
        }

        ImageBytes::N64(boot) => {
            let mappings = super::report_mappings(admitted);
            let code = image.executable().ranges();
            let view = BootView::new(boot, options)?;
            let names = resources
                .project
                .map_or_else(BTreeMap::new, |p| p.entries.clone());
            inspect_static(
                out,
                options,
                Inspection {
                    label: "n64",
                    target: image.target(),
                    abi: image.abi(),
                    names: &names,
                    roots: &roots,
                    image: Image {
                        origin: &view.origin,
                        digest,
                        placement: view.placement,
                        mappings: &mappings,
                        readonly: &view.readonly,
                        readonly_contract: Default::default(),
                    },
                    decode_admission: Some(DecodeAdmission::ranges(code)),
                    initial_data: &[],
                    frame,
                    index: resources.index,
                    starts: &|_| false,
                    local_tables: None,
                    same_function: None,
                    ast,
                },
                |_, at| {
                    let Some(range) = code
                        .iter()
                        .find(|r| r.context == at.context.0 && r.start <= at.pc && at.pc < r.end)
                    else {
                        return Ok(None);
                    };
                    boot.decode_with_contract(at, Some(range.end), aligned)
                },
                false,
                aligned,
            )
        }
    }
}
fn inspect_static(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolve_indirect: bool,
    aligned: bool,
) -> Result<(), String> {
    // ELF process entry is 16-byte aligned, whereas a normal call pushes
    // eight bytes first. A shared analysis of both can assume only mod 8.
    let entry_abi;
    let module = if let Some(LoadedExecutable::Elf(elf)) =
        module.decode_admission.and_then(|a| a.executable)
        && module.roots.contains(&elf.entry)
    {
        entry_abi = Abi {
            entry_stack: None,
            ..*module.abi
        };
        Inspection {
            abi: &entry_abi,
            ..module
        }
    } else {
        module
    };
    let Inspection {
        target,
        abi,
        roots,
        image,
        frame,
        starts,
        local_tables,
        same_function,
        ..
    } = module;
    if options.directional_or_specialized() && roots.len() != 1 {
        return Err(format!(
            "directional slicing and specialization require exactly one root; selected {}. Choose one --symbol or --entry",
            roots.len()
        ));
    }
    let restricted;
    let mut image = image;
    let mut frame = frame;
    let project = options.resources.project;
    if let Some(project) = project {
        let binding = Identity::target(
            image.digest.ok_or("project requires image identity")?,
            target,
            image.placement,
        )
        .bind(Some(project))?;
        restricted = binding.readonly(image.readonly);
        if options
            .specialize
            .as_ref()
            .is_some_and(|s| s.include_initial_data)
            && project
                .manifest
                .memory
                .iter()
                .filter(|range| range.kind == ir_analysis::project::MemoryKind::Mmio)
                .any(|range| {
                    module.initial_data.iter().any(|&(base, bytes)| {
                        base < range.end && range.start < base.saturating_add(bytes.len() as u64)
                    })
                })
        {
            return Err("--include-initial-data overlaps project MMIO; those bytes cannot be assumed ordinary RAM".into());
        }
        image.readonly = &restricted;
        frame = binding.frame(frame);
    }
    let mut tails_enabled = true;
    if let Some(query) = &options.direction_slice {
        let mem2reg = matches!(
            options.view,
            View::Clean {
                private_stack: true
            }
        );
        frame = query.frame(frame, project, mem2reg);
        tails_enabled = slice::generic_reason(
            slice::non_ram(project, target.profile().isa() == arch_common::Isa::Gba),
            frame,
            query.memory(),
        )
        .is_none();
    }
    if options.resources.receipts.is_some() && frame != FrameContract::AbiPrivateLocals {
        return Err("checked guest applications require the ABI-private frame contract".into());
    }
    let declared = &Declarations::new(project, abi, target)?;
    let indexed_roots =
        options.root_only && module.index.is_some() || options.directional_or_specialized();
    let limits = root_limits(options.limits, roots, indexed_roots);
    // Executable specialization follows all locally decodable jumps. A
    // symbol on a switch case does not make that branch a machine call.
    let starts = if options.specialize.is_some() {
        ir_analysis::discover::Tails::REFUSED.starts
    } else {
        starts
    };
    let tails = ir_analysis::discover::Tails {
        starts,
        contract: frame,
        enabled: tails_enabled,
        local_tables,
        numeric_readonly: None,
        same_function,
    };
    let module = Inspection {
        image,
        frame,
        ..module
    };
    let image = module.report_image(options);
    let mut lift = SpecializationLift::new(module, options);
    let observation = lift.observation();
    let mut resolver = PathSatResolver::default();
    let mut discover_decode = |root, at| {
        if indexed_roots && !roots.contains(&root) {
            return Ok(None);
        }
        let mut unit = decode(root, at)?;
        if options.specialize.is_some()
            && let Some(unit) = &mut unit
        {
            lift.prepare(at, unit)?;
        }
        Ok(unit)
    };
    let resolver = resolve_indirect
        .then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver);
    let mut discovered = if let Some(project) = project {
        if options.specialize.is_some() {
            project.discover_with_declared_observed(
                roots,
                abi,
                image.readonly,
                limits,
                &mut discover_decode,
                resolver,
                &declared.bodies,
                tails,
                &observation,
            )?
        } else {
            project.discover_with_declared(
                roots,
                abi,
                image.readonly,
                limits,
                &mut discover_decode,
                resolver,
                &declared.bodies,
                tails,
            )?
        }
    } else if options.specialize.is_some() {
        ir_analysis::discover::discover_scoped_observed(
            roots,
            abi,
            image.readonly,
            limits,
            &mut discover_decode,
            resolver,
            tails,
            &observation,
        )?
    } else {
        discover_scoped(
            roots,
            abi,
            image.readonly,
            limits,
            &mut discover_decode,
            resolver,
            tails,
        )?
    };
    discovered
        .graph
        .diagnostics
        .retain(|d| !lift.status_guard(d));
    report_discovery(
        out,
        options,
        module,
        &discovered,
        declared,
        decode,
        aligned,
        &observation,
    )
}

struct SpecializationLift {
    x86: bool,
    token_widths: Option<Vec<ir_core::ast::Width>>,
    guards: BTreeSet<Address>,
}

impl SpecializationLift {
    fn new(module: Inspection<'_>, options: &Options) -> Self {
        let presentation = options.format.is_pseudo_family()
            && !options.pseudo_strict
            && module.frame == FrameContract::AbiPrivateLocals;
        Self {
            x86: (module.target.profile().isa() == arch_common::Isa::X86_64),
            token_widths: (options.specialize.is_some() && !presentation)
                .then(|| crate::eval::token_widths(module.abi, target::lifter(module.target))),
            guards: BTreeSet::new(),
        }
    }

    fn observation(&self) -> ir_passes::ObservationContract {
        let layout = ir_workbench::eval_status::layout(
            self.x86 && self.token_widths.is_some(),
            self.token_widths.as_deref().unwrap_or(&[]),
        );
        ir_workbench::eval_status::replay(layout)
    }

    fn prepare(&mut self, at: Address, unit: &mut Lifted) -> Result<(), String> {
        if let Some(widths) = &self.token_widths {
            if self.x86 {
                let unsupported = |unit: &Lifted| {
                    unit.function.blocks.iter().any(|b| {
                        matches!(
                            b.term,
                            ir_core::ast::Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                        )
                    })
                };
                let supported = !unsupported(unit);
                crate::eval::prepare_x86(unit)?;
                if supported && unsupported(unit) {
                    self.guards.insert(at);
                }
            }
            crate::eval::preserve_uses(unit, widths)?;
        } else if self.x86 && unit.exits.call_site().is_none() {
            crate::eval::normalize_x86(unit, &ir_passes::CANONICAL)?;
        }
        Ok(())
    }

    // Discovery reports both unimplemented machine instructions and an
    // explicit validity failure as UnsupportedInstruction. Only the latter
    // was introduced here, and remains an executable, sourced trap edge.
    fn status_guard(&self, d: &ir_analysis::discover::Diagnostic) -> bool {
        d.kind == ir_analysis::discover::DiagnosticKind::UnsupportedInstruction
            && d.target.is_none()
            && self.guards.contains(&d.source)
    }
}

fn root_limits(
    mut limits: ir_analysis::discover::Limits,
    roots: &[Address],
    indexed_roots: bool,
) -> ir_analysis::discover::Limits {
    if indexed_roots {
        limits.max_functions = limits.max_functions.min(roots.len());
    }
    limits
}

#[allow(clippy::too_many_arguments)]
fn report_discovery(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    discovered: &ir_analysis::discover::Discovery,
    declared: &Declarations,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    aligned: bool,
    observation: &ir_passes::ObservationContract,
) -> Result<(), String> {
    let Inspection {
        label,
        target,
        abi,
        names,
        roots,
        frame,
        index: callee_index,
        ..
    } = module;
    let image = module.report_image(options);
    let project = options.resources.project;
    let view = match options.view {
        View::Canonical => IrView::Canonical,
        View::Guided => IrView::FactGuided,
        View::Clean { private_stack } => IrView::Clean {
            private_stack,
            packs: project
                .and_then(|p| p.manifest.selected_rule_packs())
                .unwrap_or_else(|| target::rule_packs(target)),
        },
    };
    let mxcsr = executable::mxcsr(options.assume_default_mxcsr);
    let prune_policy = options.smt_prune.then(|| prune::Policy {
        declared: !declared.contracts.is_empty()
            || discovered
                .bodies
                .keys()
                .any(|&entry| discovered.is_declared(entry)),
        mxcsr,
        assume_aligned_loads: aligned,
        n64_immutable_payload: options.n64_immutable_payload,
        assume_canonical_addresses: matches!(target.profile().isa(), arch_common::Isa::X86_64)
            && !(target == MachineTarget::X86_SYSV
                && options.format.is_pseudo_family()
                && !options.pseudo_strict
                && options.resources.receipts.is_some()),
    });
    let mut slice_window: Option<ir_report::pseudo::PseudoWindow> = None;
    let mut slice_memory: Option<MemoryContract> = None;
    if options.directional_or_specialized() {
        let [entry] = *roots else {
            return Err("directional slicing and specialization require exactly one root".into());
        };
        let function = discovered.function(&entry).ok_or_else(|| {
            format!(
                "root {} has no lifted body; check the entry address and executable code ranges",
                ir_analysis::Pc::from(entry)
            )
        })?;
        if let Some(query) = &options.direction_slice {
            let source = discovered
                .source(&entry)
                .ok_or("lifted root has no provenance map")?;
            let selected;
            let (function, source) = if view == IrView::Canonical {
                (function, source)
            } else {
                selected = ir_analysis::view::prepare(function, source, abi, frame, view)?;
                (&selected.0, &selected.1)
            };
            if discovered.is_declared(entry) {
                return Err(
                    "directional slicing requires a lifted L1 body, not a declared replacement"
                        .into(),
                );
            }
            let report = slice::run(
                slice::Body {
                    entry,
                    name: names.get(&entry).unwrap_or(&function.name),
                    function,
                    source,
                    discovery: discovered,
                    lifter: target::lifter(target),
                    abi,
                    view,
                    frame,
                    memory: query.memory(),
                    image_contract: image.origin,
                    aligned_loads: aligned,
                    non_ram: slice::non_ram(
                        project,
                        target.profile().isa() == arch_common::Isa::Gba,
                    ),
                },
                query,
            )?;
            if options.format != Format::Pseudo {
                return report.write(out, options.format == Format::SliceJson);
            }
            slice_memory = Some(query.memory());
            slice_window = Some(report.pseudo_window(options.window_radius, options.window_limit));
        } else {
            if options.specialize.as_ref().is_some_and(|s| s.closed_image) && project.is_some() {
                return Err("--closed-image cannot be combined with --project; omit --closed-image to keep the project assumptions".into());
            }
            let mut leaves = BTreeMap::new();
            let mut resolve = |block, target| {
                use std::collections::btree_map::Entry;
                let Some(source) = discovered
                    .source(&entry)
                    .and_then(|map| map.get(&ir_core::provenance::Site::Term(block)))
                    .and_then(|bundle| bundle.first())
                else {
                    return Ok(None);
                };
                let Some(unit) = decode(entry, source.address)? else {
                    return Ok(None);
                };
                let Some((_, resume)) = unit.exits.call_site() else {
                    return Ok(None);
                };
                let full = leaves.len() >= 16;
                let leaf = match leaves.entry(target) {
                    Entry::Occupied(slot) => slot.into_mut(),
                    Entry::Vacant(_) if full => return Ok(None),
                    Entry::Vacant(slot) => {
                        // No ambient data assumptions in the leaf: transfer uses the
                        // caller's current store facts, not the initial image anew.
                        let limits = ir_analysis::discover::Limits {
                            max_functions: 1,
                            max_blocks_per_function: options.limits.max_blocks_per_function.min(256),
                            max_indirect_targets: 0,
                        };
                        let mut lift = SpecializationLift::new(module, options);
                        let leaf = ir_analysis::discover::discover_scoped_observed(
                            &[target],
                            abi,
                            &[],
                            limits,
                            |root, at| {
                                if root != target {
                                    return Ok(None);
                                }
                                let mut unit = decode(root, at)?;
                                if let Some(unit) = &mut unit {
                                    lift.prepare(at, unit)?;
                                }
                                Ok(unit)
                            },
                            None,
                            ir_analysis::discover::Tails::REFUSED,
                            observation,
                        )?;
                        let mut closed = true;
                        for d in &leaf.graph.diagnostics {
                            // Unverified loader bytes decline this optional callee
                            // leaf so the caller keeps `call` and traps concretely.
                            if matches!(
                                &d.kind,
                                ir_analysis::discover::DiagnosticKind::DecodeFailed(msg)
                                    if msg == super::bytes::UNVERIFIED_LOADER_BYTES
                            ) {
                                closed = false;
                                continue;
                            }
                            if let Some(error) = crate::eval::discovery_error(d) {
                                return Err(error);
                            }
                            closed &= lift.status_guard(d)
                                || matches!(d.kind, ir_analysis::discover::DiagnosticKind::MachineReturn);
                        }
                        slot.insert(leaf.bodies.get(&target).filter(|_| closed).map(|body| {
                            (body.verified().shared_function(), body.shared_provenance())
                        }))
                    }
                };
                Ok(leaf.as_ref().map(|(function, provenance)| ir_passes::specialize::Leaf {
                    function: function.clone(),
                    provenance: provenance.clone(),
                    resume,
                }))
            };
            return specialize::write(
                out,
                options
                    .specialize
                    .as_ref()
                    .ok_or("missing specialization request")?,
                options.format,
                specialize::Context {
                    entry,
                    observation,
                    module: label,
                    image,
                    initial_data: module.initial_data,
                    target: target.identity(),
                    lifter: target::lifter(target),
                    abi,
                    discovery: discovered,
                    names: Some(names),
                    reg_names: &|r| target.bank().name(r),
                    frame,
                    limits: options.limits,
                    aligned_loads: aligned,
                    verbose: options.verbose,
                    assume_default_mxcsr: mxcsr,
                    strict: options.pseudo_strict,
                    prune_policy,
                },
                &mut resolve,
            );
        }
    }
    let pseudo_window = if let Some(window) = slice_window {
        Some(window)
    } else if let Some(sel) = options.around_pc {
        if roots.len() != 1 {
            return Err("--around-pc requires exactly one root".into());
        }
        let site = ir_index::GuestSite::resolve(abi, sel)?;
        let resolved = site.selector();
        Some(ir_report::pseudo::PseudoWindow::AroundPc {
            pc: resolved.pc,
            context: resolved.context.map(ir_core::ast::ContextId),
            radius_blocks: options.window_radius.unwrap_or(2),
            limit_blocks: options.window_limit,
        })
    } else if let Some(blocks) = &options.window_blocks {
        if roots.len() != 1 {
            return Err("--blocks requires exactly one root".into());
        }
        Some(ir_report::pseudo::PseudoWindow::Blocks {
            blocks: blocks.clone(),
            limit_blocks: options.window_limit,
        })
    } else if let Some(limit) = options.window_limit {
        if roots.len() != 1 {
            return Err("--limit-blocks requires exactly one root".into());
        }
        Some(ir_report::pseudo::PseudoWindow::Head {
            limit_blocks: limit,
        })
    } else {
        None
    };
    let mut prepared = prepare_module(discovered, abi, frame, view)?;
    let mut proofs = prune_policy
        .map(|policy| {
            prune::prepare(
                &mut prepared,
                abi,
                view,
                frame,
                image.readonly,
                options.root_only.then_some(roots),
                policy,
            )
        })
        .transpose()?;
    if options.format.is_pseudo_family()
        && !options.pseudo_strict
        && let Some(receipts) = options.resources.receipts
    {
        let mut attached = proofs.take().unwrap_or_default();
        for &entry in roots {
            if let Some(body) = prepared.bodies.get(&entry) {
                let notes = if view == IrView::Canonical && !options.smt_prune {
                    receipts.site_notes_canonical(entry, body, project)
                } else {
                    receipts.site_notes(entry, body)
                };
                if !notes.is_empty() {
                    prune::attach_receipt_annotations(&mut attached, entry, body.id(), notes);
                }
            }
        }
        if !attached.is_empty() {
            proofs = Some(attached);
        }
    }
    let supplements = Supplements {
        names: Some(names),
        project,
        index: callee_index,
        declared_contracts: &declared.contracts,
        assume_default_mxcsr: mxcsr,
        register_admission: callee_index
            .filter(|_| options.format.is_pseudo_family())
            .and(module.decode_admission)
            .and_then(|admission| admission.register_admission(module.image.readonly, project)),
        register_declarations: &declared.identities,
        assume_aligned_loads: aligned,
        ..Default::default()
    };
    if options.format == Format::Ir
        || options.emit_ir && options.format == Format::Text && options.slices.is_empty()
    {
        writeln!(out, "// {label}; view={view:?}; aligned loads={aligned}")
            .map_err(|e| e.to_string())?;
        return functions(out, &prepared, discovered, &supplements);
    }
    let (analysis, types) = match prepared.analyze_for_report(abi, 100_000, frame, image.readonly) {
        Err(reason)
            if options.emit_ir
                && matches!(options.format, Format::Text | Format::Dossier)
                && !options.summary_only
                && options.slices.is_empty() =>
        {
            return without_analysis(
                out,
                &prepared,
                discovered,
                &supplements,
                options.format,
                &reason,
            );
        }
        result => result?,
    };
    let type_notice = (!types.partial_regions.is_empty() || !types.widened_regions.is_empty()
        || !types.reduced_summaries.is_empty() || !types.withheld_summaries.is_empty()).then(|| format!(
        "type-analysis budget: partial types ({} functions in partial regions, {} widened; {} callee summaries reduced, {} withheld). Lifted IR and effects are retained.",
        types.partial_regions.len(), types.widened_regions.len(), types.reduced_summaries.len(), types.withheld_summaries.len(),
    ));
    let supplements = Supplements {
        type_notice: type_notice.as_deref(),
        ..supplements
    };
    emit(
        out,
        options,
        target,
        roots,
        Input {
            module: label,
            isa: target.identity().0,
            abi_name: target.identity().1,
            abi,
            image,
            discovery: discovered,
            view,
            functions: &prepared,
            provenance: &prepared,
            analysis: &analysis,
            memory: slice_memory.unwrap_or(MemoryContract::Normal),
            frame,
            limits: options.limits,
            supplements,
        },
        PseudoExtras {
            proofs: proofs.as_ref(),
            window: pseudo_window.as_ref(),
        },
        module.ast,
    )
}

#[derive(Clone, Copy)]
struct PseudoExtras<'a> {
    proofs: Option<&'a BTreeMap<Address, ir_report::pseudo::FunctionProofs>>,
    window: Option<&'a ir_report::pseudo::PseudoWindow>,
}

fn emit(
    out: &mut impl Write,
    options: &Options,
    target: MachineTarget,
    roots: &[Address],
    input: Input<'_>,
    pseudo: PseudoExtras<'_>,
    ast: Option<&OnceCell<DecompFunc>>,
) -> Result<(), String> {
    let PseudoExtras { proofs, window } = pseudo;
    let supplements = Supplements {
        trace: options.resources.trace,
        hardware: dossier::hardware_map(target),
        reg_names: Some(&|r| target.bank().name(r)),
        emit_ir: options.emit_ir,
        slice_only: options.slice_only,
        summary_only: options.summary_only,
        report_roots: options.root_only.then_some(roots),
        ..input.supplements
    };
    let input = Input {
        supplements,
        ..input
    };
    let mut queried = Vec::new();
    let mut unmatched = Vec::new();
    for seed in &options.slices {
        let requests = ir_report::dossier::query_focus(&input, roots, seed)?;
        if requests.is_empty() {
            unmatched.push(seed);
        }
        queried.extend(requests);
    }
    let input = Input {
        supplements: Supplements {
            focus: &queried,
            ..input.supplements
        },
        ..input
    };

    let overlay = options.resources.overlay;
    if let Some(ast) = ast {
        let entry = *roots.first().ok_or("no selected entry")?;
        let opts = ir_report::pseudo::PseudoOptions {
            strict: options.pseudo_strict,
            verbose: options.verbose,
            proofs,
            ..Default::default()
        };
        let f = ir_report::pseudo::decompile_report(
            &input,
            entry,
            &opts,
            overlay.map(|o| o as &dyn ir_report::pseudo::PresentationOverlay),
        )
        .map_err(|e| e.to_string())?;
        return ast.set(f).map_err(|_| "duplicate selected function".into());
    }
    match options.format {
        Format::Pseudo => write_pseudo(
            out,
            &input,
            ir_report::pseudo::PseudoOptions {
                strict: options.pseudo_strict,
                verbose: options.verbose,
                proofs,
                window,
                window_root: window.and_then(|_| roots.first().copied()),
                ..Default::default()
            },
            overlay,
        )?,
        Format::PseudoJson => write_pseudo_json(
            out,
            &input,
            ir_report::pseudo::PseudoOptions {
                strict: options.pseudo_strict,
                verbose: options.verbose,
                proofs,
                ..Default::default()
            },
            overlay,
        )?,
        Format::IrJson => {
            ir_report::ir_json::write(out, &input).map_err(|error| error.to_string())?
        }
        Format::Dossier => {
            dossier::write(out, input)?;
            for seed in unmatched {
                ir_report::dossier::write_row(
                    out,
                    &serde_json::json!({
                        "kind": "focus_no_match", "seed": seed,
                        "reason": "no_matching_site_in_reported_view",
                    }),
                )
                .map_err(|error| error.to_string())?;
            }
        }
        Format::Brief | Format::Text => {
            if options.format == Format::Brief {
                ir_report::brief::write_with_verbosity(out, &input, options.verbose)
                    .map_err(|error| error.to_string())?;
                if let Some(overlay) = overlay {
                    write_overlay_notes(out, &input, overlay).map_err(|error| error.to_string())?;
                }
            } else {
                report::show_text(out, &input, target)?;
                if options.emit_ir {
                    ir_report::brief::write_all_ir(out, &input)
                        .map_err(|error| error.to_string())?;
                }
                ir_report::brief::write_focus(out, &input).map_err(|error| error.to_string())?;
            }
            for seed in unmatched {
                writeln!(out, "Focus {seed}: no matching site in the reported L1")
                    .map_err(|error| error.to_string())?;
            }
        }
        Format::SliceJson | Format::Ir => {
            unreachable!("analysis-only format handled before ordinary reports")
        }
    }
    Ok(())
}

pub(crate) fn write_pseudo(
    out: &mut impl Write,
    input: &Input<'_>,
    options: ir_report::pseudo::PseudoOptions<'_>,
    overlay: Option<&ir_index::overlay::Overlay>,
) -> Result<(), String> {
    ir_report::pseudo::render_pseudo(
        out,
        input,
        &options,
        overlay.map(|o| o as &dyn ir_report::pseudo::PresentationOverlay),
    )
    .and_then(|()| overlay.map_or(Ok(()), |overlay| write_overlay_notes(out, input, overlay)))
    .map_err(|e| e.to_string())
}

pub(crate) fn write_pseudo_json(
    out: &mut impl Write,
    input: &Input<'_>,
    options: ir_report::pseudo::PseudoOptions<'_>,
    overlay: Option<&ir_index::overlay::Overlay>,
) -> Result<(), String> {
    ir_report::pseudo::render_pseudo_json(
        out,
        input,
        &options,
        overlay.map(|o| o as &dyn ir_report::pseudo::PresentationOverlay),
    )
    .map_err(|e| e.to_string())
}

fn write_overlay_notes(
    out: &mut impl Write,
    input: &Input<'_>,
    overlay: &ir_index::overlay::Overlay,
) -> std::io::Result<()> {
    let mut header = false;
    let mut row = |args: std::fmt::Arguments<'_>| {
        if !std::mem::replace(&mut header, true) {
            writeln!(out, "  // Presentation overlay (not analysis evidence):")?;
        }
        let formatted = format!("{args}");
        for line in formatted.lines() {
            let safe: String = line
                .chars()
                .flat_map(|c| {
                    if c.is_control() {
                        c.escape_default().collect::<Vec<_>>()
                    } else {
                        vec![c]
                    }
                })
                .collect();
            writeln!(out, "  // {safe}")?;
        }
        if formatted.is_empty() {
            writeln!(out, "  // ")?;
        }
        Ok::<(), std::io::Error>(())
    };
    for &entry in input.functions.keys().filter(|entry| {
        input
            .supplements
            .report_roots
            .is_none_or(|roots| roots.contains(entry))
    }) {
        let entry = ir_analysis::Pc::from(entry);
        if let Some(note) = overlay.function(entry) {
            if let Some(name) = &note.name {
                row(format_args!(
                    "{entry} name={} [overlay:{}]",
                    name.value, name.provenance
                ))?;
            }
            if let Some(comment) = &note.comment {
                row(format_args!(
                    "{entry} note={} [overlay:{}]",
                    comment.value, comment.provenance
                ))?;
            }
            if let Some(ret) = &note.return_hint {
                let mut parts = Vec::new();
                if let Some(name) = &ret.value.name {
                    parts.push(format!("name={name}"));
                }
                if let Some(ty) = &ret.value.type_hint {
                    parts.push(format!("type={ty}"));
                }
                if let Some(en) = &ret.value.enum_ref {
                    parts.push(format!("enum={en}"));
                }
                row(format_args!(
                    "{entry} return {} [overlay:{}]",
                    parts.join(" "),
                    ret.provenance
                ))?;
            }
            for (reg, name) in &note.param_names {
                row(format_args!(
                    "  parameter {reg}={} [overlay:{}]",
                    name.value, name.provenance
                ))?;
            }
            for (reg, hint) in &note.param_types {
                row(format_args!(
                    "  parameter {reg} type={} [overlay:{}]",
                    hint.value, hint.provenance
                ))?;
            }
        }
        if !overlay.site_notes.is_empty() {
            for (pc, note) in overlay.sites_for(entry) {
                let mut parts = Vec::new();
                if let Some(comment) = &note.comment {
                    parts.push(format!(
                        "note={} [overlay:{}]",
                        comment.value, comment.provenance
                    ));
                }
                let eval_prov = note
                    .evaluated_provenance
                    .map(|p| format!(" [overlay:{p}]"))
                    .unwrap_or_default();
                if let Some(decoded) = &note.decoded_string {
                    parts.push(format!("decoded={decoded:?}{eval_prov}"));
                }
                if let Some(wide) = &note.decoded_utf16le {
                    parts.push(format!("utf16le={wide:?}{eval_prov}"));
                }
                if let Some(bytes) = &note.evaluated_bytes_hex {
                    parts.push(format!("bytes={bytes}{eval_prov}"));
                }
                if !parts.is_empty() {
                    row(format_args!("{entry}@{pc} {}", parts.join(" ")))?;
                }
            }
        }
    }
    for (addr, global) in &overlay.globals {
        let mut parts = Vec::new();
        if let Some(name) = &global.name {
            parts.push(format!("name={} [overlay:{}]", name.value, name.provenance));
        }
        if let Some(ty) = &global.type_hint {
            parts.push(format!("type={} [overlay:{}]", ty.value, ty.provenance));
        }
        if let Some(comment) = &global.comment {
            parts.push(format!(
                "note={} [overlay:{}]",
                comment.value, comment.provenance
            ));
        }
        if !parts.is_empty() {
            row(format_args!("global {addr} {}", parts.join(" ")))?;
        }
    }
    for (name, def) in &overlay.structs {
        match &def.size {
            Some(size) => row(format_args!(
                "struct {name} size={} [overlay:{}]",
                size.value, size.provenance
            ))?,
            None => row(format_args!("struct {name}"))?,
        }
        for field in &def.fields {
            let mut extra = String::new();
            if let Some(ty) = &field.type_hint {
                extra.push_str(&format!(" type={ty}"));
            }
            if let Some(en) = &field.enum_ref {
                extra.push_str(&format!(" enum={en}"));
            }
            if let Some(comment) = &field.comment {
                extra.push_str(&format!(" note={comment}"));
            }
            row(format_args!(
                "  {:+#x} bv{} {}{} [overlay:{}]",
                field.offset, field.width, field.name, extra, field.provenance
            ))?;
        }
    }
    for (name, def) in &overlay.enums {
        let kind = if def.bitflags { "bitflags" } else { "enum" };
        row(format_args!("{kind} {name} bv{}", def.width))?;
        for (&val, label) in &def.members {
            row(format_args!(
                "  {val:#x} = {} [overlay:{}]",
                label.value, label.provenance
            ))?;
        }
    }
    Ok(())
}

use ir_analysis::view::PreparedModule;
fn without_analysis(
    out: &mut impl Write,
    prepared: &PreparedModule<'_>,
    discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>,
    format: Format,
    reason: &str,
) -> Result<(), String> {
    if format == Format::Dossier {
        let mut row = |v| ir_report::dossier::write_row(out, &v).map_err(|e| e.to_string());
        row(serde_json::json!({
            "kind": "analysis_unavailable",
            "reason": reason,
            "declared_callee_bodies": supplements.declared_contracts,
            "proved_receipt_bodies": [],
        }))?;
        for (at, f) in prepared.bodies.iter().map(|(a, body)| (a, body.function())) {
            row(serde_json::json!({
                "kind": "raw_ir",
                "entry": format!("{:#x}", at.pc),
                "context": at.context.0,
                "ir": f.to_string(),
                "declared_contract_evidence": supplements.declared_evidence(discovery, *at),
                "proved_receipt_sha1": null,
            }))?;
        }
        Ok(())
    } else {
        writeln!(out, "// analysis unavailable: {reason}").map_err(|e| e.to_string())?;
        functions(out, prepared, discovery, supplements)
    }
}

fn functions(
    out: &mut impl Write,
    prepared: &PreparedModule<'_>,
    discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>,
) -> Result<(), String> {
    supplements
        .write_declared_contracts(out, "// Contract: ")
        .map_err(|e| e.to_string())?;
    for d in &discovery.graph.diagnostics {
        writeln!(
            out,
            "// {:?} at {:#x}/ctx{} (owner {:#x})",
            d.kind, d.source.pc, d.source.context.0, d.function.pc
        )
        .map_err(|e| e.to_string())?;
    }
    for (address, body) in prepared.bodies.iter().map(|(a, body)| (a, body.function())) {
        write!(out, "// entry {:#x}/ctx{}", address.pc, address.context.0)
            .map_err(|e| e.to_string())?;
        if let Some(name) = supplements.names.and_then(|m| m.get(address)) {
            write!(out, " {name:?}").map_err(|e| e.to_string())?;
        }
        if let Some(evidence) = supplements.declared_evidence(discovery, *address) {
            write!(out, " declared-contract: {evidence}").map_err(|e| e.to_string())?;
        }
        writeln!(out, "\n{body}").map_err(|e| e.to_string())?;
    }
    Ok(())
}
