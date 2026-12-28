use super::arithmetic::DivisionAudit;
use super::*;
use arch_common::registers::mips::MIPS;
use ir_analysis::project::CodeRange;
use ir_image::Placement;
use crate::workspace::Identity;

pub fn index_placement(model: Placement) -> ir_index::ImagePlacement {
    use ir_index::{BootMemory, ElfPlacement, ImagePlacement, PeLoaderModel, PltGotModel, RelroModel};
    match model {
        Placement::Elf {
            load_base,
            pie,
            protected_relro,
        } => ImagePlacement::Elf64 {
            mode: if pie {
                ElfPlacement::PositionIndependent
            } else {
                ElfPlacement::Fixed
            },
            load_base,
            relro: if protected_relro {
                RelroModel::ProtectedFullPages
            } else {
                RelroModel::NotAssumed
            },
            pltgot: PltGotModel::BoundPltMutableResolverSlots,
        },
        Placement::Pe { load_base, .. } => ImagePlacement::Pe32Plus {
            load_base,
            loader: PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
        },
        Placement::Cartridge { load_base } => ImagePlacement::Cartridge { load_base },
        Placement::MappedBoot { entry } => ImagePlacement::MappedBoot {
            entry,
            memory: BootMemory::Mutable,
        },
    }
}
fn executable_admission(
    loaded: LoadedExecutable<'_>,
    project: Option<&Project>,
    spans: &[(u64, &[u8])],
) -> Option<ir_index::ImageAdmission> {
    let (ranges, scopes) = match loaded {
        LoadedExecutable::Elf(image) => (image.decode_ranges(), image.decode_scopes()),
        LoadedExecutable::Pe(image) => (image.decode_ranges(), image.decode_scopes()),
    };
    let clipped = project
        .filter(|p| !p.manifest.code.is_empty())
        .map(|p| p.intersect_code(&ranges));
    let admitted = clipped.as_deref().unwrap_or(&ranges);
    if !loaded.admits_numeric(admitted, spans) {
        return None;
    }
    if loaded.split_readonly() {
        let static_spans = loaded.static_dispatch().into_spans();
        let dispatch = project_spans(project, &static_spans);
        return Some(
            ir_index::ImageAdmission::from_scoped_ranges(admitted, &scopes, &dispatch).with_eval_readonly(spans),
        );
    }
    Some(ir_index::ImageAdmission::from_scoped_ranges(admitted, &scopes, spans))
}
fn project_spans<'s, 'i>(project: Option<&Project>, spans: &'s [(u64, &'i [u8])]) -> Cow<'s, [(u64, &'i [u8])]> {
    if let Some(project) = project.filter(|project| !project.manifest.memory.is_empty()) {
        Cow::Owned(project.readonly(spans))
    } else {
        Cow::Borrowed(spans)
    }
}
pub(super) fn effective_code<'i>(image: &'i AdmittedImage, project: Option<&Project>) -> Cow<'i, [CodeRange]> {
    let ranges = image.executable().ranges();
    match project.filter(|p| !p.manifest.code.is_empty()) {
        Some(p) => Cow::Owned(p.intersect_code(ranges)),
        None => Cow::Borrowed(ranges),
    }
}

pub(super) fn code_end(code: &[CodeRange], addr: Address) -> Option<u64> {
    if addr.context != MIPS || !addr.pc.is_multiple_of(4) {
        return None;
    }
    let word_end = addr.pc.checked_add(4)?;
    let end = code.partition_point(|range| (range.context, range.start) <= (addr.context.0, addr.pc));
    let range = code.get(end.checked_sub(1)?)?;
    (range.context == addr.context.0 && word_end <= range.end).then_some(range.end)
}

#[derive(Debug)]
pub enum PreparationError {
    Message(String),
    Receipt(ir_sat::receipt::Refusal),
}
impl From<String> for PreparationError {
    fn from(s: String) -> Self {
        Self::Message(s)
    }
}
impl From<&str> for PreparationError {
    fn from(s: &str) -> Self {
        Self::Message(s.into())
    }
}
impl From<ir_sat::receipt::Refusal> for PreparationError {
    fn from(e: ir_sat::receipt::Refusal) -> Self {
        Self::Receipt(e)
    }
}
impl std::fmt::Display for PreparationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Message(s) => f.write_str(s),
            Self::Receipt(e) => write!(f, "receipt: {e}"),
        }
    }
}

/// The borrowed image and its concrete, validated immutable bytes stay paired.
/// In particular PE dispatch thunks never enter this numeric projection.
pub struct MachineMemory<'i> {
    image: &'i AdmittedImage,
    project: Option<&'i Project>,
    pub(super) readonly: ReadOnlyImage<'i>,
    cartridge: Option<(ExecutableMap<'i>, BTreeMap<Address, String>)>,
}
impl<'i> MachineMemory<'i> {
    pub fn new(image: &'i AdmittedImage, project: Option<&'i Project>) -> Result<Self, String> {
        let binding = Identity::image(image).bind(project)?;
        let mut spans = image.numeric().into_spans();
        let mut cartridge = None;
        match image.bytes() {
            ImageBytes::Gba { rom, symbols } => {
                if symbols.is_none() {
                    return Err("guest analysis requires a matched cartridge ELF and ROM".into());
                }
                if image.is_patched() {
                    // Base (ROM, ELF) agreement was authenticated before deriving this revision.
                    // Use static_dispatch() (MatchedCartridge ELF-verified sections), NOT numeric()
                    // (which exposes the full foldable ROM).
                    spans = binding.readonly(&image.static_dispatch().into_spans()).into_owned();
                } else {
                    let elf = gba_image::parse_elf(symbols.as_deref().expect("checked matched ELF"))?;
                    let cart = ExecutableRom::new(&elf, rom)?;
                    // Restrict the numeric ROM view to ELF-verified immutable sections.
                    spans = binding.readonly(cart.readonly()).into_owned();
                }
                let ranges = binding.code(image.executable().ranges());
                let windows = ranges.iter().map(|range| {
                    let address = Address { context: ContextId(range.context), pc: range.start };
                    let bytes = gba_image::rom_bytes(rom, range.start, (range.end - range.start) as usize)
                        .expect("intersection of matched ROM ranges");
                    (arch_common::Window { address, bytes }, if address.context == THUMB { 2 } else { 4 })
                });
                let code = ExecutableMap::new(rom, windows)?.with_scopes(image.executable().scopes().to_vec());
                let names = image
                    .symbols()
                    .functions()
                    .iter()
                    .map(|(&at, (name, _))| (at, name.clone()))
                    .collect();
                cartridge = Some((code, names));
            }
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => {
                if let Cow::Owned(restricted) = binding.readonly(&spans) { spans = restricted; }
            }
            ImageBytes::N64(_) => {}
        }
        Ok(Self {
            image,
            project,
            readonly: ReadOnlyImage::from_owned(spans)?,
            cartridge,
        })
    }
    pub fn admission(&self) -> Option<ir_index::ImageAdmission> {
        let spans = self.readonly.ranges();
        match self.image.bytes() {
            ImageBytes::Elf(image) => executable_admission(LoadedExecutable::Elf(image), self.project, spans),
            ImageBytes::Pe(image) => executable_admission(LoadedExecutable::Pe(image), self.project, spans),
            ImageBytes::Gba { .. } => Some(ir_index::ImageAdmission::from_scoped_ranges(
                &effective_code(self.image, self.project),
                self.image.executable().scopes(),
                spans,
            )),
            ImageBytes::N64(_) => Some(ir_index::ImageAdmission::from_ranges(&effective_code(self.image, self.project), spans)),
        }
    }
}

pub struct MachinePreparation<'i, 's> {
    pub(super) memory: &'i MachineMemory<'i>,
    pub entry: Address,
    pub private_stack: bool,
    pub ordinary_ram: bool,
    pub aligned: bool,
    pub mxcsr: bool,
    /// Retain the architectural canonical-address guards for comparison.
    pub include_exceptions: bool,
    pub inline_depth: usize,
    pub observe: CommitPoint,
    pub trampolines: bool,
    pub caller_ranges: bool,
    pub solver: Option<(Limits, &'s SolverBudget)>,
    pub receipts: Option<&'s receipts::Session<'i>>,
}
impl<'i> MachinePreparation<'i, '_> {
    pub(super) fn observation(&self) -> &'static ObservationContract {
        static TERMINATORS: ObservationContract = ObservationContract::observing_terminators(
            ir_core::MemoryContract::Normal, ir_core::observation::HostBus::GenericBus,
        );
        match self.observe {
            CommitPoint::Exit => &ir_passes::CANONICAL,
            CommitPoint::Terminator => &TERMINATORS,
            CommitPoint::Instruction => &ir_analysis::view::INSTRUCTION,
        }
    }

    pub fn new(memory: &'i MachineMemory<'i>, entry: Address) -> Self {
        Self {
            memory,
            entry,
            private_stack: false,
            ordinary_ram: false,
            aligned: false,
            mxcsr: false,
            include_exceptions: false,
            inline_depth: 0,
            observe: CommitPoint::Exit,
            trampolines: false,
            caller_ranges: false,
            solver: None,
            receipts: None,
        }
    }
}

pub fn prepare_machine<'i>(
    image: &'i AdmittedImage,
    request: MachinePreparation<'i, '_>,
) -> Result<MachineSubject<'i>, PreparationError> {
    if !std::ptr::eq(image, request.memory.image) {
        return Err("machine memory belongs to a different admitted image".into());
    }
    prepare(&request, None)
}

pub(super) fn prepare<'i>(
    r: &MachinePreparation<'i, '_>,
    mut audit: Option<&mut DivisionAudit>,
) -> Result<MachineSubject<'i>, PreparationError> {
    let memory = r.memory;
    let image = memory.image;
    let abi = image.abi();
    let entry = r.entry;
    let project = memory.project;
    if r.inline_depth != 0 && (memory.cartridge.is_none() || project.is_some() || r.receipts.is_some()) {
        return Err("inlining requires a cartridge image without a project or summaries".into());
    }
    if r.observe == CommitPoint::Instruction && r.receipts.is_some() {
        return Err("checked applications require original, unexpanded calls".into());
    }
    if r.mxcsr && !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
        return Err("assume_default_mxcsr requires an ELF or PE image".into());
    }
    if r.aligned && !matches!(image.bytes(), ImageBytes::N64(_)) {
        return Err("assume_aligned_loads requires an N64 image".into());
    }
    let (mut body, mut control) = if let Some((code, names)) = &memory.cartridge {
        cartridge::lift_original(code, names, r)?
    } else {
        let mut discovery = match image.bytes() {
            ImageBytes::Gba { .. } => unreachable!("matched cartridge"),
            ImageBytes::N64(n64) => {
                if let Some(p) = project
                    && p.manifest.contracts.iter().any(|c| c == "immutable-boot-ranges")
                {
                    return Err("check --n64 does not model an immutable boot-RAM contract".into());
                }
                let code = effective_code(image, project);
                if code_end(&code, entry).is_none() {
                    return Err("entry outside admitted boot code".into());
                }
                discover_body(r, audit.as_deref_mut(), |_, at| match code_end(&code, at) {
                    Some(end) => n64.decode_with_contract(at, Some(arch_common::StaticVa(end)), r.aligned.into()),
                    None => Ok(None),
                })?
            }
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => {
                let lifter = if r.include_exceptions || r.receipts.is_some() {
                    ir_image::elf::proof_lifter(r.mxcsr)
                } else {
                    ir_image::elf::analysis_lifter(r.mxcsr)
                };
                discover_body(r, audit, |root, at| {
                    decode_x86_with_lifter(image, project, &lifter, root, at)
                })?
            }
        };
        let canonical = discovery.bodies.remove(&entry)
            .filter(|body| body.origin() == ir_analysis::BodyOrigin::Decoded)
            .ok_or("no lifted root function")?;
        let control = ControlInventory::new(
            discovery.reentry_call(entry),
            discovery.take_redirected_calls(entry),
            canonical.admitted_windows().to_vec(),
        );
        let provenance = canonical.shared_provenance();
        let prepared = PreparedFunction::from_body(
            canonical, &memory.readonly, r.private_stack.then_some(abi), r.ordinary_ram,
        )?;
        let digest = image.digest();
        let (label, boot_mapping) = match image.bytes() {
            ImageBytes::N64(n64) => {
                let span = n64.kernel_range();
                (
                    format!("N64 {:#018x} sha1={digest} aligned_loads={}", entry.pc, r.aligned),
                    Some(ir_index::GlobalRegion {
                        start: span.start,
                        end: span.end,
                    }),
                )
            }
            ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::Gba { .. } => {
                let kind = if matches!(image.bytes(), ImageBytes::Elf(_)) {
                    "ELF"
                } else {
                    "PE"
                };
                let name = image.symbols().functions().get(&entry).map_or_else(
                    || Cow::Owned(format!("{:#x}", entry.pc)),
                    |(n, _)| Cow::Borrowed(n.as_str()),
                );
                let note = if r.mxcsr { ir_image::elf::DEFAULT_MXCSR_NOTE } else { "" };
                (
                    format!("x86-64 {kind} {name}@{:#x} sha1={digest}{note}", entry.pc),
                    None,
                )
            }
        };
        (
            SubjectData {
                label,
                entry: Some(entry),
                admission: None,
                placement: index_placement(image.mapping().placement()),
                boot_mapping,
                prepared,
                provenance,
                inlined: vec![],
                retained: vec![],
                calls: None,
                names: None,
                trampolines: BTreeMap::new(),
            },
            control,
        )
    };
    if r.caller_ranges {
        body.admission = memory.admission();
        if body.admission.is_some_and(|a| a.eval_readonly_sha256 != ir_index::ImageAdmission::from_ranges(&[],memory.readonly.ranges()).readonly_sha256) {
            return Err("caller-range assumptions disagree with concrete immutable bytes".into());
        }
    }
    if let Some(session) = r.receipts {
        let mxcsr = if r.mxcsr { ir_index::MxcsrAssumption::DefaultControlsAtOpSites } else { ir_index::MxcsrAssumption::Checked };
        session.bind(image, project, &mut body, &mut control, mxcsr, r.aligned)?;
    }
    let owner = SubjectOwner::new(&body.prepared);
    let is_x86 = matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_));
    let retain_guards = r.include_exceptions || r.receipts.is_some();
    let address_guard_policy = if is_x86 {
        if retain_guards {
            AddressGuardPolicy::Retained
        } else {
            AddressGuardPolicy::AssumeCanonicalMemoryAndControlTargets
        }
    } else {
        AddressGuardPolicy::NotApplicable
    };
    Ok(MachineSubject {
        image,
        observation: r.observation(),
        body,
        control,
        owner,
        premises: if r.mxcsr { vec![Premise::DefaultMxcsr] } else { vec![] },
        aligned: r.aligned,
        mxcsr: r.mxcsr,
        canonical_inputs: is_x86 && !retain_guards,
        address_guard_policy,
    })
}

pub(super) fn decode_x86_with_lifter(
    image: &AdmittedImage,
    project: Option<&Project>,
    lifter: &dyn Lifter,
    root: Address,
    at: Address,
) -> Result<Option<arch_common::Lifted>, String> {
    let restricted = project.filter(|p| !p.manifest.code.is_empty());
    if restricted.is_some_and(|p| !p.admits_code(at, 1)) {
        return Ok(None);
    }
    let unit = ir_image::guard_instruction(
        |len| image.overlaps_unverified_bytes(at.pc, len),
        || match image.bytes() {
            ImageBytes::Elf(elf) => receipts::elf_decode(elf, root, at, lifter),
            ImageBytes::Pe(pe) => pe.decode_scoped(root, at, lifter),
            ImageBytes::N64(_) | ImageBytes::Gba { .. } => unreachable!("x86 image"),
        },
        |_| Err("instruction overlaps unverified loader bytes".into()),
    )?;
    Ok(unit.filter(|u| restricted.is_none_or(|p| p.admits_code(at, u.len as u64))))
}

fn discover_body(
    r: &MachinePreparation<'_, '_>,
    mut audit: Option<&mut DivisionAudit>,
    mut decode: impl FnMut(Address, Address) -> Result<Option<arch_common::Lifted>, String>,
) -> Result<discover::Discovery, String> {
    let limits = cartridge::discovery_limits(true);
    let entry = r.entry;
    let abi = r.memory.image.abi();
    let spans = r.memory.readonly.ranges();
    let check_status = audit.is_some() && matches!(r.memory.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_));
    let annotated = |root, at| {
        let mut unit = decode(root, at)?;
        if root == entry
            && let (Some(divisions), Some(unit)) = (&mut audit, &mut unit)
        {
            divisions.collect(unit, at);
        }
        Ok(unit)
    };
    let discovered = if check_status {
        discover::discover_checked(entry, abi, spans, limits, annotated, r.observation(), crate::eval_status::check_discovered)?
    } else if let (ImageBytes::N64(_), Some(project)) = (r.memory.image.bytes(), r.memory.project) {
        project.discover_with_declared_observed(
            &[entry], abi, spans, limits, annotated, None, &BTreeMap::new(), discover::Tails::REFUSED, r.observation(),
        )?
    } else {
        discover::discover_scoped_observed(
            &[entry], abi, spans, limits, annotated, None, discover::Tails::REFUSED, r.observation(),
        )?
    };
    if let Some(divisions) = audit {
        divisions.retain_phase(entry, abi, spans, limits, &discovered, decode)?;
    }
    Ok(discovered)
}

pub type BootRanges<'i> = Vec<(u64, &'i [u8])>;

/// Verify boot RAM against the current payload, not a caller-supplied slice.
pub fn audit_boot_ranges<'i>(
    admitted: &'i AdmittedImage,
    header: &ir_index::Header,
) -> Result<Option<BootRanges<'i>>, String> {
    let ImageBytes::N64(image) = admitted.bytes() else {
        return Ok(None);
    };
    let c = &header.semantic_contract;
    let payload = image.kernel_range();
    if c.memory_regions
        != [ir_index::GlobalRegion {
            start: payload.start,
            end: payload.end,
        }]
    {
        return Err("index differs from mapped boot payload".into());
    }
    let spans = c
        .boot_rodata
        .iter()
        .map(|&(start, end)| {
            if !payload.contains(&start) {
                return Err("unmapped boot contract");
            }
            Ok((
                start,
                image.payload_slice(start..end).ok_or("boot range exceeds payload")?,
            ))
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let admission = ir_index::ImageAdmission::from_ranges(admitted.executable().ranges(), &spans);
    if admission.readonly_sha256 != c.admission.readonly_sha256
        || admission.eval_readonly_sha256 != c.admission.eval_readonly_sha256
    {
        return Err("boot contract bytes disagree with index admission".into());
    }
    Ok(Some(spans))
}

/// Index-declared immutable boot RAM is available only inside the audit workflow.
/// ```compile_fail
/// use ir_workbench::claim::{AuditMemory, MachinePreparation};
/// fn ordinary(memory: &AuditMemory<'_>, entry: ir_core::provenance::Address) {
///     MachinePreparation::new(memory, entry);
/// }
/// ```
pub struct AuditMemory<'i>(pub(super) MachineMemory<'i>);

impl<'i> MachineMemory<'i> {
    pub fn for_audit(image: &'i AdmittedImage, index: &ir_index::Index) -> Result<AuditMemory<'i>, String> {
        Identity::image(image).check_index(&index.header.semantic_contract)?;
        let mut memory = Self::new(image, None)?;
        if let Some(spans) = audit_boot_ranges(image, &index.header)? {
            memory.readonly = ReadOnlyImage::from_owned(spans)?;
        }
        Ok(AuditMemory(memory))
    }
}
impl AuditMemory<'_> {
    pub fn audit_admission<'a>(&self, index: &'a ir_index::Index) -> ir_index::NumericAdmission<'a> {
        let placement = if matches!(self.0.image.bytes(), ImageBytes::N64(_)) {
            index.header.semantic_contract.placement
        } else {
            index_placement(self.0.image.mapping().placement())
        };
        ir_index::AdmissionCapabilities::numeric(index, placement, false, ir_index::MxcsrAssumption::Checked, || {
            self.0.admission()
                .ok_or(ir_index::NumericRejection::MissingConcreteEvidence)
        })
    }
}
