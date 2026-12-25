//! Inspection and indexing of ELF64 and PE32+ executables under their loader models.
use ir_image::ImageBytes;
use std::{collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use arch_common::{Lifted, Lifter};
use arch_common::registers::x86::LONG;
use ir_analysis::frame::FrameContract;
use ir_analysis::project::Project;
use ir_core::provenance::Address;
use ir_index::ObjectName;
use ir_passes::ReadOnlyImage;
use ir_report::dossier::{Image, ReadonlyContract};

use super::{Inspection, index::ImportRef, options::Options};
use arch_common::MachineTarget;
use ir_image::{elf, pe};
use ir_image::{LoadedExecutable, ReadonlyPurpose};

#[derive(Clone, Copy)]
pub(crate) enum Kind { Elf, Pe }

impl Kind {
    pub(crate) const fn option(self) -> &'static str {
        match self { Self::Elf => "--elf", Self::Pe => "--pe" }
    }

    pub(crate) const fn name(self) -> &'static str {
        match self { Self::Elf => "ELF", Self::Pe => "PE" }
    }

    pub(crate) const fn target(self) -> MachineTarget {
        match self { Self::Elf => MachineTarget::X86_SYSV, Self::Pe => MachineTarget::X86_WIN64 }
    }
}

pub(crate) fn elf_symbol(image: &elf::Executable, wanted: &str) -> Result<Address, String> {
    find_symbol(wanted, elf_symbols(image))
}

pub(crate) fn pe_symbol(image: &pe::Executable, wanted: &str) -> Result<Address, String> {
    find_symbol(wanted, pe_symbols(image))
}

pub(crate) fn elf_symbols(image: &elf::Executable) -> impl Iterator<Item = (&str, Address)> {
    image.functions.iter().map(|(&at, (name, _))| (name.as_str(), at))
        .chain(image.function_aliases.iter().map(|(name, at)| (name.as_str(), *at)))
}

fn pe_entry(image: &pe::Executable, export: &pe::Export) -> Option<Address> {
    let pe::ExportTarget::Address(pc) = export.target else { return None };
    let entry = Address { context: LONG, pc };
    image.functions.contains_key(&entry).then_some(entry)
}

pub(crate) fn pe_symbols(image: &pe::Executable) -> impl Iterator<Item = (&str, Address)> {
    image.exports.iter().filter_map(|export| Some((export.name.as_deref()?, pe_entry(image, export)?)))
}

/// An exact name, else whole trailing C++ scope components (`Class::method`
/// against mangled names), else a substring. Several functions at one tier are
/// ambiguous and listed.
pub(crate) fn symbol_matches<'a>(wanted: &str, coordinate: Option<ir_index::overlay::PcSelector>,
    symbols: impl Iterator<Item = (&'a str, Address)>,
) -> BTreeMap<Address, BTreeSet<&'a str>> {
    let scoped = ir_index::symbol::query_path(wanted);
    let mut best = 3;
    let mut found = BTreeMap::<Address, BTreeSet<&str>>::new();
    for (name, at) in symbols {
        let tier = if name == wanted {
            0
        } else if scoped.as_ref().is_some_and(|path| ir_index::symbol::matches(name, path)) {
            1
        } else if coordinate.is_none() && name.contains(wanted) {
            2
        } else { continue };
        if tier < best { best = tier; found.clear(); }
        if tier == best { found.entry(at).or_default().insert(name); }
    }
    if let Some(pc) = coordinate {
        found.retain(|at, _| at.pc == pc.pc && pc.context.is_none_or(|context| context == at.context.0));
    }
    found
}

fn find_symbol<'a>(wanted: &str, symbols: impl Iterator<Item = (&'a str, Address)>) -> Result<Address, String> {
    let found = symbol_matches(wanted, None, symbols);
    if found.len() > 1 {
        let candidates: Vec<_> = found.iter().take(12)
            .map(|(at, names)| format!("{} at {:#x}", names.iter().copied().collect::<Vec<_>>().join(" / "), at.pc)).collect();
        let more = found.len().saturating_sub(candidates.len());
        let more = if more == 0 { String::new() } else { format!(" and {more} more") };
        return Err(format!("multiple function symbols match {wanted:?}: {}{more}; give the exact name or select a listed guest address", candidates.join(", ")));
    }
    found.into_keys().next().ok_or_else(|| format!("no function symbol named or containing {wanted:?}; check the ELF function or PE code export name, or select a loaded guest address"))
}

fn select(options: &Options, symbol: impl Fn(&str) -> Result<Address, String>, code_end: impl Fn(u64) -> Option<u64>) -> Result<Vec<Address>, String> {
    let mut roots = Vec::with_capacity(options.symbols.len() + options.entries.len());
    for wanted in &options.symbols {
        roots.push(symbol(wanted)?);
    }
    for entry in &options.entries {
        roots.push(code_entry(entry.code(), &code_end)?);
    }
    roots.dedup();
    Ok(roots)
}

pub(crate) fn code_entry(entry: ir_index::GuestCodePc, code_end: impl Fn(u64) -> Option<u64>) -> Result<Address, String> {
    let pc = entry.address().pc;
    if code_end(pc).is_none() {
        return Err(format!("entry {pc:#x} is outside the executable code; check the image base and use a loaded guest address, not a file offset"));
    }
    Ok(entry.address())
}

pub(crate) fn elf_start(image: &elf::Executable, at: Address) -> bool {
    image.code_end(at.pc).is_some() && (image.functions.contains_key(&at) || at == image.entry
        || (at.context == LONG && (image.constructors.contains(&at.pc) || image.unwind.contains_key(&at.pc))))
}

pub(crate) use ir_workbench::claim::receipts::elf_decode;

pub(crate) fn admitted_elf_decode(
    image: &elf::Executable, root: Address, at: Address, lifter: &dyn Lifter,
) -> Result<Option<Lifted>, String> {
    admitted_decode(|len| image.overlaps_unverified_bytes(at.pc, len), || elf_decode(image, root, at, lifter))
}

// Scoped listings reproduce the index's function windows. Unscoped
// listings retain their usual extent policy but must guard the same bytes.
pub(super) fn elf_listing_decoder<'a>(image: &'a elf::Executable, lifter: &'a dyn Lifter,
    options: &Options, scoped: bool) -> impl Fn(Address, Address) -> Result<Option<Lifted>, String> + 'a {
    let scoped = scoped || options.specialize.enabled();
    let pseudo = options.format.is_pseudo_family();
    move |root, at| {
        if scoped { admitted_elf_decode(image, root, at, lifter) }
        else if pseudo { admitted_decode(|len| image.overlaps_unverified_bytes(at.pc, len), || image.decode(at, None, lifter)) }
        else { image.decode(at, None, lifter) }
    }
}

// Specialization replays machine instructions, not analysis-only thunk redirects.
pub(super) fn admitted_decode(
    overlaps: impl Fn(usize) -> bool, decode: impl FnOnce() -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    ir_image::guard_instruction(overlaps, decode,
        |_| Err("instruction overlaps unverified loader bytes".into()))
}

pub(super) fn specialization_origin(kind: Kind, base: u64, mxcsr: bool) -> String {
    format!("x86-64 {} at base {base:#x}: eval immutable mappings only; no synthetic import bytes or thunk redirects; assumes 48-bit canonical dynamic data spans and near control targets{}",
        kind.name(), if mxcsr { elf::DEFAULT_MXCSR_NOTE } else { "" })
}

pub(crate) struct PeDecoder<'a> {
    image: &'a pe::Executable,
    readonly: ReadOnlyImage<'a>,
    lifter: &'a dyn Lifter,
    project: Option<&'a Project>,
}

impl<'a> PeDecoder<'a> {
    pub(crate) fn new(
        image: &'a pe::Executable, readonly: &'a [(u64, &'a [u8])],
        lifter: &'a dyn Lifter, project: Option<&'a Project>,
    ) -> Result<Self, String> {
        Ok(Self { image, readonly: ReadOnlyImage::new(readonly)?, lifter, project })
    }

    pub(crate) fn decode(&self, root: Address, at: Address, purpose: ReadonlyPurpose) -> Result<Option<Lifted>, String> {
        // A data binding is never instruction evidence: even an immediate
        // that only partly overlaps a patched slot must remain unavailable.
        let mut unit = self.image.decode_admitted(root, at, self.lifter)?;
        if purpose == ReadonlyPurpose::StaticDispatch && !self.image.imports.is_empty()
            && let Some(unit) = &mut unit
            && let arch_common::Transfer::DirectCall(call) = &mut unit.exits.transfer
            && let Some(target) = self.bound_thunk(Some(at), call.target).filter(|target| *target != call.target)
        {
            // Discovery links the call through this metadata. Its machine
            // push of the caller's return address and its original PC stay intact.
            call.original_target = Some(call.target);
            call.target = target;
        }
        Ok(unit)
    }

    /// A called IAT thunk is transparent only for an exact immutable
    /// `jmp qword ptr [rip+disp32]` (optionally preceded by ENDBR64) to a
    /// known bound import. No other instructions or mutable reads are elided.
    /// Without a call source this is an initializer observation: require
    /// the unprefixed form and a file-backed, non-writable code and IAT pair.
    fn bound_thunk(&self, source: Option<Address>, stub: Address) -> Option<Address> {
        if stub.context != LONG { return None; }
        let end = self.image.code_end(stub.pc)?;
        let bytes = self.immutable_bytes(stub.pc)?;
        let jump = if source.is_some() {
            bytes.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]).unwrap_or(bytes)
        } else { bytes };
        let [0xff, 0x25, displacement @ ..] = jump.get(..6)? else { return None };
        let len = (bytes.len() - jump.len()) as u64 + 6;
        let next = stub.pc.checked_add(len)?;
        if next > end || self.image.overlaps_import_slot(stub.pc, len as usize) || self.project.is_some_and(|p| {
            let jump = Address { pc: next - 6, ..stub };
            p.contracts.contains_key(&stub)
                || (!p.manifest.code.is_empty() && !p.admits_code(stub, len))
                || p.targets.iter().any(|hint| source == Some(hint.source) || [stub, jump].contains(&hint.source))
        }) {
            return None;
        }
        let slot = next.wrapping_add_signed(i64::from(i32::from_le_bytes(displacement.try_into().ok()?)));
        self.immutable_bytes(slot)?.get(..8)?;
        if source.is_none() && !self.image.initial_thunk_pair(stub.pc, slot) { return None; }
        Some(Address { context: LONG, pc: self.image.eager_binding(slot)? })
    }

    fn immutable_bytes(&self, at: u64) -> Option<&[u8]> {
        let ranges = self.readonly.ranges();
        let index = ranges.partition_point(|&(base, _)| base <= at).checked_sub(1)?;
        let (base, bytes) = ranges[index];
        bytes.get(usize::try_from(at - base).ok()?..)
    }
}

struct Loaded<'a> {
    entry_coverage: bool,
    kind: Kind,
    image: Image<'a>,
    decode_admission: super::DecodeAdmission<'a>,
    entry: Option<Address>,
    starts: &'a BTreeSet<Address>,
    selected: Vec<Address>,
    functions: &'a BTreeMap<Address, (String, u64)>,
    imports: &'a BTreeMap<u64, String>,
    objects: Vec<ObjectName>,
    rtti_truncated: bool,
    started: std::time::Instant,
    /// The image's own addresses, its exports and its imports, for linking.
    extent: (u64, u64),
    exports: Vec<ir_index::Export>,
    import_refs: Vec<ImportRef>,
    dispatch_data: Vec<(u64, u64)>,
    data_ranges: &'a [(u64, u64)],
    initial_data: Vec<(u64, &'a [u8])>,
    leaf_loader: Option<(&'a PeDecoder<'a>, bool)>,
    local_tables: Option<ir_analysis::discover::LocalTables<'a>>,
    receipts: Option<&'a ir_workbench::claim::receipts::Session<'a>>,
}

fn elf_rtti(image: &elf::Executable, readonly: &[(u64, &[u8])]) -> Result<ir_index::whole::rtti::RttiObjects, String> {
    let immutable = ReadOnlyImage::new(readonly)?;
    Ok(ir_index::whole::rtti::itanium_objects(&immutable, image.data_ranges(),
        |at| image.code_end(at).is_some() || image.imports.contains_key(&at),
        |slot, value| image.imported_typeinfo_vptr(slot, value)))
}

fn pe_rtti(image: &pe::Executable, readonly: &ReadOnlyImage<'_>, data_ranges: &[(u64, u64)]) -> ir_index::whole::rtti::RttiObjects {
    ir_index::whole::rtti::msvc_objects(readonly, data_ranges, image.base(),
        |at| image.code_end(at).is_some() || image.imports.contains_key(&at), |at| image.initial_data(at))
}

fn trace_classes(objects: Vec<ObjectName>) -> BTreeMap<u64, String> {
    objects.into_iter().filter(|o| o.provenance == Some(ir_index::ObjectProvenance::Rtti))
        .map(|o| (o.base, o.name)).collect()
}

pub(crate) fn bound_trace_classes(image: &crate::image_bytes::Image) -> Result<BTreeMap<u64, String>, String> {
    let objects = match image.bytes() {
        ImageBytes::Elf(image) => elf_rtti(image, LoadedExecutable::Elf(image).static_dispatch().spans())?.objects,
        ImageBytes::Pe(image) => pe_rtti(image, &ReadOnlyImage::new(LoadedExecutable::Pe(image).static_dispatch().spans())?, &image.data_ranges()).objects,
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => Vec::new(),
    };
    Ok(trace_classes(objects))
}

pub(super) fn compact_pseudo(options: &Options) -> bool {
    options.format.is_pseudo_family() && !options.pseudo_strict
}

// Indexed compact listings need the dispatch bytes to reproduce the
// archive digest, then analyze with the concrete subset (report_image).
// Other pseudo listings, including strict L1, can use it from the outset.
pub(super) fn readonly<'a>(image: LoadedExecutable<'a>, options: &Options, scoped: bool) -> (Vec<(u64, &'a [u8])>, ReadonlyContract) {
    let strict_elf = matches!(image, LoadedExecutable::Elf(_)) && options.format.is_pseudo_family();
    if options.specialize.enabled() || !scoped && (compact_pseudo(options) || strict_elf) {
        let relro = matches!(image, LoadedExecutable::Elf(elf) if elf.eval_relro.is_some());
        (image.numeric().into_spans(), eval_contract(options, relro))
    } else { (image.static_dispatch().into_spans(), ReadonlyContract::LoadBound) }
}

pub(super) fn pe_decode_purpose(options: &Options) -> ReadonlyPurpose {
    if options.index.index_out.is_none() && (options.specialize.enabled() || compact_pseudo(options)) {
        ReadonlyPurpose::EvalNumeric
    } else { ReadonlyPurpose::StaticDispatch }
}

pub(super) fn eval_contract(options: &Options, relro: bool) -> ReadonlyContract {
    ReadonlyContract::Eval { relro, initial_data: options.specialize.include_initial_data }
}

pub(super) fn run(kind: Kind, path: &Path, options: &mut Options, receipts: Option<&Path>, out: &mut impl Write) -> Result<(), String> {
    let started = std::time::Instant::now();
    let bytes = ir_core::io::read_file(path, ir_core::io::MAX_EXECUTABLE_BYTES)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let indexing = options.index.index_out.is_some();
    let assume_mxcsr = if indexing
        && let Some(out_path) = options.index.index_out.as_deref()
    {
        let pinned_parent = options
            .index
            .pinned_index_out
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .map(|p| p.pinned_parent());
        let parent = pinned_parent
            .as_deref()
            .or_else(|| out_path.parent().filter(|p| !p.as_os_str().is_empty()))
            .unwrap_or_else(|| Path::new("."));
        let managed = std::fs::symlink_metadata(parent.join(ir_workbench::workspace::refresh::BUILD_PROVENANCE_FILE)).is_ok()
            || std::fs::symlink_metadata(parent.join(ir_workbench::workspace::refresh::ACCEPTED_PREMISES_FILE)).is_ok();
        if managed {
            let premises = ir_workbench::workspace::refresh::read_accepted_premises(parent)?;
            let mxcsr = options.assume_default_mxcsr
                || premises.contains(&ir_workbench::workspace::refresh::AcceptedPremise::DefaultMxcsr);
            if mxcsr {
                options.assume_default_mxcsr = true;
            }
            options.workspace_premises = Some(premises);
            mxcsr
        } else {
            options.workspace_premises = Some(std::collections::BTreeSet::new());
            options.assume_default_mxcsr
        }
    } else if options.use_index_assumptions
        && let Some(index_path) = options.index_file.as_deref()
    {
        let session = ir_index::WorkspaceSession::open(index_path)?;
        let mxcsr = session.header().semantic_contract.assumptions.assume_default_mxcsr
            == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
        options.assume_default_mxcsr = mxcsr;
        mxcsr
    } else {
        options.assume_default_mxcsr
    };
    let source = match kind {
        Kind::Elf => ir_image::ImageSource::Elf(&bytes),
        Kind::Pe => ir_image::ImageSource::Pe(&bytes),
    };
    let loaded = crate::image_bytes::Image::admit(path, source, options.base)?;
    options.bind(ir_workbench::workspace::Identity::image(&loaded))?;
    let mappings = crate::image_bytes::report_mappings(&loaded);
    let ranges = loaded.executable().ranges();
    let mut objects: Vec<_> = if indexing {
        loaded.symbols().objects().iter().map(|symbol| {
            let provenance = match (kind, symbol.import) {
                (Kind::Elf, true) => ir_index::ObjectProvenance::ElfImport,
                (Kind::Elf, false) => ir_index::ObjectProvenance::Elf,
                (Kind::Pe, _) => ir_index::ObjectProvenance::PeImport,
            };
            ObjectName { base: symbol.base, size: symbol.size, name: symbol.name.clone(), provenance: Some(provenance) }
        }).collect()
    } else { Vec::new() };
    match loaded.bytes() {
        ImageBytes::Elf(image) => {
            let scoping_check = !indexing
                && options.format.is_pseudo_family()
                && !options.pseudo_strict
                && receipts.is_some();
            let lifter = if scoping_check { elf::proof_lifter(assume_mxcsr) } else { elf::analysis_lifter(assume_mxcsr) };
            let specializing = options.specialize.enabled();
            let scoped = indexing || compact_pseudo(options) && options.index_file.is_some();
            let executable = LoadedExecutable::Elf(image);
            let (readonly, readonly_contract) = readonly(executable, options, scoped);
            let numeric = if scoped { executable.numeric_subset(options.project.as_ref()) } else { None };
            let dispatch_data = readonly.iter().filter_map(|&(base, bytes)| {
                let end = base.checked_add(bytes.len() as u64)?;
                (!mappings.iter().any(|m| m.guest.pc < end && base < m.guest.pc + m.len)).then_some((base, end))
            }).collect();
            let data_ranges = image.data_ranges();
            let rtti_truncated = if indexing || options.trace_path.is_some() {
                let rtti = elf_rtti(image, &readonly)?;
                if indexing { objects.extend(rtti.objects); }
                else { options.trace_classes = trace_classes(rtti.objects); }
                rtti.truncated
            } else { false };
            let origin = if specializing { specialization_origin(kind, image.base, assume_mxcsr) } else { image.origin(assume_mxcsr) };
            let selected = select(options, |name| elf_symbol(image, name), |pc| image.code_end(pc))?;
            let starts = image.functions.keys().copied()
                .chain([image.entry])
                .chain(image.exports.values().flatten().map(|&pc| Address { context:LONG,pc }))
                .chain(image.constructors.iter().chain(image.unwind.keys()).map(|&pc| Address { context: LONG, pc }))
                .filter(|at| image.code_end(at.pc).is_some())
                .collect();
            let exports = if indexing {
                image.exports.iter().map(|(name, &pc)| ir_index::Export {
                    name: Some(name.clone()), ordinal: None, entry: pc.map(|pc| Address { context: LONG, pc }.into()), forward: None, summary: None,
                }).collect()
            } else { Vec::new() };
            let import_refs = image.imports.iter().map(|(&pc, name)| ImportRef {
                at: Address { context: LONG, pc }, library: None, name: Some(name.clone()), ordinal: None,
            }).collect();
            let local_tables = ir_analysis::discover::LocalTables {
                instruction_starts: &|root| image.local_instruction_starts(root),
                data_range: &|base, stop| image.table_data_range(base, stop),
            };
            let scopes = if scoped { loaded.executable().scopes() } else { &[] };
            let receipt_session = if !indexing
                && options.format.is_pseudo_family()
                && !options.pseudo_strict
                && let Some(dir) = receipts
            {
                Some(crate::check::Session::load(dir, &loaded, Some(&bytes), options.project.as_ref(), assume_mxcsr)
                    .map_err(|e| format!("receipt admission failed: {e}"))?)
            } else { None };
            let r = run_loaded(out, options, Loaded {
                kind, image: Image { origin: &origin, digest: Some(&image.digest), placement: loaded.placement(), mappings: &mappings, readonly: &readonly, readonly_contract },
                decode_admission: super::DecodeAdmission { ranges, scopes, numeric_readonly: numeric.as_deref(), executable: Some(executable), ..Default::default() },
                entry_coverage:image.entry_coverage,
                entry: (image.entry.pc != image.base || image.code_end(image.entry.pc).is_some()).then_some(image.entry), starts: &starts, selected, functions: &image.functions, imports: &image.imports, objects, started,
                extent: image.image(), exports, import_refs, dispatch_data, data_ranges, leaf_loader: None, rtti_truncated,
                initial_data: if indexing || options.specialize.include_initial_data { initial_for_index(image.initial_data_spans(), &readonly) } else { Vec::new() },
                local_tables: Some(local_tables),
                receipts: receipt_session.as_ref().map(|s| &s.checked),
            }, elf_listing_decoder(image, &lifter, options, scoped));
            if r.is_ok() && options.format != crate::format::Format::PseudoJson {
                if let Some(session) = receipt_session {
                    session.write_pseudo_notes(out).map_err(|e| e.to_string())?;
                } else if let Some(receipts) = receipts {
                    let session = crate::check::Session::load(receipts, &loaded, Some(&bytes), options.project.as_ref(), assume_mxcsr)
                        .map_err(|e| format!("receipt admission failed: {e}"))?;
                    session.write_pseudo_notes(out).map_err(|e| e.to_string())?;
                }
            }
            r
        }
        ImageBytes::Pe(image) => {
            let lifter = pe::analysis_lifter(assume_mxcsr);
            let selected = select(options, |name| pe_symbol(image, name), |pc| image.code_end(pc))?;
            // Restricted builds cannot see every constructor, member or instruction boundary.
            // A pack confined to bound import slots replaces no executable
            // bytes and does not change the loader's instruction boundaries.
            let full_image = options.project.as_ref().is_none_or(|project| {
                project.manifest.code.is_empty() && project.manifest.memory.is_empty()
                    && project.entries.is_empty() && project.targets.is_empty()
                    && project.contracts.values().any(|c| c.allocator.is_some())
                    && project.contracts.keys().all(|a| a.context == LONG && image.imports.contains_key(&a.pc))
            });
            // A catalog-only run still needs to recognize valid intervening
            // leaf bodies when validating the prefix of a known method.
            let check_layouts = indexing && selected.is_empty() && full_image;
            if check_layouts { image.track_leaf_boundaries(); }
            let leaf_enabled = check_layouts && !options.index.max_functions_explicit;
            let specializing = options.specialize.enabled();
            let scoped = indexing || compact_pseudo(options) && options.index_file.is_some();
            let r = {
                let executable = LoadedExecutable::Pe(image);
                let (readonly, readonly_contract) = readonly(executable, options, scoped);
                let numeric = if scoped { executable.numeric_subset(options.project.as_ref()) } else { None };
                let purpose = pe_decode_purpose(options);
                let origin = if specializing { specialization_origin(kind, image.base(), assume_mxcsr) } else { image.origin(assume_mxcsr) };
                let project = options.project.as_ref();
                let restricted;
                let thunk_readonly = if let Some(project) = project {
                    restricted = project.readonly(&readonly);
                    restricted.as_slice()
                } else { &readonly };
                let decoder = PeDecoder::new(image, thunk_readonly, &lifter, project)?;
                let data_ranges = image.data_ranges();
                let rtti_truncated = if indexing {
                    let rtti = pe_rtti(image, &decoder.readonly, &data_ranges);
                    objects.extend(rtti.objects);
                    rtti.truncated
                } else { false };
                if options.trace_path.is_some() {
                    options.trace_classes = trace_classes(pe_rtti(image, &decoder.readonly, &data_ranges).objects);
                }
                let exports = if indexing {
                    image.exports.iter().map(|export| ir_index::Export {
                        name: export.name.clone(), ordinal: Some(export.ordinal),
                        entry: pe_entry(image, export).map(Into::into),
                        forward: match &export.target { pe::ExportTarget::Forwarder(to) => Some(to.clone()), pe::ExportTarget::Address(_) => None },
                        summary: None,
                    }).collect()
                } else { Vec::new() };
                let import_refs = image.import_table().iter().map(|import| ImportRef {
                    at: Address { context: LONG, pc: import.address }, library: Some(import.dll.clone()),
                    name: match &import.name { pe::ImportName::Name(name) => Some(name.clone()), pe::ImportName::Ordinal(_) => None },
                    ordinal: match import.name { pe::ImportName::Ordinal(n) => Some(u32::from(n)), pe::ImportName::Name(_) => None },
                }).collect();
                let scopes = loaded.executable().scopes();
                let thunk = |stub| decoder.bound_thunk(None, stub);
                let receipt_session = if !indexing
                    && options.format.is_pseudo_family()
                    && !options.pseudo_strict
                    && let Some(dir) = receipts
                {
                    Some(crate::check::Session::load(dir, &loaded, Some(&bytes), options.project.as_ref(), assume_mxcsr)
                        .map_err(|e| format!("receipt admission failed: {e}"))?)
                } else { None };
                let r = run_loaded(out, options, Loaded {
                    kind, image: Image { origin: &origin, digest: Some(&image.digest), placement: loaded.placement(), mappings: &mappings, readonly: &readonly, readonly_contract },
                    decode_admission: super::DecodeAdmission { ranges, scopes, guard_dispatch: image.guard_dispatch,
                        numeric_readonly: numeric.as_deref(), executable: Some(executable),
                        initial_thunk: Some(ir_index::whole::InitialThunk(&thunk)) },
                    entry_coverage:false, // PE TLS and exception callbacks are not an exhaustive entry inventory.
                    entry: image.entry, starts: &image.roots, selected, functions: &image.functions, imports: &image.imports, objects, started,
                    extent: image.image(), exports, import_refs, dispatch_data: image.dispatch_data(), data_ranges: &data_ranges,
                    local_tables: None,
                    leaf_loader: Some((&decoder, leaf_enabled)), rtti_truncated,
                    initial_data: if indexing || options.specialize.include_initial_data { initial_for_index(image.initial_data_spans(), &readonly) } else { Vec::new() },
                    receipts: receipt_session.as_ref().map(|s| &s.checked),
                }, |root, at| decoder.decode(root, at, purpose));
                (r, receipt_session)
            };
            let (r, receipt_session) = r;
            if r.is_ok() && options.format != crate::format::Format::PseudoJson {
                if let Some(session) = receipt_session {
                    session.write_pseudo_notes(out).map_err(|e| e.to_string())?;
                } else if let Some(receipts) = receipts {
                    let session = crate::check::Session::load(receipts, &loaded, Some(&bytes), options.project.as_ref(), assume_mxcsr)
                        .map_err(|e| format!("receipt admission failed: {e}"))?;
                    session.write_pseudo_notes(out).map_err(|e| e.to_string())?;
                }
            }
            r
        }
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => unreachable!("x86 input"),
    }
}

/// An index's known initial data must not overlap its immutable view.
pub(super) fn initial_for_index<'a>(mut initial: Vec<(u64, &'a [u8])>, readonly: &[(u64, &[u8])]) -> Vec<(u64, &'a [u8])> {
    let mut split = Vec::new();
    initial.retain_mut(|span| {
        let (base, bytes) = *span;
        let end = base + bytes.len() as u64;
        let mut start = base;
        let mut first = None;
        let mut keep = |lo, hi| {
            if lo < hi {
                let part = (lo, &bytes[(lo - base) as usize..(hi - base) as usize]);
                if first.is_none() { first = Some(part); } else { split.push(part); }
            }
        };
        let overlap = readonly.partition_point(|&(at, bytes)| at + bytes.len() as u64 <= base);
        for &(at, bytes) in &readonly[overlap..] {
            if at >= end { break; }
            keep(start, at);
            start = at + bytes.len() as u64;
        }
        keep(start, end);
        if let Some(first) = first { *span = first; true } else { false }
    });
    if !split.is_empty() {
        initial.append(&mut split);
        initial.sort_unstable_by_key(|&(base, _)| base);
    }
    initial
}

fn run_loaded(
    out: &mut impl Write, options: &Options, loaded: Loaded<'_>,
    decode: impl Fn(Address, Address) -> Result<Option<Lifted>, String> + Sync,
) -> Result<(), String> {
    let Loaded { kind, image, decode_admission, entry, starts, mut selected, functions, imports, objects, started, extent, exports, import_refs, dispatch_data, data_ranges, initial_data, leaf_loader, rtti_truncated, local_tables, entry_coverage, receipts } = loaded;
    let target = kind.target();
    let abi = target.abi();
    let names = names(functions, imports);
    if options.index.index_out.is_some() {
        let label = |&at: &Address| (at, names.get(&at).cloned().unwrap_or_else(|| format!("{:#x}", at.pc)));
        let roots = if selected.is_empty() { starts.iter().map(label).collect() } else { selected.iter().map(label).collect() };
        // Even a restricted catalog must check PE fixups at every word.
        let word = |slot| {
            let decoder = leaf_loader?.0;
            decoder.immutable_bytes(slot)?.get(..8)?;
            decoder.image.table_word(slot)
        };
        let leaf_end = |entry| leaf_loader?.0.image.leaf_end(entry);
        let leaf_vtables = leaf_loader.map(|(_, discover)| (ir_index::whole::LeafVtables { word: &word, leaf_end: &leaf_end }, discover));
        return super::index::build(out, options, super::index::Input {
            target, abi, image, roots, names: &names, objects, start: started, extent, exports, imports: import_refs,
            entry_coverage:entry_coverage && selected.is_empty(),
            verified_entry: &|at| starts.contains(&at),
            decode_admission,
            dispatch_data: &dispatch_data, data_ranges, initial_data: &initial_data, leaf_vtables, rtti_truncated, local_tables,
        }, true, decode);
    }
    if selected.is_empty() {
        let missing_entry = match kind {
            Kind::Pe => "PE image has no entry point; select a code export with --symbol NAME or a loaded code address with --entry HEX",
            Kind::Elf => "ELF image has no entry point (e_entry is zero and the load base is not executable); use --symbol NAME or --entry HEX with a loaded code address",
        };
        let root = entry.ok_or(missing_entry)?;
        if matches!(kind, Kind::Elf) && !starts.contains(&root) {
            return Err(format!(
                "ELF entry point {:#x} is outside executable code; use --symbol NAME, --entry HEX with a loaded code address, or --index-all --index-out FILE",
                root.pc
            ));
        }
        selected.push(root);
    }
    if !options.links.is_empty() || options.project.as_ref().is_some_and(|p| !p.linked_libraries.is_empty()) {
        return Err("--link and project linked libraries apply to index builds; add --index-all --index-out FILE or omit the library bindings".into());
    }
    let callee_index = super::load_index(options, target, image.digest, image.placement)?;
    let label = label(kind, options.assume_default_mxcsr);
    super::inspect_static(out, options, Inspection {
        label: &label, target, abi, names: &names, roots: &selected, image,
        decode_admission: Some(decode_admission),
        initial_data: &initial_data,
        frame: FrameContract::AbiPrivateLocals, index: callee_index.as_ref(),
        starts: &|at| starts.contains(&at),
        local_tables,
        same_function: None,
        resources: receipts.map(|receipts| super::bound::Resources {
            index: callee_index.as_ref(),
            project: options.project.as_ref(),
            overlay: options.sidecar.as_ref(),
            trace: None,
            receipts: Some(receipts),
        }),
    }, decode, true, false)
}

pub(crate) fn mxcsr(assumed: bool) -> ir_index::MxcsrAssumption {
    if assumed { ir_index::MxcsrAssumption::DefaultControlsAtOpSites } else { ir_index::MxcsrAssumption::Checked }
}

pub(super) fn label(kind: Kind, assume_default_mxcsr: bool) -> String {
    let mxcsr_note = if assume_default_mxcsr { elf::DEFAULT_MXCSR_NOTE } else { "" };
    format!("x86-64 {}{mxcsr_note}", kind.name())
}

pub(super) fn names(functions: &BTreeMap<Address, (String, u64)>, imports: &BTreeMap<u64, String>) -> BTreeMap<Address, String> {
    let mut names: BTreeMap<_, _> = functions.iter().map(|(&at, (name, _))| (at, name.clone())).collect();
    for (&pc, name) in imports {
        names.entry(Address { context: LONG, pc }).or_insert_with(|| name.clone());
    }
    names
}

#[derive(serde::Serialize)]
pub(crate) struct LocalDisplacementHit {
    pub(crate) function: ir_analysis::Pc,
    pub(crate) block: u32,
    pub(crate) inst: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) source: Option<ir_analysis::Pc>,
    pub(crate) base_value: u32,
    pub(crate) offset: i64,
    pub(crate) width: u16,
    pub(crate) write: bool,
    pub(crate) label: &'static str,
}

pub(crate) const MAX_LOCAL_DISP_HITS: usize = 200;

pub(crate) struct LocalDispQuery<'a> {
    pub(crate) entries: &'a [ir_analysis::Pc],
    pub(crate) offset: i128,
    pub(crate) width: Option<u16>,
    pub(crate) reads_only: bool,
    pub(crate) writes_only: bool,
    pub(crate) assume_mxcsr: bool,
    pub(crate) project: Option<&'a Project>,
}

/// Opt-in, bounded single-function live-body displacement scan (never mutates or
/// weakens index `param_fields` or Retypd `shapes` lanes).
pub(crate) fn scan_local_displacements(
    image: &crate::image_bytes::Image,
    query: LocalDispQuery<'_>,
) -> Result<(Vec<LocalDisplacementHit>, bool), String> {
    let LocalDispQuery { entries, offset, width, reads_only, writes_only, assume_mxcsr, project } = query;
    use ir_analysis::discover::{Limits, Tails, discover_scoped};
    use ir_core::ast::{Binary, Op, Operand};
    let abi = image.abi();
    let mut hits = Vec::new();
    let mut truncated = false;
    for &entry in entries {
        let addr = Address::from(entry);
        let discovery = match image.bytes() {
            ImageBytes::Pe(pe) => {
                let lifter = pe::analysis_lifter(assume_mxcsr);
                let ro = LoadedExecutable::Pe(pe).numeric().into_spans();
                let restricted;
                let active_ro = if let Some(p) = project {
                    restricted = p.readonly(&ro);
                    restricted.as_slice()
                } else { &ro };
                let decoder = PeDecoder::new(pe, active_ro, &lifter, project)?;
                let tails = Tails {
                    starts: &|at| pe.functions.contains_key(&at),
                    contract: FrameContract::AbiPrivateLocals,
                    enabled: false,
                    local_tables: None,
                    numeric_readonly: None,
                    same_function: None,
                };
                discover_scoped(
                    &[addr], abi, active_ro,
                    Limits { max_functions: 1, ..Limits::default() },
                    |root, at| decoder.decode(root, at, ReadonlyPurpose::EvalNumeric),
                    None, tails,
                )?
            }
            ImageBytes::Elf(elf) => {
                let lifter = elf::analysis_lifter(assume_mxcsr);
                let ro = LoadedExecutable::Elf(elf).numeric().into_spans();
                let restricted;
                let active_ro = if let Some(p) = project {
                    restricted = p.readonly(&ro);
                    restricted.as_slice()
                } else { &ro };
                let tails = Tails {
                    starts: &|at| elf_start(elf, at),
                    contract: FrameContract::AbiPrivateLocals,
                    enabled: false,
                    local_tables: None,
                    numeric_readonly: None,
                    same_function: None,
                };
                discover_scoped(
                    &[addr], abi, active_ro,
                    Limits { max_functions: 1, ..Limits::default() },
                    |root, at| admitted_elf_decode(elf, root, at, &lifter),
                    None, tails,
                )?
            }
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                return Err("--include-local-displacements currently supports PE and ELF images".into());
            }
        };
        let Some(body) = discovery.function(&addr) else {
            return Err(format!("could not lift {entry} for local-displacement inspection"));
        };
        let prov = discovery.source(&addr);
        let mut defs = BTreeMap::new();
        for block in &body.blocks {
            for inst in &block.insts {
                if let [res] = inst.results.as_slice() {
                    defs.insert(res.id, inst);
                }
            }
        }
        let signed_i64 = |imm: &ir_core::ast::Bits| -> Option<i64> {
            let bits = imm.width().bits();
            if bits == 0 || bits > 64 { return None; }
            let raw = imm.low_u64();
            Some(if bits == 64 { raw as i64 } else { ((raw << (64 - bits)) as i64) >> (64 - bits) })
        };
        let small_i64 = |op: &Operand| -> Option<i64> {
            match op {
                Operand::Imm(imm) => signed_i64(imm),
                Operand::Value(id) => {
                    let def = defs.get(id)?;
                    if let Op::Const(imm) = &def.op {
                        signed_i64(imm)
                    } else {
                        None
                    }
                }
            }
        };
        let mut fn_hits = 0usize;
        'blocks: for (b_idx, block) in body.blocks.iter().enumerate() {
            let block_id = ir_core::ast::BlockId(b_idx as u32);
            for (i_idx, inst) in block.insts.iter().enumerate() {
                let (access, write) = if let Op::ReadMem(a) = inst.op {
                    (a, false)
                } else if let Op::WriteMem(a) = inst.op {
                    (a, true)
                } else {
                    continue;
                };
                if reads_only && write || writes_only && !write { continue; }
                let w_bits = access.width.bits();
                if width.is_some_and(|want| want != w_bits) { continue; }
                let addr_op = inst.args.first().expect("memory access address");
                let (base_id, off) = match addr_op {
                    Operand::Value(id) => match defs.get(id) {
                        Some(def) => match (&def.op, def.args.as_slice()) {
                            (Op::Binary(Binary::Add), [a, b]) => match (a, b) {
                                (Operand::Value(base), k) if small_i64(k).is_some() => (*base, small_i64(k).expect("checked")),
                                (k, Operand::Value(base)) if small_i64(k).is_some() => (*base, small_i64(k).expect("checked")),
                                _ => (*id, 0),
                            },
                            (Op::Binary(Binary::Sub), [Operand::Value(base), k]) => {
                                small_i64(k).and_then(i64::checked_neg).map_or((*id, 0), |v| (*base, v))
                            }
                            _ => (*id, 0),
                        },
                        None => (*id, 0),
                    },
                    Operand::Imm(_) => continue,
                };
                if i128::from(off) != offset { continue; }
                if fn_hits >= MAX_LOCAL_DISP_HITS {
                    truncated = true;
                    break 'blocks;
                }
                let source = prov
                    .and_then(|p| p.get(&ir_core::provenance::Site::Inst(block_id, i_idx)))
                    .and_then(|s| s.first())
                    .map(|s| ir_analysis::Pc::from(s.address));
                hits.push(LocalDisplacementHit {
                    function: entry,
                    block: b_idx as u32,
                    inst: i_idx,
                    source,
                    base_value: base_id.0,
                    offset: off,
                    width: w_bits,
                    write,
                    label: "local-displacement candidate (parameter origin unknown)",
                });
                fn_hits += 1;
            }
        }
    }
    Ok((hits, truncated))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_decoder_never_adopts_an_output_format() {
        let mut options = Options::bound(crate::format::Format::Pseudo, false, false);
        assert!(pe_decode_purpose(&options) == ReadonlyPurpose::EvalNumeric);
        options.index.index_out = Some("dispatch.index".into());
        assert!(pe_decode_purpose(&options) == ReadonlyPurpose::StaticDispatch);
    }

    #[test]
    fn initializer_spans_keep_only_bytes_outside_the_immutable_view() {
        let writable = vec![(0x1000, &b"abcdefgh"[..]), (0x2000, b"ijkl"), (0x3000, b"mnop")];
        let readonly = [(0x0fff, &b"za"[..]), (0x1003, b"de"), (0x1007, b"h"), (0x2000, b"ijkl")];
        assert_eq!(initial_for_index(writable, &readonly), [(0x1001, &b"bc"[..]), (0x1005, b"fg"), (0x3000, b"mnop")]);
    }
}
