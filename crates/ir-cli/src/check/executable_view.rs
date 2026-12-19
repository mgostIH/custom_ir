use super::cartridge::discovery_limits;
use super::*;

impl LoadedExecutable<'_> {
    pub(super) fn admission(
        &self,
        project: Option<&Project>,
        spans: &[(u64, &[u8])],
    ) -> Option<ir_index::ImageAdmission> {
        let (ranges, scopes) = match self {
            Self::Elf(image) => (image.decode_ranges(), image.decode_scopes()),
            Self::Pe(image) => (image.decode_ranges(), image.decode_scopes()),
        };
        let clipped = project.filter(|p| !p.manifest.code.is_empty()).map(|p| p.intersect_code(&ranges));
        let admitted = clipped.as_deref().unwrap_or(&ranges);
        if !self.admits_numeric(admitted, spans) {
            return None;
        }
        if self.split_readonly() {
            let static_spans = self.readonly(ReadonlyPurpose::StaticDispatch);
            let dispatch = project_spans(project, &static_spans);
            return Some(
                ir_index::ImageAdmission::from_scoped_ranges(admitted, &scopes, &dispatch).with_eval_readonly(spans),
            );
        }
        Some(ir_index::ImageAdmission::from_scoped_ranges(admitted, &scopes, spans))
    }
}

pub(super) fn with_loaded_executable<T>(
    options: &Options<'_>,
    root: ElfRoot<'_>,
    mxcsr: bool,
    loaded: LoadedExecutable<'_>,
    (phase, project): (bool, Option<&Project>),
    use_subject: impl FnOnce(&Subject<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    let use_ranges = options.caller_index.is_some();
    let purpose = if use_ranges { ReadonlyPurpose::EvalNumeric } else { ReadonlyPurpose::StaticDispatch };
    let spans = loaded.readonly(purpose);
    let spans = project_spans(project, &spans);
    let admission = if use_ranges { loaded.admission(project, &spans) } else { None };
    let mxcsr_note = if mxcsr { crate::elf::DEFAULT_MXCSR_NOTE } else { "" };
    let label = |kind: Kind, entry: Address, functions: &BTreeMap<Address, (String, u64)>, digest: &str| {
        let name = functions
            .get(&entry)
            .map_or_else(|| Cow::Owned(format!("{:#x}", entry.pc)), |(name, _)| Cow::Borrowed(name.as_str()));
        format!("x86-64 {} {name}@{:#x} sha1={digest}{mxcsr_note}", kind.name(), entry.pc)
    };
    match loaded {
        LoadedExecutable::Elf(image) => {
            let entry = match root {
                ElfRoot::Symbol(name) => executable::elf_symbol(image, name)?,
                ElfRoot::Entry(pc) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            };
            let lifter = crate::elf::analysis_lifter(mxcsr);
            with_executable_subject(
                options,
                entry,
                Kind::Elf.target().abi(),
                &spans,
                (label(Kind::Elf, entry, &image.functions, &image.digest), &image.digest, image.index_placement(), admission),
                (phase, project, false),
                |root, at| executable::elf_decode(image, root, at, &lifter),
                |subject, _| use_subject(subject),
            )
        }
        LoadedExecutable::Pe(image) => {
            let entry = match root {
                ElfRoot::Symbol(name) => executable::pe_symbol(image, name)?,
                ElfRoot::Entry(pc) => executable::code_entry(pc.code(), |pc| image.code_end(pc))?,
            };
            let lifter = crate::pe::analysis_lifter(mxcsr);
            let decoder = PeDecoder::new(image, &spans, &lifter, project)?;
            with_executable_subject(
                options,
                entry,
                Kind::Pe.target().abi(),
                &spans,
                (label(Kind::Pe, entry, &image.functions, &image.digest), &image.digest, image.index_placement(), admission),
                (phase, project, false),
                |root, at| decoder.decode(root, at, purpose),
                |subject, _| use_subject(subject),
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn with_executable_subject<T>(
    options: &Options<'_>,
    entry: Address,
    abi: &arch_common::Abi<'_>,
    spans: &[(u64, &[u8])],
    (label, digest, placement, admission): (String, &str, ir_index::ImagePlacement, Option<ir_index::ImageAdmission>),
    (phase, project, audit): (bool, Option<&Project>, bool),
    mut decode: impl FnMut(Address, Address) -> Result<Option<arch_common::Lifted>, String>,
    use_subject: impl FnOnce(&Subject<'_, '_>, &crate::audit::DivisionAudit) -> Result<T, String>,
) -> Result<T, String> {
    if admission
        .is_some_and(|a| a.eval_readonly_sha256 != ir_index::ImageAdmission::from_ranges(&[], spans).readonly_sha256)
    {
        return Err("caller-range assumptions disagree with concrete immutable bytes".into());
    }
    let limits = discovery_limits(true);
    let restricted = project.filter(|project| !project.manifest.code.is_empty());
    let mut decode = |root, address| {
        if restricted.is_some_and(|project| !project.admits_code(address, 1)) {
            return Ok(None);
        }
        let unit = decode(root, address)?;
        Ok(unit.filter(|unit| restricted.is_none_or(|project| project.admits_code(address, unit.len as u64))))
    };
    let mut divisions = crate::audit::DivisionAudit::default();
    let mut discovered = if phase {
        discover::discover_scoped_phase(&[entry], abi, spans, limits, &mut decode, None, discover::Tails::REFUSED)?
    } else {
        discover::discover_scoped(&[entry], abi, spans, limits, |root, at| {
            let mut unit = decode(root, at)?;
            if audit && root == entry && let Some(unit) = &mut unit { divisions.collect(unit, at); }
            Ok(unit)
        }, None, discover::Tails::REFUSED)?
    };
    divisions.retain_phase(entry, abi, spans, limits, &mut discovered, decode)?;
    let f = discovered.functions.remove(&entry).ok_or("no lifted root function")?;
    let provenance = discovered.provenance.remove(&entry).unwrap_or_default();
    let readonly = ReadOnlyImage::new(spans)?;
    let prepared =
        PreparedFunction::new(Cow::Owned(f), &readonly, options.private_stack.then_some(abi), options.ordinary_ram)?;
    let subject = Subject {
        entry: Some(entry),
        image_sha1: Some(digest.to_owned()),
        placement,
        admission,
        boot_mapping: None,
        label,
        prepared,
        names: None,
        provenance,
        reentry_call: discovered.reentry_call(entry),
        redirected_calls: discovered.take_redirected_calls(entry),
        inlined: Vec::new(),
        summarized: Vec::new(),
        retained: Vec::new(),
        windows: Vec::new(),
        trampolines: BTreeMap::new(),
        guarded_calls: None,
        receipts: Vec::new(),
    };
    use_subject(&subject, &divisions)
}

fn project_spans<'s, 'i>(project: Option<&Project>, spans: &'s [(u64, &'i [u8])]) -> Cow<'s, [(u64, &'i [u8])]> {
    if let Some(project) = project.filter(|project| !project.manifest.memory.is_empty()) {
        Cow::Owned(project.readonly(spans))
    } else {
        Cow::Borrowed(spans)
    }
}
