//! Present the CLI inspection pipeline over resources opened before the request.
use std::{collections::{BTreeMap, BTreeSet}, io::Write};

use ir_analysis::{discover::LocalTables, frame::FrameContract, project::{Project, ProvedBodies}};
use ir_core::provenance::Address;
use ir_index::{WorkspaceSession, overlay::{Overlay, parse_pc}};
use ir_report::{brief::CalleeIndex, dossier::{Image as ReportImage, ImageMapping}, pseudo::TracePresentation};

use crate::{eval::{Guest, Literal, cartridge_elf}, image_bytes::Image};
use super::{Inspection, executable::{self, Kind, PeDecoder}, options::Options, real, rom, target::Target};

#[derive(Clone, Copy)]
pub(crate) struct Resources<'a> {
    pub index: Option<&'a CalleeIndex>,
    pub project: Option<&'a Project>,
    pub proved: Option<&'a ProvedBodies>,
    pub overlay: Option<&'a Overlay>,
    pub trace: Option<TracePresentation<'a>>,
}

fn select(image: &Image, guest: &Guest<'_, '_>, target: &str, mut session: Option<&mut WorkspaceSession>,
    resources: Resources<'_>,
) -> Result<Address, String> {
    let target_literal = || Literal::Text(target.to_owned());
    if parse_pc(target).is_some() && (target.starts_with(|c: char| c.is_ascii_digit()) || target.contains("/ctx")) {
        return guest.select(&target_literal(), session);
    }
    let mut best = 3;
    let mut matches = BTreeSet::new();
    let scoped = ir_index::symbol::query_path(target);
    let mut consider = |name: &str, address| {
        let tier = if name == target { 0 }
            else if scoped.as_ref().is_some_and(|path| ir_index::symbol::matches(name, path)) { 1 }
            else if name.contains(target) { 2 }
            else { return; };
        if tier < best { best = tier; matches.clear(); }
        if tier == best { matches.insert(address); }
    };
    if let Some(index) = session.as_deref_mut() {
        for (name, entry) in index.report_snapshot()?.presentation_symbols() { consider(name, entry.into()); }
    }
    match image {
        Image::Pe(image) => for (name, at) in executable::pe_symbols(image) { consider(name, at); },
        Image::Elf(image) => {
            for (&at, (name, _)) in &image.functions { consider(name, at); }
            for (name, at) in &image.function_aliases { consider(name, *at); }
        }
        Image::Real { .. } => if let Some(cartridge) = &guest.cartridge {
            for (name, at) in cartridge.executable_symbols() { consider(name, at); }
        },
        Image::N64 { .. } => {}
    }
    if let Some(project) = resources.project {
        for (&at, name) in &project.entries { consider(name, at); }
    }
    if let Some(overlay) = resources.overlay {
        for (key, note) in &overlay.functions {
            if let Some((name, pc)) = note.name.as_deref().zip(parse_pc(key)) { consider(name, pc.into()); }
        }
    }
    match matches.len() {
        1 => Ok(*matches.first().expect("one candidate")),
        0 => guest.select(&target_literal(), session),
        _ => Err(format!("ambiguous function {target:?}: {:?}; use PC/context", matches.iter().take(12).collect::<Vec<_>>())),
    }
}

pub(crate) fn render(out: &mut impl Write, image: &Image, session: Option<&mut WorkspaceSession>,
    target: &str, options: Options, resources: Resources<'_>,
) -> Result<(), String> {
    render_with_audit(out, image, session, target, options, resources, None)
}

pub(crate) fn render_with_audit(out: &mut impl Write, image: &Image, session: Option<&mut WorkspaceSession>,
    target: &str, options: Options, resources: Resources<'_>, audit: Option<super::l3_audit::Audit<'_>>,
) -> Result<(), String> {
    let mxcsr = options.assume_default_mxcsr;
    let aligned = options.assume_aligned_loads;
    let x86 = matches!(image, Image::Elf(_) | Image::Pe(_));
    if !x86 && (mxcsr || options.specialize.include_initial_data || options.specialize.closed_image) {
        return Err("assume_default_mxcsr, closed_image and specialization include_initial_data require ELF or PE".into());
    }
    if x86 && aligned { return Err("assume_aligned_loads is not available for ELF or PE".into()); }
    let origin = match image {
        Image::Elf(image) if options.specialize.enabled() => Some(executable::specialization_origin(Kind::Elf, image.base, mxcsr)),
        Image::Pe(image) if options.specialize.enabled() => Some(executable::specialization_origin(Kind::Pe, image.base, mxcsr)),
        Image::Elf(image) => Some(image.origin(mxcsr)),
        Image::Pe(image) => Some(image.origin(mxcsr)),
        Image::Real { .. } | Image::N64 { .. } => None,
    };
    let placement = image.placement();
    if let Some(index) = session.as_ref() {
        let contract = &index.header().semantic_contract;
        if x86 {
            executable::check_index_contract(contract, placement, mxcsr)?;
        } else if matches!(image, Image::N64 { .. }) {
            crate::n64::check_index_contracts(contract.placement, placement)?;
        }
    }
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let entry = select(image, &guest, target, session, resources)?;
    let roots = [entry];
    let digest = Some(image.digest());
    let frame = FrameContract::AbiPrivateLocals;
    let resources_opt = Some(resources);
    match image {
        Image::Elf(image) => {
            executable::code_entry(entry.pc, |pc| image.code_end(pc))?;
            let readonly = if options.specialize.enabled() { image.eval_readonly() } else { image.readonly() };
            let mappings = image.mappings();
            let code = image.decode_ranges();
            let scoped = executable::scoped_pseudo(&options, resources.index.is_some());
            let scopes = if scoped { image.decode_scopes() } else { Vec::new() };
            let origin = origin.as_deref().expect("ELF origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = crate::elf::analysis_lifter(mxcsr);
            let initial_data = if options.specialize.include_initial_data {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else { Vec::new() };
            super::inspect_static_with_audit(out, &options, Inspection {
                label: &executable::label(Kind::Elf, mxcsr), target: Target::X86, abi: guest.abi,
                names: &names, roots: &roots, image: ReportImage { origin, digest, placement, mappings: &mappings, readonly: &readonly },
                decode_admission: Some(super::DecodeAdmission { ranges: &code, scopes: &scopes }),
                initial_data: &initial_data, frame, index: resources.index,
                starts: &|at| image.code_end(at.pc).is_some() && (image.functions.contains_key(&at) || at == image.entry
                    || (at.context == arch_x86::LONG && (image.constructors.contains(&at.pc) || image.unwind.contains_key(&at.pc)))),
                local_tables: Some(LocalTables {
                    instruction_starts: &|root| image.local_instruction_starts(root),
                    data_end: &|base, stop| image.table_data_end(base, stop),
                }), resources: resources_opt,
            }, |root, at| {
                if options.specialize.enabled() {
                    executable::admitted_decode(|len| image.overlaps_unverified_bytes(at.pc, len), || image.decode(at, None, &lifter))
                } else if scoped { executable::elf_decode(image, root, at, &lifter) }
                else { image.decode(at, None, &lifter) }
            }, true, false, audit)
        }
        Image::Pe(image) => {
            executable::code_entry(entry.pc, |pc| image.code_end(pc))?;
            let readonly = if options.specialize.enabled() { image.eval_readonly() } else { image.readonly() };
            let mappings = image.mappings();
            let code = image.decode_ranges();
            let scopes = image.decode_scopes();
            let origin = origin.as_deref().expect("PE origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = crate::pe::analysis_lifter(mxcsr);
            let restricted = resources.project.map(|project| project.readonly(&readonly));
            let decoder = PeDecoder::new(image, restricted.as_deref().unwrap_or(&readonly), &lifter, resources.project)?;
            let initial_data = if options.specialize.include_initial_data {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else { Vec::new() };
            super::inspect_static_with_audit(out, &options, Inspection {
                label: &executable::label(Kind::Pe, mxcsr), target: Target::Win64, abi: guest.abi,
                names: &names, roots: &roots, image: ReportImage { origin, digest, placement, mappings: &mappings, readonly: &readonly },
                decode_admission: Some(super::DecodeAdmission { ranges: &code, scopes: &scopes }),
                initial_data: &initial_data, frame, index: resources.index,
                starts: &|at| image.roots.contains(&at), local_tables: None, resources: resources_opt,
            }, |root, at| {
                if options.specialize.enabled() {
                    executable::admitted_decode(|len| image.overlaps_import_slot(at.pc, len), || image.decode_scoped(root, at, &lifter))
                } else { decoder.decode(root, at) }
            }, true, false, audit)
        }
        Image::Real { bytes, path, .. } => {
            let aligned_lifter = arch_gba::assume_aligned_loads();
            let lifter = if aligned { &aligned_lifter } else { guest.lifter };
            if let Some(cartridge) = &guest.cartridge {
                let names = cartridge.select(&[], &[entry.pc], Some(entry.context))?.names;
                let mut names = names;
                if cartridge.executable_symbols().any(|(name, at)| name == target && at == entry) {
                    names.insert(entry, target.to_owned());
                }
                let catalog = cartridge.function_catalog();
                let mappings = real::cartridge_mappings(cartridge);
                let code = real::cartridge_code(cartridge);
                let scoped = executable::scoped_pseudo(&options, resources.index.is_some());
                let scopes = if scoped { real::cartridge_scopes(&catalog) } else { Vec::new() };
                return super::inspect_static_with_audit(out, &options, Inspection {
                    label: real::QUERY_LABEL, target: Target::Gba, abi: guest.abi, names: &names, roots: &roots,
                    image: ReportImage { origin: real::QUERY_ORIGIN, digest, placement, mappings: &mappings, readonly: cartridge.readonly() },
                    decode_admission: Some(super::DecodeAdmission { ranges: &code, scopes: &scopes }),
                    initial_data: &[], frame, index: resources.index,
                    starts: &|at| catalog.contains_key(&at), local_tables: None, resources: resources_opt,
                }, |root, at| {
                    if scoped { real::scoped_decode(cartridge, &catalog, lifter, root, at) }
                    else { cartridge.decode(at, lifter) }
                }, true, aligned, audit);
            }
            let readonly = bytes.get((gba_image::FOLDABLE_START - gba_image::ROM) as usize..).filter(|b| !b.is_empty())
                .map(|bytes| (gba_image::FOLDABLE_START, bytes));
            if let Some(audit) = audit {
                // Raw images admit successors as they are decoded. Keep the two
                // projections' admission sets separate; only the work cap is shared.
                let mut strict = rom::Decoder::for_root(bytes, entry);
                let mut private = rom::Decoder::for_root(bytes, entry);
                return audit.run_stateful(super::l3_audit::Source {
                    entry, abi: guest.abi, view: ir_analysis::view::IrView::Canonical, readonly: readonly.as_slice(),
                    project: None, bodies: &BTreeMap::new(), limits: options.limits, tails: ir_analysis::discover::Tails::REFUSED,
                    resolve_indirect: false, restrict_support: false,
                }, |frame, _, at| match frame {
                    FrameContract::StrictFlatMemory => strict.decode(at, lifter),
                    FrameContract::AbiPrivateLocals => private.decode(at, lifter),
                });
            }
            let mappings = [ImageMapping { guest: Address { context: entry.context, pc: gba_image::ROM }, file_offset: 0, len: bytes.len() as u64 }];
            let names = BTreeMap::from([(entry, rom::root_name(entry, resources.project))]);
            let mut decoder = rom::Decoder::for_root(bytes, entry);
            let code = decoder.decode_ranges();
            super::inspect_static_with_audit(out, &options, Inspection {
                label: &rom::label(path), target: Target::Gba, abi: guest.abi, names: &names, roots: &roots,
                image: ReportImage { origin: rom::ORIGIN, digest, placement, mappings: &mappings, readonly: readonly.as_slice() },
                decode_admission: resources.project.filter(|project| !project.manifest.code.is_empty()).is_none()
                    .then(|| super::DecodeAdmission::ranges(&code)),
                initial_data: &[], frame, index: resources.index,
                starts: &|at| at == entry, local_tables: None, resources: resources_opt,
            }, |_, at| decoder.decode(at, lifter), false, aligned, None)
        }
        Image::N64 { image, digest } => crate::n64::inspect_bound(out, image, digest, entry, options, resources, audit),
    }
}
