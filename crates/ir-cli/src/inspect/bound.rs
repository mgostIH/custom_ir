//! Present the CLI inspection pipeline over resources opened before the request.
use ir_image::ImageBytes;
use std::{collections::BTreeMap, io::Write};

use ir_analysis::{discover::LocalTables, frame::FrameContract, project::Project};
use ir_core::provenance::Address;
use ir_index::{WorkspaceSession, overlay::Overlay};
use ir_report::{brief::CalleeIndex, dossier::{Image as ReportImage, ImageMapping}, pseudo::TracePresentation};

use crate::{eval::{Guest, Literal, cartridge_elf}, image_bytes::Image};
use super::{Inspection, executable::{self, Kind, PeDecoder}, options::Options, real, rom};
use arch_common::MachineTarget;
use ir_image::LoadedExecutable;

#[derive(Clone, Copy)]
pub(crate) struct Resources<'a> {
    pub index: Option<&'a CalleeIndex>,
    pub project: Option<&'a Project>,
    pub overlay: Option<&'a Overlay>,
    pub trace: Option<TracePresentation<'a>>,
    pub receipts: Option<&'a ir_workbench::claim::receipts::Session<'a>>,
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
    let x86 = matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_));
    if !x86 && (mxcsr || options.specialize.include_initial_data || options.specialize.inline_leaves) {
        return Err("assume_default_mxcsr, inline_leaves and specialization include_initial_data require ELF or PE".into());
    }
    if x86 { options.validate_x86_mode(if matches!(image.bytes(), ImageBytes::Elf(_)) { "--elf" } else { "--pe" })?; }
    let origin = match image.bytes() {
        ImageBytes::Elf(image) if options.specialize.enabled() => Some(executable::specialization_origin(Kind::Elf, image.base, mxcsr)),
        ImageBytes::Pe(image) if options.specialize.enabled() => Some(executable::specialization_origin(Kind::Pe, image.base(), mxcsr)),
        ImageBytes::Elf(image) => Some(image.origin(mxcsr)),
        ImageBytes::Pe(image) => Some(image.origin(mxcsr)),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
    };
    let placement = image.placement();
    if let Some(index) = session.as_ref() {
        let contract = &index.header().semantic_contract;
        if x86 {
            ir_workbench::workspace::Identity::image(image).check_executable(contract, executable::mxcsr(mxcsr))?;
        } else {
            ir_workbench::workspace::Identity::image(image).check_index(contract)?;
            if matches!(image.bytes(), ImageBytes::N64(_)) {
                crate::n64::check_index_contracts(contract.placement, placement)?;
            }
        }
    }
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let code = guest.select_with_names(&Literal::Text(target.to_owned()), session, resources.project, resources.overlay)?;
    let entry = code.address();
    if let Some(req_mode) = options.mode
        && entry.context != req_mode
    {
        return Err(format!(
            "target {target:?} has context {}, conflicting with requested mode {}",
            entry.context.0, req_mode.0
        ));
    }
    let roots = [entry];
    let digest = Some(image.digest());
    let admitted = image;
    let frame = FrameContract::AbiPrivateLocals;
    let resources_opt = Some(resources);
    match image.bytes() {
        ImageBytes::Elf(image) => {
            executable::code_entry(code, |pc| image.code_end(pc))?;
            let scoped = executable::compact_pseudo(&options) && resources.index.is_some();
            let loaded = LoadedExecutable::Elf(image);
            let (readonly, readonly_contract) = executable::readonly(loaded, &options, scoped);
            let mappings = crate::image_bytes::report_mappings(admitted);
            let code = admitted.executable().ranges();
            let scopes = if scoped { admitted.executable().scopes() } else { &[] };
            let numeric = if scoped { loaded.numeric_subset(resources.project) } else { None };
            let origin = origin.as_deref().expect("ELF origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = ir_image::elf::analysis_lifter(mxcsr);
            let initial_data = if options.specialize.include_initial_data {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else { Vec::new() };
            super::inspect_static_with_audit(out, &options, Inspection {
                label: &executable::label(Kind::Elf, mxcsr), target: MachineTarget::X86_SYSV, abi: guest.abi,
                names: &names, roots: &roots, image: ReportImage { origin, digest, placement, mappings: &mappings, readonly: &readonly, readonly_contract },
                decode_admission: Some(super::DecodeAdmission { ranges: code, scopes,
                    numeric_readonly: numeric.as_deref(), executable: Some(loaded), ..Default::default() }),
                initial_data: &initial_data, frame, index: resources.index,
                starts: &|at| executable::elf_start(image, at),
                local_tables: Some(LocalTables {
                    instruction_starts: &|root| image.local_instruction_starts(root),
                    data_range: &|base, stop| image.table_data_range(base, stop),
                }), same_function: None, resources: resources_opt,
            }, executable::elf_listing_decoder(image, &lifter, &options, scoped), true, false, audit)
        }
        ImageBytes::Pe(image) => {
            executable::code_entry(code, |pc| image.code_end(pc))?;
            let scoped = executable::compact_pseudo(&options) && resources.index.is_some();
            let loaded = LoadedExecutable::Pe(image);
            let (readonly, readonly_contract) = executable::readonly(loaded, &options, scoped);
            let numeric = if scoped { loaded.numeric_subset(resources.project) } else { None };
            let purpose = executable::pe_decode_purpose(&options);
            let mappings = crate::image_bytes::report_mappings(admitted);
            let code = admitted.executable().ranges();
            let scopes = admitted.executable().scopes();
            let origin = origin.as_deref().expect("PE origin");
            let names = executable::names(&image.functions, &image.imports);
            let lifter = ir_image::pe::analysis_lifter(mxcsr);
            let restricted = resources.project.map(|project| project.readonly(&readonly));
            let decoder = PeDecoder::new(image, restricted.as_deref().unwrap_or(&readonly), &lifter, resources.project)?;
            let initial_data = if options.specialize.include_initial_data {
                executable::initial_for_index(image.initial_data_spans(), &readonly)
            } else { Vec::new() };
            super::inspect_static_with_audit(out, &options, Inspection {
                label: &executable::label(Kind::Pe, mxcsr), target: MachineTarget::X86_WIN64, abi: guest.abi,
                names: &names, roots: &roots, image: ReportImage { origin, digest, placement, mappings: &mappings, readonly: &readonly, readonly_contract },
                decode_admission: Some(super::DecodeAdmission { ranges: code, scopes,
                    numeric_readonly: numeric.as_deref(), executable: Some(loaded), ..Default::default() }),
                initial_data: &initial_data, frame, index: resources.index,
                starts: &|at| image.roots.contains(&at), local_tables: None, same_function: None, resources: resources_opt,
            }, |root, at| decoder.decode(root, at, purpose), true, false, audit)
        }
        ImageBytes::Gba { rom: bytes, .. } => {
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
                let scoped = resources.index.is_some() && executable::compact_pseudo(&options);
                let map = real::cartridge_map(cartridge, &catalog, scoped)?;
                let fn_scopes = real::cartridge_scopes(&catalog);
                let same_function = |entry: Address, target: Address| super::scopes_contain(&fn_scopes, entry, target);
                return super::inspect_static_with_audit(out, &options, Inspection {
                    label: real::QUERY_LABEL, target: MachineTarget::GBA, abi: guest.abi, names: &names, roots: &roots,
                    image: ReportImage { origin: real::QUERY_ORIGIN, digest, placement, mappings: &mappings, readonly: cartridge.readonly(), readonly_contract: Default::default() },
                    decode_admission: Some(super::DecodeAdmission { ranges: &code, scopes: map.scopes(), ..Default::default() }),
                    initial_data: &[], frame, index: resources.index,
                    starts: &|at| catalog.contains_key(&at), local_tables: None, same_function: Some(&same_function), resources: resources_opt,
                }, |root, at| map.decode_scoped(root, at, lifter), true, aligned, audit);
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
                let mappings = crate::image_bytes::report_mappings(admitted);
                let same_function = |entry: Address, target: Address| super::scopes_contain(fn_scopes, entry, target);
                let _ = lifter;
                return super::inspect_static_with_audit(out, &options, Inspection {
                    label: real::QUERY_LABEL, target: MachineTarget::GBA, abi: guest.abi, names: &names, roots: &roots,
                    image: ReportImage { origin: real::QUERY_ORIGIN, digest, placement, mappings: &mappings, readonly: &readonly, readonly_contract: Default::default() },
                    decode_admission: Some(super::DecodeAdmission { ranges: code, scopes: fn_scopes, ..Default::default() }),
                    initial_data: &[], frame, index: None,
                    starts: &|at| catalog.contains_key(&at), local_tables: None, same_function: Some(&same_function), resources: resources_opt,
                }, |_, at| {
                    let Ok(pc) = image.target().pc(at.context, at.pc) else { return Ok(None) };
                    if aligned
                        && let ImageBytes::Gba { rom, .. } = image.bytes()
                    {
                        let ranges = image.executable().ranges();
                        let past = ranges.partition_point(|r| r.start <= at.pc);
                        let Some(range) = ranges[..past].last().filter(|r| at.pc < r.end && r.context == at.context.0)
                        else {
                            return Ok(None);
                        };
                        let slice = &rom[(at.pc - gba_image::ROM) as usize..(range.end - gba_image::ROM) as usize];
                        return lifter.lift(arch_common::Window { address: at, bytes: slice }).map(Some);
                    }
                    image.decode(pc).map_err(|e| e.to_string())
                }, true, aligned, audit);
            }
            let readonly = ir_image::foldable_rom(bytes);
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
                label: &rom::label(&image.path), target: MachineTarget::GBA, abi: guest.abi, names: &names, roots: &roots,
                image: ReportImage { origin: rom::ORIGIN, digest, placement, mappings: &mappings, readonly: readonly.as_slice(), readonly_contract: Default::default() },
                decode_admission: resources.project.filter(|project| !project.manifest.code.is_empty()).is_none()
                    .then(|| super::DecodeAdmission::ranges(&code)),
                initial_data: &[], frame, index: resources.index,
                starts: &|at| at == entry, local_tables: None, same_function: None, resources: resources_opt,
            }, |_, at| decoder.decode(at, lifter), false, aligned, None)
        }
        ImageBytes::N64(boot) => crate::n64::inspect_bound(out, boot, image.digest(), entry, options, resources, audit),
    }
}
