//! Rendering over an already loaded guest; no request-time file opens.
use std::{borrow::Cow, collections::{BTreeMap, BTreeSet}, io::Write};

use ir_analysis::{
    Pc, discover::{Limits, Tails, discover_scoped}, frame::FrameContract,
    view::{IrView, prepare_module},
};
use ir_core::provenance::Address;
use ir_index::{WorkspaceSession, overlay::{Overlay, parse_pc}};
use ir_report::{brief::CalleeIndex, dossier::{Image as ReportImage, ImageMapping, Input, Supplements}};

use crate::{eval::{Guest, Literal, cartridge_elf}, image_bytes::Image};
use crate::format::Format;

pub(crate) struct Options<'a> {
    pub target: String,
    pub format: Format,
    pub strict: bool,
    pub verbose: bool,
    pub smt_prune: bool,
    pub index: Option<&'a CalleeIndex>,
    pub overlay: Option<&'a Overlay>,
    pub trace: Option<ir_report::pseudo::TracePresentation<'a>>,
}

pub(crate) fn render(out: &mut impl Write, image: &Image, mut session: Option<&mut WorkspaceSession>,
    options: Options<'_>,
) -> Result<(), String> {
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let target = &options.target;
    let entry = if parse_pc(target).is_some() && (target.starts_with(|c: char| c.is_ascii_digit()) || target.contains("/ctx")) {
        guest.select(&Literal::Text(options.target.clone()), session)?
    } else {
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
            Image::Pe(image) => for (name, at) in super::executable::pe_symbols(image) { consider(name, at); },
            Image::Elf(image) => {
                for (&at, (name, _)) in &image.functions { consider(name, at); }
                for (name, at) in &image.function_aliases { consider(name, *at); }
            }
            Image::Real { .. } if let Some(cartridge) = &guest.cartridge => {
                for (name, at) in cartridge.executable_symbols() { consider(name, at); }
            }
            Image::Real { .. } | Image::N64 { .. } => {}
        }
        if let Some(overlay) = options.overlay {
            for (key, note) in &overlay.functions {
                if let Some((name, pc)) = note.name.as_deref().zip(parse_pc(key)) { consider(name, pc.into()); }
            }
        }
        match matches.len() {
            1 => *matches.first().expect("one candidate"),
            0 => guest.select(&Literal::Text(options.target.clone()), session)?,
            _ => return Err(format!("ambiguous function {target:?}: {:?}; use PC/context", matches.iter().take(12).collect::<Vec<_>>())),
        }
    };
    let (isa, module, readonly) = match image {
        Image::Pe(image) => ("x86", "PE32+", Cow::Owned(image.readonly())),
        Image::Elf(image) => ("x86", "ELF64", Cow::Owned(image.readonly())),
        Image::Real { bytes, .. } => ("gba", "cartridge", guest.cartridge.as_ref().map_or_else(|| {
            Cow::Owned(bytes.get((gba_image::FOLDABLE_START - gba_image::ROM) as usize..).filter(|b| !b.is_empty())
                .map_or_else(Vec::new, |data| vec![(gba_image::FOLDABLE_START, data)]))
        }, |rom| Cow::Borrowed(rom.readonly()))),
        Image::N64 { .. } => ("mips", "N64 boot payload", Cow::Borrowed(&[][..])),
    };
    let origin = match image {
        Image::Pe(image) => Cow::Owned(image.origin(false)),
        Image::Elf(image) => Cow::Owned(image.origin(false)),
        Image::Real { .. } => Cow::Borrowed("startup-bound cartridge; immutable ROM except the header"),
        Image::N64 { image, .. } if options.format == Format::IrJson => Cow::Owned(format!(
            "startup-bound boot payload ({}, file offsets refer to normalized z64 bytes); no immutable RAM assumption", image.order)),
        Image::N64 { .. } => Cow::Borrowed("startup-bound mapped boot payload; no immutable RAM assumption"),
    };
    let pe_lifter = crate::pe::analysis_lifter(false);
    let elf_lifter = crate::elf::analysis_lifter(false);
    let pe = if let Image::Pe(image) = image {
        Some(super::executable::PeDecoder::new(image, &readonly, &pe_lifter, None)?)
    } else { None };
    let mut raw = if let Image::Real { bytes, .. } = image && guest.cartridge.is_none() {
        Some(super::rom::Decoder::for_root(bytes, entry))
    } else { None };
    let frame = FrameContract::AbiPrivateLocals;
    let roots = [entry];
    let indexed = options.index.is_some();
    let limits = Limits { max_functions: if indexed || options.format == Format::IrJson { 1 } else { 16 }, ..Limits::default() };
    let named = |at: Address| match image {
        Image::Pe(image) => image.functions.get(&at).map(|(name, _)| name.as_str()).or_else(|| image.imports.get(&at.pc).map(String::as_str)),
        Image::Elf(image) => image.functions.get(&at).map(|(name, _)| name.as_str()).or_else(|| image.imports.get(&at.pc).map(String::as_str)),
        Image::Real { .. } | Image::N64 { .. } => None,
    };
    let starts = |at| named(at).is_some();
    let discovery = discover_scoped(&roots, guest.abi, &readonly, limits,
        |root, at| {
            if let Some(pe) = &pe { pe.decode(root, at) }
            else if let Image::Elf(image) = image { image.decode(at, None, &elf_lifter) }
            else if let Some(raw) = &mut raw { raw.decode(at, guest.lifter) }
            else { guest.decode_machine(root, at) }
        }, None, Tails { starts: &starts, contract: frame, ..Tails::REFUSED })?;
    if !discovery.functions.contains_key(&entry) {
        let reason = discovery.diagnostics.iter().find(|d| d.function == entry);
        return Err(format!("no executable body at {}: {:?}", Pc::from(entry), reason.map(|d| &d.kind)));
    }
    let view = IrView::Canonical;
    let mut prepared = prepare_module(&discovery, guest.abi, frame, view, None, Default::default())?;
    let proofs = options.smt_prune.then(|| super::smt_prune::prepare(&mut prepared, guest.abi, view, frame, &readonly,
        Some(&roots), Default::default())).transpose()?;
    let (analysis, _) = prepared.analyze_for_report(guest.abi, 100_000, frame, &readonly)?;
    let mut names = BTreeMap::new();
    for &at in discovery.functions.keys().chain(discovery.edges().iter().map(|edge| &edge.target)) {
        if let Some(name) = named(at) { names.entry(at).or_insert_with(|| name.to_owned()); }
    }
    let reg = |id| guest.lifter.register(id).map(|desc| desc.name);
    let mappings = if options.format == Format::IrJson {
        match image {
            Image::Pe(image) => image.mappings(),
            Image::Elf(image) => image.mappings(),
            Image::Real { bytes, .. } => {
                if let Some(cartridge) = &guest.cartridge { super::real::cartridge_mappings(cartridge) }
                else {
                    [arch_gba::ARM, arch_gba::THUMB].into_iter().map(|context| ImageMapping {
                        guest: Address { context, pc: gba_image::ROM }, file_offset: 0, len: bytes.len() as u64,
                    }).collect()
                }
            }
            Image::N64 { image, .. } => {
                let span = image.kernel_range();
                vec![ImageMapping { guest: image.entry, file_offset: crate::n64::image::BOOT_START as u64,
                    len: span.end - span.start }]
            }
        }
    } else { Vec::new() };
    let input = Input {
        module, isa, abi_name: guest.abi.name, abi: guest.abi,
        image: ReportImage { origin: &origin, digest: Some(image.digest()), mappings: &mappings, readonly: &readonly },
        discovery: &discovery, view, functions: &prepared.functions, provenance: &prepared.provenance, analysis: &analysis,
        memory: ir_passes::MemoryContract::Normal, frame, limits,
        supplements: Supplements { names: Some(&names), reg_names: Some(&reg), index: options.index,
            report_roots: Some(&roots), trace: options.trace, ..Default::default() },
    };
    if options.format == Format::IrJson { return ir_report::ir_json::write(out, &input).map_err(|e| e.to_string()); }
    super::write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
        strict: options.strict, verbose: options.verbose, proofs: proofs.as_ref(), ..Default::default()
    }, options.overlay)
}
