//! `custom-ir inspect`: one GBA (or fixture) guest address space; hardware mode
//! also replays captured observations. `custom-ir query` reuses its index path.
use std::{collections::{BTreeMap, BTreeSet}, io::Write};

use arch_common::{Abi, Lifted};
use ir_report::{brief::CalleeIndex, dossier::{Image, Input, Supplements}};
use ir_analysis::{discover::discover_scoped, view::IrView, frame::FrameContract, project::Project, view::prepare_module};
use ir_core::{ast::Function, provenance::Address};
use ir_passes::MemoryContract;
use ir_sat::resolve::PathSatResolver;

pub(crate) mod bound;
mod dossier;
pub(crate) use dossier::indexed_hardware;
pub(crate) mod executable;
pub mod fixture;
mod hybrid;
mod index;
pub(crate) mod l3_audit;
pub(crate) mod options;
mod real;
pub(crate) use real::{cartridge_admission, cartridge_map};
mod report;
mod rom;
pub(crate) mod slice_view;
pub(crate) mod specialize_view;
pub(crate) mod smt_prune;
pub mod target;

use crate::format::Format;
use crate::image_bytes::{LoadedExecutable, RealPath};
use options::{Options, Source, USAGE, View};
use target::Target;

impl Target {
    const fn rule_packs(self) -> ir_passes::saturate::RulePacks {
        use ir_passes::saturate::RulePacks;
        match self { Self::Gba => RulePacks::for_gba(), Self::X86 | Self::Win64 => RulePacks::for_x86() }
    }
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
    fn ranges(ranges: &'a [ir_analysis::project::CodeRange]) -> Self {
        Self { ranges, ..Self::default() }
    }

    fn code(self, project: Option<&Project>) -> std::borrow::Cow<'a, [ir_analysis::project::CodeRange]> {
        match project.filter(|p| !p.manifest.code.is_empty()) {
            Some(p) => std::borrow::Cow::Owned(p.intersect_code(self.ranges)),
            None => std::borrow::Cow::Borrowed(self.ranges),
        }
    }

    /// Recording the archive's actual inputs does not grant permission to
    /// consume them. In particular an empty concrete view has a real digest
    /// representation but cannot certify indexed register dataflow.
    fn capture(self, readonly: &[(u64, &[u8])], code: &[ir_analysis::project::CodeRange]) -> ir_index::ImageAdmission {
        let admission = ir_index::ImageAdmission::from_scoped_ranges(code, self.scopes, readonly);
        self.numeric_readonly.map_or(admission, |spans| admission.with_eval_readonly(spans))
    }

    fn register_admission(self, readonly: &[(u64, &[u8])], project: Option<&Project>) -> Option<ir_index::ImageAdmission> {
        let code = self.code(project);
        if let Some(executable) = self.executable {
            let concrete = if executable.split_readonly() { self.numeric_readonly? } else { readonly };
            if !executable.admits_numeric(&code, concrete) { return None; }
        }
        Some(self.capture(readonly, &code))
    }
}

#[derive(Clone, Copy)]
struct Inspection<'a> {
    label: &'a str,
    target: Target,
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
    resources: Option<bound::Resources<'a>>,
}

impl<'a> Inspection<'a> {
    // Keep the dispatch view for matching the snapshot contract. Never
    // substitute its synthetic bindings into the compact listing itself.
    fn report_image(self, options: &Options) -> Image<'a> {
        let mut image = self.image;
        if executable::compact_pseudo(options)
            && let Some(DecodeAdmission { numeric_readonly, executable: Some(executable), .. }) = self.decode_admission
        {
            // With identical numeric and dispatch mappings there is no
            // separate subset. Both paths use the final project restriction.
            if let Some(concrete) = numeric_readonly { image.readonly = concrete; }
            let relro = matches!(executable, LoadedExecutable::Elf(elf) if elf.includes_eval_relro(image.readonly));
            image.readonly_contract = executable::eval_contract(options, relro);
        }
        image
    }

    fn project(self, options: &'a Options) -> Option<&'a Project> {
        self.resources.and_then(|r| r.project).or(options.project.as_ref())
    }
}

fn load_index(options: &Options, target: Target, digest: Option<&str>) -> Result<Option<CalleeIndex>, String> {
    let Some(path) = &options.index_file else { return Ok(None); };
    let (isa, abi) = target.identity();
    let digest = digest.ok_or("--index requires an image SHA-1")?;
    let result = std::fs::File::open(path)
        .map_err(|error| error.to_string())
        .and_then(|file| CalleeIndex::read(std::io::BufReader::new(file), digest, isa, abi));
    result.map(Some).map_err(|error| format!("{}: {error}", path.display()))
}

#[derive(Default)]
struct Declarations {
    bodies: BTreeMap<Address, Function>,
    contracts: Vec<String>,
    identities: Vec<ir_index::EntryIdentity>,
}

impl Declarations {
    fn new(project: Option<&Project>, abi: &Abi<'_>, target: Target) -> Result<Self, String> {
        let mut contracts = Vec::new();
        let bodies = ir_index::driver::declared_bodies(project, abi, &|reg| target.register_width(reg), &mut contracts)?;
        if !bodies.is_empty() {
            // Declarations use IR returns and cannot model a machine stack pop.
            ir_analysis::frame::bare_return(abi).map_err(|error| format!("declared bodies: {error}"))?;
        }
        let identities = ir_index::driver::declaration_identities(&bodies, &ir_index::driver::declared_allocators(project));
        Ok(Self { bodies, contracts, identities })
    }
}

fn inspect(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    mut decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolve_indirect: bool,
) -> Result<(), String> {
    inspect_static(out, options, module, |_, at| decode(at), resolve_indirect, options.assume_aligned_loads)
}

fn inspect_static(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolve_indirect: bool,
    aligned: bool,
) -> Result<(), String> {
    inspect_static_with_audit(out, options, module, decode, resolve_indirect, aligned, None)
}

fn inspect_static_with_audit(
    out: &mut impl Write, options: &Options, module: Inspection<'_>,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, resolve_indirect: bool, aligned: bool,
    audit: Option<l3_audit::Audit<'_>>,
) -> Result<(), String> {
    // ELF process entry is 16-byte aligned, whereas a normal call pushes
    // eight bytes first. A shared analysis of both can assume only mod 8.
    let entry_abi;
    let module = if let Some(LoadedExecutable::Elf(elf)) = module.decode_admission.and_then(|a| a.executable)
        && module.roots.contains(&elf.entry)
    {
        entry_abi = Abi { entry_stack: None, ..*module.abi };
        Inspection { abi: &entry_abi, ..module }
    } else { module };
    let Inspection { target, abi, roots, image, frame, starts, local_tables, .. } = module;
    if options.directional_or_specialized() && roots.len() != 1 {
        return Err("directional slicing and specialization require exactly one root (--function or --entry)".into());
    }
    let restricted;
    let mut image = image;
    let mut frame = frame;
    let project = module.project(options);
    if let Some(project) = project {
        let (isa, name) = target.identity();
        project.check_image(image.digest.ok_or("project requires image identity")?, isa, name)?;
        restricted = project.readonly(image.readonly);
        if options.specialize.include_initial_data && project.manifest.memory.iter()
            .filter(|range| range.kind == ir_analysis::project::MemoryKind::Mmio)
            .any(|range| module.initial_data.iter().any(|&(base, bytes)|
                base < range.end && range.start < base.saturating_add(bytes.len() as u64)))
        {
            return Err("--include-initial-data overlaps project MMIO; those bytes cannot be assumed ordinary RAM".into());
        }
        image.readonly = &restricted;
        frame = index::project_contract(project, frame)?;
        if options.export_ir.is_some() && roots.iter().any(|entry| project.contracts.contains_key(entry)) {
            return Err("standalone IR export cannot encode a declared body assumption".into());
        }
    }
    let mut tails_enabled = true;
    if let Some(query) = &options.direction_slice {
        let mem2reg = matches!(options.view, View::Clean { private_stack: true });
        frame = query.frame(frame, project, mem2reg);
        tails_enabled = slice_view::generic_reason(slice_view::non_ram(project, matches!(target, Target::Gba)),
            frame, query.memory()).is_none();
    }
    let declared = options.declared.get_or_init(|| Declarations::new(
        project.filter(|_| options.export_ir.is_none()), abi, target))
        .as_ref().map_err(Clone::clone)?;
    let indexed_roots = options.root_only && module.index.is_some() || options.directional_or_specialized();
    let limits = root_limits(options.limits, roots, indexed_roots);
    let tails = ir_analysis::discover::Tails { starts, contract: frame, enabled: tails_enabled, local_tables, numeric_readonly: None };
    if let Some(audit) = audit {
        let [entry] = *roots else { return Err("L3 explanation requires exactly one root".into()); };
        return audit.run(l3_audit::Source { entry, abi, view: IrView::Canonical, readonly: image.readonly,
            project, bodies: &declared.bodies, limits, tails, resolve_indirect, restrict_support: true }, decode);
    }
    let module = Inspection { image, frame, ..module };
    let image = module.report_image(options);
    let mut lift = SpecializationLift::new(module, options);
    let mut resolver = PathSatResolver::default();
    let mut discover_decode = |root, at| {
        if indexed_roots && !roots.contains(&root) { return Ok(None); }
        let mut unit = decode(root, at)?;
        if options.specialize.enabled() && let Some(unit) = &mut unit { lift.prepare(at, unit)?; }
        Ok(unit)
    };
    let resolver = resolve_indirect.then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver);
    let mut discovered = if let Some(project) = project {
        if options.specialize.enabled() {
            project.discover_with_declared_precise(roots, abi, image.readonly, limits, &mut discover_decode, resolver, &declared.bodies, tails)?
        } else {
            project.discover_with_declared(roots, abi, image.readonly, limits, &mut discover_decode, resolver, &declared.bodies, tails)?
        }
    } else if options.specialize.enabled() {
        ir_analysis::discover::discover_scoped_precise(roots, abi, image.readonly, limits, &mut discover_decode, resolver, tails)?
    } else {
        discover_scoped(roots, abi, image.readonly, limits, &mut discover_decode, resolver, tails)?
    };
    discovered.diagnostics.retain(|d| !lift.status_guard(d));
    report_discovery(out, options, module, &discovered, declared, decode, aligned)
}

struct SpecializationLift {
    x86: bool,
    token_widths: Option<Vec<ir_core::ast::Width>>,
    guards: BTreeSet<Address>,
}

impl SpecializationLift {
    fn new(module: Inspection<'_>, options: &Options) -> Self {
        let presentation = options.format == Format::Pseudo && !options.pseudo_strict
            && module.frame == FrameContract::AbiPrivateLocals;
        Self {
            x86: matches!(module.target, Target::X86 | Target::Win64),
            token_widths: (options.specialize.enabled() && !presentation)
                .then(|| crate::eval_lift::token_widths(module.abi, module.target.lifter())),
            guards: BTreeSet::new(),
        }
    }

    fn prepare(&mut self, at: Address, unit: &mut Lifted) -> Result<(), String> {
        if let Some(widths) = &self.token_widths {
            if self.x86 {
                let unsupported = |unit: &Lifted| unit.function.blocks.iter().any(|b|
                    matches!(b.term, ir_core::ast::Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)));
                let supported = !unsupported(unit);
                crate::eval_lift::prepare_x86(unit)?;
                if supported && unsupported(unit) { self.guards.insert(at); }
            }
            crate::eval_lift::preserve_uses(unit, widths)?;
        } else if self.x86 && unit.exits.call_site().is_none() {
            crate::eval_lift::normalize_x86(unit)?;
        }
        Ok(())
    }

    // Discovery reports both unimplemented machine instructions and an
    // explicit validity failure as UnsupportedInstruction. Only the latter
    // was introduced here, and remains an executable, sourced trap edge.
    fn status_guard(&self, d: &ir_analysis::discover::Diagnostic) -> bool {
        d.kind == ir_analysis::discover::DiagnosticKind::UnsupportedInstruction
            && d.target.is_none() && self.guards.contains(&d.source)
    }
}

pub(crate) fn root_limits(mut limits: ir_analysis::discover::Limits, roots: &[Address], indexed_roots: bool) -> ir_analysis::discover::Limits {
    if indexed_roots { limits.max_functions = limits.max_functions.min(roots.len()); }
    limits
}

fn report_discovery(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    discovered: &ir_analysis::discover::Discovery,
    declared: &Declarations,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    aligned: bool,
) -> Result<(), String> {
    let Inspection { label, target, abi, names, roots, frame, index: callee_index, .. } = module;
    let image = module.report_image(options);
    let project = module.project(options);
    let view = match options.view {
        View::Canonical => IrView::Canonical,
        View::Guided => IrView::FactGuided,
        View::Clean { private_stack } => IrView::Clean { private_stack,
            packs: project.and_then(|p| p.manifest.selected_rule_packs()).unwrap_or_else(|| target.rule_packs()) },
    };
    if options.directional_or_specialized() {
        let [entry] = *roots else { return Err("directional slicing and specialization require exactly one root".into()); };
        let function = discovered.functions.get(&entry).ok_or_else(|| format!("root {entry:?} has no lifted body"))?;
        if let Some(query) = &options.direction_slice {
            let source = discovered.provenance.get(&entry).ok_or("lifted root has no provenance map")?;
            let selected;
            let (function, source) = if view == IrView::Canonical { (function, source) } else {
                selected = ir_analysis::view::prepare(function, source, abi, frame, view)?;
                (&selected.0, &selected.1)
            };
            if discovered.is_declared(entry) {
                return Err("directional slicing requires a lifted L1 body, not a declared replacement".into());
            }
            return slice_view::run(slice_view::Body {
                entry, name: names.get(&entry).unwrap_or(&function.name), function, source, discovery: discovered,
                lifter: target.lifter(), abi, view, frame, memory: query.memory(), image_contract: image.origin,
                aligned_loads: aligned && matches!(target, Target::Gba),
                non_ram: slice_view::non_ram(project, matches!(target, Target::Gba)),
            }, query)?.write(out, options.format == Format::Json);
        }
        if options.specialize.closed_image && project.is_some() {
            return Err("--closed-image does not admit project memory or body replacements".into());
        }
        let mut leaves = BTreeMap::new();
        let mut resolve = |block, target| {
            let source = discovered.provenance.get(&entry)?.get(&ir_core::provenance::Site::Term(block))?.first()?;
            let unit = decode(entry, source.address).ok()??;
            let (_, resume) = unit.exits.call_site()?;
            if leaves.len() >= 16 && !leaves.contains_key(&target) { return None; }
            let (function, provenance) = leaves.entry(target).or_insert_with(|| {
                // No ambient data assumptions in the leaf: transfer uses the
                // caller's current store facts, not the initial image anew.
                let limits = ir_analysis::discover::Limits { max_functions: 1,
                    max_blocks_per_function: options.limits.max_blocks_per_function.min(256), max_indirect_targets: 0 };
                let mut lift = SpecializationLift::new(module, options);
                let mut leaf = ir_analysis::discover::discover_scoped_precise(&[target], abi, &[], limits, |root, at| {
                    if root != target { return Ok(None); }
                    let mut unit = decode(root, at)?;
                    if let Some(unit) = &mut unit { lift.prepare(at, unit)?; }
                    Ok(unit)
                }, None, ir_analysis::discover::Tails::REFUSED).ok()?;
                if leaf.diagnostics.iter().any(|d| !lift.status_guard(d)
                    && !matches!(d.kind, ir_analysis::discover::DiagnosticKind::MachineReturn)) {
                    return None;
                }
                Some((std::sync::Arc::new(leaf.functions.remove(&target)?),
                    std::sync::Arc::new(leaf.provenance.remove(&target)?)))
            }).clone()?;
            Some(ir_passes::specialize::Leaf { function, provenance, resume })
        };
        return specialize_view::write(out, &options.specialize, options.format, specialize_view::Context {
            entry, module: label, image, initial_data: module.initial_data, target: target.identity(), lifter: target.lifter(),
            abi, discovery: discovered, names: Some(names), reg_names: target.reg_names(), frame, limits: options.limits,
            aligned_loads: aligned && matches!(target, Target::Gba), verbose: options.verbose,
            assume_default_mxcsr: executable::mxcsr(options.assume_default_mxcsr),
            strict: options.pseudo_strict, smt_prune: options.smt_prune,
        }, &mut resolve);
    }
    let mut prepared = prepare_module(discovered, abi, frame, view)?;
    if let Some(path) = &options.export_ir {
        let [root] = roots else { return Err("--export-ir requires exactly one root".into()); };
        return crate::emit::export(path, *root, &prepared);
    }
    let proofs = options.smt_prune.then(|| smt_prune::prepare(&mut prepared, abi, view, frame, image.readonly,
        options.root_only.then_some(roots), !declared.contracts.is_empty()
            || discovered.functions.keys().any(|&entry| discovered.is_declared(entry)))).transpose()?;
    let supplements = Supplements { names: Some(names), project,
        index: callee_index, declared_contracts: &declared.contracts,
        assume_default_mxcsr: executable::mxcsr(options.assume_default_mxcsr),
        register_admission: callee_index.filter(|_| options.format == Format::Pseudo)
            .and(module.decode_admission).and_then(|admission| admission.register_admission(module.image.readonly, project)),
        register_declarations: &declared.identities,
        assume_aligned_loads: aligned && matches!(target, Target::Gba), ..Default::default() };
    if options.emit_ir && options.format == Format::Text && options.slices.is_empty() {
        writeln!(out, "// {label}; view={view:?}; aligned loads={aligned}").map_err(|e| e.to_string())?;
        return crate::emit::functions(out, &prepared, discovered, &supplements);
    }
    let (analysis, types) = match prepared.analyze_for_report(abi,100_000,frame,image.readonly) {
        Err(reason) if options.emit_ir && !options.summary_only && options.slices.is_empty() => return crate::emit::without_analysis(out,&prepared,discovered,&supplements,options.format,&reason),
        result => result?,
    };
    let type_notice = (!types.partial_regions.is_empty() || !types.widened_regions.is_empty()
        || !types.reduced_summaries.is_empty() || !types.withheld_summaries.is_empty()).then(|| format!(
        "type-analysis budget: partial types ({} functions in partial regions, {} widened; {} callee summaries reduced, {} withheld). Lifted IR and effects are retained.",
        types.partial_regions.len(), types.widened_regions.len(), types.reduced_summaries.len(), types.withheld_summaries.len(),
    ));
    let supplements = Supplements { type_notice: type_notice.as_deref(), ..supplements };
    emit(out, options, target, roots, Input {
        module: label,
        isa: target.identity().0,
        abi_name: target.identity().1,
        abi,
        image,
        discovery: discovered,
        view,
        functions:&prepared.functions,
        provenance:&prepared.provenance,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: options.limits,
        supplements,
    }, proofs.as_ref(), module.resources)
}

fn emit(
    out: &mut impl Write, options: &Options, target: Target, roots: &[Address], input: Input<'_>,
    proofs: Option<&BTreeMap<Address, ir_report::pseudo::FunctionProofs>>,
    resources: Option<bound::Resources<'_>>,
) -> Result<(), String> {
    let supplements = Supplements {
        hardware: dossier::hardware_map(target),
        reg_names: Some(target.reg_names()),
        emit_ir: options.emit_ir,
        slice_only: options.slice_only,
        summary_only: options.summary_only,
        report_roots: options.root_only.then_some(roots),
        ..input.supplements
    };
    let input = Input { supplements, ..input };
    if let Some(resources) = resources {
        let input = Input { supplements: Supplements { trace: resources.trace, ..input.supplements }, ..input };
        return match options.format {
            Format::Pseudo => write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
                strict: options.pseudo_strict, verbose: options.verbose, proofs, ..Default::default()
            }, resources.overlay),
            Format::IrJson => ir_report::ir_json::write(out, &input).map_err(|error| error.to_string()),
            Format::Text | Format::Brief | Format::Dossier | Format::Json | Format::Ir => Err("unsupported bound report format".into()),
        };
    }
    let mut queried = Vec::new();
    let mut unmatched = Vec::new();
    for seed in &options.slices {
        let requests = ir_report::dossier::query_focus(&input, roots, seed)?;
        if requests.is_empty() { unmatched.push(seed); }
        queried.extend(requests);
    }
    let input = Input { supplements: Supplements { focus: &queried, ..input.supplements }, ..input };
    let trace = options.trace_path.as_deref().map(|path| ir_index::trace::Trace::load(std::path::Path::new(path),
        input.image.digest.ok_or("--trace requires an image SHA-1")?,
        input.image.placement.load_base())?.bind_isa(input.isa)).transpose()?;
    let input = Input { supplements: Supplements { trace: trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation {
        trace, classes: &options.trace_classes,
    }), ..input.supplements }, ..input };
    let overlay = options.overlay.load(options.index.project.as_deref(), input.image.digest)?;
    if let Some(overlay) = &overlay {
        let base = if input.isa == "x86" {
            (input.image.placement != ir_index::ImagePlacement::Unmapped).then(|| input.image.placement.load_base())
        } else { Some(0) };
        overlay.check_base(base)?;
    }
    match options.format {
        Format::Pseudo => write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
            strict: options.pseudo_strict, verbose: options.verbose, proofs, ..Default::default()
        }, overlay.as_ref())?,
        Format::IrJson => ir_report::ir_json::write(out, &input).map_err(|error| error.to_string())?,
        Format::Dossier => {
            dossier::write(out, input)?;
            for seed in unmatched {
                ir_report::dossier::write_row(out, &serde_json::json!({
                    "kind": "focus_no_match", "seed": seed,
                    "reason": "no_matching_site_in_reported_view",
                })).map_err(|error| error.to_string())?;
            }
        }
        Format::Brief | Format::Text => {
            if options.format == Format::Brief {
                ir_report::brief::write_with_verbosity(out, &input, options.verbose).map_err(|error| error.to_string())?;
                if let Some(overlay) = &overlay { write_overlay_notes(out, &input, overlay).map_err(|error| error.to_string())?; }
            } else {
                report::show_text(out, &input, target)?;
                if options.emit_ir {
                    ir_report::brief::write_all_ir(out, &input).map_err(|error| error.to_string())?;
                }
                ir_report::brief::write_focus(out, &input).map_err(|error| error.to_string())?;
            }
            for seed in unmatched {
                writeln!(out, "Focus {seed}: no matching site in the reported L1").map_err(|error| error.to_string())?;
            }
        }
        Format::Json | Format::Ir => unreachable!("analysis-only format handled before ordinary reports"),
    }
    Ok(())
}

pub(crate) fn write_pseudo(out: &mut impl Write, input: &Input<'_>, options: ir_report::pseudo::PseudoOptions<'_>,
    overlay: Option<&ir_index::overlay::Overlay>,
) -> Result<(), String> {
    ir_report::pseudo::render_pseudo(out, input, &options, overlay.map(|o| o as &dyn ir_report::pseudo::PresentationOverlay))
        .and_then(|()| overlay.map_or(Ok(()), |overlay| write_overlay_notes(out, input, overlay)))
        .map_err(|e| e.to_string())
}

pub(crate) fn write_overlay_notes(out: &mut impl Write, input: &Input<'_>, overlay: &ir_index::overlay::Overlay) -> std::io::Result<()> {
    let mut header = false;
    let mut row = |args: std::fmt::Arguments<'_>| {
        if !std::mem::replace(&mut header, true) { writeln!(out, "  // Presentation overlay (not analysis evidence):")?; }
        writeln!(out, "  // {args}")
    };
    for &entry in input.functions.keys().filter(|entry| input.supplements.report_roots.is_none_or(|roots| roots.contains(entry))) {
        let entry = ir_analysis::Pc::from(entry);
        if let Some(note) = overlay.function(entry) {
            row(format_args!("{entry} [overlay:{}] name={:?} comment={:?}", note.provenance, note.name, note.comment))?;
            for (reg, name) in &note.param_names {
                row(format_args!("  parameter {reg}={name} [overlay:{}]", note.provenance))?;
            }
            for (reg, hint) in &note.param_types {
                row(format_args!("  parameter {reg} type={hint:?} [overlay:{}]", note.provenance))?;
            }
        }
        if !overlay.site_notes.is_empty() {
            for (pc, note) in overlay.sites_for(entry) {
                row(format_args!("{entry}@{pc} [overlay:{}] comment={:?} [overlay:{}] decoded={:?} utf16le={:?} bytes={:?}",
                    note.provenance, note.comment, note.evaluated_provenance.unwrap_or(note.provenance), note.decoded_string, note.decoded_utf16le, note.evaluated_bytes_hex))?;
            }
        }
    }
    for (addr, global) in &overlay.globals {
        row(format_args!("global {addr} [overlay:{}] name={:?} type={:?} comment={:?}",
            global.provenance, global.name, global.type_hint, global.comment))?;
    }
    for (name, def) in &overlay.structs {
        row(format_args!("struct {name} [overlay:{}] size={:?}", def.provenance, def.size))?;
        for field in &def.fields {
            row(format_args!("  {:+#x} bv{} {} type={:?} comment={:?}",
                field.offset, field.width, field.name, field.type_hint, field.comment))?;
        }
    }
    Ok(())
}

/// Run `custom-ir inspect` with its arguments (after the subcommand name).
pub fn run_to(args: impl Iterator<Item = String>, out: &mut impl Write) -> Result<(), String> {
    use ir_index::driver::{IndexOptions, USAGE as INDEX_USAGE};
    let mut args: Vec<_> = args.collect();
    let options = args.iter().take_while(|arg| *arg != "--");
    let transform = options.clone().any(|arg| matches!(arg.as_str(), "--slice-to" | "--slice-from" | "--specialize"));
    if transform && !options.clone().any(|arg| arg == "--query-index") {
        for arg in args.iter_mut().take_while(|arg| *arg != "--") {
            if arg == "--function" { "--symbol".clone_into(arg); }
        }
    }
    if args.iter().take_while(|arg| *arg != "--").any(|arg| arg == "--n64") {
        return crate::n64::run(args.into_iter().map(std::ffi::OsString::from), out, &mut std::io::sink())
            .map_err(|e| e.to_string());
    }
    let mut args = args.into_iter();
    let mut overlay = crate::overlay::Options::default();
    let mut trace_path = None;
    let mut forwarded = Vec::new();
    while let Some(arg) = args.next() {
        if arg == "--" { forwarded.push(arg); forwarded.extend(args); break; }
        if arg == "--trace" {
            if trace_path.replace(crate::overlay::argument(&arg, &mut args)?).is_some() { return Err("repeated --trace".into()); }
            continue;
        }
        if !overlay.take(&arg, &mut args)? { forwarded.push(arg); }
    }
    let (index, rest) = IndexOptions::peel(forwarded)?;
    if let Some(path) = &index.query_index {
        if overlay.path.is_some() || overlay.allow_mismatch || index.project.is_some() || trace_path.is_some() {
            let mut session = ir_index::WorkspaceSession::open(path)?;
            let presence = overlay.load(index.project.as_deref(), Some(&session.header().semantic_contract.sha1))?;
            if let Some(overlay) = &presence { overlay.check_base(crate::overlay::index_base(session.header()))?; }
            let hardware = indexed_hardware(&session.header().semantic_contract.isa);
            let trace = trace_path.as_deref().map(|path| crate::trace_audit::load_indexed(path, session.header())).transpose()?;
            return index.run_session_query_with_trace(&mut session, out, hardware, None, presence.as_ref(), trace.as_ref());
        }
        index.run_query_with_names(out, dossier::indexed_hardware)?;
        return Ok(());
    }
    let project = index.project.as_deref().map(ir_analysis::project::Project::load).transpose()?;
    let (source, mut options) = options::parse(rest.into_iter(), Options { index, project, overlay, trace_path, ..Default::default() })?;
    if matches!(source, Source::Hardware { .. }) && options.index.index_out.is_some() {
        return Err("--hardware does not build an index; use --real or --rom with --index-all/--index-out".into());
    }
    if matches!(source, Source::Hardware { .. }) && options.format == Format::IrJson {
        return Err("--format ir-json requires a static guest image inspection".into());
    }
    if options.index.index_out.is_some() && (!matches!(options.view, View::Canonical)
        || options.assume_aligned_loads || options.emit_ir || !options.slices.is_empty() || options.format != Format::Text) {
        return Err("indexing uses canonical L1; display, slice and transformed-view flags require a separate inspection".into());
    }
    let receipts_dir = options.receipts.clone();
    let result = match source {
        Source::Help => return writeln!(out, "{USAGE}\n  {INDEX_USAGE}").map_err(|error| error.to_string()),
        Source::Fixture(mode) => {
            if receipts_dir.is_some() { return Err("--receipts requires a file-backed ELF, PE, or paired GBA checkout".into()); }
            let multi_json = mode.is_none() && options.format == Format::IrJson;
            if multi_json {
                write!(out, "{{\"ir_json_version\":{},\"fixtures\":[", ir_report::ir_json::VERSION).map_err(|e| e.to_string())?;
            }
            let mut first = true;
            fixture::visit(mode.as_deref(), |fixture| {
                if multi_json && !std::mem::replace(&mut first, false) {
                    out.write_all(b",").map_err(|e| e.to_string())?;
                }
                if options.index.index_out.is_some() && mode.is_none() {
                    return Err("select one fixture architecture per index (--fixture thumb|arm|x86)".into());
                }
                let aligned = arch_gba::assume_aligned_loads();
                let lifter = if options.assume_aligned_loads && matches!(fixture.target, Target::Gba) {
                    &aligned as &dyn arch_common::Lifter
                } else {
                    fixture.lifter
                };
                let image = fixture.image();
                let ranges = fixture.decode_ranges();
                let admission = DecodeAdmission::ranges(&ranges);
                if options.index.index_out.is_some() {
                    let roots = fixture.roots.iter().map(|&pc| (pc,fixture.names[&pc].clone())).collect();
                    let mut data_ranges: Vec<_> = fixture.readonly.iter().map(|&(start, bytes)| (start, start + bytes.len() as u64)).collect();
                    data_ranges.sort_unstable();
                    return index::build(out, &options, index::Input {target:fixture.target,abi:fixture.abi,
                        verified_entry: &|at| fixture.roots.contains(&at),
                        entry_coverage:false,
                        decode_admission: admission,
                        image,roots,names:&fixture.names,objects:Vec::new(),start:std::time::Instant::now(),extent:(0,0),exports:Vec::new(),
                        imports:Vec::new(),dispatch_data:&[],data_ranges:&data_ranges,initial_data:&[],leaf_vtables:None,rtti_truncated:false,local_tables:None},
                        true, |_, a| fixture.decode(a, lifter));
                }
                let callee_index = load_index(&options, fixture.target, image.digest)?;
                inspect(out, &options, Inspection {
                    label: &format!("fixture {}", fixture.mode),
                    target: fixture.target,
                    abi: fixture.abi,
                    names: &fixture.names,
                    roots: &fixture.roots,
                    image: Image {
                        origin: if options.assume_aligned_loads && matches!(fixture.target, Target::X86) {
                            "embedded x86-64 fixture; assumes 48-bit canonical dynamic memory spans and near control targets; GBA alignment contract not applicable"
                        } else { image.origin },
                        ..image
                    },
                    decode_admission: Some(admission),
                    initial_data: &[],
                    frame: FrameContract::AbiPrivateLocals,
                    index: callee_index.as_ref(),
                    starts: &|at| fixture.roots.contains(&at),
                    local_tables: None,
                    resources: None,
                }, |address| fixture.decode(address, lifter), true)
            })?;
            if multi_json { out.write_all(b"]}\n").map_err(|e| e.to_string())?; }
            Ok(())
        }
        Source::Real(RealPath::Checkout(ref dir)) => {
            let resolved = gba_image::checkout(dir.clone())?;
            let r = real::run(&resolved, &mut options, out);
            if r.is_ok() && let Some(dir) = &receipts_dir {
                append_real_receipt_notes(dir, &resolved, options.project.as_ref(), out)?;
            }
            r
        }
        Source::Real(RealPath::Direct(ref path)) if path.is_dir() => {
            let r = real::run(path, &mut options, out);
            if r.is_ok() && let Some(dir) = &receipts_dir {
                append_real_receipt_notes(dir, path, options.project.as_ref(), out)?;
            }
            r
        }
        Source::Real(RealPath::Direct(path)) | Source::Rom(path) => {
            if receipts_dir.is_some() { return Err("--receipts requires a paired ELF/ROM directory, ELF, or PE".into()); }
            rom::run(&path, &mut options, out)
        }
        Source::Executable(kind, ref path) => {
            let r = executable::run(kind, path, &mut options, out);
            if r.is_ok() && let Some(dir) = &receipts_dir {
                append_exec_receipt_notes(dir, kind, path, options.base, options.project.as_ref(), out)?;
            }
            r
        }
        Source::Hardware { traces } => {
            if receipts_dir.is_some() { return Err("--receipts does not apply to --hardware".into()); }
            hybrid::run(&gba_image::checkout(options.checkout.clone())?, traces, &mut options, out)
        }
    };
    result
}

fn append_real_receipt_notes(
    receipts: &std::path::Path,
    checkout: &std::path::Path,
    project: Option<&Project>,
    out: &mut impl Write,
) -> Result<(), String> {
    let paired = gba_image::read_images(checkout)?
        .ok_or_else(|| format!("missing paired GBA ELF/ROM in {}", checkout.display()))?;
    let parsed = gba_image::parse_elf(&paired.elf)?;
    let cart = gba_image::ExecutableRom::new(&parsed, &paired.rom)?;
    let digest = target::hex_digest(arch_common::image_sha1(&paired.rom));
    let image = crate::image_bytes::Image::Real {
        digest,
        bytes: paired.rom.clone(),
        elf: Some(paired.elf.clone()),
        path: checkout.to_path_buf(),
    };
    let session = crate::check::Session::load(receipts, &image, Some(&cart), None, project)
        .map_err(|e| format!("receipt admission failed: {e}"))?;
    session.write_pseudo_notes(out).map_err(|e| e.to_string())
}

fn append_exec_receipt_notes(
    receipts: &std::path::Path,
    kind: executable::Kind,
    path: &std::path::Path,
    base: Option<u64>,
    project: Option<&Project>,
    out: &mut impl Write,
) -> Result<(), String> {
    let mut opts = crate::image_bytes::Options::default();
    let flag = match kind {
        executable::Kind::Elf => "--elf",
        executable::Kind::Pe => "--pe",
    };
    opts.take(flag, &mut std::iter::once(path.to_string_lossy().into_owned()).peekable())?;
    if let Some(b) = base {
        opts.take("--base", &mut std::iter::once(format!("{b:#x}")).peekable())?;
    }
    let (image, raw) = opts.load_for_project(true)?;
    let image = image.ok_or("missing executable image")?;
    let session = crate::check::Session::load(receipts, &image, None, raw.as_deref(), project)
        .map_err(|e| format!("receipt admission failed: {e}"))?;
    session.write_pseudo_notes(out).map_err(|e| e.to_string())
}
