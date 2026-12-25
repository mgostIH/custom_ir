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
mod report;
mod rom;
pub(crate) mod slice_view;
pub(crate) mod specialize_view;
pub(crate) mod smt_prune;
pub mod target;

use crate::format::Format;
use crate::image_bytes::RealPath;
use ir_image::LoadedExecutable;
use ir_workbench::workspace::Identity;
use options::{Options, Source, USAGE, View};
use arch_common::MachineTarget;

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
    resources: Option<bound::Resources<'a>>,
}

pub(super) fn scopes_contain(scopes: &[(ir_analysis::Pc, u64, u64)], entry: Address, target: Address) -> bool {
    entry.context == target.context
        && scopes.binary_search_by_key(&ir_analysis::Pc::from(entry), |&(pc, _, _)| pc)
            .is_ok_and(|i| {
                let (_, lo, hi) = scopes[i];
                lo <= target.pc && target.pc < hi
            })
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

fn load_index(options: &Options, target: MachineTarget, digest: Option<&str>, placement: ir_index::ImagePlacement) -> Result<Option<CalleeIndex>, String> {
    let Some(path) = &options.index_file else { return Ok(None); };
    let (isa, abi) = target.identity();
    let digest = digest.ok_or("--index requires an image SHA-1")?;
    let result = std::fs::File::open(path)
        .map_err(|error| error.to_string())
        .and_then(|file| CalleeIndex::read(std::io::BufReader::new(file), digest, isa, abi));
    let index = result.map_err(|error| format!("{}: {error}", path.display()))?;
    let identity = Identity::target(digest, target, placement);
    if target.profile().isa() == arch_common::Isa::X86_64 {
        identity.check_executable(index.contract(), executable::mxcsr(options.assume_default_mxcsr))?;
    } else {
        identity.check_index(index.contract())?;
    }
    Ok(Some(index))
}

#[derive(Default)]
struct Declarations {
    bodies: BTreeMap<Address, Function>,
    contracts: Vec<String>,
    identities: Vec<ir_index::EntryIdentity>,
}

impl Declarations {
    fn new(project: Option<&Project>, abi: &Abi<'_>, target: MachineTarget) -> Result<Self, String> {
        let mut contracts = Vec::new();
        let bodies = ir_index::driver::declared_bodies(project, abi, &|reg| target.bank().register(reg).map(|r| r.width), &mut contracts)?;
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
    let Inspection { target, abi, roots, image, frame, starts, local_tables, same_function, .. } = module;
    if options.directional_or_specialized() && roots.len() != 1 {
        return Err(format!("directional slicing and specialization require exactly one root; selected {}. Choose one --symbol or --entry", roots.len()));
    }
    let restricted;
    let mut image = image;
    let mut frame = frame;
    let project = module.project(options);
    if let Some(project) = project {
        let binding = Identity::target(image.digest.ok_or("project requires image identity")?, target, image.placement)
            .bind(Some(project))?;
        restricted = binding.readonly(image.readonly);
        if options.specialize.include_initial_data && project.manifest.memory.iter()
            .filter(|range| range.kind == ir_analysis::project::MemoryKind::Mmio)
            .any(|range| module.initial_data.iter().any(|&(base, bytes)|
                base < range.end && range.start < base.saturating_add(bytes.len() as u64)))
        {
            return Err("--include-initial-data overlaps project MMIO; those bytes cannot be assumed ordinary RAM".into());
        }
        image.readonly = &restricted;
        frame = binding.frame(frame);
        if options.export_ir.is_some() && roots.iter().any(|entry| project.contracts.contains_key(entry)) {
            return Err("standalone IR export cannot encode a declared body assumption".into());
        }
    }
    let mut tails_enabled = true;
    if let Some(query) = &options.direction_slice {
        let mem2reg = matches!(options.view, View::Clean { private_stack: true });
        frame = query.frame(frame, project, mem2reg);
        tails_enabled = slice_view::generic_reason(slice_view::non_ram(project, target.profile().isa() == arch_common::Isa::Gba),
            frame, query.memory()).is_none();
    }
    let declared = options.declared.get_or_init(|| Declarations::new(
        project.filter(|_| options.export_ir.is_none()), abi, target))
        .as_ref().map_err(Clone::clone)?;
    let indexed_roots = options.root_only && module.index.is_some() || options.directional_or_specialized();
    let limits = root_limits(options.limits, roots, indexed_roots);
    // Executable specialization follows all locally decodable jumps. A
    // symbol on a switch case does not make that branch a machine call.
    let starts = if options.specialize.enabled() { ir_analysis::discover::Tails::REFUSED.starts } else { starts };
    let tails = ir_analysis::discover::Tails { starts, contract: frame, enabled: tails_enabled, local_tables, numeric_readonly: None, same_function };
    if let Some(audit) = audit {
        let [entry] = *roots else { return Err("L3 explanation requires exactly one root".into()); };
        return audit.run(l3_audit::Source { entry, abi, view: IrView::Canonical, readonly: image.readonly,
            project, bodies: &declared.bodies, limits, tails, resolve_indirect, restrict_support: true }, decode);
    }
    let module = Inspection { image, frame, ..module };
    let image = module.report_image(options);
    let mut lift = SpecializationLift::new(module, options);
    let observation = lift.observation();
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
            project.discover_with_declared_observed(roots, abi, image.readonly, limits, &mut discover_decode, resolver, &declared.bodies, tails, &observation)?
        } else {
            project.discover_with_declared(roots, abi, image.readonly, limits, &mut discover_decode, resolver, &declared.bodies, tails)?
        }
    } else if options.specialize.enabled() {
        ir_analysis::discover::discover_scoped_observed(roots, abi, image.readonly, limits, &mut discover_decode, resolver, tails, &observation)?
    } else {
        discover_scoped(roots, abi, image.readonly, limits, &mut discover_decode, resolver, tails)?
    };
    discovered.graph.diagnostics.retain(|d| !lift.status_guard(d));
    report_discovery(out, options, module, &discovered, declared, decode, aligned, &observation)
}

struct SpecializationLift {
    x86: bool,
    token_widths: Option<Vec<ir_core::ast::Width>>,
    guards: BTreeSet<Address>,
}

impl SpecializationLift {
    fn new(module: Inspection<'_>, options: &Options) -> Self {
        let presentation = options.format.is_pseudo_family() && !options.pseudo_strict
            && module.frame == FrameContract::AbiPrivateLocals;
        Self {
            x86: (module.target.profile().isa() == arch_common::Isa::X86_64),
            token_widths: (options.specialize.enabled() && !presentation)
                .then(|| crate::eval_lift::token_widths(module.abi, target::lifter(module.target))),
            guards: BTreeSet::new(),
        }
    }

    fn observation(&self) -> ir_passes::ObservationContract {
        let layout = crate::eval_status::layout(self.x86 && self.token_widths.is_some(), self.token_widths.as_deref().unwrap_or(&[]));
        crate::eval_status::replay(layout)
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
            crate::eval_lift::normalize_x86(unit, &ir_passes::CANONICAL)?;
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
    let Inspection { label, target, abi, names, roots, frame, index: callee_index, .. } = module;
    let image = module.report_image(options);
    let project = module.project(options);
    let view = match options.view {
        View::Canonical => IrView::Canonical,
        View::Guided => IrView::FactGuided,
        View::Clean { private_stack } => IrView::Clean { private_stack,
            packs: project.and_then(|p| p.manifest.selected_rule_packs()).unwrap_or_else(|| target::rule_packs(target)) },
    };
    let mut slice_window: Option<ir_report::pseudo::PseudoWindow> = None;
    let mut slice_memory: Option<MemoryContract> = None;
    if options.directional_or_specialized() {
        let [entry] = *roots else { return Err("directional slicing and specialization require exactly one root".into()); };
        let function = discovered.function(&entry).ok_or_else(|| format!("root {} has no lifted body; check the entry address and executable code ranges", ir_analysis::Pc::from(entry)))?;
        if let Some(query) = &options.direction_slice {
            let source = discovered.source(&entry).ok_or("lifted root has no provenance map")?;
            let selected;
            let (function, source) = if view == IrView::Canonical { (function, source) } else {
                selected = ir_analysis::view::prepare(function, source, abi, frame, view)?;
                (&selected.0, &selected.1)
            };
            if discovered.is_declared(entry) {
                return Err("directional slicing requires a lifted L1 body, not a declared replacement".into());
            }
            let report = slice_view::run(slice_view::Body {
                entry, name: names.get(&entry).unwrap_or(&function.name), function, source, discovery: discovered,
                lifter: target::lifter(target), abi, view, frame, memory: query.memory(), image_contract: image.origin,
                aligned_loads: aligned && (target.profile().isa() == arch_common::Isa::Gba),
                non_ram: slice_view::non_ram(project, target.profile().isa() == arch_common::Isa::Gba),
            }, query)?;
            if options.format != Format::Pseudo {
                return report.write(out, options.format == Format::Json);
            }
            slice_memory = Some(query.memory());
            slice_window = Some(report.pseudo_window(options.window_radius, options.window_limit));
        } else {
        if options.specialize.closed_image && project.is_some() {
            return Err("--closed-image cannot be combined with --project; omit --closed-image to keep the project assumptions".into());
        }
        let mut leaves = BTreeMap::new();
        let mut resolve = |block, target| {
            let source = discovered.source(&entry)?.get(&ir_core::provenance::Site::Term(block))?.first()?;
            let unit = decode(entry, source.address).ok()??;
            let (_, resume) = unit.exits.call_site()?;
            if leaves.len() >= 16 && !leaves.contains_key(&target) { return None; }
            let (function, provenance) = leaves.entry(target).or_insert_with(|| {
                // No ambient data assumptions in the leaf: transfer uses the
                // caller's current store facts, not the initial image anew.
                let limits = ir_analysis::discover::Limits { max_functions: 1,
                    max_blocks_per_function: options.limits.max_blocks_per_function.min(256), max_indirect_targets: 0 };
                let mut lift = SpecializationLift::new(module, options);
                let leaf = ir_analysis::discover::discover_scoped_observed(&[target], abi, &[], limits, |root, at| {
                    if root != target { return Ok(None); }
                    let mut unit = decode(root, at)?;
                    if let Some(unit) = &mut unit { lift.prepare(at, unit)?; }
                    Ok(unit)
                }, None, ir_analysis::discover::Tails::REFUSED, observation).ok()?;
                if leaf.graph.diagnostics.iter().any(|d| !lift.status_guard(d)
                    && !matches!(d.kind, ir_analysis::discover::DiagnosticKind::MachineReturn)) {
                    return None;
                }
                let body = leaf.bodies.get(&target)?;
                Some((body.verified().shared_function(), body.shared_provenance()))
            }).clone()?;
            Some(ir_passes::specialize::Leaf { function, provenance, resume })
        };
        return specialize_view::write(out, &options.specialize, options.format, specialize_view::Context {
            entry, observation, module: label, image, initial_data: module.initial_data, target: target.identity(), lifter: target::lifter(target),
            abi, discovery: discovered, names: Some(names), reg_names: &|r| target.bank().name(r), frame, limits: options.limits,
            aligned_loads: aligned && (target.profile().isa() == arch_common::Isa::Gba), verbose: options.verbose,
            assume_default_mxcsr: executable::mxcsr(options.assume_default_mxcsr),
            strict: options.pseudo_strict, smt_prune: options.smt_prune,
        }, &mut resolve);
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
        Some(ir_report::pseudo::PseudoWindow::Head { limit_blocks: limit })
    } else {
        None
    };
    let mut prepared = prepare_module(discovered, abi, frame, view)?;
    if let Some(path) = &options.export_ir {
        let [root] = roots else { return Err("--export-ir requires exactly one root".into()); };
        return if let Some(pinned) = options
            .pinned_export_ir
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .take()
        {
            crate::emit::export_pinned(pinned, *root, &prepared)
        } else if options.export_exclusive {
            crate::emit::export_exclusive(path, *root, &prepared)
        } else {
            crate::emit::export(path, *root, &prepared)
        };
    }
    let mxcsr = executable::mxcsr(options.assume_default_mxcsr);
    let mut proofs = options.smt_prune.then(|| smt_prune::prepare(&mut prepared, abi, view, frame, image.readonly,
        options.root_only.then_some(roots), !declared.contracts.is_empty()
            || discovered.bodies.keys().any(|&entry| discovered.is_declared(entry)), mxcsr)).transpose()?;
    if options.format.is_pseudo_family()
        && !options.pseudo_strict
        && let Some(receipts) = module.resources.and_then(|r| r.receipts)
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
                    smt_prune::attach_receipt_annotations(&mut attached, entry, body.id(), notes);
                }
            }
        }
        if !attached.is_empty() {
            proofs = Some(attached);
        }
    }
    let supplements = Supplements { names: Some(names), project,
        index: callee_index, declared_contracts: &declared.contracts,
        assume_default_mxcsr: mxcsr,
        register_admission: callee_index.filter(|_| options.format.is_pseudo_family())
            .and(module.decode_admission).and_then(|admission| admission.register_admission(module.image.readonly, project)),
        register_declarations: &declared.identities,
        assume_aligned_loads: aligned && (target.profile().isa() == arch_common::Isa::Gba), ..Default::default() };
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
        functions:&prepared,
        provenance:&prepared,
        analysis: &analysis,
        memory: slice_memory.unwrap_or(MemoryContract::Normal),
        frame,
        limits: options.limits,
        supplements,
    }, PseudoExtras { proofs: proofs.as_ref(), window: pseudo_window.as_ref() }, module.resources)
}

#[derive(Clone, Copy)]
struct PseudoExtras<'a> {
    proofs: Option<&'a BTreeMap<Address, ir_report::pseudo::FunctionProofs>>,
    window: Option<&'a ir_report::pseudo::PseudoWindow>,
}

fn emit(
    out: &mut impl Write, options: &Options, target: MachineTarget, roots: &[Address], input: Input<'_>,
    pseudo: PseudoExtras<'_>,
    resources: Option<bound::Resources<'_>>,
) -> Result<(), String> {
    let PseudoExtras { proofs, window } = pseudo;
    let supplements = Supplements {
        hardware: dossier::hardware_map(target),
        reg_names: Some(&|r| target.bank().name(r)),
        emit_ir: options.emit_ir,
        slice_only: options.slice_only,
        summary_only: options.summary_only,
        report_roots: options.root_only.then_some(roots),
        ..input.supplements
    };
    let input = Input { supplements, ..input };
    let resources = if resources
        .is_some_and(|r| r.index.is_none() && r.project.is_none() && r.receipts.is_none())
        && matches!(options.format, Format::Text | Format::Brief | Format::Dossier)
    {
        None
    } else {
        resources
    };
    if let Some(resources) = resources {
        let trace_fallback = options.trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation {
            trace, classes: &options.trace_classes,
        });
        let overlay = resources.overlay.or(options.sidecar.as_ref());
        let input = Input { supplements: Supplements { trace: resources.trace.or(trace_fallback), ..input.supplements }, ..input };
        return match options.format {
            Format::Pseudo => write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
                strict: options.pseudo_strict, verbose: options.verbose, proofs, window,
                window_root: window.and_then(|_| roots.first().copied()), ..Default::default()
            }, overlay),
            Format::PseudoJson => write_pseudo_json(out, &input, ir_report::pseudo::PseudoOptions {
                strict: options.pseudo_strict, verbose: options.verbose, proofs, ..Default::default()
            }, overlay),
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
    let input = Input { supplements: Supplements { trace: options.trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation {
        trace, classes: &options.trace_classes,
    }), ..input.supplements }, ..input };
    let overlay = &options.sidecar;
    match options.format {
        Format::Pseudo => write_pseudo(out, &input, ir_report::pseudo::PseudoOptions {
            strict: options.pseudo_strict, verbose: options.verbose, proofs, window,
            window_root: window.and_then(|_| roots.first().copied()), ..Default::default()
        }, overlay.as_ref())?,
        Format::PseudoJson => write_pseudo_json(out, &input, ir_report::pseudo::PseudoOptions {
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
                if let Some(overlay) = overlay { write_overlay_notes(out, &input, overlay).map_err(|error| error.to_string())?; }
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

pub(crate) fn write_pseudo_json(out: &mut impl Write, input: &Input<'_>, options: ir_report::pseudo::PseudoOptions<'_>,
    overlay: Option<&ir_index::overlay::Overlay>,
) -> Result<(), String> {
    ir_report::pseudo::render_pseudo_json(out, input, &options, overlay.map(|o| o as &dyn ir_report::pseudo::PresentationOverlay))
        .map_err(|e| e.to_string())
}

pub(crate) fn write_overlay_notes(out: &mut impl Write, input: &Input<'_>, overlay: &ir_index::overlay::Overlay) -> std::io::Result<()> {
    let mut header = false;
    let mut row = |args: std::fmt::Arguments<'_>| {
        if !std::mem::replace(&mut header, true) { writeln!(out, "  // Presentation overlay (not analysis evidence):")?; }
        let formatted = format!("{args}");
        for line in formatted.lines() {
            let safe: String = line.chars().flat_map(|c| {
                if c.is_control() { c.escape_default().collect::<Vec<_>>() } else { vec![c] }
            }).collect();
            writeln!(out, "  // {safe}")?;
        }
        if formatted.is_empty() {
            writeln!(out, "  // ")?;
        }
        Ok::<(), std::io::Error>(())
    };
    for &entry in input.functions.keys().filter(|entry| input.supplements.report_roots.is_none_or(|roots| roots.contains(entry))) {
        let entry = ir_analysis::Pc::from(entry);
        if let Some(note) = overlay.function(entry) {
            if let Some(name) = &note.name {
                row(format_args!("{entry} name={} [overlay:{}]", name.value, name.provenance))?;
            }
            if let Some(comment) = &note.comment {
                row(format_args!("{entry} note={} [overlay:{}]", comment.value, comment.provenance))?;
            }
            if let Some(ret) = &note.return_hint {
                let mut parts = Vec::new();
                if let Some(name) = &ret.value.name { parts.push(format!("name={name}")); }
                if let Some(ty) = &ret.value.type_hint { parts.push(format!("type={ty}")); }
                if let Some(en) = &ret.value.enum_ref { parts.push(format!("enum={en}")); }
                row(format_args!("{entry} return {} [overlay:{}]", parts.join(" "), ret.provenance))?;
            }
            for (reg, name) in &note.param_names {
                row(format_args!("  parameter {reg}={} [overlay:{}]", name.value, name.provenance))?;
            }
            for (reg, hint) in &note.param_types {
                row(format_args!("  parameter {reg} type={} [overlay:{}]", hint.value, hint.provenance))?;
            }
        }
        if !overlay.site_notes.is_empty() {
            for (pc, note) in overlay.sites_for(entry) {
                let mut parts = Vec::new();
                if let Some(comment) = &note.comment {
                    parts.push(format!("note={} [overlay:{}]", comment.value, comment.provenance));
                }
                let eval_prov = note.evaluated_provenance.map(|p| format!(" [overlay:{p}]")).unwrap_or_default();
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
            parts.push(format!("note={} [overlay:{}]", comment.value, comment.provenance));
        }
        if !parts.is_empty() {
            row(format_args!("global {addr} {}", parts.join(" ")))?;
        }
    }
    for (name, def) in &overlay.structs {
        match &def.size {
            Some(size) => row(format_args!("struct {name} size={} [overlay:{}]", size.value, size.provenance))?,
            None => row(format_args!("struct {name}"))?,
        }
        for field in &def.fields {
            let mut extra = String::new();
            if let Some(ty) = &field.type_hint { extra.push_str(&format!(" type={ty}")); }
            if let Some(en) = &field.enum_ref { extra.push_str(&format!(" enum={en}")); }
            if let Some(comment) = &field.comment { extra.push_str(&format!(" note={comment}")); }
            row(format_args!("  {:+#x} bv{} {}{} [overlay:{}]",
                field.offset, field.width, field.name, extra, field.provenance))?;
        }
    }
    for (name, def) in &overlay.enums {
        let kind = if def.bitflags { "bitflags" } else { "enum" };
        row(format_args!("{kind} {name} bv{}", def.width))?;
        for (&val, label) in &def.members {
            row(format_args!("  {val:#x} = {} [overlay:{}]", label.value, label.provenance))?;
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
    if index.query_index.is_some() {
        return crate::query::inspect_index(&index, &overlay, trace_path.as_deref(), out);
    }
    let (source, mut options) = options::parse(rest.into_iter(), Options { index, overlay, trace_path, ..Default::default() })?;
    if matches!(source, Source::Hardware { .. }) && options.index.index_out.is_some() {
        return Err("--hardware does not build an index; use --real or --rom with --index-all/--index-out".into());
    }
    if matches!(source, Source::Hardware { .. }) && options.format == Format::IrJson {
        return Err("--format ir-json requires static inspection; use --format dossier for structured --hardware output".into());
    }
    if options.index.index_out.is_some() && (!matches!(options.view, View::Canonical)
        || options.assume_aligned_loads || options.emit_ir || !options.slices.is_empty() || options.format != Format::Text) {
        return Err("indexing uses canonical L1; report formats, --emit-ir, --slice, --assume-aligned-loads and transformed views require a separate inspection".into());
    }
    let receipts_dir = options.receipts.clone();
    match source {
        Source::Help => writeln!(out, "{USAGE}\n  {INDEX_USAGE}").map_err(|error| error.to_string()),
        Source::Fixture(mode) => {
            if options.patch_file.is_some() { return Err("--patch does not apply to built-in --fixture input".into()); }
    if receipts_dir.is_some() { return Err("--receipts requires a file-backed ELF, PE, or paired GBA checkout".into()); }
            let multi_ir_json = mode.is_none() && options.format == Format::IrJson;
            let multi_pseudo_json = mode.is_none() && options.format == Format::PseudoJson;
            let multi_json = multi_ir_json || multi_pseudo_json;
            if multi_ir_json {
                write!(out, "{{\"ir_json_version\":{},\"fixtures\":[", ir_report::ir_json::VERSION).map_err(|e| e.to_string())?;
            } else if multi_pseudo_json {
                write!(out, "{{\"pseudo_json_version\":{},\"fixtures\":[", ir_report::pseudo::PSEUDO_JSON_VERSION).map_err(|e| e.to_string())?;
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
                let lifter = if options.assume_aligned_loads && (fixture.target.profile().isa() == arch_common::Isa::Gba) {
                    &aligned as &dyn arch_common::Lifter
                } else {
                    fixture.lifter
                };
                let image = fixture.image();
                options.bind_with_trace_base(
                    Identity::target(image.digest.expect("fixture digest"), fixture.target, image.placement),
                    Some(0),
                )?;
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
                let callee_index = load_index(&options, fixture.target, image.digest, image.placement)?;
                inspect(out, &options, Inspection {
                    label: &format!("fixture {}", fixture.mode),
                    target: fixture.target,
                    abi: fixture.abi,
                    names: &fixture.names,
                    roots: &fixture.roots,
                    image: Image {
                        origin: if options.assume_aligned_loads && (fixture.target.profile().isa() == arch_common::Isa::X86_64) {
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
                    same_function: None,
                    resources: None,
                }, |address| fixture.decode(address, lifter), true)
            })?;
            if multi_json { out.write_all(b"]}\n").map_err(|e| e.to_string())?; }
            Ok(())
        }
        Source::Real(RealPath::Checkout(ref dir)) => {
            let resolved = gba_image::checkout(dir.clone())?;
            let rom = resolved.join("pokeemerald.gba");
            let elf = resolved.join("pokeemerald.elf");
            preflight_inspect_outputs(&mut options, &[("input cartridge ROM", &rom), ("input cartridge ELF", &elf)])?;
            if let Some(patch_path) = options.patch_file.take() {
                let raw = crate::patch::load_raw_image(None, None, None, None, Some(Some(&resolved)), None, None)?;
                return render_patched(out, raw.image, &mut options, receipts_dir.as_deref(), &patch_path);
            }
            real::run(&resolved, &mut options, receipts_dir.as_deref(), out)
        }
        Source::Real(RealPath::Direct(ref path)) if path.is_dir() => {
            let rom = path.join("pokeemerald.gba");
            let elf = path.join("pokeemerald.elf");
            preflight_inspect_outputs(&mut options, &[("input cartridge ROM", &rom), ("input cartridge ELF", &elf)])?;
            if let Some(patch_path) = options.patch_file.take() {
                let raw = crate::patch::load_raw_image(None, None, None, None, Some(Some(path)), None, None)?;
                return render_patched(out, raw.image, &mut options, receipts_dir.as_deref(), &patch_path);
            }
            real::run(path, &mut options, receipts_dir.as_deref(), out)
        }
        Source::Real(RealPath::Direct(path)) | Source::Rom(path) => {
            if receipts_dir.is_some() { return Err("--receipts requires a paired ELF/ROM directory, ELF, or PE".into()); }
            preflight_inspect_outputs(&mut options, &[("input binary", &path)])?;
            if let Some(patch_path) = options.patch_file.take() {
                let raw = crate::patch::load_raw_image(None, None, None, Some(&path), None, None, None)?;
                return render_patched(out, raw.image, &mut options, None, &patch_path);
            }
            rom::run(&path, &mut options, out)
        }
        Source::Executable(kind, ref path) => {
            preflight_inspect_outputs(&mut options, &[("input binary", path)])?;
            if let Some(patch_path) = options.patch_file.take() {
                let (elf, pe) = match kind {
                    executable::Kind::Elf => (Some(path.as_path()), None),
                    executable::Kind::Pe => (None, Some(path.as_path())),
                };
                let raw = crate::patch::load_raw_image(elf, pe, None, None, None, None, options.base)?;
                return render_patched(out, raw.image, &mut options, receipts_dir.as_deref(), &patch_path);
            }
            executable::run(kind, path, &mut options, receipts_dir.as_deref(), out)
        }
        Source::Hardware { traces } => {
            if options.patch_file.is_some() { return Err("--patch does not apply to --hardware".into()); }
            if receipts_dir.is_some() { return Err("--receipts does not apply to --hardware".into()); }
            let resolved = gba_image::checkout(options.checkout.clone())?;
            let rom = resolved.join("pokeemerald.gba");
            let elf = resolved.join("pokeemerald.elf");
            preflight_inspect_outputs(&mut options, &[("input cartridge ROM", &rom), ("input cartridge ELF", &elf)])?;
            hybrid::run(&resolved, traces, &mut options, out)
        }
    }
}

fn preflight_inspect_outputs(options: &mut Options, primary_inputs: &[(&str, &std::path::Path)]) -> Result<(), String> {
    use ir_core::io::WritePolicy;
    enum Slot { ExportIr, IndexOut, ProfileOut }
    let mut slots = Vec::new();
    let mut outputs: Vec<(&str, &std::path::Path, WritePolicy)> = Vec::new();
    if let Some(p) = options.export_ir.as_deref() {
        let policy = if options.export_exclusive || options.patch_file.is_some() {
            WritePolicy::CreateNew
        } else {
            WritePolicy::Replace
        };
        slots.push(Slot::ExportIr);
        outputs.push(("--export-ir", p, policy));
    }
    if let Some(p) = options.index.index_out.as_deref() {
        slots.push(Slot::IndexOut);
        outputs.push(("--index-out", p, WritePolicy::Replace));
    }
    if let Some(p) = options.index.profile_out.as_deref() {
        slots.push(Slot::ProfileOut);
        outputs.push(("--profile-out", p, WritePolicy::Replace));
    }
    if outputs.is_empty() {
        return Ok(());
    }
    let mut inputs: Vec<(&str, &std::path::Path)> = primary_inputs.to_vec();
    if let Some(p) = options.index_file.as_deref() {
        inputs.push(("--index", p));
    }
    if let Some(p) = options.patch_file.as_deref() {
        inputs.push(("--patch", p));
    }
    if let Some(p) = options.overlay.path.as_deref() {
        inputs.push(("--overlay", p));
    }
    if let Some(p) = options.trace_path.as_deref() {
        inputs.push(("--trace", std::path::Path::new(p)));
    }
    for (_, link_path) in &options.links {
        inputs.push(("--link", link_path.as_path()));
    }
    if let Some(project) = options.project.as_ref() {
        for (_, link_path) in &project.linked_libraries {
            inputs.push(("project linked library", link_path.as_path()));
        }
    }
    let pinned = ir_core::io::prepare_outputs(&outputs, &inputs)?;
    for (slot, pin) in slots.into_iter().zip(pinned) {
        match slot {
            Slot::ExportIr => *options.pinned_export_ir.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin),
            Slot::IndexOut => *options.index.pinned_index_out.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin),
            Slot::ProfileOut => *options.index.pinned_profile_out.lock().unwrap_or_else(std::sync::PoisonError::into_inner) = Some(pin),
        }
    }
    Ok(())
}

pub(crate) fn render_patched(
    out: &mut impl Write,
    base: crate::image_bytes::Image,
    options: &mut Options,
    receipts_dir: Option<&std::path::Path>,
    patch_path: &std::path::Path,
) -> Result<(), String> {
    if options.index.index_out.is_some() {
        return Err("--patch cannot build a whole-image index (--index-out); omit --index-all and --index-out and select one --symbol or --entry".into());
    }
    if options.use_index_assumptions {
        return Err("--patch cannot be combined with --use-index-assumptions (base index assumptions do not apply to patched revisions)".into());
    }
    if options.index.project.is_some() || options.project.is_some() {
        return Err("--patch cannot be combined with --project contracts (use --overlay for presentation annotations)".into());
    }
    if options.trace_path.is_some() || options.trace.is_some() {
        return Err("--patch cannot be combined with --trace (base-image traces do not describe patched bytes)".into());
    }
    if receipts_dir.is_some() {
        return Err("--patch cannot be combined with --receipts; proofs for the original image do not cover the patched bytes".into());
    }
    if let Some(out_path) = options.export_ir.as_deref() {
        let is_gba_checkout = matches!(base.bytes(), ir_image::ImageBytes::Gba { symbols: Some(_), .. }) && base.path.is_dir();
        if crate::emit::same_file(out_path, &base.path)
            || crate::emit::same_file(out_path, patch_path)
            || (is_gba_checkout
                && (crate::emit::same_file(out_path, &base.path.join("pokeemerald.gba"))
                    || crate::emit::same_file(out_path, &base.path.join("pokeemerald.elf"))))
        {
            return Err("refusing to overwrite the input binary or patch file with --export-ir".into());
        }
    }
    let rev = crate::patch::load_and_bind(patch_path, &base)?;
    let meta = crate::patch::PatchMeta::from_revision(&rev);
    let patched = crate::image_bytes::Image::from_admitted(base.path.clone(), rev.into_admitted());
    let index_joins = if let Some(idx_path) = options.index_file.as_deref() {
        let session = ir_index::WorkspaceSession::open(idx_path)?;
        Some(meta.unavailable_note(&session.header().semantic_contract.sha1))
    } else {
        None
    };
    let rebound_ov = match options.overlay.load(options.index.project.as_deref(), Some(Identity::image(&base)))? {
        Some(ov) => Some(crate::patch::rebind_overlay(&ov, &base, &meta, None)?),
        None => None,
    };
    let target = match (options.symbols.as_slice(), options.entries.as_slice()) {
        ([sym], []) => sym.clone(),
        ([], [entry]) => {
            let sel = entry.selector();
            if let Some(ctx) = sel.context {
                format!("{:#x}/ctx{ctx}", sel.pc)
            } else {
                format!("{:#x}", sel.pc)
            }
        }
        _ => return Err("--patch inspection requires exactly one --symbol NAME or --entry ADDR".into()),
    };
    let mut moved_opts = std::mem::take(options);
    moved_opts.index_file = None;
    moved_opts.export_exclusive = true;
    moved_opts.sidecar = rebound_ov.as_ref().map(|r| r.overlay.clone());
    let resources = bound::Resources {
        index: None,
        project: None,
        overlay: rebound_ov.as_ref().map(|r| &r.overlay),
        trace: None,
        receipts: None,
    };
    let format_for_comments = moved_opts.format;
    // Render body into a buffer first so a failing `--around-pc` or render error
    // never leaks revision/overlay comment headers onto stdout.
    let mut rendered = Vec::new();
    bound::render(&mut rendered, &patched, None, &target, moved_opts, resources)?;
    let text_comments = !matches!(format_for_comments, Format::Json | Format::PseudoJson | Format::IrJson | Format::Dossier);
    if meta.is_patched() {
        if text_comments {
            writeln!(out, "# image_revision: {} (base={} effective={} edits={})", meta.revision_id.short(), meta.base_sha1, meta.effective_sha1, meta.patches.edits().len())
                .map_err(|e| e.to_string())?;
        } else {
            eprintln!("image_revision: {} (base={} effective={} edits={})", meta.revision_id.short(), meta.base_sha1, meta.effective_sha1, meta.patches.edits().len());
        }
    }
    if let Some(note) = &index_joins {
        if text_comments {
            writeln!(out, "# index_joins: {note}").map_err(|e| e.to_string())?;
        } else {
            eprintln!("index_joins: {note}");
        }
    }
    if let Some(rebound) = &rebound_ov
        && (!rebound.patched_functions.is_empty() || !rebound.patched_sites.is_empty())
    {
        let mut msg = format!(
            "overlay_dirty: functions={} sites={}",
            rebound.patched_functions.len(),
            rebound.patched_sites.len()
        );
        if !rebound.patched_functions.is_empty() {
            let names: Vec<&str> = rebound.patched_functions.iter().map(String::as_str).collect();
            msg.push_str(&format!(" dirty_functions={}", names.join(",")));
        }
        if !rebound.patched_sites.is_empty() {
            let names: Vec<&str> = rebound.patched_sites.iter().map(String::as_str).collect();
            msg.push_str(&format!(" dirty_sites={}", names.join(",")));
        }
        if text_comments {
            writeln!(out, "# {msg}").map_err(|e| e.to_string())?;
        } else {
            eprintln!("{msg}");
        }
    }
    out.write_all(&rendered).map_err(|e| e.to_string())
}
