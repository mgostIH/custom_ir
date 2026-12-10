//! `custom-ir inspect`: one GBA (or fixture) guest address space; hardware mode
//! also replays captured observations. `custom-ir query` reuses its index path.
use std::{collections::BTreeMap, io::Write};

use arch_common::{Abi, Lifted};
use ir_report::{brief::CalleeIndex, dossier::{Image, Input, Supplements}};
use ir_analysis::{discover::{discover_scoped, discover_with_declared}, view::IrView, frame::FrameContract, project::Project, view::prepare_module};
use ir_core::{ast::Function, provenance::Address};
use ir_passes::MemoryContract;
use ir_sat::resolve::PathSatResolver;

mod dossier;
pub(crate) use dossier::indexed_hardware;
pub(crate) mod executable;
pub mod fixture;
mod hybrid;
mod index;
mod options;
mod real;
mod report;
mod rom;
pub mod target;

use crate::format::Format;
use options::{Options, Source, USAGE, View};
use target::Target;

impl Target {
    const fn rule_packs(self) -> ir_passes::saturate::RulePacks {
        use ir_passes::saturate::RulePacks;
        match self { Self::Gba => RulePacks::for_gba(), Self::X86 | Self::Win64 => RulePacks::for_x86() }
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
    frame: FrameContract,
    index: Option<&'a CalleeIndex>,
    /// The image's known function entries: a verified constant transfer to one
    /// is a tail call, as in the index (see `discover::discover_scoped`).
    starts: &'a dyn Fn(Address) -> bool,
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
    proved_contracts: Vec<String>,
}

impl Declarations {
    fn new(project: Option<&Project>, abi: &Abi<'_>, target: Target, proved: &ir_analysis::project::ProvedBodies) -> Result<Self, String> {
        let mut contracts = Vec::new();
        let mut bodies = ir_index::driver::declared_bodies(project, abi, &|reg| target.register_width(reg), &mut contracts)?;
        if !bodies.is_empty() {
            // Live substitution still uses the scalar L3 boundary, which cannot
            // model a machine return that advances the stack pointer.
            ir_analysis::frame::bare_return(abi).map_err(|error| format!("declared bodies: {error}"))?;
        }
        for (&entry, body) in &proved.bodies {
            bodies.entry(entry).or_insert_with(|| body.clone());
        }
        let mut proved_contracts = Vec::new();
        ir_index::driver::proved_receipt_contracts(proved, &mut proved_contracts);
        Ok(Self { bodies, contracts, proved_contracts })
    }
}

/// Byte-bound receipts do not describe the body used at a declared entry.
pub(crate) fn keep_unshadowed_summaries(project: &mut Project) {
    project.summaries.retain(|summary| !project.contracts.contains_key(&summary.entry.into()));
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
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    resolve_indirect: bool,
    aligned: bool,
) -> Result<(), String> {
    let Inspection { target, abi, roots, image, frame, starts, .. } = module;
    let restricted;
    let mut image = image;
    let mut frame = frame;
    if let Some(project) = &options.project {
        let (isa, name) = target.identity();
        project.check_image(image.digest.ok_or("project requires image identity")?, isa, name)?;
        restricted = project.readonly(image.readonly);
        image.readonly = &restricted;
        frame = index::project_contract(project, frame)?;
        if options.export_ir.is_some() && roots.iter().any(|entry| project.contracts.contains_key(entry)) {
            return Err("standalone IR export cannot encode a declared body assumption".into());
        }
    }
    let declared = options.declared.get_or_init(|| Declarations::new(
        options.project.as_ref().filter(|_| options.export_ir.is_none()), abi, target, &options.proved))
        .as_ref().map_err(Clone::clone)?;
    let mut resolver = PathSatResolver::default();
    let resolver = resolve_indirect.then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver);
    let tails = ir_analysis::discover::Tails { starts, contract: frame };
    let mut discovered = if let Some(project) = &options.project {
        project.discover_with_declared(roots, abi, image.readonly, options.limits, &mut decode, resolver, &declared.bodies, tails)?
    } else {
        discover_scoped(roots, abi, image.readonly, options.limits, &mut decode, resolver, tails)?
    };
    discovered.mark_proved_receipts(options.proved.bodies.keys().copied());
    report_discovery(out, options, Inspection { image, frame, ..module }, &discovered, declared, decode, aligned)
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
    let Inspection { label, target, abi, names, roots, image, frame, index: callee_index, .. } = module;
    let view = match options.view {
        View::Canonical => IrView::Canonical,
        View::Guided => IrView::FactGuided,
        View::Clean { private_stack } => IrView::Clean { private_stack,
            packs: options.project.as_ref().and_then(|p| p.manifest.selected_rule_packs()).unwrap_or_else(|| target.rule_packs()) },
    };
    let bound=options.bound.as_ref();
    let support=ir_analysis::view::support_inputs(discovered,abi,frame,bound,|entries,limits| {
        let project=options.project.as_ref().filter(|p| !p.manifest.code.is_empty());
        discover_with_declared(entries,abi,image.readonly,limits,|root, at| {
            if project.is_some_and(|p| !p.admits_code(at,1)) {return Ok(None);}
            Ok(decode(root, at)?.filter(|u| project.is_none_or(|p|p.admits_code(at,u.len as u64))))
        },None,&declared.bodies)
    });
    let prepared = prepare_module(discovered,abi,frame,view,bound,support)?;
    if let Some(path) = &options.export_ir {
        let [root] = roots else { return Err("--export-ir requires exactly one root".into()); };
        return crate::emit::export(path, *root, &prepared);
    }
    let supplements = Supplements { names: Some(names), project: options.project.as_ref(),
        index: callee_index, summary:prepared.summary.as_ref(), declared_contracts: &declared.contracts,
        proved_receipt_contracts: &declared.proved_contracts, proved_receipts: Some(&options.proved.receipts),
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
    })
}

fn emit(
    out: &mut impl Write, options: &Options, target: Target, roots: &[Address], input: Input<'_>,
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
    let mut queried = Vec::new();
    let mut unmatched = Vec::new();
    for seed in &options.slices {
        let requests = ir_report::dossier::query_focus(&input, roots, seed)?;
        if requests.is_empty() { unmatched.push(seed); }
        queried.extend(requests);
    }
    let input = Input { supplements: Supplements { focus: &queried, ..input.supplements }, ..input };
    match options.format {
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
    }
    Ok(())
}

/// Run `custom-ir inspect` with its arguments (after the subcommand name).
pub fn run_to(args: impl Iterator<Item = String>, out: &mut impl Write) -> Result<(), String> {
    use ir_index::driver::{IndexOptions, USAGE as INDEX_USAGE};
    let (index, rest) = IndexOptions::peel(args)?;
    if index.run_query_with_names(out, dossier::indexed_hardware)? { return Ok(()); }
    let project = index.project.as_deref().map(ir_analysis::project::Project::load).transpose()?;
    let (source, mut options) = options::parse(rest.into_iter(), Options { index, project, ..Default::default() })?;
    if options.use_summaries && let Some(project) = &mut options.project { keep_unshadowed_summaries(project); }
    if matches!(source, Source::Hardware { .. }) && options.index.index_out.is_some() {
        return Err("--hardware does not build an index; use --real or --rom with --index-all/--index-out".into());
    }
    if options.index.index_out.is_some() && (!matches!(options.view, View::Canonical)
        || options.assume_aligned_loads || options.emit_ir || !options.slices.is_empty() || options.format != Format::Text) {
        return Err("indexing uses canonical L1; display, slice and transformed-view flags require a separate inspection".into());
    }
    match source {
        Source::Help => writeln!(out, "{USAGE}\n  {INDEX_USAGE}").map_err(|error| error.to_string()),
        Source::Fixture(mode) => fixture::visit(mode.as_deref(), |fixture, bytes| {
            if options.index.index_out.is_some() && mode.is_none() {
                return Err("select one fixture architecture per index (--fixture thumb|arm|x86)".into());
            }
            let aligned = arch_gba::assume_aligned_loads();
            let lifter = if options.assume_aligned_loads && matches!(fixture.target, Target::Gba) {
                &aligned as &dyn arch_common::Lifter
            } else {
                fixture.lifter
            };
            if options.use_summaries {
                let p=options.project.as_ref().ok_or("--use-summaries requires --project")?;
                let (isa,name)=fixture.target.identity();
                options.bound=Some(p.bind_summaries(bytes,isa,name,fixture.abi,|at,len| {
                    fixture.code_window(at).and_then(|b|b.get(..usize::try_from(len).ok()?))
                        .ok_or_else(|| format!("summary outside admitted fixture code at {at:?}"))
                })?);
            }
            let image = fixture.image();
            if options.index.index_out.is_some() {
                let roots = fixture.roots.iter().map(|&pc| (pc,fixture.names[&pc].clone())).collect();
                let mut data_ranges: Vec<_> = fixture.readonly.iter().map(|&(start, bytes)| (start, start + bytes.len() as u64)).collect();
                data_ranges.sort_unstable();
                return index::build(out, &options, index::Input {target:fixture.target,abi:fixture.abi,
                    image,roots,names:&fixture.names,objects:Vec::new(),start:std::time::Instant::now(),extent:(0,0),exports:Vec::new(),
                    imports:Vec::new(),dispatch_data:&[],data_ranges:&data_ranges,leaf_vtables:None,rtti_truncated:false},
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
                frame: FrameContract::AbiPrivateLocals,
                index: callee_index.as_ref(),
                starts: &|at| fixture.roots.contains(&at),
            }, |address| fixture.decode(address, lifter), true)
        }),
        Source::Real => real::run(&gba_image::checkout(options.checkout.clone())?, &mut options, out),
        Source::Rom(path) => rom::run(&path, &mut options, out),
        Source::Executable(kind, path) => executable::run(kind, &path, &mut options, out),
        Source::Hardware { traces } => {
            hybrid::run(&gba_image::checkout(options.checkout.clone())?, traces, &mut options, out)
        }
    }
}
