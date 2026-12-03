//! Inspect one guest address space; hardware mode also replays captured observations.
use std::{collections::BTreeMap, io::Write, path::Path};

use arch_common::{Abi, Lifted};
use ir_analysis::{
    analyze_with_readonly,
    discover::discover,
    dossier::{Image, Input, IrView, Supplements},
    frame::FrameContract,
};
use ir_core::provenance::Address;
use ir_passes::MemoryContract;
use ir_sat::resolve::PathSatResolver;

#[path = "inspect/dossier.rs"]
mod dossier;
#[path = "inspect/fixture.rs"]
mod fixture;
#[path = "inspect/hybrid.rs"]
mod hybrid;
#[path = "inspect/options.rs"]
mod options;
#[path = "inspect/real.rs"]
mod real;
#[path = "inspect/report.rs"]
mod report;
#[path = "inspect/rom.rs"]
mod rom;
#[path = "inspect/target.rs"]
mod target;

use options::{Format, Options, Source, USAGE};
use target::Target;

struct Inspection<'a> {
    label: &'a str,
    target: Target,
    abi: &'a Abi<'a>,
    names: &'a BTreeMap<Address, String>,
    roots: &'a [Address],
    image: Image<'a>,
    frame: FrameContract,
}

fn inspect(
    out: &mut impl Write,
    options: &Options,
    module: Inspection<'_>,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolve_indirect: bool,
) -> Result<(), String> {
    let Inspection { label, target, abi, names, roots, image, frame } = module;
    let mut resolver = PathSatResolver::default();
    let discovered = discover(
        roots, abi, image.readonly, options.limits, decode,
        resolve_indirect.then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver),
    )?;
    let analysis = analyze_with_readonly(
        &discovered.functions, abi, 100_000, &discovered.provenance, frame, image.readonly,
    )?;
    emit(out, options, target, roots, Input {
        module: label,
        abi_name: target.abi_name(),
        abi,
        image,
        discovery: &discovered,
        view: IrView::Canonical,
        functions: &discovered.functions,
        provenance: &discovered.provenance,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: options.limits,
        supplements: Supplements { names: Some(names), ..Default::default() },
    })
}

fn emit(
    out: &mut impl Write, options: &Options, target: Target, roots: &[Address], input: Input<'_>,
) -> Result<(), String> {
    let supplements = Supplements {
        hardware: dossier::hardware_map(target),
        reg_names: Some(target.reg_names()),
        assume_aligned_loads: options.assume_aligned_loads && matches!(target, Target::Gba),
        emit_ir: options.emit_ir,
        ..input.supplements
    };
    let input = Input { supplements, ..input };
    let mut queried = Vec::new();
    let mut unmatched = Vec::new();
    for seed in &options.slices {
        let requests = ir_analysis::dossier::query_focus(&input, roots, seed)?;
        if requests.is_empty() { unmatched.push(seed); }
        queried.extend(requests);
    }
    let input = Input { supplements: Supplements { focus: &queried, ..input.supplements }, ..input };
    match options.format {
        Format::Dossier => {
            dossier::write(out, input)?;
            for seed in unmatched {
                ir_analysis::dossier::write_row(out, &serde_json::json!({
                    "kind": "focus_no_match", "seed": seed,
                    "reason": "no_matching_site_in_reported_view",
                })).map_err(|error| error.to_string())?;
            }
        }
        Format::Brief | Format::Text => {
            if options.format == Format::Brief {
                ir_analysis::brief::write(out, &input).map_err(|error| error.to_string())?;
            } else {
                report::show_text(out, &input, target)?;
                if options.emit_ir {
                    ir_analysis::brief::write_all_ir(out, &input).map_err(|error| error.to_string())?;
                }
                ir_analysis::brief::write_focus(out, &input).map_err(|error| error.to_string())?;
            }
            for seed in unmatched {
                writeln!(out, "Focus {seed}: no matching site in the reported L1").map_err(|error| error.to_string())?;
            }
        }
    }
    Ok(())
}

#[cfg(not(test))]
fn main() -> Result<(), String> {
    run_to(std::env::args().skip(1), &mut std::io::stdout())
}

pub(crate) fn run_to(args: impl Iterator<Item = String>, out: &mut impl Write) -> Result<(), String> {
    let (source, options) = options::parse(args)?;
    match source {
        Source::Help => writeln!(out, "{USAGE}").map_err(|error| error.to_string()),
        Source::Fixture(mode) => fixture::visit(mode.as_deref(), |fixture| {
            let aligned = arch_gba::assume_aligned_loads();
            let lifter = if options.assume_aligned_loads && matches!(fixture.target, Target::Gba) {
                &aligned as &dyn arch_common::Lifter
            } else {
                fixture.lifter
            };
            let image = fixture.image();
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
            }, |address| fixture.decode(address, lifter), true)
        }),
        Source::Real(dir) => real::run(
            dir.as_deref().unwrap_or_else(|| Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../Github/pokeemerald"))),
            &options,
            out,
        ),
        Source::Rom(path) => rom::run(&path, &options, out),
        Source::Hardware { checkout, traces } => hybrid::run(&checkout, traces, &options, out),
    }
}
