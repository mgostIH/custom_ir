//! Verified pass workbench for a single standalone L1 function.
use std::{borrow::Cow, collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::{IrView, PreparedFunction, PreparedModule}};
use ir_core::{ast::{Function, Operand}, provenance::Provenance, verify::verify};
use ir_passes::{ReadOnlyImage, saturate, simplify};
use ir_report::{dossier::{Image, Input, Supplements}, pseudo::{FunctionProofs, PseudoOptions}};
use ir_sat::{check::Scope, prune::{self, Budget}};

use crate::{format::IrFormat as Format, image_bytes::value, standalone};

pub(super) const USAGE: &str = "\
Usage: custom-ir opt FILE.ir [--simplify] [--cse] [--saturate] [--smt-prune] [--format ir|pseudo|ir-json]
Verify one standalone L1 function. With no pass flags, print the input function unchanged except for formatting.
Passes run in this order: simplify, CSE, algebraic saturation, bounded SMT pruning. Unknown proofs do not rewrite IR.
The default format is ir. Standalone IR has no image, external callee bodies, or ABI assumptions.";

#[derive(Default)]
pub(super) struct Passes {
    pub simplify: bool,
    pub cse: bool,
    pub saturate: bool,
    pub smt_prune: bool,
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let path = value("opt", &mut args)?;
    let mut seen = BTreeSet::new();
    let mut format = Format::Ir;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--format" => {
                format = match value(&flag, &mut args)?.as_str() {
                    "ir" => Format::Ir,
                    "pseudo" => Format::Pseudo,
                    "ir-json" => Format::IrJson,
                    _ => return Err("--format expects ir, pseudo or ir-json".into()),
                };
            }
            "--simplify" | "--cse" | "--saturate" | "--smt-prune" => (),
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
        if !seen.insert(flag.clone()) { return Err(format!("repeated {flag}")); }
    }
    let (f, _) = standalone::load(Path::new(&path))?;
    write(out, f, format, Passes {
        simplify: seen.contains("--simplify"), cse: seen.contains("--cse"),
        saturate: seen.contains("--saturate"), smt_prune: seen.contains("--smt-prune"),
    })
}

pub(super) fn write(out: &mut impl Write, mut f: Function, format: Format, passes: Passes) -> Result<(), String> {
    for (enabled, flag, pass) in [
        (passes.simplify, "--simplify", simplify::simplify as fn(&mut Function) -> Result<(), String>),
        (passes.cse, "--cse", simplify::cse),
        (passes.saturate, "--saturate", |f| saturate::saturate(f).map(|_| ())),
    ] {
        if enabled {
            pass(&mut f).and_then(|()| verify(&f)).map_err(|error| format!("{flag}: {error}"))?;
        }
    }
    let proofs = if passes.smt_prune { prune(&mut f)? } else { FunctionProofs::default() };
    match format {
        Format::Ir => writeln!(out, "// Contract: standalone-ir; verified L1, no image or ABI assumptions.\n{f}").map_err(|e| e.to_string()),
        Format::Pseudo | Format::IrJson => report(f, format, proofs, out),
    }
}

fn prune(f: &mut Function) -> Result<FunctionProofs, String> {
    let budget = Budget::default();
    let readonly = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(f), &readonly, None, false)?;
    let scope = Scope::new(&prepared, budget.per_site);
    let plan = prune::plan(&scope, &standalone::ABI, budget.sites, None)?;
    let branches = if plan.changes_cfg() {
        plan.apply(f, &mut Provenance::new()).into_iter().map(|branch| format!(
            "sat-smt pruned: bb{} -> bb{} unreachable (UNSAT under standalone-ir)",
            branch.original_block.0, branch.original_dead_target.0,
        )).collect()
    } else { Vec::new() };
    // Replace uses of proved constants; a producer is removed only if it is total and unused.
    if !plan.constants.is_empty() {
        let replace = |operand: &mut Operand| {
            if let Operand::Value(id) = operand && let Some(value) = plan.constants.get(id) {
                *operand = Operand::Imm(value.clone());
            }
        };
        for block in &mut f.blocks {
            for i in &mut block.insts { i.args.iter_mut().for_each(replace); }
            block.term.visit_operands_mut(replace);
        }
    }
    verify(f)?;
    if !branches.is_empty() || !plan.constants.is_empty() {
        simplify::simplify(f)?;
        verify(f)?;
    }
    Ok(FunctionProofs { branches, ..Default::default() })
}

fn report(f: Function, format: Format, proofs: FunctionProofs, out: &mut impl Write) -> Result<(), String> {
    let name = f.name.clone();
    let entry = standalone::ENTRY;
    let module = PreparedModule {
        functions: Cow::Owned(BTreeMap::from([(entry, f)])),
        provenance: Cow::Owned(BTreeMap::new()), summary: None,
    };
    let abi = &standalone::ABI;
    let frame = FrameContract::StrictFlatMemory;
    let analysis = module.analyze(abi, 1000, frame, &[])?;
    let names = BTreeMap::from([(entry, name)]);
    let input = Input {
        module: standalone::SOURCE, isa: "none", abi_name: abi.name, abi,
        image: Image { origin: standalone::SOURCE, digest: None, mappings: &[], readonly: &[], placement: ir_index::ImagePlacement::Unmapped },
        discovery: &Discovery::default(), view: IrView::Canonical, functions: &module.functions,
        provenance: &module.provenance, analysis: &analysis, memory: ir_passes::MemoryContract::Normal,
        frame, limits: Limits::default(), supplements: Supplements { names: Some(&names), ..Default::default() },
    };
    match format {
        Format::Pseudo => ir_report::pseudo::render_pseudo(out, &input, &PseudoOptions {
            strict: true, proofs: Some(&BTreeMap::from([(entry, proofs)])), ..Default::default()
        }, None),
        Format::IrJson => ir_report::ir_json::write(out, &input),
        Format::Ir => unreachable!("L1 text does not need report analysis"),
    }.map_err(|e| e.to_string())
}
