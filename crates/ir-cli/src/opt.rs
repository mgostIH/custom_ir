//! Verified pass workbench for a single standalone L1 function.
use std::{borrow::Cow, collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::{IrView, PreparedFunction, PreparedModule}};
use ir_core::{MemoryContract, ast::{Bits, Function, Operand, RegId}, provenance::Provenance, verify::verify};
use ir_passes::{ReadOnlyImage, saturate::{self, SaturationStops}, simplify};
use ir_report::{dossier::{Image, Input, Supplements}, pseudo::{FunctionProofs, ProofAuthority, ProofCompleteness, PseudoOptions}};
use ir_sat::{check::Scope, equiv::{self, Counterexample, Observation}, prune::{self, Budget}};
use serde_json::{Value, json};

use crate::{format::IrFormat as Format, image_bytes::value, standalone};

pub(super) const USAGE: &str = "\
Usage: custom-ir opt FILE.ir [--specialize] [--simplify] [--cse] [--saturate]
                     [--probe] [--smt-prune] [--validate] [--format ir|pseudo|ir-json]

Verify and optionally optimize one standalone L1 function (UTF-8, up to 16 MiB).
Example: custom-ir opt function.ir --simplify --validate

Passes run in this order, regardless of flag order:
  --specialize  Propagate known values within the function, then simplify.
  --simplify    Fold expressions, simplify branches and remove dead code.
  --cse         Reuse common expressions where the earlier result is available.
  --saturate    Search for simpler algebraic forms within fixed limits, then probe.
  --probe       Try pure word rewrites; apply only those proved by the solver.
                Included in --saturate, never run twice.
  --smt-prune   Use bounded solver queries to remove unreachable branches
                and substitute proven constants.

  --validate    Check each enabled pass against its input under the Normal memory
                contract. Refuted stops the pipeline, prints a replay witness
                instead of an optimized body and exits 1. Unsupported and
                Inconclusive do not stop output or certify equivalence.
  --format      Print L1 text (ir, default), pseudocode (pseudo) or structured
                IR (ir-json) to stdout. Without passes, only verify and render.

No image, external callee bodies or ABI assumptions. The file is not rewritten.";

#[derive(Default)]
pub(super) struct Passes {
    pub specialize: bool,
    pub simplify: bool,
    pub cse: bool,
    pub saturate: bool,
    pub probe: bool,
    pub smt_prune: bool,
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<Outcome, String> {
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
                    other => return Err(format!("--format expects ir, pseudo or ir-json; got {other:?}")),
                };
            }
            "--specialize" | "--simplify" | "--cse" | "--saturate" | "--probe" | "--smt-prune" | "--validate" => (),
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
        if !seen.insert(flag.clone()) { return Err(format!("repeated {flag}")); }
    }
    let (f, _) = standalone::load(Path::new(&path))?;
    let passes = Passes {
        specialize: seen.contains("--specialize"),
        probe: seen.contains("--probe"),
        simplify: seen.contains("--simplify"), cse: seen.contains("--cse"),
        saturate: seen.contains("--saturate"), smt_prune: seen.contains("--smt-prune"),
    };
    optimize(f, passes, seen.contains("--validate"))?.write(out, format)
}

pub(super) enum Outcome {
    Optimized,
    Refuted(&'static str),
}

impl Outcome {
    pub(super) fn into_result(self) -> Result<(), String> {
        match self {
            Self::Optimized => Ok(()),
            Self::Refuted(pass) => Err(format!("--{pass}: Refuted; no optimized body emitted. See the replay witness on stdout.")),
        }
    }
}

#[derive(Clone, Copy)]
enum Pass { Specialize, Simplify, Cse, Saturate, Probe, SmtPrune }

impl Pass {
    fn name(self) -> &'static str {
        match self {
            Self::Specialize => "specialize",
            Self::Probe => "probe",
            Self::Simplify => "simplify", Self::Cse => "cse",
            Self::Saturate => "saturate", Self::SmtPrune => "smt-prune",
        }
    }
}

pub(super) struct OptOutput {
    pub function: Function,
    pub report: OptReport,
    proofs: FunctionProofs,
}

pub(super) fn optimize(mut function: Function, passes: Passes, validate: bool) -> Result<OptOutput, String> {
    let mut report = OptReport { validate, passes: Vec::new() };
    let mut proofs = FunctionProofs::default();
    for (enabled, pass) in [
        (passes.specialize, Pass::Specialize),
        (passes.simplify, Pass::Simplify), (passes.cse, Pass::Cse),
        (passes.saturate, Pass::Saturate), (passes.probe && !passes.saturate, Pass::Probe),
        (passes.smt_prune, Pass::SmtPrune),
    ] {
        if !enabled { continue; }
        apply_pass(&mut function, &mut report, pass, |f| match pass {
            Pass::Specialize => {
                *f = ir_passes::specialize(ir_passes::SpecializationInput { function: f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Default::default(), calls: None }, &ir_passes::ObservationContract::canonical(MemoryContract::Normal, ir_passes::HostBus::GenericBus))?.function;
                simplify::simplify(f).map(|()| (None, None))
            }
            Pass::Simplify => simplify::simplify(f).map(|()| (None, None)),
            Pass::Cse => simplify::cse(f).map(|()| (None, None)),
            Pass::Saturate | Pass::Probe => {
                let stops = matches!(pass, Pass::Saturate).then(|| saturate::saturate(f)).transpose()?;
                let stats = ir_sat::probe::simplify(f, &mut Provenance::new(), &ir_passes::CANONICAL)?;
                if stats.proved != 0 { simplify::simplify(f)?; }
                Ok((stops, Some(stats)))
            }
            Pass::SmtPrune => {
                proofs = prune(f)?;
                Ok((None, None))
            }
        })?;
        if report.refuted().is_some() { break; }
    }
    Ok(OptOutput { function, report, proofs })
}

fn apply_pass(
    f: &mut Function,
    report: &mut OptReport,
    pass: Pass,
    apply: impl FnOnce(&mut Function) -> Result<(Option<SaturationStops>, Option<ir_sat::probe::Stats>), String>,
) -> Result<(), String> {
    // Independent validation bit-blasts the whole before/after pair. Give
    // word identities a bounded carry-chain proof even when sat-smt solved
    // their local miters without bit-blasting.
    let mut limits = equiv::Limits::default();
    if matches!(pass, Pass::Probe | Pass::Saturate) { limits.max_sat_ticks = 64_000_000; }
    let before = report.validate.then(|| limits.check_input(f).map(|()| f.clone()));
    let (saturation, probe) = apply(f).and_then(|stops| verify(f).map(|()| stops))
        .map_err(|error| format!("--{}: {error}", pass.name()))?;
    let validation = before.map(|before| match before {
        Err(limit) => Validation::Inconclusive(limit.to_string()),
        Ok(before) => match equiv::equivalence_with_limits(&before, f, MemoryContract::Normal, limits) {
            Ok(equiv::Outcome::Equivalent) => Validation::Validated,
            Ok(equiv::Outcome::Different(witness)) => Validation::Refuted(Box::new(Refutation {
                before_ir: before.to_string(), after_ir: f.to_string(), witness: *witness,
            })),
            Ok(equiv::Outcome::Inconclusive(limit)) => Validation::Inconclusive(limit.to_string()),
            Err(reason) => Validation::not_proved(reason),
        },
    });
    if saturation.is_some() || validation.is_some() || probe.is_some() {
        report.passes.push(PassReport { pass, saturation, probe, validation });
    }
    Ok(())
}

pub(super) struct OptReport {
    validate: bool,
    passes: Vec<PassReport>,
}

struct PassReport {
    pass: Pass,
    saturation: Option<SaturationStops>,
    probe: Option<ir_sat::probe::Stats>,
    validation: Option<Validation>,
}

enum Validation {
    Validated,
    Refuted(Box<Refutation>),
    Unsupported(String),
    Inconclusive(String),
}

struct Refutation {
    before_ir: String,
    after_ir: String,
    witness: Counterexample,
}

impl Validation {
    fn not_proved(reason: equiv::EquivError) -> Self {
        match reason {
            equiv::EquivError::Unsupported(reason) => Self::Unsupported(reason),
            equiv::EquivError::Internal(reason) => Self::Inconclusive(reason),
        }
    }

    fn status(&self) -> &'static str {
        match self {
            Self::Validated => "Validated",
            Self::Refuted(_) => "Refuted",
            Self::Unsupported(_) => "Unsupported",
            Self::Inconclusive(_) => "Inconclusive",
        }
    }
}

fn saturation_reason(stops: SaturationStops) -> &'static str {
    if stops == SaturationStops::default() { "fixed_point" } else { "budget_exhausted" }
}

pub(super) fn probe_json(stats: ir_sat::probe::Stats) -> Value {
    json!({"proved": stats.proved, "rejected": stats.rejected, "unknown": stats.unknown,
        "ticks": stats.ticks, "budget_hit": stats.budget_hit})
}

pub(super) fn write_probe(out: &mut impl Write, stats: ir_sat::probe::Stats) -> std::io::Result<()> {
    writeln!(out, "// sat-smt probe: proved={}; rejected={}; unknown={}; ticks={}; budget_hit={}",
        stats.proved, stats.rejected, stats.unknown, stats.ticks, stats.budget_hit)
}

impl OptReport {
    fn refuted(&self) -> Option<Pass> {
        self.passes.last().filter(|pass| matches!(pass.validation, Some(Validation::Refuted(_))))
            .map(|pass| pass.pass)
    }

    fn is_empty(&self) -> bool { !self.validate && self.passes.is_empty() }

    fn json(&self) -> Value {
        let passes: Vec<_> = self.passes.iter().map(|pass| {
            let mut item = json!({"pass": pass.pass.name()});
            if let Some(stats) = pass.probe { item["probe"] = probe_json(stats); }
            if let Some(stops) = pass.saturation {
                item["saturation"] = json!({
                    "stop_reason": saturation_reason(stops),
                    "tuple_limited_regions": stops.tuple_limited_regions,
                    "iteration_limited_regions": stops.iteration_limited_regions,
                });
            }
            if let Some(validation) = &pass.validation {
                let mut status = json!({"status": validation.status()});
                match validation {
                    Validation::Validated => (),
                    Validation::Unsupported(reason) | Validation::Inconclusive(reason) => status["reason"] = json!(reason),
                    Validation::Refuted(refutation) => status["witness"] = refutation.json(),
                }
                item["validation"] = status;
            }
            item
        }).collect();
        let mut report = json!({"passes": passes});
        if self.validate { report["validation_contract"] = json!("Normal"); }
        report
    }

    fn write_text(&self, out: &mut impl Write) -> std::io::Result<()> {
        if self.validate { writeln!(out, "// Opt validation contract: Normal")?; }
        for pass in &self.passes {
            let name = pass.pass.name();
            if let Some(stats) = pass.probe { write_probe(out, stats)?; }
            if let Some(stops) = pass.saturation {
                writeln!(out, "// Opt {name} stop: {} (tuple-limited regions: {}, iteration-limited regions: {})",
                    saturation_reason(stops), stops.tuple_limited_regions, stops.iteration_limited_regions)?;
            }
            if let Some(validation) = &pass.validation {
                write!(out, "// Opt {name}: {}", validation.status())?;
                match validation {
                    Validation::Validated => (),
                    Validation::Unsupported(reason) | Validation::Inconclusive(reason) => write!(out, ": {reason}")?,
                    Validation::Refuted(refutation) => write!(out, "; replay witness: {}", refutation.json())?,
                }
                writeln!(out)?;
            }
        }
        Ok(())
    }
}

impl Refutation {
    fn json(&self) -> Value {
        fn bits(value: &Bits) -> Value {
            json!({"width_bits": value.width().bits(), "value": value.to_string()})
        }
        fn registers(values: &BTreeMap<RegId, Bits>) -> Vec<Value> {
            values.iter().map(|(reg, value)| json!({"register": reg.0, "bits": bits(value)})).collect()
        }
        fn observation(value: &Observation) -> Value {
            json!({"kind": format!("{:?}", value.kind), "args": value.args.iter().map(bits).collect::<Vec<_>>(),
                "registers": registers(&value.registers)})
        }
        let witness = &self.witness;
        json!({
            "before_ir": self.before_ir, "after_ir": self.after_ir,
            "inputs": witness.inputs.iter().map(bits).collect::<Vec<_>>(),
            "initial_registers": registers(&witness.initial_registers),
            "host_reads": witness.host_reads.iter().map(|(&(ordinal, _), value)|
                json!({"ordinal": ordinal, "bits": bits(value)})).collect::<Vec<_>>(),
            "host_registers": witness.host_registers.iter().map(|(&(ordinal, reg), value)|
                json!({"ordinal": ordinal, "register": reg.0, "bits": bits(value)})).collect::<Vec<_>>(),
            "ordinal": witness.ordinal, "left": observation(&witness.left), "right": observation(&witness.right),
        })
    }
}

impl OptOutput {
    pub(super) fn write(self, out: &mut impl Write, format: Format) -> Result<Outcome, String> {
        let Self { function, report, proofs } = self;
        let io_error = |error: std::io::Error| error.to_string();
        if let Some(pass) = report.refuted() {
            // Do not emit a refuted candidate as an optimized body. Both bodies
            // are included in the replay witness, together with the host model.
            match format {
                Format::Ir | Format::Pseudo => report.write_text(out).map_err(io_error)?,
                Format::IrJson => writeln!(out, "{}", json!({"opt_report": report.json()})).map_err(io_error)?,
            }
            return Ok(Outcome::Refuted(pass.name()));
        }
        match format {
            Format::Ir => {
                writeln!(out, "// Contract: standalone-ir; verified L1, no image or ABI assumptions.").map_err(io_error)?;
                report.write_text(out).map_err(io_error)?;
                writeln!(out, "{function}").map_err(io_error)
            }
            Format::Pseudo | Format::IrJson => render(function, format, proofs, &report, out),
        }?;
        Ok(Outcome::Optimized)
    }
}

fn prune(f: &mut Function) -> Result<FunctionProofs, String> {
    let budget = Budget::default();
    let readonly = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(f), &readonly, None, false)?;
    let scope = Scope::new(&prepared, budget.per_site);
    let contract = prune::Contract { readonly: &readonly, abi: &standalone::ABI, context: None,
        frame: FrameContract::StrictFlatMemory, ordinary_ram: false };
    let mut provenance = Provenance::new();
    let plan = prune::plan(&scope, &provenance, contract.abi, budget.sites, contract.context)?;
    let applied = plan.apply(f, &mut provenance, contract)?;
    let branches: Vec<_> = applied.branches.into_iter().map(|branch| format!(
        "sat-smt pruned: bb{} -> bb{} unreachable (UNSAT under standalone-ir)",
        branch.original_block.0, branch.original_dead_target.0,
    )).collect();
    // Replace uses of proved constants; a producer is removed only if it is total and unused.
    if !applied.constants.is_empty() {
        let replace = |operand: &mut Operand| {
            if let Operand::Value(id) = operand && let Some(value) = applied.constants.get(id) {
                *operand = Operand::Imm(value.clone());
            }
        };
        for block in &mut f.blocks {
            for i in &mut block.insts { i.args.iter_mut().for_each(replace); }
            block.term.visit_operands_mut(replace);
        }
    }
    if !branches.is_empty() || !applied.constants.is_empty() {
        verify(f)?;
        simplify::simplify(f)?;
    }
    Ok(FunctionProofs {
        subject_entry: Some(standalone::ENTRY),
        body_id: None,
        authority: ProofAuthority::sat_smt(Some("standalone-ir".into()), ProofCompleteness::Complete, Vec::new()),
        branches,
        ..Default::default()
    })
}

fn render(f: Function, format: Format, mut proofs: FunctionProofs, report: &OptReport, out: &mut impl Write) -> Result<(), String> {
    let name = f.name.clone();
    let entry = standalone::ENTRY;
    let module = PreparedModule::single(entry, f, Default::default())?;
    proofs.body_id = Some(module.bodies[&entry].id());
    let abi = &standalone::ABI;
    let frame = FrameContract::StrictFlatMemory;
    let analysis = module.analyze(abi, 1000, frame, &[])?;
    let names = BTreeMap::from([(entry, name)]);
    let input = Input {
        module: standalone::SOURCE, isa: "none", abi_name: abi.name, abi,
        image: Image { origin: standalone::SOURCE, digest: None, mappings: &[], readonly: &[], placement: ir_index::ImagePlacement::Unmapped, readonly_contract: Default::default() },
        discovery: &Discovery::default(), view: IrView::Canonical, functions: &module,
        provenance: &module, analysis: &analysis, memory: MemoryContract::Normal,
        frame, limits: Limits::default(), supplements: Supplements { names: Some(&names), ..Default::default() },
    };
    match format {
        Format::Pseudo => {
            report.write_text(out).map_err(|e| e.to_string())?;
            ir_report::pseudo::render_pseudo(out, &input, &PseudoOptions {
                strict: true, infix: true, proofs: Some(&BTreeMap::from([(entry, proofs)])), ..Default::default()
            }, None)
        }
        Format::IrJson if !report.is_empty() => ir_report::ir_json::write_optimized(out, &input, report.json()),
        Format::IrJson => ir_report::ir_json::write(out, &input),
        Format::Ir => unreachable!("L1 text does not need report analysis"),
    }.map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use std::io;

    use super::*;
    use ir_core::{ast::Width, text::parse};
    use ir_eval::{Event, Executable, Exit, MachineEnv};

    use crate::output::CliOutput;

    #[test]
    fn a_refuted_pass_emits_both_bodies_and_replays_ordinal_reads() -> Result<(), String> {
        let before = "\
fn @observe(%addr: bv32) -> (bv8, bv8) {
entry:
    %a: bv8 = read_mem[bv8, le, align=1] %addr
    %b: bv8 = read_mem[bv8, le, align=1] %addr
    ret %a, %b
}";
        let refute = || -> Result<OptOutput, String> {
            let mut function = parse(before)?;
            let wrong = parse(&before.replace("ret %a, %b", "ret %b, %a"))?;
            let mut report = OptReport { validate: true, passes: Vec::new() };
            apply_pass(&mut function, &mut report, Pass::Cse, |f| {
                *f = wrong;
                Ok((None, None))
            })?;
            Ok(OptOutput { function, report, proofs: FunctionProofs::default() })
        };
        struct BrokenPipe {
            fail_on_write: bool,
            wrote: bool,
            flushed: bool,
        }
        impl Write for BrokenPipe {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                self.wrote = true;
                if self.fail_on_write { Err(io::ErrorKind::BrokenPipe.into()) } else { Ok(buf.len()) }
            }

            fn flush(&mut self) -> io::Result<()> {
                self.flushed = true;
                Err(io::ErrorKind::BrokenPipe.into())
            }
        }
        for fail_on_write in [true, false] {
            let mut pipe = BrokenPipe { fail_on_write, wrote: false, flushed: false };
            let result = CliOutput::run_to_verdict(&mut pipe, |out| refute()?.write(out, Format::IrJson))?;
            assert!(matches!(result, Outcome::Refuted("cse")));
            assert!(pipe.wrote);
            assert_eq!(pipe.flushed, !fail_on_write);
        }
        let mut bytes = Vec::new();
        let result = CliOutput::run_to_verdict(&mut bytes, |out| refute()?.write(out, Format::IrJson))?.into_result();
        assert!(result.expect_err("refutation must fail the command").contains("--cse: Refuted"));
        let payload: Value = serde_json::from_slice(&bytes).expect("refutation JSON");
        let mut mcp = Vec::new();
        let mut is_error = false;
        crate::mcp::write_optimization(refute()?, &mut mcp, Format::IrJson, &mut is_error)?;
        assert!(is_error);
        assert_eq!(mcp, bytes);
        assert!(payload.get("functions").is_none(), "must not present the refuted body as optimized");
        let validation = &payload["opt_report"]["passes"][0]["validation"];
        assert_eq!(validation["status"], "Refuted");
        let witness = &validation["witness"];
        assert_eq!(witness["ordinal"], 2);

        fn decode(value: &Value) -> Bits {
            let width = value["width_bits"].as_u64().expect("width");
            let width = Width::new(u16::try_from(width).expect("u16 width")).expect("nonzero width");
            Bits::parse(width, value["value"].as_str().expect("bits")).expect("value fits width")
        }
        fn decode_list(value: &Value) -> Vec<Bits> {
            value.as_array().expect("bit vector list").iter().map(decode).collect()
        }
        struct Host<'a> {
            addr: u64,
            reads: &'a BTreeMap<u64, Bits>,
            ordinal: u64,
        }
        impl MachineEnv for Host<'_> {
            fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
                let Event::ReadMem(addr, access) = event else { return Err(format!("unexpected event {event:?}")); };
                assert_eq!(addr, self.addr);
                let value = self.reads[&self.ordinal].clone();
                assert_eq!(value.width(), access.width);
                self.ordinal += 1;
                Ok(Some(value))
            }
        }
        let inputs = decode_list(&witness["inputs"]);
        let reads: BTreeMap<_, _> = witness["host_reads"].as_array().expect("host reads").iter()
            .map(|row| (row["ordinal"].as_u64().expect("event ordinal"), decode(&row["bits"]))).collect();
        let replay = |field: &str| -> Result<Exit, String> {
            let f = parse(witness[field].as_str().expect("witness IR"))?;
            let mut env = Host { addr: inputs[0].low_u64(), reads: &reads, ordinal: 0 };
            let exit = Executable::new(&f)?.start(&inputs)?.run(&mut env, 3)?;
            assert_eq!(env.ordinal, 2);
            Ok(exit)
        };
        let left = replay("before_ir")?;
        let right = replay("after_ir")?;
        assert_eq!(left, Exit::Return(decode_list(&witness["left"]["args"])));
        assert_eq!(right, Exit::Return(decode_list(&witness["right"]["args"])));
        // The two reads use one address, but the normal host contract does not
        // promise the stable values of ordinary RAM.
        assert_ne!(left, right);
        Ok(())
    }

    #[test]
    fn opt_validation_reports_work_exhaustion_for_wide_division() -> Result<(), String> {
        let function = parse("fn @wide(%a: bv4096, %b: bv4096) -> (bv4096) {\n\
            entry:\n %q: bv4096 = udiv %a, %b\n ret %q\n}")?;
        let output = optimize(function, Passes { cse: true, ..Passes::default() }, true)?;
        let mut bytes = Vec::new();
        output.write(&mut bytes, Format::Ir)?.into_result()?;
        let text = std::str::from_utf8(&bytes).expect("UTF-8 IR");
        assert!(text.contains("// Opt cse: Inconclusive: equivalence construction work budget exhausted"));
        assert!(text.contains("udiv"), "the budget only limits validation");
        Ok(())
    }

    #[test]
    fn solver_failures_are_inconclusive_with_the_exact_reason() {
        let reason = "AIG construction budget exhausted";
        assert!(matches!(Validation::not_proved(equiv::EquivError::Internal(reason.into())),
            Validation::Inconclusive(error) if error == reason));
    }
}
