//! `custom-ir verify`: prove or test an explicit interface between a lifted guest
//! and a mnemonic IR specification.
use ir_sat::{
    receipt::{self, Refusal, wire},
    spec::{
        Counterexample, HoudiniOptions, Obligation, ObligationTrace, Verdict, differential_with_register_cases,
        synthesize,
    },
};
use std::{error::Error, io::Write, path::Path, sync::Arc};

mod cli;
mod contract;
mod demo;
mod export;
pub use export::{gba_program, x86_program};
pub(crate) mod evidence;
mod load;
mod parametric;
mod proofs;
mod scaffold;

use cli::{Check, Guest, Input};

/// A completed check: a proof or passing test, or a concrete counterexample.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Success,
    Counterexample,
    NotProved,
}

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

fn needs_live_gba(c: &ir_sat::spec::Contract) -> bool {
    use ir_sat::spec::{Base, BinaryExit, Output, Source};
    c.binary_exit == BinaryExit::MachineReturn
        || c.regions.iter().any(|r| r.span.base == Base::EntrySp)
        || c.binary_args.iter().chain(&c.spec_args).any(|s| matches!(s, Source::Memory(w) if w.span.base == Base::EntrySp))
        || c.outputs.iter().flat_map(|(a, b)| [a, b]).any(|o| matches!(o, Output::Memory(w) if w.span.base == Base::EntrySp))
}

/// Run `custom-ir verify` with its arguments (after the subcommand name).
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome> {
    if args.iter().any(|arg| arg.as_ref() == "--scaffold-contract") {
        return match scaffold::run(args, out) {
            Ok(()) => Ok(Outcome::Success),
            Err(error) => argument_error(args, out, error),
        };
    }
    let options = match cli::parse(args) {
        Ok(options) => options,
        Err(error) => return argument_error(args, out, error.into()),
    };
    let Some(options) = options else {
        writeln!(out, "{}\n\n{}", cli::USAGE, contract::HELP)?;
        return Ok(Outcome::Success);
    };
    let pinned_cex = match preflight_verify_outputs(&options) {
        Ok(pinned) => pinned,
        Err(error) => return argument_error(args, out, error.into()),
    };
    let mut record = options.json.then(|| evidence::header(&options));
    let mut decision = evidence::VerificationResult::default();
    let required = options.require_total;
    let result = if record.is_some() {
        execute(options, pinned_cex, &mut std::io::sink(), &mut record, &mut decision)
    } else {
        execute(options, pinned_cex, out, &mut record, &mut decision)
    };
    if let Some(mut record) = record {
        if let Err(error) = &result {
            decision = evidence::VerificationResult::Inconclusive;
            record["error"] = serde_json::json!(error.to_string());
            record["refusal"] = evidence::refusal(error.downcast_ref::<Refusal>(), &error.to_string());
        }
        if !matches!(&decision, evidence::VerificationResult::Total(..) | evidence::VerificationResult::Partial(..))
            && let Some(tel) = record.get_mut("telemetry").and_then(serde_json::Value::as_object_mut)
        {
            tel.insert("eliminated_sites".into(), serde_json::json!([]));
        }
        decision.write_json(&mut record);
        serde_json::to_writer(&mut *out, &record)?;
        writeln!(out)?;
    }
    let status = result?;
    let satisfies = match required {
        None => true,
        Some(cli::RequireTotal::Closed) => {
            matches!(&decision, evidence::VerificationResult::Total(_, premises) if premises.is_empty())
        }
        Some(cli::RequireTotal::Conditional) => {
            matches!(&decision, evidence::VerificationResult::Total(..))
        }
    };
    Ok(if status == Outcome::Success && !satisfies {
        Outcome::NotProved
    } else {
        status
    })
}

fn argument_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, error: Box<dyn Error>) -> Result<Outcome> {
    let text = error.to_string();
    if !crate::is_help_option_error(&text) && crate::wants_json(args.iter().map(|arg| Some(arg.as_ref()))) {
        write_error(args, out, &text)?;
    }
    Err(error)
}

pub(crate) fn write_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, reason: &str) -> Result<(), String> {
    let record = serde_json::json!({"format":wire::REPORT,"arguments":args.iter().map(AsRef::as_ref).collect::<Vec<_>>(),
        "verdict":"error","termination":"not_applicable","evidence_kind":"inconclusive","error":reason,
        "refusal":evidence::refusal(None,reason),"artifacts":{}});
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

fn format_bits_hex(bits: &ir_core::ast::Bits) -> String {
    match bits.as_biguint() {
        Some(u) => format!("0x{u:x}"),
        None => format!("{:#x}", bits.low_u64()),
    }
}

fn execute(
    options: cli::Options<'_>,
    pinned_cex: Option<ir_core::io::PinnedOutput>,
    out: &mut impl Write,
    record: &mut Option<serde_json::Value>,
    decision: &mut evidence::VerificationResult,
) -> Result<Outcome> {
    let proof_dir = match options.check {
        Check::Exact { proof_dir, .. } => proof_dir,
        Check::Differential(_) | Check::Replay { .. } => None,
    };
    proofs::retire(options.callee_summary, [options.export_summary, proof_dir])?;
    if options.mxcsr {
        writeln!(out, "Conditional premise: {}", evidence::DEFAULT_MXCSR)?;
    }
    if proof_dir.is_some() && options.aligned {
        return Err("--proof-dir requires the lossless GBA lift; omit --assume-aligned-loads".into());
    }
    let view = if options.aligned {
        "assume-aligned-loads (dynamic specialized word/halfword CPU addresses must be naturally aligned)"
    } else {
        "lossless GBA lift"
    };
    let aligned = options.aligned;
    let (houdini, trace_obligations) = (options.houdini, options.trace_obligations);
    let mut narrowed = None;
    let exact_limits = match &options.check {
        Check::Exact { limits, .. } | Check::Replay { limits, .. } => *limits,
        Check::Differential(_) => Default::default(),
    };
    let package = (options.callee_summary.is_some() || proof_dir.is_some()
        || (options.export_summary.is_some() && matches!(options.check, Check::Exact { .. })))
    .then_some(options.callee_summary);
    let (binary, spec, mut contract, samples, summary, axiom_lift_ctx, is_stack_elf_return) = match options.input {
        Input::Files { guest, spec, contract } => {
            let view = if matches!(guest, Guest::Ir(_)) {
                "supplied mnemonic guest IR"
            } else {
                view
            };
            let layer = if matches!(guest, Guest::Ir(_)) { "" } else { "L0 of " };
            // One snapshot of every input: what is proved is what a receipt seals.
            let spec_text = load::read_text(spec)?;
            let spec = ir_core::text::parse(&spec_text).map_err(|error| format!("{}: {error}", spec.display()))?;
            let (contract, binary, summary, axiom_ctx, is_stack_elf_return) = match guest {
                Guest::Elf { elf, rom, entry, mode } => {
                    let elf_bytes = load::read_elf(elf)?;
                    let image = load::read_rom(rom)?;
                    let elf = gba_image::parse_elf(&elf_bytes)?;
                    let cartridge = gba_image::ExecutableRom::new(&elf, &image)?;
                    // `"from_rom"` regions copy the paired ELF/ROM's immutable matched bytes.
                    let contract = contract::read(
                        contract,
                        Some(cartridge.readonly()),
                        options.max_bytes,
                        Some(&arch_common::abi::AAPCS),
                    )?;
                    writeln!(out, "View: {layer}{view}")?;
                    let at = load::elf_entry(&cartridge, entry, mode)?;
                    let machine = needs_live_gba(&contract);
                    let prepared = package.or_else(|| machine.then_some(None))
                        .map(|dir| export::prepare(&cartridge, at, dir, options.lift_budget))
                        .transpose()?;
                    if aligned && (machine || prepared.is_some()) {
                        return Err("machine returns and entry_sp require the lossless GBA lift; omit --assume-aligned-loads".into());
                    }
                    let binary = match &prepared {
                        Some(p) => p.program.original().function().clone(),
                        None => load::elf_guest(&load::executable_map(&cartridge)?, at, aligned, options.lift_budget)?,
                    };
                    (contract, binary, prepared, None, false)
                }
                guest @ (Guest::Raw { .. } | Guest::Fixture) if proof_dir.is_some() => {
                    let contract = contract::read(contract, None, options.max_bytes, Some(&arch_common::abi::AAPCS))?;
                    let program = load::raw_program(guest, options.lift_budget)?;
                    let binary = program.original().function().clone();
                    writeln!(out, "View: {layer}{view}")?;
                    (contract, binary, Some(export::Prepared { program, dependencies: vec![], admitted: None }), None, false)
                }
                Guest::StackElf { elf, entry } => {
                    let raw = load::read_elf(elf)?;
                    let image = ir_image::elf::Executable::load(&raw, None)?;
                    let contract = contract::read(contract, None, options.max_bytes, Some(&arch_common::abi::SYSV))?;
                    let is_stack_elf_return = matches!(options.check, Check::Exact { .. })
                        && contract.binary_exit == ir_sat::spec::BinaryExit::Return
                        && contract.regions.is_empty()
                        && contract.binary_args.is_empty();
                    let at = match entry {
                        cli::StackEntry::Symbol(name) => crate::inspect::executable::elf_symbol(&image, name)?,
                        cli::StackEntry::Pc(pc) => ir_core::provenance::Address {
                            context: arch_common::registers::x86::LONG,
                            pc,
                        },
                    };
                    writeln!(out, "View: {layer}x86-64 SysV ELF64")?;
                    let prepared = export::prepare_x86(&image, &raw, at, options.callee_summary, options.mxcsr, options.lift_budget)?;
                    let binary = prepared.program.original().function().clone();
                    let mut contract = contract;
                    contract.symbolic_undefined_flags = true;
                    let ctx = options.axioms.map(|_| (raw, image));
                    (contract, binary, Some(prepared), ctx, is_stack_elf_return)
                }
                Guest::Pe { pe, entry } => {
                    let raw = load::read_elf(pe)?;
                    let image = ir_image::pe::Executable::load(&raw, None)?;
                    let contract = contract::read(contract, None, options.max_bytes, Some(&arch_common::abi::WIN64))?;

                    let at = match entry {
                        cli::StackEntry::Symbol(name) => crate::inspect::executable::pe_symbol(&image, name)?,
                        cli::StackEntry::Pc(pc) => ir_core::provenance::Address {
                            context: arch_common::registers::x86::LONG,
                            pc,
                        },
                    };
                    writeln!(out, "View: {layer}Win64 PE32+")?;
                    let prepared = export::prepare_pe(&image, &raw, at, options.callee_summary, options.mxcsr, options.lift_budget)?;
                    let binary = prepared.program.original().function().clone();
                    let mut contract = contract;
                    contract.symbolic_undefined_flags = true;
                    (contract, binary, Some(prepared), None, false)
                }
                Guest::N64 { n64, entry } => {
                    let rom = ir_core::io::read_file(n64, ir_image::n64::MAX_ROM_BYTES)
                        .map_err(|e| format!("{}: {e}", n64.display()))?;
                    let image = ir_image::n64::Image::parse(rom)?;
                    let contract = contract::read(contract, None, options.max_bytes, Some(&arch_common::abi::O32))?;
                    let at = ir_core::provenance::Address {
                        context: arch_common::registers::mips::MIPS,
                        pc: entry,
                    };
                    writeln!(out, "View: {layer}N64 O32")?;
                    let prepared = export::prepare_n64(&image, at, options.callee_summary, options.lift_budget)?;
                    let binary = prepared.program.original().function().clone();
                    (contract, binary, Some(prepared), None, false)
                }
                guest @ (Guest::Ir(_) | Guest::Raw { .. } | Guest::Fixture) => {
                    let abi = match guest {
                        Guest::Ir(_) => None,
                        Guest::Raw { .. } | Guest::Fixture => Some(&arch_common::abi::AAPCS),
                        Guest::Elf { .. } | Guest::StackElf { .. } | Guest::Pe { .. } | Guest::N64 { .. } => {
                            unreachable!("binary image handled above")
                        }
                    };
                    let contract = contract::read(contract, None, options.max_bytes, abi)?;
                    writeln!(out, "View: {layer}{view}")?;
                    if abi.is_some() && needs_live_gba(&contract) {
                        if aligned { return Err("machine returns and entry_sp require the lossless GBA lift; omit --assume-aligned-loads".into()); }
                        let program = load::raw_program(guest, options.lift_budget)?;
                        let binary = program.original().function().clone();
                        (contract, binary, Some(export::Prepared { program, dependencies: vec![], admitted: None }), None, false)
                    } else {
                        (contract, load::guest(guest, aligned, options.lift_budget)?, None, None, false)
                    }
                }
            };
            (binary, spec, contract, demo::SamplePlan::Default, summary, axiom_ctx, is_stack_elf_return)
        }
        Input::Demo {
            name,
            real,
            mutant,
            inductive,
            invariant,
            entry_range,
            extra_results,
        } => {
            let (domain, layer) = demo::domain(name, aligned)?;
            // An explicit real checkout must exist; the embedded fixture is never substituted.
            let checkout = real
                .map(|dir| gba_image::checkout(dir.map(Path::to_path_buf)))
                .transpose()?;
            let checkout = checkout.as_deref();
            let demo::Loaded {
                binary,
                spec,
                mut contract,
                samples,
                export,
            } = demo::load_lifting(
                name,
                checkout,
                mutant,
                aligned,
                options.lift_budget,
                package,
                demo::ExtraResults::new(extra_results, entry_range),
            )?;
            let bytes = contract
                .regions
                .iter()
                .try_fold(0usize, |total, r| total.checked_add(r.bytes.len()));
            if bytes.is_none_or(|bytes| bytes > options.max_bytes) {
                return Err(format!(
                    "the {name} contract's regions exceed the {}-byte budget (--max-bytes)",
                    options.max_bytes
                )
                .into());
            }
            let origin = if checkout.is_some() {
                "real paired ELF/ROM"
            } else {
                "embedded offline fixture"
            };
            writeln!(
                out,
                "Demo: {name} ({origin}{})\nView: {layer} of {view}\nDomain: {domain}",
                if mutant { ", mutant spec" } else { "" }
            )?;
            if let Some(cli::EntryRange { register, lo, hi }) = entry_range {
                let init = contract.registers.get(&register).cloned();
                let (width, was_lo, was_hi) = match init {
                    Some(ir_sat::spec::WordInit::Range { lo: l, hi: h }) => {
                        if l.width().bits() > 64 {
                            return Err(format!("{name} register r{} exceeds 64-bit --entry-range", register.0).into());
                        }
                        (l.width(), l.low_u64(), h.low_u64())
                    }
                    Some(ir_sat::spec::WordInit::Full(w)) => {
                        if w.bits() > 64 {
                            return Err(format!("{name} register r{} exceeds 64-bit --entry-range", register.0).into());
                        }
                        (w, 0, u64::MAX >> (64 - w.bits()))
                    }
                    _ => return Err(format!("{name} has no ranged entry register r{}", register.0).into()),
                };
                if lo < was_lo || hi > was_hi {
                    return Err(format!(
                        "--entry-range must narrow r{}'s domain {was_lo:#x}..={was_hi:#x}",
                        register.0
                    )
                    .into());
                }
                contract.registers.insert(
                    register,
                    ir_sat::spec::WordInit::range(
                        ir_core::ast::Bits::from_u64(width, lo),
                        ir_core::ast::Bits::from_u64(width, hi),
                    )?,
                );
                narrowed = Some((register, lo..=hi));
                writeln!(
                    out,
                    "Entry range: r{} in {lo:#x}..={hi:#x} (narrowed domain)",
                    register.0
                )?;
            }
            if inductive {
                let binary = &binary;
                contract.loops = demo::loop_annotations(name, checkout, binary, invariant, houdini)?;
                let heads: Vec<String> = contract.loops.iter().map(|a| format!("bb{}", a.header)).collect();
                let what = if houdini { "core relations" } else { "invariants" };
                writeln!(out, "Loops: built-in {what} at cut points {}", heads.join(", "))?;
            }
            (binary, spec, contract, samples, export, None, false)
        }
    };
    if let Some(claim) = options.guarded_return {
        export::predicate(&mut contract, &spec, claim)?;
        writeln!(
            out,
            "Guarded postcondition: entry(r{}) >= {} => exit(r{}) < entry(r{})",
            claim.divisor, claim.min, claim.result, claim.divisor
        )?;
    }
    if let Some(prepared) = &summary {
        receipt::bind_machine(&prepared.program, &mut contract, options.max_bytes)?;
        contract.regions.sort_by_key(|r| r.span);
        if let Some(plan) = &prepared.admitted {
            let calls = plan.calls(&prepared.program, &contract)?;
            if calls.decisions().next().is_none() {
                return Err(Refusal::UnresolvedTarget.into());
            }
            evidence::applications(&calls, out, record)?;
            evidence::checked(plan, out, record)?;
            contract.calls = Some(Arc::new(calls));
        }
        if options.export_summary.is_some()
            && contract.calls.is_none()
            && prepared.program.machine() == receipt::MachineKind::GbaAapcs
        {
            let entry = prepared.program.entry();
            let size = match prepared.program.origin() {
                receipt::Origin::Machine(m) => m
                    .extents
                    .iter()
                    .map(|e| e.start.pc + e.bytes.get())
                    .max()
                    .unwrap_or(entry.pc)
                    .saturating_sub(entry.pc),
                receipt::Origin::SuppliedIr { .. } => 0,
            };
            let sp = prepared
                .program
                .machine_body()
                .map_or(arch_common::registers::gba::SP, |body| body.sp);
            let below = contract
                .registers
                .get(&sp)
                .and_then(|v| match v {
                    ir_sat::spec::WordInit::Fixed(x) => contract
                        .regions
                        .iter()
                        .find(|r| r.absolute_base().ok().and_then(|b| b.checked_add(r.bytes.len() as u64)) == Some(x.low_u64())),
                    ir_sat::spec::WordInit::Full(_) | ir_sat::spec::WordInit::Range { .. } => None,
                })
                .map_or(0, |r| r.bytes.len() as u64);
            let frame = parametric::check(&binary, &contract, entry, size, below, exact_limits);
            if let Some(record) = record {
                record["frame_obligation"] = serde_json::json!(frame);
            }
            writeln!(
                out,
                "Frame analysis (entry restrictions retained): {}",
                frame.unwrap_or_else(|e| e)
            )?;
        }
    }
    if let Some(record) = record.as_mut() {
        record["contract"] = evidence::contract(&contract);
        record["guest_ir"] = evidence::hex(receipt::ir_key(&binary).bytes()).into();
        record["spec_ir"] = evidence::hex(receipt::ir_key(&spec).bytes()).into();
    }
    if let Some(axioms_path) = options.axioms {
        let Some(prepared) = &summary else {
            return Err("--axioms requires an x86-64 ELF function; use --elf FILE with --symbol NAME or --entry ADDR".into());
        };
        let (plan, descriptors) = match &axiom_lift_ctx {
            Some((raw, image)) => {
                let lift = |at| export::x86_program(image, raw, at, options.mxcsr, options.lift_budget);
                crate::proof::load_site_axioms(axioms_path, &prepared.program, image, lift)?
            }
            None => {
                return Err("--axioms requires an x86-64 ELF function; use --elf FILE with --symbol NAME or --entry ADDR".into());
            }
        };
        contract.site_axioms = Some(plan);
        if let Some(record) = record {
            record["axioms"] = serde_json::json!(descriptors);
        }
        if !matches!(options.check, Check::Replay { .. }) {
        let outcome = ir_sat::spec::axioms::exact_with_axioms(&binary, &spec, &contract, exact_limits)
            .map_err(|e| format!("INCONCLUSIVE: {e}"))?;
        match outcome {
            ir_sat::spec::axioms::AxiomVerdict::ProvedConditional { certificate, premises } => {
                let premises: Box<[_]> = premises.into_iter().collect();
                for id in &premises {
                    writeln!(out, "Conditional premise: {}", evidence::hex(id.key().bytes()))?;
                }
                if let Some(record) = record {
                    record["trust"] = "Conditional".into();
                    record["premises"] = "Conditional".into();
                }
                *decision = evidence::VerificationResult::Total((&certificate).into(), premises);
                writeln!(
                    out,
                    "PROVED (Conditional): the contract holds under the declared axioms\nCertificate: {}",
                    proofs::describe(&certificate)
                )?;
                return Ok(Outcome::Success);
            }
            ir_sat::spec::axioms::AxiomVerdict::ReplayedCounterexample(mismatch) => {
                *decision = evidence::VerificationResult::Counterexample;
                writeln!(out, "COUNTEREXAMPLE (ReplayedCounterexample): reproduced on original binary")?;
                let witness = contract::encode_witness(&mismatch, &contract, aligned, None)?;
                if let Some(pinned) = pinned_cex {
                    write_pinned_file(pinned, &witness)?;
                }
                if let Some(record) = record {
                    record["witness_provenance"] = "ReplayedOriginalBodies".into();
                    record["witness"] = serde_json::from_slice(&witness)?;
                }
                out.write_all(&witness)?;
                return Ok(Outcome::Counterexample);
            }
            ir_sat::spec::axioms::AxiomVerdict::AbstractCountermodel {
                reasons,
                assignments,
                dispatched_target,
            } => {
                let reasons_json: Vec<String> = reasons.iter().map(|r| format!("{r:?}")).collect();
                let assign_json: serde_json::Map<String, serde_json::Value> = assignments
                    .into_iter()
                    .map(|(k, v)| (k, serde_json::json!(format_bits_hex(&v))))
                    .collect();
                writeln!(
                    out,
                    "AbstractCountermodel: not reproduced concretely (reasons={reasons_json:?})"
                )?;
                if let Some(record) = record {
                    record["witness_provenance"] = "Abstract".into();
                    record["failure_kind"] = "AbstractCountermodel".into();
                    record["reasons"] = serde_json::json!(reasons_json);
                    record["assignments"] = serde_json::Value::Object(assign_json);
                    if let Some(t) = dispatched_target {
                        record["dispatched_target"] = serde_json::json!(format!("{:#x}", t.pc));
                    }
                }
                return Ok(Outcome::NotProved);
            }
        }
        }
    }
    writeln!(
        out,
        "Data buses: binary={:?}, spec={:?}",
        contract.binary_bus, contract.spec_bus
    )?;
    let (result, proof_dir, seed) = match options.check {
        Check::Exact { limits, proof_dir } if houdini => {
            let limits = if is_stack_elf_return { ir_sat::spec::ExactLimits { drat: true, ..limits } } else { limits };
            let result = match synthesize(&binary, &spec, &contract, limits, HoudiniOptions::default()) {
                Ok(found) => {
                    let s = &found.stats;
                    writeln!(
                        out,
                        "Houdini: {} cut states from {} runs ({} at the visit limit, {} at the block limit); {} candidate clauses, {} true in every run ({} more past the clause limit, {} cut points at a generation or restoration work bound), {} dropped by checker witnesses, {} restored from dropped constants, {} kept; {} inductive checks, {} measures tried",
                        s.cut_states,
                        HoudiniOptions::default().runs,
                        s.visit_limited_runs,
                        s.block_limited_runs,
                        s.generated,
                        s.after_runs,
                        s.truncated,
                        s.capped_cuts,
                        s.dropped,
                        s.restored,
                        s.kept,
                        s.rounds,
                        s.measures
                    )?;
                    for (header, clauses) in &found.clauses {
                        writeln!(out, "Synthesized at bb{header}:")?;
                        for clause in clauses {
                            writeln!(out, "  {clause}")?;
                        }
                    }
                    contract.loops = found.loops;
                    if let Some(record) = record {
                        record["contract"] = evidence::contract(&contract);
                        record["houdini_trace"] = serde_json::json!({
                            "runs": HoudiniOptions::default().runs,
                            "cut_states": s.cut_states,
                            "visit_limited_runs": s.visit_limited_runs,
                            "block_limited_runs": s.block_limited_runs,
                        });
                    }
                    Ok(found.verdict)
                }
                Err(error) => Err(if is_stack_elf_return {
                    match ir_analysis::frame::check_stack_return(&binary, &arch_common::abi::SYSV) {
                        Err(frame) => format!("{frame}: {error}"),
                        Ok(_) => error,
                    }
                } else {
                    error
                }),
            };
            (result, proof_dir, None)
        }
        Check::Exact { limits, proof_dir } if trace_obligations => {
            let limits = if is_stack_elf_return { ir_sat::spec::ExactLimits { drat: true, ..limits } } else { limits };
            let mut trace = Vec::new();
            let mut telemetry = ir_sat::spec::EliminationTelemetry::default();
            let result = ir_sat::spec::exact_with_telemetry(&binary, &spec, &contract, limits, &mut trace, Some(&mut telemetry))
                .map_err(|why| {
                    if is_stack_elf_return {
                        match ir_analysis::frame::check_stack_return(&binary, &arch_common::abi::SYSV) {
                            Err(frame) => format!("{frame}: {why}"),
                            Ok(_) => why,
                        }
                    } else {
                        why
                    }
                });
            if let Some(record) = record {
                record["obligation_trace"] = serde_json::json!(trace.iter().map(|t| serde_json::json!({
                    "obligation":format!("{:?}",t.obligation),"from":t.from,"case":t.case,"outcome":t.outcome,"micros":t.micros,"counted":t.counted,
                    "ticks":t.ticks,"gates":t.gates,"div_refinements":t.div_refinements,"mul_refinements":t.mul_refinements})).collect::<Vec<_>>());
                record["telemetry"] = telemetry_json(&telemetry, limits.force_original, summary.as_ref().map(|p| p.program.entry()), Some(&binary), &result);
            }
            print_trace(&trace, out)?;
            print_telemetry("Verify", &telemetry, limits.force_original, out)?;
            (result, proof_dir, None)
        }
        Check::Exact { limits, proof_dir } => {
            let limits = if is_stack_elf_return { ir_sat::spec::ExactLimits { drat: true, ..limits } } else { limits };
            let mut trace = Vec::new();
            let mut telemetry = ir_sat::spec::EliminationTelemetry::default();
            let result = ir_sat::spec::exact_with_telemetry(&binary, &spec, &contract, limits, &mut trace, Some(&mut telemetry))
                .map_err(|why| {
                    if is_stack_elf_return {
                        match ir_analysis::frame::check_stack_return(&binary, &arch_common::abi::SYSV) {
                            Err(frame) => format!("{frame}: {why}"),
                            Ok(_) => why,
                        }
                    } else {
                        why
                    }
                });
            if let Some(record) = record {
                record["telemetry"] = telemetry_json(&telemetry, limits.force_original, summary.as_ref().map(|p| p.program.entry()), Some(&binary), &result);
            }
            print_telemetry("Verify", &telemetry, limits.force_original, out)?;
            (result, proof_dir, None)
        }
        Check::Differential(test) => {
            writeln!(
                out,
                "Testing {} cases (seed {:#x}, block budget {} per run)",
                test.cases, test.seed, test.block_budget
            )?;
            // Edge-case overrides of a narrowed register outside its range are skipped.
            let keep = |&(reg, value): &(ir_core::ast::RegId, u64)| {
                narrowed
                    .as_ref()
                    .is_none_or(|(r, range)| *r != reg || range.contains(&value))
            };
            (
                differential_with_register_cases(&binary, &spec, &contract, test, |case| {
                    samples.overrides(case).filter(keep)
                }),
                None,
                Some(test.seed),
            )
        }
        Check::Replay { file, block_budget, .. } => {
            let (inputs, undef_flags) = contract::replay_case(file, &contract, aligned)?;
            if let Some(record) = record {
                record["artifacts"]["replay"] = serde_json::json!(file);
            }
            let (binary_outputs, spec_outputs) = if contract.site_axioms.is_some() {
                ir_sat::spec::replay_with_axioms_and_choices(&binary, &spec, &contract, &inputs, block_budget, &undef_flags)
            } else {
                ir_sat::spec::replay_with_choices(&binary, &spec, &contract, &inputs, block_budget, &undef_flags)
            }
            .map_err(|error| format!("INCONCLUSIVE: {error}"))?;
            if binary_outputs == spec_outputs {
                *decision = evidence::VerificationResult::Replay;
                writeln!(out, "{}: this concrete case agrees (not a proof)", decision.heading())?;
                return Ok(Outcome::Success);
            }
            let mismatch = Counterexample {
                inputs,
                binary_outputs,
                spec_outputs,
                case: None,
                undef_flags,
            };
            *decision = evidence::VerificationResult::Counterexample;
            writeln!(out, "REPLAY {}: concrete observations differ", decision.heading())?;
            let witness = contract::encode_witness(&mismatch, &contract, aligned, None)?;
            if let Some(record) = record {
                record["witness"] = serde_json::from_slice(&witness)?;
            }
            out.write_all(&witness)?;
            return Ok(Outcome::Counterexample);
        }
    };
    match result.map_err(|error| format!("INCONCLUSIVE: {error}"))? {
        verdict @ (Verdict::ProvedEquivalent { .. } | Verdict::ProvedPartial { .. }) => {
            let (total, certificate) = match verdict {
                Verdict::ProvedEquivalent { certificate } => (true, certificate),
                Verdict::ProvedPartial { certificate } => (false, certificate),
                Verdict::Counterexample(_) | Verdict::InvariantFailed(_) | Verdict::DifferentialPassed { .. } => {
                    unreachable!()
                }
            };
            if proof_dir.is_some() || options.export_summary.is_some() {
                let force_original = exact_limits.force_original;
                let requests = proofs::package(summary, &binary, &spec, &contract, &certificate)?;
                proofs::publish([options.export_summary, proof_dir], &requests, force_original, out, record)?;
            }
            let premises: Box<[_]> = contract.proof_premises().into_iter().collect();
            for id in &premises { writeln!(out, "Conditional premise: {}", evidence::hex(id.key().bytes()))?; }
            *decision = if total {
                evidence::VerificationResult::Total((&certificate).into(), premises)
            } else {
                evidence::VerificationResult::Partial((&certificate).into(), premises)
            };
            let detail = if total {
                "both sides complete and satisfy the declared observations in the selected view"
            } else {
                "every completing input matches; termination is not proved"
            };
            if is_stack_elf_return && total {
                if let Some(record) = record {
                    record["stack_return_adjust"] = arch_common::abi::SYSV.call_return_stack_adjust.into();
                }
                writeln!(
                    out,
                    "{}: normal stack return, intact return slot, exit SP = entry SP + {}\nCertificate: {}",
                    decision.heading(),
                    arch_common::abi::SYSV.call_return_stack_adjust,
                    proofs::describe(&certificate)
                )?;
            } else {
                writeln!(
                    out,
                    "{}: {detail}\nCertificate: {}",
                    decision.heading(),
                    proofs::describe(&certificate)
                )?;
            }
            Ok(Outcome::Success)
        }
        Verdict::InvariantFailed(failure) => {
            if let Some(record) = record {
                record["reason"] = contract::describe_failure(&failure).into();
                record["failure"] = contract::failure_record(&failure, &contract);
            }
            writeln!(
                out,
                "INVARIANT FAILED (not a proof, not a counterexample of the contract):"
            )?;
            out.write_all(contract::describe_failure(&failure).as_bytes())?;
            Ok(Outcome::NotProved)
        }
        Verdict::DifferentialPassed { cases, elapsed_ms } => {
            if let Some(record) = record {
                record["test"] = serde_json::json!({"cases":cases,"seed":seed,"elapsed_ms":elapsed_ms});
            }
            *decision = evidence::VerificationResult::Differential;
            writeln!(
                out,
                "{}: {cases} cases in {elapsed_ms} ms (not a proof)",
                decision.heading()
            )?;
            if let Some(dir) = options.export_summary {
                let schedule = samples.schedule();
                let corpus = arch_common::sha256::digest(&serde_json::to_vec(
                    &serde_json::json!({"contract":evidence::contract(&contract),"schedule":schedule,"cases":cases,"seed":seed}),
                )?);
                let sample = wire::EvidenceRecord::EmpiricalSample(wire::SampleRecord {
                    seed: seed.expect("sample seed"),
                    cases: cases as u64,
                    corpus,
                });
                let path = receipt::publish_sample(dir, &sample)?;
                if let Some(record) = record {
                    record["artifacts"]["sample"] = serde_json::json!(path);
                }
                writeln!(out, "EmpiricalSample: {} (no exact claim)", path.display())?;
            }
            Ok(Outcome::Success)
        }
        Verdict::Counterexample(item) => {
            let witness = contract::encode_witness(&item, &contract, aligned, seed)?;
            if let Some(pinned) = pinned_cex {
                write_pinned_file(pinned, &witness)?;
            }
            if let Some(record) = record {
                record["witness"] = serde_json::from_slice(&witness)?;
                record["artifacts"]["counterexample"] = serde_json::json!(options.counterexample);
            }
            *decision = evidence::VerificationResult::Counterexample;
            writeln!(
                out,
                "{}: concrete observations differ; use the witness JSON below as --replay FILE with the same guest, spec, contract and view",
                decision.heading()
            )?;
            out.write_all(&witness)?;
            Ok(Outcome::Counterexample)
        }
    }
}

fn telemetry_json(
    t: &ir_sat::spec::EliminationTelemetry,
    force_original: bool,
    caller_entry: Option<ir_core::provenance::Address>,
    binary: Option<&ir_core::ast::Function>,
    result: &Result<ir_sat::spec::Verdict, String>,
) -> serde_json::Value {
    let proved = matches!(result, Ok(ir_sat::spec::Verdict::ProvedEquivalent { .. } | ir_sat::spec::Verdict::ProvedPartial { .. }));
    let eliminated_sites: Vec<serde_json::Value> = if proved
        && t.run_count == 1
        && !t.applications.is_empty()
        && let (Some(entry), Some(binary)) = (caller_entry, binary)
        && let Ok(verified) = ir_passes::VerifiedBody::canonical(binary.clone(), ir_core::provenance::Provenance::new())
    {
        let body_id = ir_analysis::CanonicalBody::standalone(entry, verified).id();
        let ir_key = *ir_sat::receipt::ir_key(binary).bytes();
        let notes = ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            t,
            ir_key,
            body_id,
            entry,
            "verify_exact",
            ir_workbench::claim::ConclusionScope::Machine,
            proved,
        );
        crate::inspect::smt_prune::site_receipt_annotations(notes)
            .into_iter()
            .map(|a| serde_json::json!({
                "caller": {"context": entry.context.0, "addr": format!("{:#x}", entry.pc)},
                "call_block": a.call_block.0,
                "invocation": {"context": a.invocation.context.0, "addr": format!("{:#x}", a.invocation.pc)},
                "observer": a.observer,
                "guard_status": a.guard_status,
                "termination": a.termination,
                "reads": a.reads,
                "writes": a.writes,
                "premises": a.premises,
                "completeness": match a.completeness {
                    ir_report::pseudo::ProofCompleteness::Complete => "complete",
                    ir_report::pseudo::ProofCompleteness::Partial => "partial",
                    ir_report::pseudo::ProofCompleteness::Unknown => "unknown",
                },
                "validity": match a.validity {
                    ir_report::pseudo::ProofValidity::Valid => "valid",
                    ir_report::pseudo::ProofValidity::Conditional => "conditional",
                    ir_report::pseudo::ProofValidity::Unverified => "unverified",
                },
                "summary": a.format_summary(),
            }))
            .collect()
    } else {
        Vec::new()
    };
    serde_json::json!({
        "force_original": force_original,
        "original_callee_activations": t.original_callee_activations,
        "projected_callee_activations": t.projected_callee_activations,
        "eliminated_callee_activations": t.eliminated_callee_activations,
        "guarded_original_activations": t.guarded_original_activations,
        "elimination_refusals": t.elimination_refusals,
        "terms_created": t.terms_created,
        "reachable_terms": t.reachable_terms,
        "gates": t.gates,
        "clauses": t.clauses,
        "solver_ticks": t.solver_ticks,
        "physical_store_bytes": t.physical_store_bytes,
        "array_stores": t.array_stores,
        "recheck_calls": t.recheck_calls,
        "recheck_ticks": t.recheck_ticks,
        "recheck_micros": t.recheck_micros,
        "run_count": t.run_count,
        "last_outcome": t.last_outcome.map(|o| match o {
            ir_sat::spec::ProofOutcome::Equivalent => "equivalent",
            ir_sat::spec::ProofOutcome::Partial => "partial",
            ir_sat::spec::ProofOutcome::NotProved => "not_proved",
        }),
        "site_refusals_sites": t.site_refusals.len(),
        "site_original_activation_sites": t.site_original_activations.len(),
        "eliminated_sites": eliminated_sites,
    })
}

fn print_telemetry(phase: &str, t: &ir_sat::spec::EliminationTelemetry, force_original: bool, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "{phase} telemetry (nonsemantic, force_original={force_original}): original_callee_activations={} projected_callee_activations={} eliminated_callee_activations={} guarded_original_activations={} terms_created={} gates={} clauses={} solver_ticks={} array_stores={} physical_store_bytes={}",
        t.original_callee_activations,
        t.projected_callee_activations,
        t.eliminated_callee_activations,
        t.guarded_original_activations,
        t.terms_created,
        t.gates,
        t.clauses,
        t.solver_ticks,
        t.array_stores,
        t.physical_store_bytes,
    )?;
    if !t.elimination_refusals.is_empty() {
        writeln!(out, "  elimination_refusals={:?}", t.elimination_refusals)?;
    }
    Ok(())
}

fn print_trace(trace: &[ObligationTrace], out: &mut impl Write) -> Result<()> {
    if trace.is_empty() {
        writeln!(out, "Obligation trace: no inductive queries")?;
        return Ok(());
    }
    let total: u128 = trace.iter().map(|t| t.micros).sum();
    let mut slowest: Vec<&ObligationTrace> = trace.iter().collect();
    slowest.sort_by_key(|t| std::cmp::Reverse(t.micros));
    slowest.truncate(10);
    writeln!(
        out,
        "Obligation trace: {} queries in {:.1} ms; slowest {}:",
        trace.len(),
        total as f64 / 1000.0,
        slowest.len()
    )?;
    for t in slowest {
        let obligation = match t.obligation {
            Obligation::Initiation => "initiation",
            Obligation::Consecution => "consecution",
            Obligation::Termination => "termination",
            Obligation::Postcondition => "postcondition",
            Obligation::Fault => "fault",
            Obligation::SplitRange => "split range",
            Obligation::UncutCycle => "uncut cycle",
        };
        let from = t.from.map_or_else(|| "entry".to_string(), |h| format!("bb{h}"));
        let case = t.case.map(|c| format!(" case {c:#x}")).unwrap_or_default();
        let work = if t.counted {
            format!(
                "{} ticks, {} gates, {} div / {} mul refinements",
                t.ticks, t.gates, t.div_refinements, t.mul_refinements
            )
        } else {
            "solver counters not sampled (DRAT query)".to_owned()
        };
        writeln!(
            out,
            "  {obligation} from {from}{case}: {}, {:.1} ms, {work}",
            t.outcome,
            t.micros as f64 / 1000.0
        )?;
    }
    Ok(())
}

fn preflight_verify_outputs(
    options: &cli::Options<'_>,
) -> std::result::Result<Option<ir_core::io::PinnedOutput>, String> {
    let Some(cex) = options.counterexample else { return Ok(None); };
    let mut inputs: Vec<(&str, &Path)> = Vec::new();
    let real_rom;
    let real_elf;
    match &options.input {
        Input::Demo { real: Some(dir), .. } => {
            if let Ok(resolved) = gba_image::checkout(dir.map(Path::to_path_buf)) {
                real_rom = resolved.join("pokeemerald.gba");
                real_elf = resolved.join("pokeemerald.elf");
                inputs.push(("input cartridge ROM", &real_rom));
                inputs.push(("input cartridge ELF", &real_elf));
            }
        }
        Input::Demo { real: None, .. } => {}
        Input::Files { guest, spec, contract } => {
            inputs.push(("--spec", spec));
            inputs.push(("--contract", contract));
            match guest {
                Guest::Ir(p) => inputs.push(("--guest-ir", p)),
                Guest::Elf { elf, rom, .. } => {
                    inputs.push(("--elf", elf));
                    inputs.push(("--rom", rom));
                }
                Guest::StackElf { elf, .. } => inputs.push(("--elf", elf)),
                Guest::Pe { pe, .. } => inputs.push(("--pe", pe)),
                Guest::N64 { n64, .. } => inputs.push(("--n64", n64)),
                Guest::Raw { rom, .. } => inputs.push(("--rom", rom)),
                Guest::Fixture => {}
            }
        }
    }
    if let Some(p) = options.callee_summary { inputs.push(("--callee-summary", p)); }
    if let Some(p) = options.axioms { inputs.push(("--axioms", p)); }
    if let Check::Replay { file, .. } = &options.check { inputs.push(("--replay", file)); }
    let mut pinned = ir_core::io::prepare_outputs(
        &[("--counterexample", cex, ir_core::io::WritePolicy::Replace)],
        &inputs,
    )?;
    Ok(pinned.pop())
}

fn write_pinned_file(pinned: ir_core::io::PinnedOutput, data: &[u8]) -> Result<()> {
    pinned.write_atomic_bytes(data)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        path::PathBuf,
        sync::atomic::{AtomicUsize, Ordering},
    };

    const GUEST: &str = "\
fn @guest(%x: bv32, %y: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, %y
    ret %sum
}";
    const FALSE_SPEC: &str = "\
fn @wrong(%x: bv32, %y: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, %y
    %off_by_one: bv32 = add %sum, 1:bv32
    ret %off_by_one
}";
    const FILE_CONTRACT: &str = r#"{
        "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 1, "hi": 15}}}],
        "regions": [{"base": "0x02000000", "kind": "read_only", "bytes": [{"hex": "feabcd12"}]}],
        "binary_args": [{"register": 0}, {"memory": {"address": "0x02000000", "width": 32, "endian": "be"}}],
        "spec_args": [{"register": 0}, {"constant": "0xfeabcd12:bv32"}],
        "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
        "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
    }"#;
    const MACHINE_SPEC: &str = "\
fn @spec(%x: bv32) -> bv32 {
entry:
    %sum: bv32 = add %x, 1:bv32
    ret %sum
}";
    const MACHINE_CONTRACT: &str = r#"{
        "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}}},
                      {"id": 14, "init": {"fixed": "0x03007f01:bv32"}}],
        "binary_args": [], "spec_args": [{"register": 0}],
        "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
        "binary_exit": {"indirect": {"address": "0x03007f00", "mode": "thumb"}},
        "binary_bus": "gba", "spec_bus": "flat"
    }"#;

    struct Temp(PathBuf);

    impl Temp {
        fn new() -> Result<Self> {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "verify_spec-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
        fn path(&self, name: &str) -> String {
            self.0.join(name).display().to_string()
        }
        fn file(&self, name: &str, data: impl AsRef<[u8]>) -> Result<String> {
            let path = self.path(name);
            fs::write(&path, data)?;
            Ok(path)
        }
    }

    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn run(args: &[&str]) -> Result<(Outcome, String)> {
        let mut out = Vec::new();
        let status = run_to(args, &mut out)?;
        Ok((status, String::from_utf8(out)?))
    }

    #[test]
    fn scaffold_selects_a_symbol_from_the_checkout_pair() -> Result<()> {
        let tmp = Temp::new()?;
        let elf = demo::FIXTURE_ELF;
        let elf_path = tmp.file("pokeemerald.elf", elf)?;
        let rom_path = tmp.file("pokeemerald.gba", demo::fixture_rom(&gba_image::parse_elf(elf)?)?)?;
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;
        let args = ["--scaffold-contract", "--symbol", "GetItemHoldEffect"];
        let (status, scaffold) = run(&[&args[..], &["--real", "--checkout", checkout, "--format", "json"]].concat())?;
        assert_eq!(status, Outcome::Success);
        let (_, explicit) = run(&[&args[..], &["--elf", &elf_path, "--rom", &rom_path]].concat())?;
        assert_eq!(scaffold, explicit);
        assert_eq!(scaffold, run(&[&args[..], &["--real", checkout]].concat())?.1);
        let demo = ["--demo", "SanitizeItemId", "--fuzz", "--cases", "2"];
        for flags in [&["--real", checkout][..], &["--real", "--checkout", checkout]] {
            let (status, report) = run(&[&demo[..], flags].concat())?;
            assert_eq!(status, Outcome::Success);
            assert!(
                report.contains("real paired ELF/ROM") && report.contains("DIFFERENTIAL PASSED: 2 cases"),
                "{report}"
            );
        }
        for mode in [&args[..], &demo[..]] {
            let error =
                run(&[mode, &["--real", checkout, "--checkout", "other"]].concat()).expect_err("conflicting paths");
            assert!(error.to_string().contains("conflicting image directories"), "{error}");
        }
        let contract: serde_json::Value = serde_json::from_str(&scaffold)?;
        assert_eq!(contract["binary_exit"], "machine_return");
        assert_eq!(contract["outputs"][0]["binary"]["register"], "r0");
        let regs = contract["registers"].as_array().ok_or("scaffold registers array")?;
        assert!(!regs.is_empty());
        assert!(regs.iter().all(|r| r["id"].is_string()), "expected consistent string register names: {regs:?}");
        fs::remove_file(rom_path)?;
        let err = run(&[&args[..], &["--real", "--checkout", checkout]].concat())
            .expect_err("missing checkout ROM must be rejected")
            .to_string();
        assert!(
            err.contains("missing GBA cartridge ELF or ROM") && err.contains(checkout),
            "{err}"
        );
        Ok(())
    }

    #[test]
    fn rejects_oversized_verify_inputs_before_parsing() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", GUEST)?;
        let contract = tmp.file("contract.json", FILE_CONTRACT)?;
        let oversized = tmp.path("oversized");
        fs::File::create(&oversized)?.set_len(16 * 1024 * 1024 + 1)?;
        for args in [
            ["--guest-ir", &oversized, "--spec", &spec, "--contract", &contract],
            ["--guest-ir", &spec, "--spec", &oversized, "--contract", &contract],
            ["--guest-ir", &spec, "--spec", &spec, "--contract", &oversized],
        ] {
            let err = run(&args)
                .expect_err("oversized verify input must be rejected")
                .to_string();
            assert!(err.contains(&oversized) && err.contains("byte limit"), "{err}");
        }
        Ok(())
    }

    #[test]
    fn generic_files_prove_and_replay_a_false_spec() -> Result<()> {
        let tmp = Temp::new()?;
        let guest = tmp.file("guest.ir", GUEST)?;
        let correct = tmp.file("correct.ir", GUEST.replace("@guest", "@correct"))?;
        let wrong = tmp.file("wrong.ir", FALSE_SPEC)?;
        let contract = tmp.file("contract.json", FILE_CONTRACT)?;
        let proof = tmp.path("proof");
        let witness = tmp.path("cex.json");
        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &correct,
            "--contract",
            &contract,
            "--proof-dir",
            &proof,
        ])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("PROVED EQUIVALENT"));
        let manifest: wire::Manifest = wire::decode(&fs::read(Path::new(&proof).join("manifest.json"))?)?;
        assert_eq!(manifest.format, wire::PACKAGE);
        assert!(out.contains("ExactSatDrat"));

        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &wrong,
            "--contract",
            &contract,
            "--counterexample",
            &witness,
        ])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("COUNTEREXAMPLE"));
        assert!(out.contains("feabcd12"));
        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &wrong,
            "--contract",
            &contract,
            "--replay",
            &witness,
        ])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("REPLAY COUNTEREXAMPLE"));
        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &correct,
            "--contract",
            &contract,
            "--replay",
            &witness,
        ])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("REPLAY MATCH"));

        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &wrong,
            "--contract",
            &contract,
            "--fuzz",
            "--seed",
            "42",
            "--cases",
            "4",
            "--counterexample",
            &witness,
        ])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("seed 0x2a") && !out.contains("DIFFERENTIAL PASSED"));
        let json: serde_json::Value = serde_json::from_slice(&fs::read(&witness)?)?;
        assert_eq!(json["seed"], "0x2a");
        assert_eq!(json["case"], 0);
        let (status, _) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &wrong,
            "--contract",
            &contract,
            "--replay",
            &witness,
        ])?;
        assert_eq!(status, Outcome::Counterexample);
        Ok(())
    }

    #[test]
    fn fixture_and_raw_rom_check_explicit_gba_interface() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", MACHINE_SPEC)?;
        let contract = tmp.file("contract.json", MACHINE_CONTRACT)?;
        let (status, out) = run(&["--fixture", "--spec", &spec, "--contract", &contract, "--sat"])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("PROVED EQUIVALENT"));

        let mut raw = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
        raw.extend([0x01, 0x30, 0x70, 0x47]);
        let rom = tmp.file("game.gba", raw)?;
        let (status, out) = run(&[
            "--rom",
            &rom,
            "--entry",
            "0x080000c1",
            "--mode",
            "thumb",
            "--spec",
            &spec,
            "--contract",
            &contract,
            "--fuzz",
            "--seed",
            "42",
            "--cases",
            "8",
        ])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("8 cases") && out.contains("seed 0x2a") && out.contains("not a proof"));
        assert!(!out.contains("PROVED EQUIVALENT"));
        Ok(())
    }

    #[test]
    fn verify_rejects_regions_outside_the_typed_gba_bus_map() -> Result<()> {
        let tmp = Temp::new()?;
        let guest = tmp.file("guest.ir", "fn @guest() -> bv8 { entry: ret 0:bv8 }")?;
        for (base, kind, reason) in [
            ("0x0e000000", "ram", "save bus"),
            ("0x0e000000", "read_only", "save bus"),
            ("0x08000000", "ram", "read-only cartridge ROM"),
            ("0x04000000", "ram", "I/O MMIO"),
            ("0x100000000", "read_only", "GBA address exceeds 32 bits"),
        ] {
            let contract = tmp.file("contract.json", format!(r#"{{
                "registers": [],
                "regions": [{{"base": "{base}", "kind": "{kind}", "bytes": [{{"fill": {{"count": 1, "value": 0, "free": "0xff"}}}}]}}],
                "binary_args": [], "spec_args": [],
                "outputs": [{{"binary": {{"return": 0}}, "spec": {{"return": 0}}}}],
                "binary_exit": "return", "binary_bus": "gba", "spec_bus": "flat"
            }}"#))?;
            for mode in ["--sat", "--fuzz"] {
                let error = run(&["--guest-ir", &guest, "--spec", &guest, "--contract", &contract, mode])
                    .expect_err("an invalid GBA domain cannot verify")
                    .to_string();
                assert!(error.contains(reason), "{base} {kind} {mode}: {error}");
            }
        }
        Ok(())
    }

    #[test]
    fn checked_alignment_rejects_misaligned_cpu_address() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", "fn @spec() -> bv32 {\nentry:\n    ret 0x01040302:bv32\n}")?;
        let contract = tmp.file(
            "contract.json",
            r#"{
            "registers": [{"id": 0, "init": {"fixed": "0x02000001:bv32"}},
                          {"id": 14, "init": {"fixed": "0x03007f01:bv32"}}],
            "regions": [{"base":"0x02000000","kind":"read_only","bytes":[{"hex":"01020304"}]}],
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
            "binary_exit": {"indirect": {"address": "0x03007f00", "mode": "thumb"}},
            "binary_bus": "gba", "spec_bus": "flat"
        }"#,
        )?;
        let mut raw = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
        raw.extend([0x00, 0x68, 0x70, 0x47]); // ldr r0,[r0]; bx lr
        let rom = tmp.file("unaligned.gba", raw)?;
        let mut args = vec![
            "--rom",
            &rom,
            "--entry",
            "0x080000c0",
            "--mode",
            "thumb",
            "--spec",
            &spec,
            "--contract",
            &contract,
        ];
        let (status, out) = run(&args)?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("lossless GBA lift") && out.contains("PROVED EQUIVALENT"));

        args.push("--assume-aligned-loads");
        let error = run(&args)
            .expect_err("specialized proof must check alignment")
            .to_string();
        assert!(
            error.contains("INCONCLUSIVE") && error.contains("alignment precondition"),
            "{error}"
        );
        args.extend(["--fuzz", "--cases", "1"]);
        let error = run(&args).expect_err("native run must check alignment").to_string();
        assert!(
            error.contains("INCONCLUSIVE") && error.contains("alignment precondition"),
            "{error}"
        );
        Ok(())
    }

    #[test]
    fn identical_programs_without_declared_input_do_not_pass() -> Result<()> {
        let tmp = Temp::new()?;
        let guest = tmp.file(
            "guest.ir",
            "fn @guest() -> bv32 {\nentry:\n    %x: bv32 = read_reg[0, bv32]\n    ret %x\n}",
        )?;
        let contract = tmp.file(
            "contract.json",
            r#"{
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
            "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
        }"#,
        )?;
        for check in ["--sat", "--fuzz"] {
            let result = run(&["--guest-ir", &guest, "--spec", &guest, "--contract", &contract, check]);
            let error = result
                .expect_err("an uninitialized read is not an output match")
                .to_string();
            assert!(error.contains("INCONCLUSIVE"), "{error}");
        }
        Ok(())
    }

    #[test]
    fn nested_machine_resume_requires_both_address_and_context() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", MACHINE_SPEC)?;
        let mut interface: serde_json::Value = serde_json::from_str(MACHINE_CONTRACT)?;
        interface["registers"]
            .as_array_mut()
            .expect("registers")
            .push(serde_json::json!({
                "id": 13, "init": {"fixed": "0x03007ef0:bv32"}
            }));
        interface["regions"] = serde_json::json!([
            {"base":"0x03007eec", "kind":"ram", "bytes":[{"hex":"00000000"}]}
        ]);
        interface["preserved"] = serde_json::json!([13]);
        let contract = tmp.file("contract.json", serde_json::to_vec(&interface)?)?;
        let base = [0xb500u16, 0x3000, 0xf000, 0xf804, 0x3001, 0xbc02, 0x4708, 0x3000];
        for (tail, expected) in [
            (&[0x4770u16][..], None),                                      // bx lr
            (&[0x4671, 0x2201, 0x4391, 0x4708][..], Some("ContextId(0)")), // ARM, same aligned PC
            (&[0x4671, 0x3102, 0x4708][..], Some("134217930")),            // Thumb, decoded PC + 2
        ] {
            let mut rom = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
            rom.extend(base.iter().chain(tail).flat_map(|op| op.to_le_bytes()));
            let path = tmp.file("nested.gba", rom)?;
            let result = run(&[
                "--rom",
                &path,
                "--entry",
                "0x080000c0",
                "--mode",
                "thumb",
                "--spec",
                &spec,
                "--contract",
                &contract,
                "--fuzz",
                "--cases",
                "8",
            ]);
            if let Some(expected) = expected {
                let error = result.expect_err("bad nested exit may not resume or pass").to_string();
                assert!(error.contains("wrong exit") && error.contains(expected), "{error}");
            } else {
                assert_eq!(result?.0, Outcome::Success);
            }
        }
        Ok(())
    }

    #[test]
    fn callee_summaries_compose_into_verified_callers() -> Result<()> {
        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        tmp.file("pokeemerald.elf", elf)?;
        tmp.file("pokeemerald.gba", &demo::fixture_rom(&gba_image::parse_elf(elf)?)?)?;
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;

        let exact = tmp.path("exact");
        run(&[
            "--demo",
            "SanitizeItemId",
            "--real",
            "--checkout",
            checkout,
            "--export-summary",
            &exact,
        ])?;
        let getter = [
            "--demo",
            "GetItemHoldEffect",
            "--real",
            "--checkout",
            checkout,
            "--callee-summary",
        ];
        let (status, out) = run(&[&getter[..], &[&exact]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(
            out.contains("Application:") && out.contains("PROVED EQUIVALENT"),
            "{out}"
        );
        let (status, out) = run(&[&getter[..], &[&exact, "--fuzz", "--cases", "3", "--format", "json"]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        let sample: serde_json::Value = serde_json::from_str(&out)?;
        assert_eq!(sample["proof_kind"], "EmpiricalSample");
        assert_eq!(sample["test"]["cases"], 3);
        let narrow = tmp.path("narrow");
        let args = [
            "--demo",
            "SanitizeItemId",
            "--real",
            "--checkout",
            checkout,
            "--entry-range",
            "r0=0:0x100",
        ];
        run(&[&args[..], &["--export-summary", &narrow]].concat())?;
        let (status, out) = run(&[&getter[..], &[&narrow]].concat())?;
        assert_eq!(status, Outcome::Success, "the original complement must run: {out}");
        let witness = tmp.path("mutant.json");
        let (status, out) = run(&[&getter[..], &[&exact, "--mutant", "--counterexample", &witness]].concat())?;
        assert_eq!(status, Outcome::Counterexample, "{out}");
        let (status, out) = run(&[&getter[..], &[&exact, "--mutant", "--replay", &witness]].concat())?;
        assert_eq!(status, Outcome::Counterexample, "{out}");
        assert!(
            out.contains("Application:") && out.contains("REPLAY COUNTEREXAMPLE"),
            "{out}"
        );
        let (status, out) = run(&[&getter[..], &[&exact, "--replay", &witness]].concat())?;
        assert!(status == Outcome::Success && out.contains("REPLAY MATCH"), "{out}");
        let proof = tmp.path("checked");
        let published = tmp.path("published");
        let (status, out) = run(&[
            &getter[..],
            &[&exact, "--proof-dir", &proof, "--export-summary", &published],
        ]
        .concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("ExactSatDrat"), "{out}");
        let child = fs::read_dir(Path::new(&exact).join("proofs"))?
            .next()
            .ok_or("missing child")??;
        fs::write(child.path(), b"{}")?;
        assert!(run(&[&getter[..], &[&exact]].concat()).is_err());
        Ok(())
    }

    /// `--extra-results` also proves a helper's further exactly defined result register
    /// (the fixture's remainder in r1, inductively); it refuses demos that are not
    /// division helpers, mutant specs, and use without a demo.
    #[test]
    fn extra_results_prove_the_fixture_remainder() -> Result<()> {
        for name in ["__udivsi3", "__divsi3", "__modsi3"] {
            let (status, out) = run(&["--demo", name, "--inductive", "--extra-results"])?;
            assert_eq!(status, Outcome::Success, "{out}");
            assert!(
                out.contains("PROVED EQUIVALENT") && out.contains("termination proved"),
                "{out}"
            );
        }
        for args in [
            &["--demo", "SanitizeItemId", "--extra-results"][..],
            &["--demo", "__udivsi3", "--mutant", "--extra-results"],
            &[
                "--guest-ir",
                "g.ir",
                "--spec",
                "s.ir",
                "--contract",
                "c.json",
                "--extra-results",
            ],
        ] {
            assert!(run(args).is_err(), "{args:?}");
        }
        Ok(())
    }

    /// `--inductive` proves the fixture's division loop at its cut point, terminating,
    /// also on a narrowed entry range; demos without built-in annotations are refused.
    #[test]
    fn inductive_demo_proves_the_division_loop() -> Result<()> {
        let (status, out) = run(&["--demo", "__udivsi3", "--inductive"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("Loops: built-in invariants at cut points bb10"), "{out}");
        assert!(
            out.contains("PROVED EQUIVALENT")
                && out.contains("inductive at cut points bb10")
                && out.contains("termination proved"),
            "{out}"
        );
        let (status, out) = run(&["--demo", "__divsi3", "--inductive", "--entry-range", "r0=0:0xffff"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(
            out.contains("Entry range: r0 in 0x0..=0xffff") && out.contains("PROVED EQUIVALENT"),
            "{out}"
        );
        assert!(run(&["--demo", "CalculateChecksum", "--inductive"]).is_err());
        // Review regression: a range reaching outside the demo's domain was accepted.
        assert!(run(&["--demo", "SetCameraCoords", "--entry-range", "r0=65535:65536"]).is_err());
        Ok(())
    }

    /// `--inductive --houdini` completes the fixture loop's core relation into a proof
    /// and prints the synthesized clauses; `--trace-obligations` lists the slowest
    /// queries with their solver work; the flags need an exact check.
    #[test]
    fn houdini_and_obligation_traces_on_the_division_loop() -> Result<()> {
        let (status, out) = run(&["--demo", "__udivsi3", "--inductive", "--houdini"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(
            out.contains("Loops: built-in core relations at cut points bb10"),
            "{out}"
        );
        assert!(
            out.contains("Synthesized at bb10:\n") && out.contains("\n  r1 == r1@entry\n"),
            "{out}"
        );
        assert!(
            out.contains("PROVED EQUIVALENT") && out.contains("termination proved"),
            "{out}"
        );
        let (status, out) = run(&["--demo", "__udivsi3", "--inductive", "--trace-obligations"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(
            out.contains("Obligation trace: ") && out.contains("; slowest 10:\n"),
            "{out}"
        );
        assert!(
            out.lines().any(|l| l.starts_with("  consecution from bb10 case ")
                && l.contains(": unsat, ")
                && l.contains(" ticks, ")),
            "{out}"
        );
        for args in [
            &["--demo", "__udivsi3", "--inductive", "--houdini", "--fuzz"][..],
            &["--demo", "__udivsi3", "--inductive", "--houdini", "--trace-obligations"],
            &[
                "--demo",
                "__udivsi3",
                "--inductive",
                "--houdini",
                "--invariant",
                "quotient",
            ],
        ] {
            assert!(run(args).is_err(), "{args:?}");
        }
        Ok(())
    }

    /// Contract-file loops: an accumulator loop (`b` additions of `a`) proves against
    /// `a * b` without unrolling, partially without a measure; a weak invariant and an
    /// uncovered split fail with exit status 2.
    #[test]
    fn contract_loops_prove_an_accumulator_or_report_the_failed_obligation() -> Result<()> {
        const MULTIPLY: &str = "fn @multiply(%a: bv32, %b: bv32) -> bv32 {
  entry:
    jump loop(%b, 0:bv32)
  loop(%n: bv32, %acc: bv32):
    %done: bv1 = eq %n, 0:bv32
    br_if %done, exit, body
  body:
    %next_acc: bv32 = add %acc, %a
    %next_n: bv32 = sub %n, 1:bv32
    jump loop(%next_n, %next_acc)
  exit:
    ret %acc
}";
        const PRODUCT: &str =
            "fn @product(%a: bv32, %b: bv32) -> bv32 {\n  entry:\n    %p: bv32 = mul %a, %b\n    ret %p\n}";
        const INVARIANT: &str = "fn @inv(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 {
  entry:
    %done: bv32 = sub %b, %n
    %want: bv32 = mul %a, %done
    %ok: bv1 = eq %acc, %want
    ret %ok
}";
        let tmp = Temp::new()?;
        let guest = tmp.file("multiply.ir", MULTIPLY)?;
        let spec = tmp.file("product.ir", PRODUCT)?;
        let contract = |invariant: &str, variant: bool, split: Option<serde_json::Value>| -> Result<String> {
            let mut lp = serde_json::json!({
                "header": 1,
                "invariant": {"ir": invariant, "args": [{"entry": 0}, {"entry": 1}, {"param": 0}, {"param": 1}]},
            });
            if variant {
                lp["variant"] =
                    serde_json::json!({"ir": "fn @count(%n: bv32) -> bv32 { entry: ret %n }", "args": [{"param": 0}]});
            }
            if let Some(split) = split {
                lp["split"] = split;
            }
            let full = serde_json::json!({"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}});
            let json = serde_json::json!({
                "registers": [{"id": 0, "init": full}, {"id": 1, "init": full}],
                "binary_args": [{"register": 0}, {"register": 1}], "spec_args": [{"register": 0}, {"register": 1}],
                "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
                "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat", "loops": [lp],
            });
            tmp.file(
                &format!("contract-{}.json", NEXT_FILE.fetch_add(1, Ordering::Relaxed)),
                json.to_string(),
            )
        };
        static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
        let run_with = |contract: &str| run(&["--guest-ir", &guest, "--spec", &spec, "--contract", contract]);

        let (status, out) = run_with(&contract(INVARIANT, true, None)?)?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(
            out.contains("PROVED EQUIVALENT")
                && out.contains("inductive at cut points bb1")
                && out.contains("termination proved"),
            "{out}"
        );
        let (status, out) = run_with(&contract(INVARIANT, false, None)?)?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("PROVED PARTIAL"), "{out}");
        let (status, out) = run(&[
            "--guest-ir",
            &guest,
            "--spec",
            &spec,
            "--contract",
            &contract(INVARIANT, false, None)?,
            "--format",
            "json",
            "--require",
            "exact-total",
        ])?;
        let record: serde_json::Value = serde_json::from_str(&out)?;
        assert_eq!(status, Outcome::NotProved);
        assert_eq!(record["termination"], "Partial");
        assert_eq!(record["verdict"], "proved_partial");
        let (status, out) = run_with(&contract(
            "fn @t(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 { entry: ret 1:bv1 }",
            true,
            None,
        )?)?;
        assert_eq!(status, Outcome::NotProved, "{out}");
        assert!(out.contains("INVARIANT FAILED"), "{out}");
        let cases = serde_json::json!({"value": {"param": 0}, "cases": [0, 1, 2]});
        let (status, out) = run_with(&contract(INVARIANT, true, Some(cases))?)?;
        assert_eq!(status, Outcome::NotProved, "{out}");
        assert!(out.contains("INVARIANT FAILED") && out.contains("SplitRange"), "{out}");
        let range = serde_json::json!({"value": {"param": 0}, "lo": 0, "cases": [1]});
        assert!(run_with(&contract(INVARIANT, true, Some(range))?).is_err());
        // Review regression: a huge range was materialized before its size was checked.
        let huge = serde_json::json!({"value": {"param": 0}, "lo": 0, "hi": "0xffffffffffffffff"});
        assert!(run_with(&contract(INVARIANT, true, Some(huge))?).is_err());
        Ok(())
    }

    #[test]
    fn cli_rejects_missing_contract_and_ambiguous_or_irrelevant_options() {
        for args in [
            &["--fixture", "--spec", "spec.ir"][..],
            &[
                "--rom",
                "game.gba",
                "--entry",
                "0x08000100",
                "--spec",
                "spec.ir",
                "--contract",
                "contract.json",
            ],
            &[
                "--elf",
                "game.elf",
                "--rom",
                "game.gba",
                "--entry",
                "0x08000100",
                "--symbol",
                "f",
                "--spec",
                "spec.ir",
                "--contract",
                "contract.json",
            ],
            &[
                "--guest-ir",
                "guest.ir",
                "--spec",
                "spec.ir",
                "--contract",
                "contract.json",
                "--assume-aligned-loads",
            ],
            &["--demo", "f", "--fuzz", "--proof-dir", "proof"],
            &["--demo", "f", "--sat", "--seed", "1"],
            &["--demo", "f", "--sat", "--fuzz"],
            &["--demo", "__divsi3", "--fuzz", "--export-summary", "project"],
            &[
                "--demo",
                "__divsi3",
                "--real",
                "--fuzz",
                "--mutant",
                "--export-summary",
                "project",
            ],
            &[
                "--demo",
                "__divsi3",
                "--real",
                "--replay",
                "witness",
                "--export-summary",
                "project",
            ],
            &[
                "--demo",
                "__divsi3",
                "--real",
                "--fuzz",
                "--assume-aligned-loads",
                "--export-summary",
                "project",
            ],
            &["--demo", "__udivsi3", "--inductive", "--fuzz"],
            &["--demo", "__udivsi3", "--inductive", "--replay", "witness"],
            &[
                "--guest-ir",
                "guest.ir",
                "--spec",
                "spec.ir",
                "--contract",
                "contract.json",
                "--inductive",
            ],
            &[
                "--guest-ir",
                "guest.ir",
                "--spec",
                "spec.ir",
                "--contract",
                "contract.json",
                "--entry-range",
                "r0=0:1",
            ],
            &["--demo", "__udivsi3", "--entry-range", "r13=0:1"],
            &["--demo", "__udivsi3", "--entry-range", "r0=5:1"],
            &["--demo", "__udivsi3", "--entry-range", "r0=0:0x100000000"],
            &["--demo", "__udivsi3", "--entry-range", "r0:0:1"],
        ] {
            assert!(cli::parse(args).is_err(), "accepted {args:?}");
        }
    }
}
