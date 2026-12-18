//! `custom-ir verify`: prove or test an explicit interface between a lifted guest
//! and a mnemonic IR specification.
use std::{collections::BTreeMap, error::Error, fs, io::Write, ops::Range, path::Path};

use ir_analysis::project::Verification;
use ir_core::ast::{BlockId, Function, RegId, Term};
use ir_sat::spec::{
    Bus, Certificate, Contract, Counterexample, HoudiniOptions, Obligation, ObligationTrace, Output, Proof, Reach, RegionKind, Verdict,
    WordInit, differential_with_register_cases, exact, exact_traced, reachable_access, reachable_call, replay, synthesize,
};

mod cli;
mod contract;
mod demo;
mod export;
mod load;
mod parametric;
mod proofs;
mod evidence;
mod scaffold;
mod stack_return;

use cli::{Check, Guest, Input};

/// A completed check: a proof or passing test, or a concrete counterexample.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome { Success, Counterexample, NotProved }

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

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
    let mut record = options.json.then(|| evidence::header(&options));
    let mut decision = evidence::Decision::default();
    let required = options.exact_total;
    let result = if record.is_some() {
        execute(options, &mut std::io::sink(), &mut record, &mut decision)
    } else {
        execute(options, out, &mut record, &mut decision)
    };
    if let Some(mut record) = record {
        if let Err(error) = &result {
            decision = evidence::Decision::Inconclusive;
            record["error"] = serde_json::json!(error.to_string());
        }
        let (verdict, termination, kind) = decision.fields();
        record["verdict"] = verdict.into();
        record["termination"] = termination.into();
        record["evidence_kind"] = kind.into();
        serde_json::to_writer(&mut *out, &record)?;
        writeln!(out)?;
    }
    let status = result?;
    Ok(if required && status == Outcome::Success && !matches!(decision, evidence::Decision::Total(_)) {
        Outcome::NotProved
    } else { status })
}

fn argument_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, error: Box<dyn Error>) -> Result<Outcome> {
    if crate::wants_json(args.iter().map(|arg| Some(arg.as_ref()))) {
        write_error(args, out, &error.to_string())?;
    }
    Err(error)
}

pub(crate) fn write_error<T: AsRef<str>>(args: &[T], out: &mut impl Write, reason: &str) -> Result<(), String> {
    let record = serde_json::json!({"format":"custom-ir-verify-v2","arguments":args.iter().map(AsRef::as_ref).collect::<Vec<_>>(),
        "verdict":"error","termination":"not_applicable","evidence_kind":"inconclusive","error":reason,"artifacts":{}});
    serde_json::to_writer(&mut *out, &record).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

fn execute(options: cli::Options<'_>, out: &mut impl Write, record: &mut Option<serde_json::Value>,
    decision: &mut evidence::Decision) -> Result<Outcome> {
    if let Input::Files { guest: Guest::StackElf { elf, symbol }, spec, contract } = &options.input {
        let task = stack_return::Input { elf, symbol, spec, contract };
        return stack_return::run(task, &options, out, record, decision);
    }
    let view = if options.aligned {
        "assume-aligned-loads (dynamic specialized word/halfword CPU addresses must be naturally aligned)"
    } else {
        "lossless GBA lift"
    };
    let aligned = options.aligned;
    let (houdini, trace_obligations) = (options.houdini, options.trace_obligations);
    let mut narrowed = None;
    // An exported receipt's parametricity query and `--callee-summary` use the proof's limits.
    let exact_limits = match &options.check {
        Check::Exact { limits, .. } | Check::Replay { limits, .. } => *limits,
        Check::Differential(_) => ir_sat::spec::ExactLimits::default(),
    };
    // Any run writing proofs to a directory locks it and invalidates an earlier
    // certified run's manifest there before anything can fail or overwrite the files
    // it binds; the lock is held until this run's artifacts are written.
    let (mut proofs, _standalone_lock) = match (&options.check, options.callee_summary) {
        (Check::Exact { proof_dir: Some(dir), .. }, Some(_)) => (Some(proofs::Proofs::begin(dir)?), None),
        (Check::Exact { proof_dir: Some(dir), .. }, None) => (None, Some(proofs::invalidate(dir)?)),
        _ => (None, None),
    };
    // `--callee-summary`: the ELF and ROM bytes and the symbol to compose.
    let mut composed = None;
    let (binary, spec, mut contract, samples, summary) = match options.input {
        Input::Files { guest, spec, contract } => {
            let view = if matches!(guest, Guest::Ir(_)) { "supplied mnemonic guest IR" } else { view };
            let layer = if matches!(guest, Guest::Ir(_)) { "" } else { "L0 of " };
            // One snapshot of every input: what is proved is what a receipt seals.
            let spec_text = load::read_text(spec)?;
            let spec = ir_core::text::parse(&spec_text).map_err(|error| format!("{}: {error}", spec.display()))?;
            let (contract, binary, summary) = match guest {
                Guest::Elf { elf, rom, entry, mode } => {
                    let elf_bytes = load::read_elf(elf)?;
                    let image = load::read_rom(rom)?;
                    let elf = gba_image::parse_elf(&elf_bytes)?;
                    let cartridge = gba_image::ExecutableRom::new(&elf, &image)?;
                    // `"from_rom"` regions copy the paired ELF/ROM's immutable matched bytes.
                    let contract = contract::read(contract, Some(cartridge.readonly()), options.max_bytes, Some(&arch_gba::AAPCS))?;
                    if options.callee_summary.is_some() {
                        // The composed L1 replaces the L0, so no lift or receipt source is made.
                        let load::ElfEntry::Symbol(symbol) = entry else { return Err("--callee-summary needs --symbol".into()); };
                        composed = Some((elf_bytes, image, symbol.to_owned(), false));
                        (contract, None, None)
                    } else {
                        writeln!(out, "View: {layer}{view}")?;
                        let entry_address = load::elf_entry(&cartridge, entry, mode)?;
                        let code = load::executable_map(&cartridge)?;
                        let binary = load::elf_guest(&code, entry_address, aligned, options.lift_budget)?;
                        // Derive or refuse the receipt projection before the proof.
                        let summary = if options.export_summary.is_some() {
                            let load::ElfEntry::Symbol(symbol) = entry else { return Err("--export-summary needs --symbol".into()); };
                            let source = export::from_contract((&cartridge, &code), (symbol, entry_address), &binary, &spec, spec_text, &contract)
                                .map_err(|reason| format!("--export-summary refused before the proof: {reason}"))?;
                            Some((source, image))
                        } else {
                            None
                        };
                        (contract, Some(binary), summary)
                    }
                }
                guest @ (Guest::Ir(_) | Guest::StackElf { .. } | Guest::Raw { .. } | Guest::Fixture) => {
                    let abi = match guest {
                        Guest::Ir(_) => None,
                        Guest::Raw { .. } | Guest::Fixture => Some(&arch_gba::AAPCS),
                        Guest::StackElf { .. } => Some(&arch_x86::SYSV),
                        Guest::Elf { .. } => unreachable!("paired cartridge handled above"),
                    };
                    let contract = contract::read(contract, None, options.max_bytes, abi)?;
                    writeln!(out, "View: {layer}{view}")?;
                    (contract, Some(load::guest(guest, aligned, options.lift_budget)?), None)
                }
            };
            (binary, spec, contract, demo::SamplePlan::Default, summary)
        }
        Input::Demo { name, real, mutant, inductive, invariant, entry_range, extra_results } => {
            let (domain, layer) = demo::domain(name, aligned)?;
            // An explicit real checkout must exist; the embedded fixture is never substituted.
            let checkout = real.map(|dir| gba_image::checkout(dir.map(Path::to_path_buf))).transpose()?;
            let checkout = checkout.as_deref();
            // Composition supplies the binary: the linked L0 is then not lifted.
            let lift_budget = options.callee_summary.is_none().then_some(options.lift_budget);
            let demo::Loaded { binary, spec, mut contract, samples, export } = demo::load_lifting(
                name, checkout, mutant, aligned, lift_budget, options.export_summary.is_some(), demo::ExtraResults::new(extra_results, entry_range),
            )?;
            let bytes = contract.regions.iter().try_fold(0usize, |total, r| total.checked_add(r.bytes.len()));
            if bytes.is_none_or(|bytes| bytes > options.max_bytes) {
                return Err(format!("the {name} contract's regions exceed the {}-byte budget (--max-bytes)", options.max_bytes).into());
            }
            if options.callee_summary.is_some() {
                let dir = checkout.ok_or("--callee-summary requires --real")?;
                let images = gba_image::read_images(dir)?.ok_or_else(|| format!("missing GBA cartridge ELF or ROM in {}", dir.display()))?;
                composed = Some((images.elf, images.rom, name.to_owned(), true));
            }
            let origin = if checkout.is_some() { "real paired ELF/ROM" } else { "embedded offline fixture" };
            writeln!(out, "Demo: {name} ({origin}{})\nView: {layer} of {view}\nDomain: {domain}", if mutant { ", mutant spec" } else { "" })?;
            if let Some(cli::EntryRange { register, lo, hi }) = entry_range {
                let Some(ir_sat::spec::WordInit::Range { width, lo: was_lo, hi: was_hi }) = contract.registers.get(&register).cloned() else {
                    return Err(format!("{name} has no ranged entry register r{}", register.0).into());
                };
                if lo < was_lo || hi > was_hi {
                    return Err(format!("--entry-range must narrow r{}'s domain {was_lo:#x}..={was_hi:#x}", register.0).into());
                }
                contract.registers.insert(register, ir_sat::spec::WordInit::Range { width, lo, hi });
                narrowed = Some((register, lo..=hi));
                writeln!(out, "Entry range: r{} in {lo:#x}..={hi:#x} (narrowed domain)", register.0)?;
            }
            if inductive {
                let binary = binary.as_ref().ok_or("--inductive needs the lifted L0")?;
                contract.loops = demo::loop_annotations(name, checkout, binary, invariant, houdini)?;
                let heads: Vec<String> = contract.loops.iter().map(|a| format!("bb{}", a.header)).collect();
                let what = if houdini { "core relations" } else { "invariants" };
                writeln!(out, "Loops: built-in {what} at cut points {}", heads.join(", "))?;
            }
            (binary, spec, contract, samples, export)
        }
    };
    let (mut fallbacks, mut windows, mut receipts) = (BTreeMap::new(), Vec::new(), Vec::new());
    let mut binary = match (binary, options.callee_summary.zip(composed.as_ref())) {
        (Some(_) | None, Some((dir, (elf, rom, symbol, demo)))) => {
            let composition = compose(dir, (elf, rom), symbol, &spec, &mut contract, *demo, out)?;
            (fallbacks, windows, receipts) = (composition.fallbacks, composition.windows, composition.receipts);
            composition.binary
        }
        (Some(binary), None) => binary,
        (None, None) => return Err("no guest to verify".into()),
    };
    if let Some(claim) = options.guarded_return {
        ir_sat::spec::observe_guarded_return(&mut binary, &contract, claim)?;
    }
    if let Some(record) = record {
        record["contract"] = evidence::contract(&contract);
        record["contract_sha1"] = evidence::contract_sha1(&record["contract"]).into();
        record["guest_ir_sha1"] = crate::n64::dossier::sha1_hex(arch_common::image_sha1(binary.to_string().as_bytes())).into();
        record["spec_ir_sha1"] = crate::n64::dossier::sha1_hex(arch_common::image_sha1(spec.to_string().as_bytes())).into();
        record["imported_receipts"] = serde_json::json!(receipts);
    }
    writeln!(out, "Data buses: binary={:?}, spec={:?}", contract.binary_bus, contract.spec_bus)?;
    if !fallbacks.is_empty() {
        // Each guarded receipt's precondition is an obligation: no contract input may
        // reach the original call its false edge keeps.
        match reachable_call(&binary, &contract, exact_limits) {
            Ok(Reach::Unreachable { proof }) => {
                certify(&mut proofs, "obligation-fallback-calls", proof, out)?;
                writeln!(out, "Summary preconditions: no contract input reaches the {} guarded fallback call(s)", fallbacks.len())?;
            }
            Ok(Reach::Reached((block, case))) => {
                if let Some(record) = record {
                    record["reason"] = "reachable_summary_fallback".into();
                    record["fallback"] = serde_json::json!({"block":block.0,"registers":case.registers.iter().map(|(r,b)| (r.0,b.to_string())).collect::<Vec<_>>(),"memory":case.memory});
                }
                let callee = fallbacks.get(&block).map_or("a callee", String::as_str);
                writeln!(out, "SUMMARY PRECONDITION MAY FAIL (not a proof): a contract input reaches the fallback call of {callee} at bb{}", block.0)?;
                let registers: Vec<String> = case.registers.iter().map(|(reg, value)| format!("r{}={:#x}", reg.0, value.low_u64())).collect();
                writeln!(out, "Witness entry registers: {}", registers.join(", "))?;
                for (region, bytes) in contract.regions.iter().zip(&case.memory) {
                    if region.bytes.iter().any(|byte| byte.free != 0) {
                        let hex: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
                        writeln!(out, "Witness memory {:#010x}: {hex}", region.base)?;
                    }
                }
                return Ok(Outcome::NotProved);
            }
            Err(error) => return Err(format!("INCONCLUSIVE: summary precondition obligation: {error}").into()),
        }
    }
    if !windows.is_empty() {
        // With every fallback call unreachable, no path stops at a call here.
        match reachable_access(&binary, &contract, exact_limits, None, &windows) {
            Ok(Reach::Unreachable { proof }) => {
                certify(&mut proofs, "obligation-erased-windows", proof, out)?;
                writeln!(out, "Erased callee windows: no access of the composed caller touches the {} window(s) below SP", windows.len())?;
            }
            Ok(Reach::Reached(())) => return Err("INCONCLUSIVE: an access of the composed caller may touch an erased callee window below SP".into()),
            Err(error) => return Err(format!("INCONCLUSIVE: erased callee windows: {error}").into()),
        }
    }
    let (result, proof_dir, seed) = match options.check {
        Check::Exact { limits, proof_dir } if houdini => {
            let result = match synthesize(&binary, &spec, &contract, limits, HoudiniOptions::default()) {
                Ok(found) => {
                    let s = &found.stats;
                    writeln!(
                        out,
                        "Houdini: {} cut states from {} runs ({} at the visit limit, {} at the block limit); {} candidate clauses, {} true in every run ({} more past the clause limit, {} cut points at a generation or restoration work bound), {} dropped by checker witnesses, {} restored from dropped constants, {} kept; {} inductive checks, {} measures tried",
                        s.cut_states, HoudiniOptions::default().runs, s.visit_limited_runs, s.block_limited_runs, s.generated, s.after_runs, s.truncated, s.capped_cuts, s.dropped, s.restored, s.kept, s.rounds, s.measures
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
                        record["contract_sha1"] = evidence::contract_sha1(&record["contract"]).into();
                        record["houdini_trace"] = serde_json::json!({
                            "runs": HoudiniOptions::default().runs,
                            "cut_states": s.cut_states,
                            "visit_limited_runs": s.visit_limited_runs,
                            "block_limited_runs": s.block_limited_runs,
                        });
                    }
                    Ok(found.verdict)
                }
                Err(error) => Err(error),
            };
            (result, proof_dir, None)
        }
        Check::Exact { limits, proof_dir } if trace_obligations => {
            let mut trace = Vec::new();
            let result = exact_traced(&binary, &spec, &contract, limits, &mut trace);
            if let Some(record) = record {
                record["obligation_trace"] = serde_json::json!(trace.iter().map(|t| serde_json::json!({
                    "obligation":format!("{:?}",t.obligation),"from":t.from,"case":t.case,"micros":t.micros,"counted":t.counted,
                    "ticks":t.ticks,"gates":t.gates,"div_refinements":t.div_refinements,"mul_refinements":t.mul_refinements})).collect::<Vec<_>>());
            }
            print_trace(&trace, out)?;
            (result, proof_dir, None)
        }
        Check::Exact { limits, proof_dir } => (exact(&binary, &spec, &contract, limits), proof_dir, None),
        Check::Differential(test) => {
            writeln!(out, "Testing {} cases (seed {:#x}, block budget {} per run)", test.cases, test.seed, test.block_budget)?;
            // Edge-case overrides of a narrowed register outside its range are skipped.
            let keep = |&(reg, value): &(ir_core::ast::RegId, u64)| narrowed.as_ref().is_none_or(|(r, range)| *r != reg || range.contains(&value));
            (differential_with_register_cases(&binary, &spec, &contract, test, |case| samples.overrides(case).filter(keep)), None, Some(test.seed))
        }
        Check::Replay { file, block_budget, .. } => {
            let inputs = contract::replay_case(file, &contract, aligned)?;
            if let Some(record) = record { record["artifacts"]["replay"] = serde_json::json!(file); }
            let (binary_outputs, spec_outputs) = replay(&binary, &spec, &contract, &inputs, block_budget)
                .map_err(|error| format!("INCONCLUSIVE: {error}"))?;
            if binary_outputs == spec_outputs {
                writeln!(out, "REPLAY MATCH: this concrete case agrees (not a proof)")?;
                *decision = evidence::Decision::Replay;
                return Ok(Outcome::Success);
            }
            let mismatch = Counterexample { inputs, binary_outputs, spec_outputs, case: None };
            writeln!(out, "REPLAY COUNTEREXAMPLE: concrete observations differ")?;
            let witness = contract::encode_witness(&mismatch, &contract, aligned, None)?;
            if let Some(record) = record { record["witness"] = serde_json::from_slice(&witness)?; }
            out.write_all(&witness)?;
            *decision = evidence::Decision::Counterexample;
            return Ok(Outcome::Counterexample);
        }
    };
    match result.map_err(|error| format!("INCONCLUSIVE: {error}"))? {
        Verdict::ProvedEquivalent { certificate } => {
            let cert_kind = evidence::certificate(&certificate);
            // Total correctness only: the receipt names the sat-smt certificate kind.
            let evidence = match &certificate {
                Certificate::SmtUnsat => Some(Verification::ExactSmtUnsat),
                Certificate::Exhaustive { domain_size } => {
                    u64::try_from(*domain_size).ok().map(|domain_size| Verification::ExactExhaustive { domain_size })
                }
                Certificate::Inductive(proof) => Some(Verification::ExactInductive { queries: proof.queries.len() }),
                Certificate::Drat(_) => None,
            };
            let kind = describe(certificate, proof_dir, "", out, &mut proofs, record)?;
            writeln!(out, "PROVED EQUIVALENT: exact UNSAT for the declared contract and selected view\nCertificate: {kind}")?;
            if let Some(proofs) = proofs.take() {
                // Last: every obligation and miter refutation is written and checked.
                let manifest = proofs.finish(&binary, &spec, &contract, &receipts)?;
                if let Some(record) = record { record["artifacts"]["proof_manifest"] = serde_json::json!(manifest); }
                writeln!(out, "Proof manifest: {} (every refutation DRAT-checked)", manifest.display())?;
            }
            if let Some(((source, rom), dir)) = summary.zip(options.export_summary) {
                let evidence = evidence.ok_or("this certificate has no summary receipt form")?;
                let fixed = match source.parametric(&binary, &contract, exact_limits) {
                    Ok(fixed) => fixed,
                    Err(reason) => {
                        *decision = evidence::Decision::Total(cert_kind);
                        if let Some(record) = record { record["export_refused"] = reason.clone().into(); }
                        writeln!(out, "Summary receipt: none (exact export refused: {reason})")?;
                        return Ok(Outcome::NotProved);
                    }
                };
                let bound = source.exact(narrowed, &kind, &fixed)?.write_guarded(&rom, dir, evidence, options.guarded_return)?;
                let receipt = &bound.record;
                if let Some(record) = record {
                    record["artifacts"]["receipt"] = serde_json::json!({"file":dir.join("facts/summaries.jsonl"), "sha1":receipt.receipt_sha1, "entry":receipt.entry});
                }
                writeln!(out, "Summary receipt: {}/facts/summaries.jsonl entry={} sha1={} (exact: {kind})\nSpec artifact: {}/facts/{} sha1={}",
                    dir.display(), receipt.entry, receipt.receipt_sha1, dir.display(), receipt.spec, receipt.spec_sha1)?;
                writeln!(out, "Projection: {}", receipt.contract.domain)?;
                if let Some(claim) = receipt.guarded_return {
                    writeln!(out, "Guarded postcondition: entry(r{}) >= {} => exit(r{}) < entry(r{}) (unsigned; normal return only)",
                        claim.divisor, claim.min, claim.result, claim.divisor)?;
                }
                writeln!(out, "{}", export::substitution(&bound))?;
            }
            *decision = evidence::Decision::Total(cert_kind);
            Ok(Outcome::Success)
        }
        Verdict::ProvedPartial { certificate } => {
            *decision = evidence::Decision::Partial(evidence::certificate(&certificate));
            let kind = describe(certificate, proof_dir, "", out, &mut proofs, record)?;
            writeln!(out, "PROVED PARTIAL: every input on which the guest completes matches the spec; termination is not proved (no measure at every cut point)\nCertificate: {kind}")?;
            if proofs.is_some() {
                writeln!(out, "Proof manifest: none (a certified composition publishes only proofs with termination)")?;
                return Ok(Outcome::NotProved);
            }
            if options.export_summary.is_some() {
                writeln!(out, "Summary receipt: none (only a proof with termination is exported)")?;
                return Ok(Outcome::NotProved);
            }
            Ok(Outcome::Success)
        }
        Verdict::InvariantFailed(failure) => {
            if let Some(record) = record { record["reason"] = contract::describe_failure(&failure).into(); }
            writeln!(out, "INVARIANT FAILED (not a proof, not a counterexample of the contract):")?;
            out.write_all(contract::describe_failure(&failure).as_bytes())?;
            Ok(Outcome::NotProved)
        }
        Verdict::DifferentialPassed { cases, elapsed_ms } => {
            if let Some(record) = record { record["test"] = serde_json::json!({"cases":cases,"seed":seed,"elapsed_ms":elapsed_ms}); }
            writeln!(out, "DIFFERENTIAL PASSED: {cases} cases in {elapsed_ms} ms (not a proof)")?;
            if let Some(((source, rom), dir)) = summary.zip(options.export_summary) {
                let evidence = Verification::CraneliftDifferential { cases, seed: seed.expect("differential test seed") };
                let receipt = source.write(&rom, dir, evidence)?.record;
                if let Some(record) = record {
                    record["artifacts"]["receipt"] = serde_json::json!({"file":dir.join("facts/summaries.jsonl"), "sha1":receipt.receipt_sha1, "entry":receipt.entry});
                }
                writeln!(out, "Summary receipt: {}/facts/summaries.jsonl entry={} sha1={}\nSpec artifact: {}/facts/{} sha1={}",
                    dir.display(), receipt.entry, receipt.receipt_sha1, dir.display(), receipt.spec, receipt.spec_sha1)?;
                writeln!(out, "Projection: {}\nTest domain: {}", receipt.contract.domain, receipt.contract.test_domain)?;
            }
            *decision = evidence::Decision::Differential;
            Ok(Outcome::Success)
        }
        Verdict::Counterexample(item) => {
            let witness = contract::encode_witness(&item, &contract, aligned, seed)?;
            if let Some(path) = options.counterexample { write_file(path, &witness)?; }
            if let Some(record) = record {
                record["witness"] = serde_json::from_slice(&witness)?;
                record["artifacts"]["counterexample"] = serde_json::json!(options.counterexample);
            }
            *decision = evidence::Decision::Counterexample;
            writeln!(out, "COUNTEREXAMPLE: concrete observations differ; replay with --replay FILE and the same guest, spec, contract and view")?;
            out.write_all(&witness)?;
            Ok(Outcome::Counterexample)
        }
    }
}

/// A `--callee-summary` composition: the binary to prove, its guards' fallback calls
/// by block, the absolute private windows of its erased calls, and every receipt of the
/// project (entry and receipt SHA-1), which a certified run's manifest binds.
struct Composition {
    binary: Function,
    fallbacks: BTreeMap<BlockId, String>,
    windows: Vec<Range<u64>>,
    receipts: Vec<(ir_analysis::Pc, String)>,
}

/// The canonical discovery L1 of `symbol` with project `dir`'s exact callee receipts
/// substituted at its direct calls (`--callee-summary`), as `check --private-stack
/// --callee-summary` builds it. That projection differs from the machine in three ways
/// the verify `contract` must not observe, which this checks before any proof:
///
/// - it folds the image's read-only bytes, so every contract byte there must lie in a
///   read-only region and be fixed to the image's;
/// - it keeps only ABI results, callee-saved registers and SP exact, so other register
///   outputs refuse, as do other preserved registers of a supplied contract; a `demo`
///   contract is narrowed instead (printed);
/// - an erased call no longer writes its private window below SP, so each window must
///   lie in unobserved contract RAM that no access of the composed caller touches (the
///   returned windows, for an exact query once the guards' obligations hold).
///
/// The receipts assume the GBA bus, which the contract must select. Any call other than
/// a guard fallback refuses: the exact engine does not model calls.
fn compose(
    dir: &Path, (elf, rom): (&[u8], &[u8]), symbol: &str, spec: &Function, contract: &mut Contract, demo: bool,
    out: &mut impl Write,
) -> Result<Composition> {
    let elf = gba_image::parse_elf(elf)?;
    let cartridge = gba_image::ExecutableRom::new(&elf, rom)?;
    let mapped = crate::check::exact_summaries(dir, &cartridge, rom)?;
    let bound = mapped.bound;
    let image = ir_passes::ReadOnlyImage::new(&mapped.ranges)?;
    let memory = crate::check::Memory { readonly: &image, private_stack: true, ordinary_ram: true };
    let subject = crate::check::lift(&cartridge, crate::check::ElfRoot::Symbol(symbol), memory, 0, Some(&bound), false)?;
    let fallbacks: BTreeMap<BlockId, String> = subject.summarized.iter()
        .flat_map(|call| call.fallbacks.iter().map(|&block| (block, call.callee.clone()))).collect();
    let function = subject.prepared.function();
    let unmodeled = function.blocks.iter().enumerate()
        .any(|(n, block)| matches!(block.term, Term::Call { .. }) && !fallbacks.contains_key(&BlockId(n as u32)));
    if unmodeled {
        return Err(format!("INCONCLUSIVE: --callee-summary needs every call substituted: {}",
            subject.retained.iter().map(ToString::to_string).collect::<Vec<_>>().join("; ")).into());
    }
    // Validation also refuses wrapping regions, so inclusive region ends below do not overflow.
    contract.validate(function, spec)?;
    if !subject.summarized.is_empty() && contract.binary_bus != Bus::Gba {
        return Err("--callee-summary substitutes receipts proved on the GBA bus; the contract's binary bus must be gba".into());
    }
    // The prepared caller used the same ROM offsets sealed by each applied
    // receipt. Coverage plus the byte comparison below bind those offsets to
    // this proof's declared memory, not merely to the cartridge on disk.
    for call in &subject.summarized {
        let receipt = bound.get(&call.entry).ok_or("applied receipt missing at composition")?;
        for r in &receipt.record.footprint.memory_reads {
            let len = usize::try_from(r.end-r.start)?;
            if !contract.locate(r.start,len).is_some_and(|(n,_)| contract.regions[n].kind == RegionKind::ReadOnly) {
                return Err(format!("composed caller must map immutable receipt reads [{:#x},{:#x}) as read_only", r.start,r.end).into());
            }
        }
    }
    let last = |base: u64, len: usize| base + (len as u64 - 1);
    for &(base, bytes) in image.ranges() {
        let image_last = last(base, bytes.len());
        for region in &contract.regions {
            let region_last = last(region.base, region.bytes.len());
            if region.base > image_last || region_last < base {
                continue;
            }
            if region.kind != RegionKind::ReadOnly {
                return Err(format!(
                    "INCONCLUSIVE: --callee-summary folds the image's read-only bytes, but the contract region at {:#010x} over them is writable",
                    region.base
                ).into());
            }
            for at in region.base.max(base)..=region_last.min(image_last) {
                let (byte, image) = (region.bytes[(at - region.base) as usize], bytes[(at - base) as usize]);
                if byte.free != 0 || byte.value != image {
                    return Err(format!(
                        "INCONCLUSIVE: --callee-summary folds the image's read-only bytes, but the contract does not fix {at:#010x} to the image's {image:#04x}"
                    ).into());
                }
            }
        }
    }
    let abi = &arch_gba::AAPCS;
    let exact = |reg: &RegId| abi.results.contains(reg) || abi.callee_saved.contains(reg) || *reg == abi.stack_pointer;
    for (binary, _) in &contract.outputs {
        match binary {
            Output::Register(reg) if !exact(reg) => {
                return Err(format!("--callee-summary keeps only ABI results, callee-saved registers and SP exact; the contract outputs r{}", reg.0).into());
            }
            Output::Register(_) | Output::Return(_) | Output::Memory(_) => {}
        }
    }
    let dropped: Vec<String> = contract.preserved.iter().filter(|reg| !exact(reg)).map(|reg| format!("r{}", reg.0)).collect();
    if !dropped.is_empty() {
        let dropped = dropped.join(", ");
        if !demo {
            return Err(format!(
                "--callee-summary keeps only ABI results, callee-saved registers and SP exact; the contract preserves {dropped}"
            ).into());
        }
        contract.preserved.retain(exact);
        writeln!(out, "Demo contract narrowed to the ABI projection: preservation of {dropped} is not part of this proof")?;
    }
    let sp = match contract.registers.get(&abi.stack_pointer) {
        Some(WordInit::Fixed(bits)) => bits.low_u64(),
        Some(WordInit::Range { .. }) | None => return Err("--callee-summary needs a fixed entry SP".into()),
    };
    let windows = call_windows(sp, &subject.windows, u64::from(abi.pointer_width.bits() / 8))?;
    for window in &windows {
        let private = contract.regions.iter()
            .any(|r| r.kind == RegionKind::Ram && r.base <= window.start && window.end - 1 <= last(r.base, r.bytes.len()));
        let observed = contract.outputs.iter().any(|(binary, _)| {
            matches!(binary, Output::Memory(word) if word.address < window.end && word.address.saturating_add(u64::from(word.width.bits() / 8)) > window.start)
        });
        if !private || observed {
            return Err(format!(
                "INCONCLUSIVE: an erased call may write [{:#010x}, {:#010x}) below SP, which the contract must map as unobserved RAM",
                window.start, window.end
            ).into());
        }
    }
    writeln!(out, "Composed: {}", subject.label)?;
    for call in &subject.summarized {
        writeln!(out, "  {}", call.line)?;
    }
    let receipts = bound.iter().map(|(entry, summary)| ((*entry).into(), summary.record.receipt_sha1.clone())).collect();
    Ok(Composition { binary: subject.prepared.into_function(), fallbacks, windows, receipts })
}

/// The absolute windows of entry-SP offset `ranges` at the fixed entry `sp`. The callee's
/// `word`-byte accesses in its window round down on the bus, so each window must start
/// and end word-aligned, inside the 32-bit address space.
fn call_windows(sp: u64, ranges: &[Range<i64>], word: u64) -> Result<Vec<Range<u64>>, String> {
    let at = |offset: i64| sp.checked_add_signed(offset).filter(|&a| a <= 1 << 32 && a.is_multiple_of(word));
    ranges.iter().filter(|w| w.start < w.end).map(|w| match (at(w.start), at(w.end)) {
        (Some(start), Some(end)) => Ok(start..end),
        (Some(_) | None, Some(_) | None) => Err(format!(
            "INCONCLUSIVE: an erased call's window [SP{:+}, SP{:+}) is not word-aligned in the 32-bit address space at the contract's SP {sp:#010x}",
            w.start, w.end
        )),
    }).collect()
}

/// The certificate's description; DRAT proofs are written to `proof_dir` (prefixed by
/// `prefix` inside an inductive proof).
/// In a certified composition (`proofs`), each refutation is recorded and checked, and a
/// certificate kind without one refuses.
fn describe(
    certificate: Certificate, proof_dir: Option<&Path>, prefix: &str, out: &mut impl Write, proofs: &mut Option<proofs::Proofs<'_>>,
    record: &mut Option<serde_json::Value>,
) -> Result<String> {
    Ok(match certificate {
        Certificate::Drat(proof) if proofs.is_some() => {
            let log = proofs.as_mut().expect("guarded");
            let (cnf, drat) = log.record(&format!("{prefix}miter"), &proof)?;
            writeln!(out, "Proof artifacts: {} and {} (DRAT checked)", cnf.display(), drat.display())?;
            "DRAT refutation".to_string()
        }
        Certificate::Drat(proof) => {
            let dir = proof_dir.ok_or("INCONCLUSIVE: DRAT certificate without a proof directory")?;
            fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
            let (cnf, drat) = (dir.join(format!("{prefix}miter.cnf")), dir.join(format!("{prefix}proof.drat")));
            // Fresh regular files: a link left in the directory cannot redirect the write.
            proofs::publish(&cnf, &proof.dimacs)?;
            proofs::publish(&drat, &proof.drat)?;
            if let Some(record) = record {
                if record["artifacts"]["refutations"].is_null() { record["artifacts"]["refutations"] = serde_json::json!([]); }
                record["artifacts"]["refutations"].as_array_mut().expect("initialized").push(serde_json::json!({"cnf":cnf,"drat":drat,"name":format!("{prefix}miter")}));
            }
            writeln!(out, "Proof artifacts: {} and {}", cnf.display(), drat.display())?;
            "DRAT refutation".to_string()
        }
        Certificate::SmtUnsat | Certificate::Exhaustive { .. } if proofs.is_some() => {
            return Err("INCONCLUSIVE: a certified composition produced a certificate without a DRAT refutation".into());
        }
        Certificate::SmtUnsat => "sat-smt UNSAT".to_string(),
        Certificate::Exhaustive { domain_size } => format!("exhaustive evaluation of {domain_size} inputs"),
        Certificate::Inductive(proof) => {
            let cuts: Vec<String> = proof.cuts.iter().map(|b| format!("bb{b}")).collect();
            let mut kinds = std::collections::BTreeMap::<String, usize>::new();
            let count = proof.queries.len();
            for (i, query) in proof.queries.into_iter().enumerate() {
                let kind = describe(query.certificate, proof_dir, &format!("{prefix}obligation{i}-"), out, proofs, record)?;
                *kinds.entry(kind).or_default() += 1;
            }
            let kinds: Vec<String> = kinds.into_iter().map(|(kind, n)| format!("{n} {kind}")).collect();
            format!(
                "inductive at cut points {} ({count} obligation queries: {}; termination {})",
                cuts.join(", "),
                kinds.join(", "),
                if proof.termination { "proved" } else { "not proved" }
            )
        }
    })
}

/// Records a composition obligation's refutation in a certified run, which fails closed
/// without one.
fn certify(proofs: &mut Option<proofs::Proofs<'_>>, name: &str, proof: Option<Proof>, out: &mut impl Write) -> Result<()> {
    let Some(log) = proofs.as_mut() else { return Ok(()) };
    let proof = proof.ok_or_else(|| format!("INCONCLUSIVE: obligation {name} has no DRAT refutation"))?;
    let (cnf, drat) = log.record(name, &proof)?;
    writeln!(out, "Proof artifacts: {} and {} (DRAT checked)", cnf.display(), drat.display())?;
    Ok(())
}

/// The slowest obligation queries of an inductive check, with their solver work.
fn print_trace(trace: &[ObligationTrace], out: &mut impl Write) -> Result<()> {
    if trace.is_empty() {
        writeln!(out, "Obligation trace: no inductive queries")?;
        return Ok(());
    }
    let total: u128 = trace.iter().map(|t| t.micros).sum();
    let mut slowest: Vec<&ObligationTrace> = trace.iter().collect();
    slowest.sort_by_key(|t| std::cmp::Reverse(t.micros));
    slowest.truncate(10);
    writeln!(out, "Obligation trace: {} queries in {:.1} ms; slowest {}:", trace.len(), total as f64 / 1000.0, slowest.len())?;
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
            format!("{} ticks, {} gates, {} div / {} mul refinements", t.ticks, t.gates, t.div_refinements, t.mul_refinements)
        } else {
            "solver counters not sampled (DRAT query)".to_owned()
        };
        writeln!(out, "  {obligation} from {from}{case}: {}, {:.1} ms, {work}", t.outcome, t.micros as f64 / 1000.0)?;
    }
    Ok(())
}

fn write_file(path: &Path, data: &[u8]) -> Result<()> {
    fs::write(path, data).map_err(|error| format!("{}: {error}", path.display()).into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{path::PathBuf, sync::atomic::{AtomicUsize, Ordering}};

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
            let path = std::env::temp_dir().join(format!("verify_spec-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
        fn path(&self, name: &str) -> String { self.0.join(name).display().to_string() }
        fn file(&self, name: &str, data: impl AsRef<[u8]>) -> Result<String> {
            let path = self.path(name);
            fs::write(&path, data)?;
            Ok(path)
        }
    }

    impl Drop for Temp {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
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
            assert!(report.contains("real paired ELF/ROM") && report.contains("DIFFERENTIAL PASSED: 2 cases"), "{report}");
        }
        for mode in [&args[..], &demo[..]] {
            let error = run(&[mode, &["--real", checkout, "--checkout", "other"]].concat()).expect_err("conflicting paths");
            assert!(error.to_string().contains("conflicting image directories"), "{error}");
        }
        let contract: serde_json::Value = serde_json::from_str(&scaffold)?;
        assert_eq!(contract["binary_exit"]["indirect"]["mode"], "thumb");
        fs::remove_file(rom_path)?;
        let err = run(&[&args[..], &["--real", "--checkout", checkout]].concat())
            .expect_err("missing checkout ROM must be rejected").to_string();
        assert!(err.contains("missing GBA cartridge ELF or ROM") && err.contains(checkout), "{err}");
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
            let err = run(&args).expect_err("oversized verify input must be rejected").to_string();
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
        let (status, out) = run(&["--guest-ir", &guest, "--spec", &correct, "--contract", &contract, "--proof-dir", &proof])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("PROVED EQUIVALENT"));
        assert!(fs::read_to_string(Path::new(&proof).join("miter.cnf"))?.contains("p cnf "));
        assert!(Path::new(&proof).join("proof.drat").is_file());

        let (status, out) = run(&["--guest-ir", &guest, "--spec", &wrong, "--contract", &contract, "--counterexample", &witness])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("COUNTEREXAMPLE"));
        assert!(out.contains("feabcd12"));
        let (status, out) = run(&["--guest-ir", &guest, "--spec", &wrong, "--contract", &contract, "--replay", &witness])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("REPLAY COUNTEREXAMPLE"));
        let (status, out) = run(&["--guest-ir", &guest, "--spec", &correct, "--contract", &contract, "--replay", &witness])?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("REPLAY MATCH"));

        let (status, out) = run(&["--guest-ir", &guest, "--spec", &wrong, "--contract", &contract, "--fuzz",
            "--seed", "42", "--cases", "4", "--counterexample", &witness])?;
        assert_eq!(status, Outcome::Counterexample);
        assert!(out.contains("seed 0x2a") && !out.contains("DIFFERENTIAL PASSED"));
        let json: serde_json::Value = serde_json::from_slice(&fs::read(&witness)?)?;
        assert_eq!(json["seed"], "0x2a");
        assert_eq!(json["case"], 0);
        let (status, _) = run(&["--guest-ir", &guest, "--spec", &wrong, "--contract", &contract, "--replay", &witness])?;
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
        let (status, out) = run(&["--rom", &rom, "--entry", "0x080000c1", "--mode", "thumb", "--spec", &spec, "--contract", &contract, "--fuzz", "--seed", "42", "--cases", "8"])?;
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
            ("0x100000000", "read_only", "32-bit GBA address space"),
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
                    .expect_err("an invalid GBA domain cannot verify").to_string();
                assert!(error.contains(reason), "{base} {kind} {mode}: {error}");
            }
        }
        Ok(())
    }

    #[test]
    fn checked_alignment_rejects_misaligned_cpu_address() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", "fn @spec() -> bv32 {\nentry:\n    ret 0x01040302:bv32\n}")?;
        let contract = tmp.file("contract.json", r#"{
            "registers": [{"id": 0, "init": {"fixed": "0x02000001:bv32"}},
                          {"id": 14, "init": {"fixed": "0x03007f01:bv32"}}],
            "regions": [{"base":"0x02000000","kind":"read_only","bytes":[{"hex":"01020304"}]}],
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
            "binary_exit": {"indirect": {"address": "0x03007f00", "mode": "thumb"}},
            "binary_bus": "gba", "spec_bus": "flat"
        }"#)?;
        let mut raw = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
        raw.extend([0x00, 0x68, 0x70, 0x47]); // ldr r0,[r0]; bx lr
        let rom = tmp.file("unaligned.gba", raw)?;
        let mut args = vec!["--rom", &rom, "--entry", "0x080000c0", "--mode", "thumb", "--spec", &spec, "--contract", &contract];
        let (status, out) = run(&args)?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("lossless GBA lift") && out.contains("PROVED EQUIVALENT"));

        args.push("--assume-aligned-loads");
        let error = run(&args).expect_err("specialized proof must check alignment").to_string();
        assert!(error.contains("INCONCLUSIVE") && error.contains("alignment precondition"), "{error}");
        args.extend(["--fuzz", "--cases", "1"]);
        let error = run(&args).expect_err("native run must check alignment").to_string();
        assert!(error.contains("INCONCLUSIVE") && error.contains("alignment precondition"), "{error}");
        Ok(())
    }

    #[test]
    fn identical_programs_without_declared_input_do_not_pass() -> Result<()> {
        let tmp = Temp::new()?;
        let guest = tmp.file("guest.ir", "fn @guest() -> bv32 {\nentry:\n    %x: bv32 = read_reg[0, bv32]\n    ret %x\n}")?;
        let contract = tmp.file("contract.json", r#"{
            "binary_args": [], "spec_args": [],
            "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
            "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
        }"#)?;
        for check in ["--sat", "--fuzz"] {
            let result = run(&["--guest-ir", &guest, "--spec", &guest, "--contract", &contract, check]);
            let error = result.expect_err("an uninitialized read is not an output match").to_string();
            assert!(error.contains("INCONCLUSIVE"), "{error}");
        }
        Ok(())
    }

    #[test]
    fn nested_machine_resume_requires_both_address_and_context() -> Result<()> {
        let tmp = Temp::new()?;
        let spec = tmp.file("spec.ir", MACHINE_SPEC)?;
        let mut interface: serde_json::Value = serde_json::from_str(MACHINE_CONTRACT)?;
        interface["registers"].as_array_mut().expect("registers").push(serde_json::json!({
            "id": 13, "init": {"fixed": "0x03007ef0:bv32"}
        }));
        interface["regions"] = serde_json::json!([
            {"base":"0x03007eec", "kind":"ram", "bytes":[{"hex":"00000000"}]}
        ]);
        interface["preserved"] = serde_json::json!([13]);
        let contract = tmp.file("contract.json", serde_json::to_vec(&interface)?)?;
        let base = [0xb500u16, 0x3000, 0xf000, 0xf804, 0x3001, 0xbc02, 0x4708, 0x3000];
        for (tail, expected) in [
            (&[0x4770u16][..], None),                               // bx lr
            (&[0x4671, 0x2201, 0x4391, 0x4708][..], Some("ContextId(0)")), // ARM, same aligned PC
            (&[0x4671, 0x3102, 0x4708][..], Some("134217930")),     // Thumb, decoded PC + 2
        ] {
            let mut rom = vec![0; (load::FIXTURE_ENTRY - gba_image::ROM) as usize];
            rom.extend(base.iter().chain(tail).flat_map(|op| op.to_le_bytes()));
            let path = tmp.file("nested.gba", rom)?;
            let result = run(&["--rom", &path, "--entry", "0x080000c0", "--mode", "thumb", "--spec", &spec,
                "--contract", &contract, "--fuzz", "--cases", "8"]);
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
    fn paired_verdict_export_is_idempotent_and_rejects_conflicts() -> Result<()> {
        use gba_image::parse_elf;
        use ir_analysis::project::{Project, Verification};

        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        tmp.file("pokeemerald.elf", elf)?;
        let parsed = parse_elf(elf)?;
        let mut rom = demo::fixture_rom(&parsed)?;
        let map_sha1 = load::executable_map(&gba_image::ExecutableRom::new(&parsed, &rom)?)?.fingerprint();
        let rom_path = tmp.file("pokeemerald.gba", &rom)?;
        let dir = tmp.path("receipt-project");
        let failed = tmp.path("failed-project");
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;
        let args = ["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--fuzz"];
        let bad = [&args[..], &["--block-budget", "1", "--export-summary", &failed]].concat();
        assert!(run(&bad).expect_err("verification must fail when out of fuel").to_string().contains("INCONCLUSIVE"));
        assert!(!Path::new(&failed).exists());

        let good = [&args[..], &["--export-summary", &dir]].concat();
        let (status, out) = run(&good)?;
        assert_eq!(status, Outcome::Success);
        assert!(out.contains("DIFFERENTIAL PASSED: 10000 cases") && out.contains("Summary receipt:"));
        let project_dir = Path::new(&dir);
        let project = Project::load(project_dir)?;
        assert_eq!(project.summaries.len(), 1);
        assert_eq!(project.summaries[0].verification, Verification::CraneliftDifferential { cases: 10_000, seed: 0x5eed_cafe });
        assert_eq!(serde_json::to_value(&project.summaries[0])?["executable_map_sha1"], map_sha1);
        let index = project_dir.join("facts/summaries.jsonl");
        let original = fs::read(&index)?;
        assert_eq!(run(&good)?.0, Outcome::Success);
        assert_eq!(fs::read(&index)?, original);

        let conflict = [&good[..], &["--seed", "42"]].concat();
        assert!(run(&conflict).expect_err("different evidence cannot replace a receipt").to_string().contains("already exists"));
        assert_eq!(fs::read(&index)?, original);

        rom.push(0); // Outside the paired ELF's sections, but still part of the image identity.
        fs::write(rom_path, rom)?;
        assert!(run(&good).expect_err("different image cannot append").to_string().contains("project SHA-1 mismatch"));
        assert_eq!(fs::read(index)?, original);
        Ok(())
    }

    /// Exact receipts (M4): SanitizeItemId's proof exports a receipt (naming the fixed
    /// entry SP and link it was checked parametric in) that `check` substitutes into
    /// GetItemHoldEffect, whose call continuation is then reachable without inlining; a
    /// receipt proved only for r0 <= 0xffff is guarded there and its reachable guard
    /// failure is reported (exit 2); CalculateChecksum's input-dependent buffer reads
    /// refuse export; an entry range on a register with a precondition narrows it to one
    /// guard; a __udivsi3 receipt binds but its call in __modsi3 is kept (r1 is read); a
    /// differential receipt is refused.
    #[test]
    fn exact_receipts_compose_in_check_and_fail_closed() -> Result<()> {
        use crate::check::{Outcome as Check, run_to as check};
        use ir_analysis::project::Project;
        use ir_sat::spec::ExactLimits;

        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        tmp.file("pokeemerald.elf", elf)?;
        let parsed = gba_image::parse_elf(elf)?;
        let rom = demo::fixture_rom(&parsed)?;
        tmp.file("pokeemerald.gba", &rom)?;
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;
        let checked = |args: &[&str]| -> Result<(Check, String)> {
            let mut out = Vec::new();
            let outcome = check(args, &mut out)?;
            Ok((outcome, String::from_utf8(out)?))
        };

        let exact = tmp.path("exact");
        let (status, out) = run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--export-summary", &exact])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("PROVED EQUIVALENT") && out.contains("(exact: "), "{out}");
        let receipt = &Project::load(Path::new(&exact))?.summaries[0];
        assert!(receipt.verification.is_exact());
        let map_sha1 = load::executable_map(&gba_image::ExecutableRom::new(&parsed, &rom)?)?.fingerprint();
        assert_eq!(serde_json::to_value(receipt)?["executable_map_sha1"], map_sha1);
        assert!(receipt.contract.test_domain.contains("SP=0x03007f00 and LR=0x0800ff01"), "{}", receipt.contract.test_domain);
        // The getter's call continuation (bb1 of its L1) folds into its entry block once
        // the summary replaces the call.
        let getter = ["--real", "--checkout", checkout, "--symbol", "GetItemHoldEffect", "--private-stack"];
        let (outcome, text) = checked(&[&getter[..], &["--reach", "bb1"]].concat())?;
        assert_eq!(outcome, Check::Unknown, "without the summary the call keeps the path inexact: {text}");
        let (outcome, text) = checked(&[&getter[..], &["--reach", "bb0", "--callee-summary", &exact]].concat())?;
        assert_eq!(outcome, Check::Holds, "{text}");
        assert!(text.contains(", 1 blocks") && text.contains("summary of SanitizeItemId") && text.contains("REACHABLE"), "{text}");

        // A receipt proved only for r0 <= 0xffff is guarded in the getter, which passes
        // its own arbitrary r0: the reachable guard failure is reported, exit 2.
        let ranged = tmp.path("ranged");
        let args = ["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--entry-range", "r0=0:0xffff"];
        let (status, out) = run(&[&args[..], &["--export-summary", &ranged]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("precondition r0 in 0x0..=0xffff"), "{out}");
        let (outcome, text) = checked(&[&getter[..], &["--reach", "bb0", "--callee-summary", &ranged]].concat())?;
        assert_eq!(outcome, Check::Unknown, "{text}");
        assert!(text.contains("guarded") && text.contains("precondition of SanitizeItemId: MAY FAIL"), "{text}");
        let (_, events) = checked(&[&getter[..], &["--format","json","--reach","bb0","--callee-summary",&ranged]].concat())?;
        let events: serde_json::Value = serde_json::from_str(&events)?;
        let applied = &events["receipt_applications"][0];
        let guard = &events["guards"][0];
        assert_eq!(applied["guarded"], true);
        assert_eq!(guard["pc"], applied["pc"]);
        assert_eq!(guard["block"], applied["fallback_blocks"][0]);
        assert_eq!(guard["status"], "reachable");

        // CalculateChecksum reads its buffer through an input-dependent address; an
        // exact query shows no input of the proof's domain touches the stack window at
        // the proof's SP, so the receipt exports. Its memory footprint keeps L3 from
        // substituting it (fail-closed).
        let checksum = tmp.path("checksum");
        let args = ["--demo", "CalculateChecksum", "--real", "--checkout", checkout, "--entry-range", "r1=0:4"];
        let (status, out) = run(&[&args[..], &["--export-summary", &checksum]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        let receipt = &Project::load(Path::new(&checksum))?.summaries[0];
        assert!(receipt.contract.test_domain.contains("its 1 input-dependent memory accesses are proved"), "{}", receipt.contract.test_domain);
        // Narrowing a register that already has a precondition keeps one guard.
        let (source, _) = demo::load("CalculateChecksum", Some(Path::new(checkout)), false, false, 4096, true, false)?.export.ok_or("no export source")?;
        let narrowed = source.exact(Some((ir_core::ast::RegId(1), 0..=4)), "test", "test")?;
        let r1: Vec<_> = narrowed.projection.preconditions.iter().filter(|p| p.register == 1).map(|p| p.constraint).collect();
        assert_eq!(r1, [ir_analysis::project::ValueConstraint::UnsignedRange { min: 0, max: 4 }]);

        // The fixture's division loop proves inductively (the CLI's --real loop labels are
        // the real helpers'). Its receipt binds, but __modsi3 reads the remainder r1 after
        // the call, which the receipt only clobbers: the call is kept.
        let demo::Loaded { binary, spec, mut contract, export, .. } =
            demo::load("__udivsi3", Some(Path::new(checkout)), false, false, 4096, true, false)?;
        contract.loops = demo::loop_annotations("__udivsi3", None, &binary, demo::Style::Quotient, false)?;
        let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = super::exact(&binary, &spec, &contract, ExactLimits::default())? else {
            return Err("the fixture division loop did not prove".into());
        };
        let udiv = tmp.path("udiv");
        let (source, rom) = export.ok_or("no export source")?;
        let fixed = source.parametric(&binary, &contract, ExactLimits::default())?;
        let source = source.exact(None, "inductive", &fixed)?;
        source.write(&rom, Path::new(&udiv), Verification::ExactInductive { queries: proof.queries.len() })?;
        let caller = ["--real", "--checkout", checkout, "--symbol", "__modsi3", "--private-stack", "--reach", "bb0"];
        let (_, text) = checked(&[&caller[..], &["--format", "json", "--callee-summary", &udiv]].concat())?;
        let events: serde_json::Value = serde_json::from_str(&text)?;
        assert_eq!(events["receipt_applications"], serde_json::json!([]));
        let kept = &events["retained_calls"][0];
        assert_eq!(kept["name"], "__udivsi3");
        assert_eq!(kept["pc"], serde_json::json!([1, 0x0800_01d4]));
        assert!(kept["reason"].as_str().is_some_and(|s| s.contains("unmodeled register outputs: r1")), "{kept}");

        let fuzz = tmp.path("fuzz");
        run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--fuzz", "--export-summary", &fuzz])?;
        let error = checked(&[&getter[..], &["--reach", "bb0", "--callee-summary", &fuzz]].concat()).expect_err("a differential receipt is not a proof");
        assert!(error.to_string().contains("differential evidence"), "{error}");
        Ok(())
    }

    /// `verify --callee-summary` proves a caller over substituted exact receipts without
    /// inlining: the getter over SanitizeItemId, and the fixture __modsi3 over a
    /// two-result __udivsi3 receipt (quotient r0, remainder r1) that `check` applies
    /// where the quotient-only receipt keeps the call. A receipt precondition the
    /// caller does not establish fails closed with a witness reaching the fallback.
    #[test]
    fn callee_summaries_compose_into_verified_callers() -> Result<()> {
        use ir_analysis::project::Project;
        use ir_sat::spec::ExactLimits;

        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        tmp.file("pokeemerald.elf", elf)?;
        tmp.file("pokeemerald.gba", &demo::fixture_rom(&gba_image::parse_elf(elf)?)?)?;
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;

        let exact = tmp.path("exact");
        run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--export-summary", &exact])?;
        let getter = ["--demo", "GetItemHoldEffect", "--real", "--checkout", checkout, "--callee-summary"];
        let (status, out) = run(&[&getter[..], &[&exact]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("Composed: GetItemHoldEffect") && out.contains("summary of SanitizeItemId at"), "{out}");
        assert!(out.contains("PROVED EQUIVALENT") && !out.contains("Summary preconditions"), "{out}");
        assert!(out.contains("ABI projection: preservation of r2, r3, r12") && out.contains("Erased callee windows: no access"), "{out}");

        let narrow = tmp.path("narrow");
        let args = ["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--entry-range", "r0=0:0x100"];
        run(&[&args[..], &["--export-summary", &narrow]].concat())?;
        let (status, out) = run(&[&getter[..], &[&narrow]].concat())?;
        assert_eq!(status, Outcome::NotProved, "{out}");
        assert!(out.contains("SUMMARY PRECONDITION MAY FAIL") && out.contains("fallback call of SanitizeItemId"), "{out}");
        let witness = out.lines().find_map(|l| l.strip_prefix("Witness entry registers: r0=0x")).ok_or("no witness")?;
        let r0 = u64::from_str_radix(witness.split(',').next().unwrap_or_default(), 16)?;
        assert!(r0 > 0x100, "the witness violates the receipt's precondition: {out}");
        assert!(out.contains("Witness memory 0x"), "the witness names its symbolic RAM: {out}");
        // Cross-review regression: a composed counterexample replays through the same
        // composition, as its message instructs.
        let witness = tmp.path("mutant.json");
        let (status, out) = run(&[&getter[..], &[&exact, "--mutant", "--counterexample", &witness]].concat())?;
        assert_eq!(status, Outcome::Counterexample, "{out}");
        let (status, out) = run(&[&getter[..], &[&exact, "--mutant", "--replay", &witness]].concat())?;
        assert_eq!(status, Outcome::Counterexample, "{out}");
        assert!(out.contains("Composed: GetItemHoldEffect") && out.contains("REPLAY COUNTEREXAMPLE"), "{out}");
        let (status, out) = run(&[&getter[..], &[&exact, "--replay", &witness]].concat())?;
        assert!(status == Outcome::Success && out.contains("REPLAY MATCH"), "{out}");
        // The composed replay's obligations take the proof's --max-* limits.
        let (status, out) = run(&[&getter[..], &[&exact, "--replay", &witness, "--max-bytes", "131072"]].concat())?;
        assert!(status == Outcome::Success && out.contains("REPLAY MATCH"), "{out}");
        assert!(run(&[&getter[..], &[&exact, "--replay", &witness, "--proof-dir", &tmp.path("drat")]].concat()).is_err());

        let demo::Loaded { binary, spec, mut contract, export, .. } =
            demo::load("__udivsi3", Some(Path::new(checkout)), false, false, 4096, true, true)?;
        contract.loops = demo::loop_annotations("__udivsi3", None, &binary, demo::Style::Quotient, false)?;
        let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = super::exact(&binary, &spec, &contract, ExactLimits::default())? else {
            return Err("the fixture division loop did not prove with its remainder".into());
        };
        let udiv = tmp.path("udiv");
        let (source, rom) = export.ok_or("no export source")?;
        let fixed = source.parametric(&binary, &contract, ExactLimits::default())?;
        source.exact(None, "inductive", &fixed)?.write(&rom, Path::new(&udiv), Verification::ExactInductive { queries: proof.queries.len() })?;
        let results: Vec<u16> = Project::load(Path::new(&udiv))?.summaries[0].contract.results.iter().map(|b| b.register).collect();
        assert_eq!(results, [0, 1]);
        let mut text = Vec::new();
        crate::check::run_to(&["--real", "--checkout", checkout, "--symbol", "__modsi3", "--private-stack", "--reach", "bb0",
            "--callee-summary", &udiv, "--format", "json"], &mut text)?;
        let text: serde_json::Value = serde_json::from_slice(&text)?;
        assert_eq!(text["retained_calls"], serde_json::json!([]));
        let applied = &text["receipt_applications"][0];
        assert_eq!(applied["name"], "__udivsi3");
        assert_eq!(applied["pc"], serde_json::json!([1, 0x0800_01d4]));
        // An arbitrary 32-bit divisor makes the signed/unsigned remainder miter SAT-hard
        // without the loop; a 4-bit divisor range keeps the composed proof quick.
        let modulo = ["--demo", "__modsi3", "--real", "--checkout", checkout, "--entry-range", "r1=0:15", "--callee-summary"];
        let (status, out) = run(&[&modulo[..], &[&udiv]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("PROVED EQUIVALENT"), "{out}");

        for args in [
            &["--demo", "GetItemHoldEffect", "--callee-summary", &exact][..],
            &[&getter[..], &[&exact, "--fuzz"]].concat(),
            &["--demo", "__modsi3", "--real", "--checkout", checkout, "--inductive", "--callee-summary", &udiv],
        ] {
            assert!(run(args).is_err(), "{args:?}");
        }

        // Round 6: a certified composition writes and checks every refutation, then the
        // manifest binding them, last.
        let drat = tmp.path("drat");
        let (status, out) = run(&[&getter[..], &[&exact, "--proof-dir", &drat]].concat())?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("(DRAT checked)") && out.contains("Proof manifest:"), "{out}");
        let manifest: serde_json::Value = serde_json::from_slice(&fs::read(Path::new(&drat).join(proofs::MANIFEST))?)?;
        let names: Vec<&str> = manifest["refutations"].as_array().ok_or("no refutations")?.iter()
            .filter_map(|r| r["name"].as_str()).collect();
        assert_eq!(names, ["obligation-erased-windows", "miter"], "{manifest}");
        assert!(Path::new(&drat).join("obligation-erased-windows.drat").is_file() && Path::new(&drat).join("miter.cnf").is_file());
        assert_eq!(manifest["receipts"].as_array().map(Vec::len), Some(1), "{manifest}");
        // Addendum regression: a later run in the same directory that does not complete
        // removes the earlier manifest first, so stale files never look certified.
        let (status, out) = run(&[&getter[..], &[&narrow, "--proof-dir", &drat]].concat())?;
        assert_eq!(status, Outcome::NotProved, "{out}");
        assert!(!Path::new(&drat).join(proofs::MANIFEST).exists(), "a stale manifest survived an incomplete run");
        // Review regression: so does a run whose composition fails before any obligation.
        run(&[&getter[..], &[&exact, "--proof-dir", &drat]].concat())?;
        assert!(Path::new(&drat).join(proofs::MANIFEST).is_file());
        assert!(run(&[&getter[..], &[&tmp.path("missing-project"), "--proof-dir", &drat]].concat()).is_err());
        assert!(!Path::new(&drat).join(proofs::MANIFEST).exists(), "a failed composition left the old manifest");
        // Round 2: a standalone proof writing the same directory also invalidates it.
        run(&[&getter[..], &[&exact, "--proof-dir", &drat]].concat())?;
        run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--proof-dir", &drat])?;
        assert!(!Path::new(&drat).join(proofs::MANIFEST).exists(), "a standalone proof left the old manifest");
        // Round 3: a run holding the directory excludes another writer until it is done.
        let held = proofs::invalidate(Path::new(&drat))?;
        let error = run(&[&getter[..], &[&exact, "--proof-dir", &drat]].concat()).expect_err("the directory is held");
        assert!(error.to_string().contains("in use by another run"), "{error}");
        drop(held);
        run(&[&getter[..], &[&exact, "--proof-dir", &drat]].concat())?;
        // Round 2: artifacts are fresh regular files; a link left in the directory
        // cannot redirect one artifact onto another.
        #[cfg(unix)]
        {
            let linked = tmp.path("linked");
            fs::create_dir(&linked)?;
            std::os::unix::fs::symlink(Path::new(&linked).join("miter.drat"), Path::new(&linked).join("miter.cnf"))?;
            let (status, out) = run(&[&getter[..], &[&exact, "--proof-dir", &linked]].concat())?;
            assert_eq!(status, Outcome::Success, "{out}");
            let cnf = Path::new(&linked).join("miter.cnf");
            assert!(fs::symlink_metadata(&cnf)?.file_type().is_file(), "the CNF artifact is still a link");
            assert!(fs::read_to_string(&cnf)?.contains("p cnf") && !fs::read_to_string(Path::new(&linked).join("miter.drat"))?.contains("p cnf"));
            // M5 review regression: a lock left as a link (here onto the CNF artifact the
            // run replaces, which would free the lock) is refused, not followed.
            fs::remove_file(Path::new(&linked).join(proofs::LOCK))?;
            std::os::unix::fs::symlink(&cnf, Path::new(&linked).join(proofs::LOCK))?;
            let error = proofs::invalidate(Path::new(&linked)).err().ok_or("a linked lock was followed")?;
            assert!(error.contains("not a regular file"), "{error}");
            // M5 review regression: a standalone proof writes fresh files too, so a link
            // into another certified directory cannot rewrite that directory's CNF.
            let certified = Path::new(&drat).join("miter.cnf");
            let before = fs::read(&certified)?;
            let other = tmp.path("other");
            fs::create_dir(&other)?;
            std::os::unix::fs::symlink(&certified, Path::new(&other).join("miter.cnf"))?;
            run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--proof-dir", &other])?;
            assert_eq!(fs::read(&certified)?, before, "the standalone proof rewrote a linked certified CNF");
            assert!(fs::symlink_metadata(Path::new(&other).join("miter.cnf"))?.file_type().is_file());
        }
        // Review regression: a demo's generated regions also honor --max-bytes.
        let error = run(&["--demo", "CalculateChecksum", "--fuzz", "--cases", "1", "--max-bytes", "1"]).expect_err("over budget");
        assert!(error.to_string().contains("--max-bytes"), "{error}");
        Ok(())
    }

    /// `verify --callee-summary` refuses contracts that observe what the composed L1 does
    /// not keep: an erased callee window in observed RAM, a scratch-register output or
    /// preservation, image bytes the contract leaves free or writable (discovery folds
    /// them), and a non-GBA bus under GBA receipts; lift options do not apply.
    #[test]
    fn callee_summary_contracts_must_match_the_projection() -> Result<()> {
        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        let elf_path = tmp.file("pokeemerald.elf", elf)?;
        let rom_path = tmp.file("pokeemerald.gba", &demo::fixture_rom(&gba_image::parse_elf(elf)?)?)?;
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;
        let exact = tmp.path("exact");
        run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--export-summary", &exact])?;
        let spec = tmp.file("spec.ir", "fn @s(%x: bv32) -> bv32 { entry: ret %x }")?;
        let saved: Vec<String> = (4..=11).map(|r| format!(r#"{{"id": {r}, "init": {{"range": {{"width": 32, "lo": 0, "hi": "0xffffffff"}}}}}}"#)).collect();
        let saved = saved.join(", ");
        let contract = |stack: &str, output: &str, rom: &str, preserved: &str| format!(
            r#"{{"registers": [{{"id": 0, "init": {{"range": {{"width": 32, "lo": 0, "hi": "0xffffffff"}}}}}},
                {{"id": 2, "init": {{"range": {{"width": 32, "lo": 0, "hi": "0xffffffff"}}}}}}, {saved},
                {{"id": 13, "init": {{"fixed": "0x03007f00:bv32"}}}}, {{"id": 14, "init": {{"fixed": "0x0800ff01:bv32"}}}}],
              "regions": [{{"base": "0x03007ec0", "kind": "{stack}", "bytes": [{{"fill": {{"count": 64, "value": 0, "free": "0xff"}}}}]}}{rom}],
              "binary_args": [], "spec_args": [{{"register": 0}}],
              "outputs": [{{"binary": {{"register": 0}}, "spec": {{"return": 0}}}}{output}],
              "preserved": [{preserved}4, 5, 6, 7, 8, 9, 10, 11, 13],
              "binary_exit": {{"indirect": {{"address": "0x0800ff00", "mode": "thumb"}}}},
              "binary_bus": "gba", "spec_bus": "flat"}}"#
        );
        let refused = |name: &str, json: String, extra: &[&str]| -> Result<String> {
            let path = tmp.file(name, json)?;
            let args = ["--elf", &elf_path, "--rom", &rom_path, "--symbol", "GetItemHoldEffect", "--spec", &spec, "--contract", &path];
            Ok(run(&[&args[..], extra, &["--callee-summary", &exact]].concat()).expect_err(name).to_string())
        };
        let error = refused("observed.json", contract("observed_ram", "", "", ""), &[])?;
        assert!(error.contains("must map as unobserved RAM"), "{error}");
        let error = refused("scratch.json", contract("ram", r#", {"binary": {"register": 2}, "spec": {"return": 0}}"#, "", ""), &[])?;
        assert!(error.contains("the contract outputs r2"), "{error}");
        let error = refused("preserved.json", contract("ram", "", "", "2, "), &[])?;
        assert!(error.contains("the contract preserves r2"), "{error}");
        let free = r#", {"base": "0x08000200", "kind": "read_only", "bytes": [{"fill": {"count": 4, "value": 0, "free": "0xff"}}]}"#;
        let error = refused("image.json", contract("ram", "", free, ""), &[])?;
        assert!(error.contains("does not fix 0x08000200"), "{error}");
        let writable = r#", {"base": "0x08000200", "kind": "ram", "bytes": [{"fill": {"count": 4, "value": 0, "free": "0xff"}}]}"#;
        let error = refused("writable.json", contract("ram", "", writable, ""), &[])?;
        assert!(error.contains("over read-only cartridge ROM"), "{error}");
        let error = refused("mode.json", contract("ram", "", "", ""), &["--mode", "arm"])?;
        assert!(error.contains("do not apply"), "{error}");
        let flat = contract("ram", "", "", "").replace(r#""binary_bus": "gba""#, r#""binary_bus": "flat""#);
        let error = refused("flat.json", flat, &[])?;
        assert!(error.contains("binary bus must be gba"), "{error}");
        Ok(())
    }

    /// Erased callee windows are word-aligned absolute ranges in the 32-bit space.
    #[test]
    fn erased_windows_must_be_word_aligned_in_the_address_space() {
        let windows = call_windows(0x0300_7f00, &[-12..-8, -4..-4], 4);
        assert_eq!(windows.as_deref().map(<[_]>::len), Ok(1));
        assert_eq!(windows.ok().and_then(|w| w.into_iter().next()), Some(0x0300_7ef4..0x0300_7ef8));
        let one = std::slice::from_ref;
        assert!(call_windows(0x0300_7ef9, one(&(-4..0)), 4).is_err_and(|e| e.contains("not word-aligned")));
        assert!(call_windows(0x10, one(&(-20..-16)), 4).is_err());
        assert!(call_windows(0xffff_fffc, one(&(4..12)), 4).is_err());
    }

    /// `--extra-results` also proves a helper's further exactly defined result register
    /// (the fixture's remainder in r1, inductively); it refuses demos that are not
    /// division helpers, mutant specs, and use without a demo.
    #[test]
    fn extra_results_prove_the_fixture_remainder() -> Result<()> {
        for name in ["__udivsi3", "__divsi3", "__modsi3"] {
            let (status, out) = run(&["--demo", name, "--inductive", "--extra-results"])?;
            assert_eq!(status, Outcome::Success, "{out}");
            assert!(out.contains("PROVED EQUIVALENT") && out.contains("termination proved"), "{out}");
        }
        for args in [
            &["--demo", "SanitizeItemId", "--extra-results"][..],
            &["--demo", "__udivsi3", "--mutant", "--extra-results"],
            &["--guest-ir", "g.ir", "--spec", "s.ir", "--contract", "c.json", "--extra-results"],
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
        assert!(out.contains("PROVED EQUIVALENT") && out.contains("inductive at cut points bb10") && out.contains("termination proved"), "{out}");
        let (status, out) = run(&["--demo", "__divsi3", "--inductive", "--entry-range", "r0=0:0xffff"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("Entry range: r0 in 0x0..=0xffff") && out.contains("PROVED EQUIVALENT"), "{out}");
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
        assert!(out.contains("Loops: built-in core relations at cut points bb10"), "{out}");
        assert!(out.contains("Synthesized at bb10:\n") && out.contains("\n  r1 == r1@entry\n"), "{out}");
        assert!(out.contains("PROVED EQUIVALENT") && out.contains("termination proved"), "{out}");
        let (status, out) = run(&["--demo", "__udivsi3", "--inductive", "--trace-obligations"])?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("Obligation trace: ") && out.contains("; slowest 10:\n"), "{out}");
        assert!(out.lines().any(|l| l.starts_with("  consecution from bb10 case ") && l.contains(": unsat, ") && l.contains(" ticks, ")), "{out}");
        for args in [
            &["--demo", "__udivsi3", "--inductive", "--houdini", "--fuzz"][..],
            &["--demo", "__udivsi3", "--inductive", "--houdini", "--trace-obligations"],
            &["--demo", "__udivsi3", "--inductive", "--houdini", "--invariant", "quotient"],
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
        const PRODUCT: &str = "fn @product(%a: bv32, %b: bv32) -> bv32 {\n  entry:\n    %p: bv32 = mul %a, %b\n    ret %p\n}";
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
                lp["variant"] = serde_json::json!({"ir": "fn @count(%n: bv32) -> bv32 { entry: ret %n }", "args": [{"param": 0}]});
            }
            if let Some(split) = split { lp["split"] = split; }
            let full = serde_json::json!({"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}});
            let json = serde_json::json!({
                "registers": [{"id": 0, "init": full}, {"id": 1, "init": full}],
                "binary_args": [{"register": 0}, {"register": 1}], "spec_args": [{"register": 0}, {"register": 1}],
                "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
                "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat", "loops": [lp],
            });
            tmp.file(&format!("contract-{}.json", NEXT_FILE.fetch_add(1, Ordering::Relaxed)), json.to_string())
        };
        static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
        let run_with = |contract: &str| run(&["--guest-ir", &guest, "--spec", &spec, "--contract", contract]);

        let (status, out) = run_with(&contract(INVARIANT, true, None)?)?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("PROVED EQUIVALENT") && out.contains("inductive at cut points bb1") && out.contains("termination proved"), "{out}");
        let (status, out) = run_with(&contract(INVARIANT, false, None)?)?;
        assert_eq!(status, Outcome::Success, "{out}");
        assert!(out.contains("PROVED PARTIAL"), "{out}");
        let (status,out) = run(&["--guest-ir",&guest,"--spec",&spec,"--contract",&contract(INVARIANT,false,None)?,
            "--format","json","--require","exact-total"])?;
        let record: serde_json::Value = serde_json::from_str(&out)?;
        assert_eq!(status, Outcome::NotProved);
        assert_eq!(record["termination"],"not_proved"); assert_eq!(record["verdict"],"proved_partial");
        let (status, out) = run_with(&contract("fn @t(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 { entry: ret 1:bv1 }", true, None)?)?;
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
            &["--rom", "game.gba", "--entry", "0x08000100", "--spec", "spec.ir", "--contract", "contract.json"],
            &["--elf", "game.elf", "--rom", "game.gba", "--entry", "0x08000100", "--symbol", "f", "--spec", "spec.ir", "--contract", "contract.json"],
            &["--guest-ir", "guest.ir", "--spec", "spec.ir", "--contract", "contract.json", "--assume-aligned-loads"],
            &["--demo", "f", "--fuzz", "--proof-dir", "proof"],
            &["--demo", "f", "--sat", "--seed", "1"],
            &["--demo", "f", "--sat", "--fuzz"],
            &["--demo", "__divsi3", "--fuzz", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--fuzz", "--mutant", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--fuzz", "--cases", "9999", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--replay", "witness", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--fuzz", "--assume-aligned-loads", "--export-summary", "project"],
            &["--demo", "GetCameraCoords", "--real", "--fuzz", "--export-summary", "project"],
            &["--demo", "__udivsi3", "--inductive", "--fuzz"],
            &["--demo", "__udivsi3", "--inductive", "--replay", "witness"],
            &["--guest-ir", "guest.ir", "--spec", "spec.ir", "--contract", "contract.json", "--inductive"],
            &["--guest-ir", "guest.ir", "--spec", "spec.ir", "--contract", "contract.json", "--entry-range", "r0=0:1"],
            &["--demo", "__udivsi3", "--entry-range", "r13=0:1"],
            &["--demo", "__udivsi3", "--entry-range", "r0=5:1"],
            &["--demo", "__udivsi3", "--entry-range", "r0=0:0x100000000"],
            &["--demo", "__udivsi3", "--entry-range", "r0:0:1"],
            &["--demo", "__divsi3", "--real", "--fuzz", "--entry-range", "r0=0:1", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--proof-dir", "proof", "--export-summary", "project"],
            &["--demo", "__divsi3", "--real", "--callee-summary", "callee", "--export-summary", "project"],
            &["--elf", "game.elf", "--rom", "game.gba", "--symbol", "f", "--spec", "spec.ir", "--contract", "contract.json",
                "--callee-summary", "callee", "--export-summary", "project"],
        ] {
            assert!(cli::parse(args).is_err(), "accepted {args:?}");
        }
    }
}
