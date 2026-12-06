//! `custom-ir verify`: prove or test an explicit interface between a lifted guest
//! and a mnemonic IR specification.
use std::{error::Error, fs, io::Write, path::Path};

use ir_analysis::project::Verification;
use ir_sat::spec::{
    Certificate, Counterexample, HoudiniOptions, Obligation, ObligationTrace, Verdict, differential_with_register_cases, exact,
    exact_traced, replay, synthesize,
};

mod cli;
mod contract;
mod demo;
mod export;
mod load;
mod parametric;

use cli::{Check, Guest, Input};

/// A completed check: a proof or passing test, or a concrete counterexample.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome { Success, Counterexample, NotProved }

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

/// Run `custom-ir verify` with its arguments (after the subcommand name).
pub fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome> {
    let Some(options) = cli::parse(args)? else {
        writeln!(out, "{}\n\n{}", cli::USAGE, contract::HELP)?;
        return Ok(Outcome::Success);
    };
    let view = if options.aligned {
        "assume-aligned-loads (dynamic specialized word/halfword CPU addresses must be naturally aligned)"
    } else {
        "lossless GBA lift"
    };
    let aligned = options.aligned;
    let (houdini, trace_obligations) = (options.houdini, options.trace_obligations);
    let mut narrowed = None;
    let (binary, spec, contract, samples, summary) = match options.input {
        Input::Files { guest, spec, contract } => {
            let view = if matches!(guest, Guest::Ir(_)) { "supplied mnemonic guest IR" } else { view };
            let layer = if matches!(guest, Guest::Ir(_)) { "" } else { "L0 of " };
            let binary = load::guest(guest, aligned, options.lift_budget)?;
            let spec = load::ir(spec)?;
            let contract = contract::read(contract)?;
            writeln!(out, "View: {layer}{view}")?;
            (binary, spec, contract, demo::SamplePlan::Default, None)
        }
        Input::Demo { name, real, mutant, inductive, invariant, entry_range } => {
            let (domain, layer) = demo::domain(name, aligned)?;
            // An explicit real checkout must exist; the embedded fixture is never substituted.
            let checkout = real.map(|dir| gba_image::checkout(dir.map(Path::to_path_buf))).transpose()?;
            let checkout = checkout.as_deref();
            let demo::Loaded { binary, spec, mut contract, samples, export } = demo::load(
                name, checkout, mutant, aligned, options.lift_budget, options.export_summary.is_some(),
            )?;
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
                contract.loops = demo::loop_annotations(name, checkout, &binary, invariant, houdini)?;
                let heads: Vec<String> = contract.loops.iter().map(|a| format!("bb{}", a.header)).collect();
                let what = if houdini { "core relations" } else { "invariants" };
                writeln!(out, "Loops: built-in {what} at cut points {}", heads.join(", "))?;
            }
            (binary, spec, contract, samples, export)
        }
    };
    writeln!(out, "Data buses: binary={:?}, spec={:?}", contract.binary_bus, contract.spec_bus)?;
    let (result, proof_dir, seed) = match options.check {
        Check::Exact { limits, proof_dir } if houdini => {
            let result = match synthesize(&binary, &spec, &contract, limits, HoudiniOptions::default()) {
                Ok(found) => {
                    let s = &found.stats;
                    writeln!(
                        out,
                        "Houdini: {} cut states from {} runs; {} candidate clauses, {} true in every run ({} more past the clause limit, {} cut points at a generation or restoration work bound), {} dropped by checker witnesses, {} restored from dropped constants, {} kept; {} inductive checks, {} measures tried",
                        s.cut_states, HoudiniOptions::default().runs, s.generated, s.after_runs, s.truncated, s.capped_cuts, s.dropped, s.restored, s.kept, s.rounds, s.measures
                    )?;
                    for (header, clauses) in &found.clauses {
                        writeln!(out, "Synthesized at bb{header}:")?;
                        for clause in clauses {
                            writeln!(out, "  {clause}")?;
                        }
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
        Check::Replay { file, block_budget } => {
            let inputs = contract::replay_case(file, &contract, aligned)?;
            let (binary_outputs, spec_outputs) = replay(&binary, &spec, &contract, &inputs, block_budget)
                .map_err(|error| format!("INCONCLUSIVE: {error}"))?;
            if binary_outputs == spec_outputs {
                writeln!(out, "REPLAY MATCH: this concrete case agrees (not a proof)")?;
                return Ok(Outcome::Success);
            }
            let mismatch = Counterexample { inputs, binary_outputs, spec_outputs, case: None };
            writeln!(out, "REPLAY COUNTEREXAMPLE: concrete observations differ")?;
            out.write_all(&contract::encode_witness(&mismatch, &contract, aligned, None)?)?;
            return Ok(Outcome::Counterexample);
        }
    };
    match result.map_err(|error| format!("INCONCLUSIVE: {error}"))? {
        Verdict::ProvedEquivalent { certificate } => {
            // Total correctness only: the receipt names the sat-smt certificate kind.
            let evidence = match &certificate {
                Certificate::SmtUnsat => Some(Verification::ExactSmtUnsat),
                Certificate::Exhaustive { domain_size } => {
                    u64::try_from(*domain_size).ok().map(|domain_size| Verification::ExactExhaustive { domain_size })
                }
                Certificate::Inductive(proof) => Some(Verification::ExactInductive { queries: proof.queries.len() }),
                Certificate::Drat(_) => None,
            };
            let kind = describe(certificate, proof_dir, "", out)?;
            writeln!(out, "PROVED EQUIVALENT: exact UNSAT for the declared contract and selected view\nCertificate: {kind}")?;
            if let Some((source, dir)) = summary.zip(options.export_summary) {
                let evidence = evidence.ok_or("this certificate has no summary receipt form")?;
                let fixed = match source.parametric(&binary, &contract) {
                    Ok(fixed) => fixed,
                    Err(reason) => {
                        writeln!(out, "Summary receipt: none (exact export refused: {reason})")?;
                        return Ok(Outcome::NotProved);
                    }
                };
                let receipt = source.exact(narrowed, &kind, &fixed)?.write(dir, evidence)?;
                writeln!(out, "Summary receipt: {}/facts/summaries.jsonl entry={} sha1={} (exact: {kind})\nSpec artifact: {}/facts/{} sha1={}",
                    dir.display(), receipt.entry, receipt.receipt_sha1, dir.display(), receipt.spec, receipt.spec_sha1)?;
                writeln!(out, "Projection: {}", receipt.contract.domain)?;
            }
            Ok(Outcome::Success)
        }
        Verdict::ProvedPartial { certificate } => {
            let kind = describe(certificate, proof_dir, "", out)?;
            writeln!(out, "PROVED PARTIAL: every input on which the guest completes matches the spec; termination is not proved (no measure at every cut point)\nCertificate: {kind}")?;
            if options.export_summary.is_some() {
                writeln!(out, "Summary receipt: none (only a proof with termination is exported)")?;
                return Ok(Outcome::NotProved);
            }
            Ok(Outcome::Success)
        }
        Verdict::InvariantFailed(failure) => {
            writeln!(out, "INVARIANT FAILED (not a proof, not a counterexample of the contract):")?;
            out.write_all(contract::describe_failure(&failure).as_bytes())?;
            Ok(Outcome::NotProved)
        }
        Verdict::DifferentialPassed { cases, elapsed_ms } => {
            writeln!(out, "DIFFERENTIAL PASSED: {cases} cases in {elapsed_ms} ms (not a proof)")?;
            if let Some((source, dir)) = summary.zip(options.export_summary) {
                let evidence = Verification::CraneliftDifferential { cases, seed: seed.expect("differential test seed") };
                let receipt = source.write(dir, evidence)?;
                writeln!(out, "Summary receipt: {}/facts/summaries.jsonl entry={} sha1={}\nSpec artifact: {}/facts/{} sha1={}",
                    dir.display(), receipt.entry, receipt.receipt_sha1, dir.display(), receipt.spec, receipt.spec_sha1)?;
                writeln!(out, "Projection: {}\nTest domain: {}", receipt.contract.domain, receipt.contract.test_domain)?;
            }
            Ok(Outcome::Success)
        }
        Verdict::Counterexample(item) => {
            let witness = contract::encode_witness(&item, &contract, aligned, seed)?;
            if let Some(path) = options.counterexample { write_file(path, &witness)?; }
            writeln!(out, "COUNTEREXAMPLE: concrete observations differ; replay with --replay FILE and the same guest, spec, contract and view")?;
            out.write_all(&witness)?;
            Ok(Outcome::Counterexample)
        }
    }
}

/// The certificate's description; DRAT proofs are written to `proof_dir` (prefixed by
/// `prefix` inside an inductive proof).
fn describe(certificate: Certificate, proof_dir: Option<&Path>, prefix: &str, out: &mut impl Write) -> Result<String> {
    Ok(match certificate {
        Certificate::Drat(proof) => {
            let dir = proof_dir.ok_or("INCONCLUSIVE: DRAT certificate without a proof directory")?;
            fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
            let (cnf, drat) = (dir.join(format!("{prefix}miter.cnf")), dir.join(format!("{prefix}proof.drat")));
            write_file(&cnf, &proof.dimacs)?;
            write_file(&drat, &proof.drat)?;
            writeln!(out, "Proof artifacts: {} and {}", cnf.display(), drat.display())?;
            "DRAT refutation".to_string()
        }
        Certificate::SmtUnsat => "sat-smt UNSAT".to_string(),
        Certificate::Exhaustive { domain_size } => format!("exhaustive evaluation of {domain_size} inputs"),
        Certificate::Inductive(proof) => {
            let cuts: Vec<String> = proof.cuts.iter().map(|b| format!("bb{b}")).collect();
            let mut kinds = std::collections::BTreeMap::<String, usize>::new();
            let count = proof.queries.len();
            for (i, query) in proof.queries.into_iter().enumerate() {
                let kind = describe(query.certificate, proof_dir, &format!("{prefix}obligation{i}-"), out)?;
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
        let mut rom = demo::fixture_rom(&parse_elf(elf)?)?;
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
        tmp.file("pokeemerald.gba", &demo::fixture_rom(&gba_image::parse_elf(elf)?)?)?;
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

        // CalculateChecksum proves, but reads its buffer through an input-dependent
        // address that could alias the stack window at the proof's SP: export refused.
        let refused = tmp.path("refused");
        let args = ["--demo", "CalculateChecksum", "--real", "--checkout", checkout, "--entry-range", "r1=0:4"];
        let (status, out) = run(&[&args[..], &["--export-summary", &refused]].concat())?;
        assert_eq!(status, Outcome::NotProved, "{out}");
        assert!(out.contains("PROVED EQUIVALENT") && out.contains("exact export refused") && out.contains("input-dependent address"), "{out}");
        // Narrowing a register that already has a precondition keeps one guard.
        let source = demo::load("CalculateChecksum", Some(Path::new(checkout)), false, false, 4096, true)?.export.ok_or("no export source")?;
        let narrowed = source.exact(Some((ir_core::ast::RegId(1), 0..=4)), "test", "test")?;
        let r1: Vec<_> = narrowed.projection.preconditions.iter().filter(|p| p.register == 1).map(|p| p.constraint).collect();
        assert_eq!(r1, [ir_analysis::project::ValueConstraint::UnsignedRange { min: 0, max: 4 }]);

        // The fixture's division loop proves inductively (the CLI's --real loop labels are
        // the real helpers'). Its receipt binds, but __modsi3 reads the remainder r1 after
        // the call, which the receipt only clobbers: the call is kept.
        let demo::Loaded { binary, spec, mut contract, export, .. } =
            demo::load("__udivsi3", Some(Path::new(checkout)), false, false, 4096, true)?;
        contract.loops = demo::loop_annotations("__udivsi3", None, &binary, demo::Style::Quotient, false)?;
        let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = super::exact(&binary, &spec, &contract, ExactLimits::default())? else {
            return Err("the fixture division loop did not prove".into());
        };
        let udiv = tmp.path("udiv");
        let source = export.ok_or("no export source")?;
        let fixed = source.parametric(&binary, &contract)?;
        let source = source.exact(None, "inductive", &fixed)?;
        source.write(Path::new(&udiv), Verification::ExactInductive { queries: proof.queries.len() })?;
        let caller = ["--real", "--checkout", checkout, "--symbol", "__modsi3", "--private-stack", "--reach", "bb0"];
        let (_, text) = checked(&[&caller[..], &["--callee-summary", &udiv]].concat())?;
        assert!(text.contains("0 applied") && text.contains("call to __udivsi3 at 0x080001d6 kept: continuation may observe unmodeled register outputs: r1"), "{text}");

        let fuzz = tmp.path("fuzz");
        run(&["--demo", "SanitizeItemId", "--real", "--checkout", checkout, "--fuzz", "--export-summary", &fuzz])?;
        let error = checked(&[&getter[..], &["--reach", "bb0", "--callee-summary", &fuzz]].concat()).expect_err("a differential receipt is not a proof");
        assert!(error.to_string().contains("differential evidence"), "{error}");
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
        ] {
            assert!(cli::parse(args).is_err(), "accepted {args:?}");
        }
    }
}
