//! Prove or test an explicit interface between a lifted guest and a mnemonic IR specification.
use std::{error::Error, fs, io::{self, Write}, path::Path, process::ExitCode};

use ir_sat::spec::{Counterexample, Verdict, differential_with_register_cases, exact, replay};

#[path = "verify/cli.rs"]
mod cli;
#[path = "verify/contract.rs"]
mod contract;
#[path = "verify/demo.rs"]
mod demo;
#[path = "verify/export.rs"]
mod export;
#[path = "verify/load.rs"]
mod load;

use cli::{Check, Guest, Input, Real};

#[derive(Debug, PartialEq, Eq)]
enum Outcome { Success, Counterexample, Skipped }

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match run_to(&args, &mut io::stdout().lock()) {
        Ok(Outcome::Success | Outcome::Skipped) => ExitCode::SUCCESS,
        Ok(Outcome::Counterexample) => ExitCode::from(1),
        Err(error) => {
            eprintln!("verify_spec: {error}");
            ExitCode::from(2)
        }
    }
}

fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome> {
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
        Input::Demo { name, real, mutant } => {
            let (domain, layer) = demo::domain(name, aligned)?;
            let checkout = match real {
                None => None,
                Some(Real::Checkout(path)) => Some(path),
                Some(Real::DefaultCheckout) => {
                    let path = Path::new(cli::DEFAULT_REAL);
                    for image in ["pokeemerald.elf", "pokeemerald.gba"] {
                        if !path.join(image).try_exists()? {
                            if options.export_summary.is_some() {
                                return Err(format!("cannot export {name}: missing {image} in {}", path.display()).into());
                            }
                            writeln!(out, "SKIPPED {name}: missing {image} in {}; no fixture substituted", path.display())?;
                            return Ok(Outcome::Skipped);
                        }
                    }
                    Some(path)
                }
            };
            let demo::Loaded { binary, spec, contract, samples, export } = demo::load(
                name, checkout, mutant, aligned, options.lift_budget, options.export_summary.is_some(),
            )?;
            let origin = if checkout.is_some() { "real paired ELF/ROM" } else { "embedded offline fixture" };
            writeln!(out, "Demo: {name} ({origin}{})\nView: {layer} of {view}\nDomain: {domain}", if mutant { ", mutant spec" } else { "" })?;
            (binary, spec, contract, samples, export)
        }
    };
    writeln!(out, "Data buses: binary={:?}, spec={:?}", contract.binary_bus, contract.spec_bus)?;
    let (result, proof_dir, seed) = match options.check {
        Check::Exact { limits, proof_dir } => (exact(&binary, &spec, &contract, limits), proof_dir, None),
        Check::Differential(test) => {
            writeln!(out, "Testing {} cases (seed {:#x}, block budget {} per run)", test.cases, test.seed, test.block_budget)?;
            (differential_with_register_cases(&binary, &spec, &contract, test, |case| samples.overrides(case)), None, Some(test.seed))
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
        Verdict::ProvedEquivalent { proof } => {
            if let Some(dir) = proof_dir {
                fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
                write_file(&dir.join("miter.cnf"), &proof.dimacs)?;
                write_file(&dir.join("proof.drat"), &proof.drat)?;
                writeln!(out, "Proof artifacts: {}/miter.cnf and {}/proof.drat", dir.display(), dir.display())?;
            }
            writeln!(out, "PROVED EQUIVALENT: exact UNSAT for the declared contract and selected view")?;
            Ok(Outcome::Success)
        }
        Verdict::DifferentialPassed { cases, elapsed_ms } => {
            writeln!(out, "DIFFERENTIAL PASSED: {cases} cases in {elapsed_ms} ms (not a proof)")?;
            if let Some((source, dir)) = summary.zip(options.export_summary) {
                let receipt = source.write(dir, cases, seed.expect("differential test seed"))?;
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

        let mut raw = vec![0; (load::FIXTURE_ENTRY - emerald_save::cartridge::ROM) as usize];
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
        let mut raw = vec![0; (load::FIXTURE_ENTRY - emerald_save::cartridge::ROM) as usize];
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
            let mut rom = vec![0; (load::FIXTURE_ENTRY - emerald_save::cartridge::ROM) as usize];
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
        use emerald_save::cartridge::parse_elf;
        use ir_analysis::project::{Project, Verification};

        let tmp = Temp::new()?;
        let elf = include_bytes!("verify/data/thumb.elf");
        tmp.file("pokeemerald.elf", elf)?;
        let mut rom = demo::fixture_rom(&parse_elf(elf)?)?;
        let rom_path = tmp.file("pokeemerald.gba", &rom)?;
        let dir = tmp.path("receipt-project");
        let failed = tmp.path("failed-project");
        let checkout = tmp.0.to_str().ok_or("temporary path is not UTF-8")?;
        let args = ["--demo", "SanitizeItemId", "--real", checkout, "--fuzz"];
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
        ] {
            assert!(cli::parse(args).is_err(), "accepted {args:?}");
        }
    }
}
