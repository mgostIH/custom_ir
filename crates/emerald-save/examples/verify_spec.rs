//! Prove or test an explicit interface between a lifted guest and a mnemonic IR specification.
use std::{error::Error, fs, io::{self, Write}, path::Path, process::ExitCode};

use ir_sat::spec::{Counterexample, Verdict, differential, exact, replay};

#[path = "verify/cli.rs"]
mod cli;
#[path = "verify/contract.rs"]
mod contract;
#[path = "verify/demo.rs"]
mod demo;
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
    let (binary, spec, contract) = match options.input {
        Input::Files { guest, spec, contract } => {
            let view = if matches!(guest, Guest::Ir(_)) { "supplied mnemonic guest IR" } else { view };
            let layer = if matches!(guest, Guest::Ir(_)) { "" } else { "L0 of " };
            let binary = load::guest(guest, aligned, options.lift_budget)?;
            let spec = load::ir(spec)?;
            let contract = contract::read(contract)?;
            writeln!(out, "View: {layer}{view}")?;
            (binary, spec, contract)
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
                            writeln!(out, "SKIPPED {name}: missing {image} in {}; no fixture substituted", path.display())?;
                            return Ok(Outcome::Skipped);
                        }
                    }
                    Some(path)
                }
            };
            let loaded = demo::load(name, checkout, mutant, aligned, options.lift_budget)?;
            let origin = if checkout.is_some() { "real paired ELF/ROM" } else { "embedded offline fixture" };
            writeln!(out, "Demo: {name} ({origin}{})\nView: {layer} of {view}\nDomain: {domain}", if mutant { ", mutant spec" } else { "" })?;
            loaded
        }
    };
    writeln!(out, "Data buses: binary={:?}, spec={:?}", contract.binary_bus, contract.spec_bus)?;
    let (result, proof_dir, seed) = match options.check {
        Check::Exact { limits, proof_dir } => (exact(&binary, &spec, &contract, limits), proof_dir, None),
        Check::Differential(test) => {
            writeln!(out, "Testing {} cases (seed {:#x}, block budget {} per run)", test.cases, test.seed, test.block_budget)?;
            (differential(&binary, &spec, &contract, test), None, Some(test.seed))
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
    fn cli_rejects_missing_contract_and_ambiguous_or_irrelevant_options() {
        for args in [
            &["--fixture", "--spec", "spec.ir"][..],
            &["--rom", "game.gba", "--entry", "0x08000100", "--spec", "spec.ir", "--contract", "contract.json"],
            &["--elf", "game.elf", "--rom", "game.gba", "--entry", "0x08000100", "--symbol", "f", "--spec", "spec.ir", "--contract", "contract.json"],
            &["--guest-ir", "guest.ir", "--spec", "spec.ir", "--contract", "contract.json", "--assume-aligned-loads"],
            &["--demo", "f", "--fuzz", "--proof-dir", "proof"],
            &["--demo", "f", "--sat", "--seed", "1"],
            &["--demo", "f", "--sat", "--fuzz"],
        ] {
            assert!(cli::parse(args).is_err(), "accepted {args:?}");
        }
    }
}
