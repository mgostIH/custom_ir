//! Three independently optimized Thumb-1 images, their ELF maps and shared specs.
//! No compiler, C source, network, or commercial ROM participates in this test.
use std::{error::Error, fs, path::{Path, PathBuf}, process::Command};
use object::{Object, ObjectSymbol};
use sat_types::dimacs::{ParseOptions, parse_dimacs};
use serde_json::{Value, json};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
fn cli(args: &[&str], code: i32) -> Result<String> {
    let run = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output()?;
    assert_eq!(run.status.code(), Some(code), "{args:?}\n{}\n{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    Ok(String::from_utf8(run.stdout)?)
}
fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 test path") }
fn sha(bytes: &[u8]) -> String { arch_common::image_sha1(bytes).iter().map(|b|format!("{b:02x}")).collect() }

const BUILDS: [&str; 3] = ["A", "B", "C"]; // -O0, -O2, -Os

struct Build {
    dir: PathBuf,
    elf: PathBuf,
    rom: PathBuf,
    receipt: PathBuf,
}

impl Build {
    fn new(root: &Path, fixture: &Path, build: &str) -> Result<Self> {
        let dir = root.join(build);
        fs::create_dir(&dir)?;
        let elf = dir.join("pokeemerald.elf");
        let rom = dir.join("pokeemerald.gba");
        fs::copy(fixture.join(format!("{build}.elf")), &elf)?;
        fs::copy(fixture.join(format!("{build}.gba")), &rom)?;
        let receipt = dir.join("receipts");
        Ok(Self { dir, elf, rom, receipt })
    }

    fn verify<'a>(&'a self, symbol: &'a str) -> [&'a str; 7] {
        ["verify", "--elf", path(&self.elf), "--rom", path(&self.rom), "--symbol", symbol]
    }

    fn check<'a>(&'a self, symbol: &'a str) -> [&'a str; 6] {
        ["check", "--real", "--checkout", path(&self.dir), "--symbol", symbol]
    }

    fn contract(&self, symbol: &str, regions: Value) -> Result<PathBuf> {
        let mut contract: Value = serde_json::from_str(&cli(&[&self.verify(symbol)[..], &["--scaffold-contract"]].concat(), 0)?)?;
        contract["regions"] = regions;
        let path = self.dir.join(format!("{symbol}-contract.json"));
        fs::write(&path, serde_json::to_vec_pretty(&contract)?)?;
        Ok(path)
    }
}

fn stack(count: usize) -> Value {
    json!({"kind":"ram", "base":0x0300_7f00-count, "bytes":[{"fill":{"count":count,"value":0,"free":255}}]})
}

fn exact_total(report: &str) -> Result<Value> {
    let result: Value = serde_json::from_str(report)?;
    assert_eq!((&result["verdict"], &result["termination"]), (&json!("proved_equivalent"), &json!("proved")), "{result}");
    Ok(result)
}

fn certify_manifest(proof: &Path, verdict: &Value) -> Result<()> {
    let manifest: Value = serde_json::from_slice(&fs::read(proof.join("proof-manifest.json"))?)?;
    assert_eq!(verdict["evidence_kind"], "exact_drat");
    assert_eq!(manifest["guest_sha1"], verdict["guest_ir_sha1"]);
    assert_eq!(manifest["spec_sha1"], verdict["spec_ir_sha1"]);
    assert_eq!(manifest["receipts"], verdict["imported_receipts"]);
    assert!(verdict["contract_sha1"].is_string());
    assert_eq!(manifest["contract_sha1"], verdict["contract_sha1"]);
    assert_eq!(manifest["receipts"].as_array().ok_or("expected receipts")?.len(), 1);
    let refs = manifest["refutations"].as_array().ok_or("expected refutations")?;
    assert!(refs.iter().any(|r| r["name"] == "miter"));
    for r in refs {
        let artifact = |kind| -> Result<_> {
            let bytes = fs::read(proof.join(r[kind].as_str().ok_or("missing proof path")?))?;
            assert_eq!(r[format!("{kind}_sha1")], sha(&bytes));
            Ok(bytes)
        };
        let cnf = artifact("cnf")?;
        let drat = artifact("drat")?;
        let parsed = parse_dimacs(&cnf, ParseOptions { relaxed: false }).map_err(|e| format!("invalid DIMACS: {e:?}"))?;
        sat_testkit::rup::check_drat_bounded(&parsed.cnf, std::str::from_utf8(&drat)?, 1 << 29)
            .map_err(|e| format!("invalid independent DRAT replay: {e}"))?;
    }
    Ok(())
}

fn refuse_unmatched_contract(build: &Build, caller_spec: &Path, contract: &Path, rom: &[u8], table: &Value) -> Result<()> {
    let original: Value = serde_json::from_slice(&fs::read(contract)?)?;
    let at = table["base"].as_u64().ok_or("missing ROM table base")?;
    let count = usize::try_from(table["from_rom"].as_u64().ok_or("missing ROM table size")?)?;
    let bytes = gba_image::rom_bytes(rom, at, count)?;
    let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let mut wrong = bytes.to_vec();
    wrong[count - 1] ^= 0x80; // one differing byte, even though the full range is mapped
    let negative_contract = build.dir.join("bad-caller-contract.json");
    let rejected_proof = build.dir.join("rejected-proof");
    fs::create_dir(&rejected_proof)?;
    let manifest = rejected_proof.join("proof-manifest.json");
    for (name, replacement, reason) in [
        ("missing-table", None, "must map immutable receipt reads"),
        ("short-table", Some(json!({"base":at,"kind":"read_only","from_rom":count-1})), "must map immutable receipt reads"),
        ("mirrored-table", Some(json!({"base":at+0x0200_0000,"kind":"read_only","bytes":[{"hex":hex(bytes)}]})), "must map immutable receipt reads"),
        ("incorrect-table", Some(json!({"base":at,"kind":"read_only","bytes":[{"hex":hex(&wrong)}]})), "does not fix"),
        ("symbolic-table", Some(json!({"base":at,"kind":"read_only","bytes":[{"fill":{"count":count,"value":0,"free":255}}]})), "does not fix"),
    ] {
        let mut bad = original.clone();
        let regions = bad["regions"].as_array_mut().ok_or("missing contract regions")?;
        if let Some(replacement) = replacement { regions[1] = replacement; } else { regions.remove(1); }
        fs::write(&negative_contract, serde_json::to_vec(&bad)?)?;
        fs::copy(build.dir.join("proof/proof-manifest.json"), &manifest)?;
        let report = cli(&[&build.verify("caller")[..], &["--spec",path(caller_spec),"--contract",path(&negative_contract),
            "--format","json","--require","exact-total","--callee-summary",path(&build.receipt),"--proof-dir",path(&rejected_proof)]].concat(), 2)?;
        let verdict: Value = serde_json::from_str(&report)?;
        assert_eq!(verdict["verdict"], "inconclusive");
        assert!(verdict["error"].as_str().is_some_and(|e| e.contains(reason)), "{name}: {report}");
        assert!(!manifest.exists(), "an incomplete run cannot leave a valid proof manifest");
        fs::write(build.dir.join(format!("{name}-refusal.json")), report)?;
    }
    // `check` has no verify-domain JSON; its readonly contract is the
    // matched cartridge narrowed by the receipt project's memory ranges.
    let manifest = build.receipt.join("manifest.json");
    let good = fs::read(&manifest)?;
    let mut clipped: Value = serde_json::from_slice(&good)?;
    clipped["memory"] = json!([{"start":at,"end":at+count as u64,"kind":"mutable"}]);
    fs::write(&manifest, serde_json::to_vec(&clipped)?)?;
    let check = cli(&[&build.check("caller")[..], &["--callee-summary",path(&build.receipt),"--emit-ir"]].concat(), 0)?;
    // The helper itself has no calls. Excluding its table must also prevent
    // the *caller preparation* pass from folding the direct ROM load.
    let helper = build.dir.join("helper-contract.json");
    let mut symbolic: Value = serde_json::from_slice(&fs::read(&helper)?)?;
    symbolic["regions"][1] = json!({"base":at,"kind":"read_only","bytes":[{"fill":{"count":count,"value":0,"free":255}}]});
    fs::write(&negative_contract, serde_json::to_vec(&symbolic)?)?;
    let spec = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build/helper.ir");
    let direct = cli(&[&build.verify("helper")[..], &["--spec",path(&spec),"--contract",path(&negative_contract),
        "--format","json","--callee-summary",path(&build.receipt)]].concat(), 1)?;
    assert_eq!(serde_json::from_str::<Value>(&direct)?["verdict"], "counterexample", "{direct}");
    fs::write(&manifest, good)?;
    assert!(check.contains("0 applied, 1 calls kept") && check.contains("lack exact immutable image coverage"), "{check}");
    Ok(())
}

#[test]
fn reuse_the_spec_never_the_receipt() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let evidence = std::env::var_os("CUSTOM_IR_FIXTURE_EVIDENCE").map(PathBuf::from);
    let root = evidence.clone().unwrap_or_else(|| std::env::temp_dir().join(format!("multi-opt-{}", std::process::id())));
    fs::create_dir(&root)?;
    let builds = BUILDS.into_iter().map(|name| Build::new(&root, &fixture, name)).collect::<Result<Vec<_>>>()?;
    let helper_spec = fixture.join("helper.ir");
    let caller_spec = fixture.join("caller.ir");
    let bounded_spec = fixture.join("bounded.ir");
    let mut machine_bodies = std::collections::BTreeSet::new();
    for (name, build) in BUILDS.into_iter().zip(&builds) {
        let rom = fs::read(&build.rom)?;
        let elf_bytes = fs::read(&build.elf)?;
        let file = object::File::parse(&*elf_bytes)?;
        let symbol = |name| file.symbols().find(|s| s.name() == Ok(name)).expect("ELF symbol");
        let readonly = |name| {
            let at = symbol(name);
            json!({"kind":"read_only", "base":at.address() & !1, "from_rom":at.size()})
        };
        // The loop has no relocations: distinct bodies cannot be explained
        // away as address fix-ups in a relink of the same object.
        let loop_code = symbol("bounded");
        let offset = usize::try_from((loop_code.address() & !1) - gba_image::ROM)?;
        assert!(machine_bodies.insert(rom[offset..offset+usize::try_from(loop_code.size())?].to_vec()), "{name}");
        let bounded = build.contract("bounded", if name == "A" { json!([stack(16)]) } else { json!([]) })?;
        let report = cli(&[&build.verify("bounded")[..], &["--contract",path(&bounded),"--spec",path(&bounded_spec),
            "--format","json","--require","exact-total"]].concat(), 0)?;
        exact_total(&report)?;
        fs::write(build.dir.join("bounded-verdict.json"), report)?;

        let idx = build.dir.join("index.gz");
        cli(&["inspect","--real","--checkout",path(&build.dir),"--index-all","--index-out",path(&idx)], 0)?;
        let callback = cli(&["query",path(&idx),"--indirect-sites","dispatch"], 0)?;
        assert!(callback.contains("TrampolineCall Field Corroborated targets=1"), "{name}: {callback}");
        assert!(callback.contains(&format!("{:#x}/ctx1", symbol("helper").address() & !1)), "{name}: {callback}");
        fs::write(build.dir.join("dispatch.txt"), callback)?;
        let switch = cli(&["query",path(&idx),"--indirect-sites","choose"], 0)?;
        if name == "B" {
            assert!(switch.contains("IndirectJump") && switch.contains("Exhaustive targets=8"), "{switch}");
        } else {
            assert!(switch.trim().is_empty(), "{name}: {switch}");
        }
        fs::write(build.dir.join("switch-sites.txt"), switch)?;
        if name == "C" {
            // Thumb-1 -Os lowers the switch into a call with an inline byte
            // table at LR. The thunk's transfer must remain unresolved.
            let brief = cli(&["inspect","--real","--checkout",path(&build.dir),"--symbol","choose","--format","brief"], 0)?;
            assert!(brief.lines().any(|line| line.contains("__gnu_thumb1_case_uqi") && line.contains("residual-indirect")), "{brief}");
            fs::write(build.dir.join("switch-brief.txt"), brief)?;
        }
        for (global, expected, exit) in [("counter","dependent",1),("state","independent",0)] {
            let obs = format!("bb0:r0:mem:{:#x}:4", symbol(global).address());
            let report = cli(&[&build.check("sample")[..], &["--ram","--depends-on",&obs,"--format","json"]].concat(), exit)?;
            assert_eq!(serde_json::from_str::<Value>(&report)?["observations"][0]["verdict"], expected, "{report}");
            fs::write(build.dir.join(format!("{global}.json")), report)?;
        }

        let (literal, table) = (readonly("helper"), readonly("key"));
        let mut regions = vec![literal.clone(), table.clone()];
        if name == "A" { regions.push(stack(8)); }
        let contract = build.contract("helper", json!(regions))?;
        let report = cli(&[&build.verify("helper")[..], &["--spec",path(&helper_spec),"--contract",path(&contract),
            "--require","exact-total","--export-summary",path(&build.receipt)]].concat(), 0)?;
        assert!(report.contains("Substitution: check/verify --callee-summary substitute")
            && report.contains("same sealed immutable bytes"), "{name}: {report}");
        assert_eq!(fs::read(build.receipt.join("facts/specs/helper.ir"))?, fs::read(&helper_spec)?);
        fs::write(build.dir.join("helper-verdict.txt"), report)?;

        let positive = cli(&[&build.check("caller")[..], &["--callee-summary",path(&build.receipt),"--private-stack","--emit-ir"]].concat(), 0)?;
        assert!(positive.contains("callee summaries: 1 applied, 0 calls kept"), "{name}: {positive}");
        fs::write(build.dir.join("check-summary.txt"), positive)?;
        let proof = build.dir.join("proof");
        let contract = build.contract("caller", json!([literal,table,stack(64)]))?;
        let report = cli(&[&build.verify("caller")[..], &["--spec",path(&caller_spec),"--contract",path(&contract),
            "--format","json","--require","exact-total","--callee-summary",path(&build.receipt),"--proof-dir",path(&proof)]].concat(), 0)?;
        certify_manifest(&proof, &exact_total(&report)?)?;
        fs::write(build.dir.join("caller-verdict.json"), report)?;
        if name == "B" {
            refuse_unmatched_contract(build, &caller_spec, &contract, &rom, &table)?;
            let report = cli(&["inspect","--real","--checkout",path(&build.dir),"--symbol","caller",
                "--project",path(&build.receipt),"--use-summaries","--format","brief"], 0)?;
            assert!(report.contains("1 scalar inlines; 0 stateful interfaces; 0 retained call sites"), "{report}");
        }
    }
    for (name, build) in BUILDS.into_iter().zip(&builds) {
        let contract = build.dir.join("caller-contract.json");
        for (other, foreign) in BUILDS.into_iter().zip(&builds).filter(|(other, _)| *other != name) {
            let check = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
                .args([&build.check("caller")[..], &["--callee-summary",path(&foreign.receipt),"--emit-ir"]].concat()).output()?;
            assert_eq!(check.status.code(), Some(2), "{name} accepted {other}");
            assert!(String::from_utf8_lossy(&check.stderr).contains("SHA-1 mismatch"));
            let refusal = cli(&[&build.verify("caller")[..], &["--spec",path(&caller_spec),"--contract",path(&contract),
                "--format","json","--require","exact-total","--callee-summary",path(&foreign.receipt)]].concat(), 2)?;
            let negative: Value = serde_json::from_str(&refusal)?;
            assert_eq!(negative["verdict"], "inconclusive");
            assert!(negative["error"].as_str().is_some_and(|s| s.contains("SHA-1 mismatch")), "{negative}");
            fs::write(build.dir.join(format!("foreign-{other}-receipt.json")), refusal)?;
        }
    }

    if evidence.is_none() { fs::remove_dir_all(root)?; }
    Ok(())
}
