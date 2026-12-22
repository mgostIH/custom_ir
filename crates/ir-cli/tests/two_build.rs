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
fn key(bytes:&[u8])->String { bytes.iter().map(|b|format!("{b:02x}")).collect() }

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
    assert_eq!((&result["verdict"], &result["termination"]), (&json!("proved_equivalent"), &json!("Total")), "{result}");
    Ok(result)
}

fn certify_manifest(proof: &Path, verdict: &Value) -> Result<()> {
    use ir_sat::receipt::wire::{self,EvidenceRecord,ExactRecord};
    let manifest:wire::Manifest = wire::decode(&fs::read(proof.join("manifest.json"))?)?;
    assert_eq!(manifest.format,wire::PACKAGE);
    assert_eq!(verdict["exact_method"],"ExactSatDrat");
    assert_eq!(manifest.nodes.len(),2);
    assert_eq!(verdict["proof_dag"]["roots"][0],key(&manifest.roots[0]));
    for node in manifest.nodes.iter().filter(|n|manifest.roots.contains(&n.proof)) {
        let record:wire::ProofRecord = wire::decode(&fs::read(proof.join(format!("proofs/{}.json",key(&node.proof))))?)?;
        assert_eq!(record.format,wire::DAG);
        assert_eq!(record.dependencies.len(),1);
        let EvidenceRecord::Exact(ExactRecord::ExactSatDrat { cnf,drat,.. }) = record.evidence else { return Err("missing DRAT".into()) };
        let artifact = |hash:&[u8;32], suffix:&str| -> Result<_> {
            let data = fs::read(proof.join(format!("artifacts/{}.{suffix}",key(hash))))?;
            assert_eq!(arch_common::sha256::digest(&data),*hash);
            Ok(data)
        };
        let cnf = artifact(&cnf,"cnf")?;
        let drat = artifact(&drat,"drat")?;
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
    let manifest = rejected_proof.join("manifest.json");
    for (name, replacement, reason) in [
        ("missing-table", None, "MappingMismatch"),
        ("short-table", Some(json!({"base":at,"kind":"read_only","from_rom":count-1})), "MappingMismatch"),
        ("mirrored-table", Some(json!({"base":at+0x0200_0000,"kind":"read_only","bytes":[{"hex":hex(bytes)}]})), "MappingMismatch"),
        ("incorrect-table", Some(json!({"base":at,"kind":"read_only","bytes":[{"hex":hex(&wrong)}]})), "MappingMismatch"),
        ("symbolic-table", Some(json!({"base":at,"kind":"read_only","bytes":[{"fill":{"count":count,"value":0,"free":255}}]})), "MappingMismatch"),
    ] {
        let mut bad = original.clone();
        let regions = bad["regions"].as_array_mut().ok_or("missing contract regions")?;
        if let Some(replacement) = replacement { regions[1] = replacement; } else { regions.remove(1); }
        fs::write(&negative_contract, serde_json::to_vec(&bad)?)?;
        fs::copy(build.dir.join("proof/manifest.json"), &manifest)?;
        let report = cli(&[&build.verify("caller")[..], &["--spec",path(caller_spec),"--contract",path(&negative_contract),
            "--format","json","--require","exact-total","--callee-summary",path(&build.receipt),"--proof-dir",path(&rejected_proof)]].concat(), 2)?;
        let verdict: Value = serde_json::from_str(&report)?;
        assert_eq!(verdict["verdict"], "inconclusive");
        assert!(verdict["refusal"]["kind"].as_str() == Some(reason) || verdict["error"].as_str().is_some_and(|e| e.contains(reason)), "{name}: {report}");
        assert!(!manifest.exists(), "an incomplete run cannot leave a valid proof manifest");
        fs::write(build.dir.join(format!("{name}-refusal.json")), report)?;
    }
    // The untrusted package may not redefine the guest mapping.
    let manifest = build.receipt.join("manifest.json");
    let good = fs::read(&manifest)?;
    let mut clipped:Value = serde_json::from_slice(&good)?;
    clipped["memory"] = json!([{"start":at,"end":at+count as u64,"kind":"mutable"}]);
    fs::write(&manifest,serde_json::to_vec(&clipped)?)?;
    let report = cli(&[&build.verify("caller")[..], &["--spec",path(caller_spec),"--contract",path(contract),"--format","json","--callee-summary",path(&build.receipt)]].concat(),2)?;
    assert_eq!(serde_json::from_str::<Value>(&report)?["verdict"],"inconclusive");
    fs::write(&manifest,good)?;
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
        let ir = cli(&["inspect","--real","--checkout",path(&build.dir),"--symbol","dispatch",
            "--root-only","--index",path(&idx),"--format","ir-json"], 0)?;
        let ir: Value = serde_json::from_str(&ir)?;
        let functions = ir["functions"].as_array().expect("root-only functions");
        assert_eq!(functions.len(), 1);
        let root = &functions[0];
        let trampoline = root["indexed_indirect_sites"].as_array().expect("function sites").iter()
            .find(|site| site["kind"] == "trampoline_call").expect("indexed veneer site");
        assert!(root["blocks"].as_array().expect("blocks").iter().any(|block|
            block["terminator"]["op"] == "call" && block["indexed_indirect_sites"].as_array()
                .is_some_and(|sites| sites.contains(trampoline))), "{name}: {ir}");
        fs::write(build.dir.join("dispatch.txt"), callback)?;
        let switch = cli(&["query",path(&idx),"--indirect-sites","choose"], 0)?;
        if matches!(name, "B" | "C") {
            assert!(switch.contains("IndirectJump") && switch.contains("Exhaustive targets=8"), "{name}: {switch}");
        } else {
            assert!(switch.trim().is_empty(), "{name}: {switch}");
        }
        fs::write(build.dir.join("switch-sites.txt"), switch)?;
        if name == "C" {
            let brief = cli(&["inspect","--real","--checkout",path(&build.dir),"--symbol","choose","--format","brief"], 0)?;
            assert_eq!(brief.lines().filter(|line| line.contains("ROM-candidate/exhaustive")).count(), 8, "{brief}");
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
        assert!(report.contains("Checked Executable") && report.contains("custom-ir-receipts-v5"),"{name}: {report}");
        fs::write(build.dir.join("helper-verdict.txt"),report)?;
        if name == "B" {
            use ir_sat::receipt::wire;
            let proof = build.dir.join("helper-proof");
            let helper = [&build.verify("helper")[..], &["--spec",path(&helper_spec),"--contract",path(&contract)]].concat();
            cli(&[&helper[..], &["--proof-dir",path(&proof)]].concat(),0)?;
            let manifest: wire::Manifest = wire::decode(&fs::read(proof.join("manifest.json"))?)?;
            let subject: wire::SubjectRecord = wire::decode(&fs::read(proof.join(format!("subjects/{}.json",key(&manifest.nodes[0].subject))))?)?;
            assert!(subject.machine_bytes.is_some());
            assert_eq!(subject.entry.1,symbol("helper").address() & !1);
            let project = build.dir.join("plain-project");
            fs::create_dir(&project)?;
            let digest: String = arch_common::image_sha1(&rom).iter().map(|b|format!("{b:02x}")).collect();
            fs::write(project.join("manifest.json"),serde_json::to_vec(&json!({"version":1,"sha1":digest,"isa":"gba","abi":"aapcs","contracts":[]}))?)?;
            let check = |flag, status| cli(&[&build.check("helper")[..], &[flag,path(&project),"--reach","bb0","--format","json"]].concat(),status);
            check("--project",0)?;
            let rejected: Value = serde_json::from_str(&check("--callee-summary",2)?)?;
            assert_eq!(rejected["refusal"]["kind"],"UnavailableProof");
            assert!(!rejected["error"].as_str().expect("error").contains('{'));
            let input = build.receipt.join("manifest.json");
            let before = fs::read(&input)?;
            let collision = Command::new(env!("CARGO_BIN_EXE_custom-ir")).current_dir(&build.dir)
                .args(&helper).args(["--callee-summary",path(&build.receipt),"--proof-dir","receipts"]).output()?;
            assert_eq!(collision.status.code(),Some(2));
            assert_eq!(fs::read(&input)?,before);
            let output = build.dir.join("replacement");
            fs::create_dir(&output)?;
            fs::copy(&input,output.join("manifest.json"))?;
            cli(&[&build.verify("helper")[..], &["--spec","missing-spec.ir","--contract",path(&contract),
                "--proof-dir",path(&proof),"--export-summary",path(&output)]].concat(),2)?;
            for dir in [proof,output] { assert!(!dir.join("manifest.json").exists()); }
        }
        let proof = build.dir.join("proof");
        let contract = build.contract("caller", json!([literal,table,stack(64)]))?;
        let report = cli(&[&build.verify("caller")[..], &["--spec",path(&caller_spec),"--contract",path(&contract),
            "--format","json","--require","exact-total","--callee-summary",path(&build.receipt),"--proof-dir",path(&proof)]].concat(), 0)?;
        certify_manifest(&proof, &exact_total(&report)?)?;
        fs::write(build.dir.join("caller-verdict.json"), report)?;
        if name == "B" {
            refuse_unmatched_contract(build, &caller_spec, &contract, &rom, &table)?;
        }
    }
    for (name, build) in BUILDS.into_iter().zip(&builds) {
        let contract = build.dir.join("caller-contract.json");
        for (other, foreign) in BUILDS.into_iter().zip(&builds).filter(|(other, _)| *other != name) {
            let refusal = cli(&[&build.verify("caller")[..], &["--spec",path(&caller_spec),"--contract",path(&contract),
                "--format","json","--require","exact-total","--callee-summary",path(&foreign.receipt)]].concat(), 2)?;
            let negative: Value = serde_json::from_str(&refusal)?;
            assert_eq!(negative["verdict"], "inconclusive");
            assert_eq!(negative["refusal"]["kind"],"ImageMismatch","{negative}");
            fs::write(build.dir.join(format!("foreign-{other}-receipt.json")), refusal)?;
        }
    }

    if evidence.is_none() { fs::remove_dir_all(root)?; }
    Ok(())
}

#[test]
fn diff_three_optimization_indexes() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let root = std::env::temp_dir().join(format!("multi-opt-diff-{}", std::process::id()));
    fs::create_dir(&root)?;
    let result = (|| {
        let mut indexes = Vec::new();
        for name in BUILDS {
            let build = Build::new(&root, &fixture, name)?;
            let index = build.dir.join("image.index");
            cli(&["inspect", "--real", "--checkout", path(&build.dir), "--index-all",
                "--index-out", path(&index)], 0)?;
            indexes.push(index);
        }
        let workload = ["helper", "caller", "install", "dispatch", "choose", "sample", "bounded"];
        for (a, b) in [(0, 1), (0, 2), (1, 2)] {
            let (left, right) = (path(&indexes[a]), path(&indexes[b]));
            let args = ["diff", left, right, "--format", "json"];
            let json = cli(&args, 0)?;
            assert_eq!(json, cli(&args, 0)?, "{left} -> {right}: nondeterministic JSON");
            let report: Value = serde_json::from_str(&json)?;
            assert_eq!(report["format"], "custom-ir-index-diff-v3");
            assert_ne!(report["before"]["sha1"], report["after"]["sha1"]);
            assert!(report["matched_functions"].as_u64().expect("match count") >= workload.len() as u64);
            let summary: Value = serde_json::from_str(&cli(&["diff", left, right, "--summary", "--top", "3", "--format", "json"], 0)?)?;
            assert_eq!(summary["format"], "custom-ir-index-diff-summary-v1");
            assert_eq!(summary["matched_functions"], report["matched_functions"]);
            assert_eq!(summary["changed_functions"].as_u64(), report["changed_functions"].as_array().map(|c| c.len() as u64));
            assert!(summary["top"].as_array().is_some_and(|top| top.len() <= 3), "{summary}");
            for key in ["added_functions", "removed_functions"] {
                for f in report[key].as_array().expect("function delta") {
                    assert!(!workload.contains(&f["name"].as_str().expect("fixture name")), "{json}");
                }
            }
            let changes = report["changed_functions"].as_array().expect("changed functions");
            let choose = changes.iter().find(|f| f["before"]["name"] == "choose")
                .unwrap_or_else(|| panic!("missing switch delta: {json}"));
            assert_eq!(choose["matched_by"], "name");
            assert_ne!(choose["before"]["entry"], choose["after"]["entry"]);
            let sites = &choose["indirect_sites"];
            if a == 0 {
                // -O0's branch tree becomes an eight-target switch in both optimized images.
                assert!(sites["removed"].as_array().expect("removed sites").is_empty(), "{json}");
                let added = sites["added"].as_array().expect("added sites");
                assert_eq!(added.len(), 1, "{json}");
                assert_eq!(added[0]["kind"], "indirect_jump");
                assert_eq!(added[0]["completeness"], "exhaustive");
                assert_eq!(added[0]["targets"].as_array().expect("switch cases").len(), 8);
            } else {
                // The optimized images both have the switch, but its local target PCs differ.
                let jump = sites["changed"].as_array().expect("changed sites").iter()
                    .find(|s| s["after"]["kind"] == "indirect_jump").expect("matched switch site");
                for side in ["before", "after"] {
                    assert_eq!(jump[side]["targets"].as_array().expect("switch cases").len(), 8, "{json}");
                }
                assert!(!jump["targets"]["added"].as_array().expect("added targets").is_empty(), "{json}");
                assert!(!jump["targets"]["removed"].as_array().expect("removed targets").is_empty(), "{json}");
            }
            if let Some(dispatch) = changes.iter().find(|f| f["before"]["name"] == "dispatch")
                && let Some(sites) = dispatch["indirect_sites"].as_object()
            {
                for site in sites["changed"].as_array().expect("changed sites") {
                    assert_eq!(site["before"]["targets"][0]["name"], "helper");
                    assert_eq!(site["after"]["targets"][0]["name"], "helper");
                    assert_eq!(site["targets"], json!({"removed":[],"added":[]}));
                }
            }
            let text = cli(&["diff", left, right], 0)?;
            assert_eq!(text, cli(&["diff", left, right, "--format", "text"], 0)?);
            assert!(text.contains("~ choose@") && text.contains("IndirectJump") && text.contains("targets=8"), "{text}");
        }
        let identical = cli(&["diff", path(&indexes[0]), path(&indexes[0]), "--format", "json"], 0)?;
        assert_eq!(serde_json::from_str::<Value>(&identical)?["changed_functions"], json!([]));
        Ok(())
    })();
    let cleanup = fs::remove_dir_all(root);
    result.and_then(|()| Ok(cleanup?))
}
