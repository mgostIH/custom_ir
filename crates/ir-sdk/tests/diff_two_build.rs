//! Three independently optimized Thumb-1 images, their ELF maps and shared specs.
//! No compiler, C source, network, or commercial ROM participates in this test.
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
};

use ir_sat::{
    receipt::{ExactMethod, Refusal},
    spec::{Byte, ByteSpan, Contract, Region, RegionKind},
};
use ir_sdk::{
    Gba, MxcsrPolicy, Program,
    index::{IndexBuildRequest, IndexOutput, diff},
    verify::{self, ReceiptSession},
};
use serde_json::{Value, json};
#[path = "index_support/gba_contract.rs"]
mod gba_contract;
#[path = "index_support/mod.rs"]
mod support;
type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
fn key(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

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
        Ok(Self {
            dir,
            elf,
            rom,
            receipt,
        })
    }

    fn open(&self) -> Result<Program<Gba>> {
        Ok(Program::<Gba>::open_gba(&self.rom, Some(&self.elf))?)
    }
    fn index(&self, path: &Path) -> Result<ir_index::Index> {
        let p = self.open()?;
        let mut req = IndexBuildRequest::new(&p);
        req.output = Some(IndexOutput::new(path));
        Ok(req.build()?.artifact)
    }
}
fn stack(size: usize) -> Region {
    Region::absolute(
        0x0300_7f00 - size as u64,
        vec![Byte::ANY; size],
        RegionKind::Ram,
    )
    .expect("stack")
}
fn spec(path: &Path) -> Result<ir_core::ast::Function> {
    Ok(ir_core::text::parse(&fs::read_to_string(path)?).map_err(|e| e.to_string())?)
}
fn certify_manifest(proof: &Path) -> Result<()> {
    use ir_sat::receipt::wire::{self, EvidenceRecord, ExactRecord};
    let manifest: wire::Manifest = wire::decode(&fs::read(proof.join("manifest.json"))?)?;
    assert_eq!(manifest.format, wire::PACKAGE);
    assert_eq!(manifest.nodes.len(), 2);

    assert_eq!(manifest.roots.len(), 1);
    for node in manifest
        .nodes
        .iter()
        .filter(|n| manifest.roots.contains(&n.proof))
    {
        let record: wire::ProofRecord = wire::decode(&fs::read(
            proof.join(format!("proofs/{}.json", key(&node.proof))),
        )?)?;
        assert_eq!(record.format, wire::DAG);
        assert_eq!(record.dependencies.len(), 1);
        let EvidenceRecord::Exact(ExactRecord::ExactSatDrat { cnf, drat, .. }) = record.evidence
        else {
            return Err("missing DRAT".into());
        };
        let artifact = |hash: &[u8; 32], suffix: &str| -> Result<_> {
            let data = fs::read(proof.join(format!("artifacts/{}.{suffix}", key(hash))))?;
            assert_eq!(arch_common::sha256::digest(&data), *hash);
            Ok(data)
        };
        let cnf = artifact(&cnf, "cnf")?;
        let drat = artifact(&drat, "drat")?;

        assert!(cnf.starts_with(b"p cnf") && !drat.is_empty());
    }
    Ok(())
}

fn refuse_unmatched_contract(build: &Build, contract: &Contract, caller_spec: &Path) -> Result<()> {
    let p = build.open()?;
    let caller = p.function_by_name("caller")?;
    let rejected = build.dir.join("rejected");
    fs::create_dir(&rejected)?;
    let manifest = rejected.join("manifest.json");
    let table = &contract.regions[1];
    let at = table.absolute_base()?;
    let n = table.bytes.len();
    for name in ["missing", "short", "mirrored", "incorrect", "symbolic"] {
        let mut bad = contract.clone();
        let bad_table = &mut bad.regions[1];
        match name {
            "missing" => {
                bad.regions.remove(1);
            }
            "short" => {
                bad_table.span = ByteSpan::absolute(at, n as u64 - 1)?;
                bad_table.bytes.pop();
            }
            "mirrored" => bad_table.span = ByteSpan::absolute(at + 0x0200_0000, n as u64)?,
            "incorrect" => bad_table.bytes[n - 1].value ^= 0x80,
            "symbolic" => bad_table.bytes.fill(Byte::ANY),
            _ => unreachable!(),
        }
        fs::copy(build.dir.join("proof/manifest.json"), &manifest)?;
        verify::retire_package_dirs(Some(&build.receipt), [Some(&rejected), None])?;
        let res = caller
            .verification(spec(caller_spec)?, bad)
            .dependencies(&build.receipt)
            .method(ExactMethod::ExactSatDrat)
            .publish(&rejected);
        assert!(
            matches!(res, Err(Refusal::MappingMismatch)),
            "{name}: {:?}",
            res.err()
        );
        assert!(!manifest.exists());
    }
    let manifest = build.receipt.join("manifest.json");
    let good = fs::read(&manifest)?;
    let mut clipped: Value = serde_json::from_slice(&good)?;
    clipped["memory"] = json!([{"start":at,"end":at+n as u64,"kind":"mutable"}]);
    fs::write(&manifest, serde_json::to_vec(&clipped)?)?;
    assert!(ReceiptSession::load_program(&build.receipt, &p, MxcsrPolicy::Checked).is_err());
    fs::write(manifest, good)?;
    Ok(())
}
#[test]
fn reuse_the_spec_never_the_receipt() -> Result<()> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let evidence = std::env::var_os("CUSTOM_IR_FIXTURE_EVIDENCE").map(PathBuf::from);
    let root = evidence
        .clone()
        .unwrap_or_else(|| std::env::temp_dir().join(format!("multi-opt-{}", std::process::id())));
    fs::create_dir(&root)?;
    let builds = BUILDS
        .into_iter()
        .map(|name| Build::new(&root, &fixture, name))
        .collect::<Result<Vec<_>>>()?;
    let helper_spec = fixture.join("helper.ir");
    let caller_spec = fixture.join("caller.ir");
    let bounded_spec = fixture.join("bounded.ir");
    let mut machine_bodies = std::collections::BTreeSet::new();
    for (name, build) in BUILDS.into_iter().zip(&builds) {
        let rom = fs::read(&build.rom)?;
        let elf_bytes = fs::read(&build.elf)?;

        let p = build.open()?;
        let symbols = ir_image::elf::link_symbols(&elf_bytes)?;
        let symbol = |name| symbols.iter().find(|s| s.name == name).expect("symbol");
        let readonly = |name| gba_contract::readonly(&p, &elf_bytes, name);
        // The loop has no relocations: distinct bodies cannot be explained
        // away as address fix-ups in a relink of the same object.
        let loop_code = symbol("bounded");
        let offset = usize::try_from((loop_code.address & !1) - gba_image::ROM)?;
        assert!(
            machine_bodies.insert(rom[offset..offset + usize::try_from(loop_code.size)?].to_vec()),
            "{name}"
        );

        let bounded = p.function_by_name("bounded")?;
        let contract = gba_contract::interface(
            bounded.pc(),
            if name == "A" { vec![stack(16)] } else { vec![] },
        );
        assert!(
            bounded
                .verification(spec(&bounded_spec)?, contract)
                .publish(&build.dir.join("bounded-proof"))
                .map_err(|e| e.to_string())?
                .scope()
                .is_closed_total()
        );
        let idx = build.dir.join("index.gz");
        let index = build.index(&idx)?;
        let callback = support::query(&idx, "--indirect-sites", Some("dispatch"));
        assert!(
            callback.contains("TrampolineCall Field Corroborated targets=1"),
            "{name}: {callback}"
        );
        assert!(
            callback.contains(&format!("{:#x}/ctx1", symbol("helper").address & !1)),
            "{name}: {callback}"
        );

        let dispatch = index
            .functions
            .iter()
            .find(|f| f.name == "dispatch")
            .expect("dispatch");
        let sites = dispatch.joined().indirect_sites.as_ref().expect("veneer");
        let veneer = sites
            .iter()
            .find(|site| site.kind == ir_index::SiteKind::TrampolineCall)
            .expect("indirect site");
        assert_eq!(veneer.targets.len(), 1);
        assert!(veneer.source.is_some());
        let switch = support::query(&idx, "--indirect-sites", Some("choose"));
        if matches!(name, "B" | "C") {
            assert!(
                switch.contains("IndirectJump") && switch.contains("Exhaustive targets=8"),
                "{name}: {switch}"
            );
        } else {
            assert!(switch.trim().is_empty(), "{name}: {switch}");
        }

        for (global, expected) in [
            ("counter", ir_workbench::claim::Outcome::Refuted),
            ("state", ir_workbench::claim::Outcome::Holds),
        ] {
            let obs = format!("mem:{:#x}:4", symbol(global).address);
            let report = p
                .function_by_name("sample")?
                .check()
                .ordinary_ram()
                .depends_on("bb0", "r0", obs)
                .run()?;
            assert_eq!(report.outcome(), expected);
        }

        let (literal, table) = (readonly("helper"), readonly("key"));
        let mut regions = vec![literal.clone(), table.clone()];
        if name == "A" {
            regions.push(stack(8));
        }

        let helper = p.function_by_name("helper")?;
        let contract = gba_contract::interface(helper.pc(), regions);
        let make = || -> Result<_> {
            Ok(helper
                .verification(spec(&helper_spec)?, contract.clone())
                .method(ExactMethod::ExactSatDrat))
        };
        assert!(
            make()?
                .publish(&build.receipt)
                .map_err(|e| e.to_string())?
                .scope()
                .is_closed_total()
        );
        if name == "B" {
            use ir_sat::receipt::wire;
            let proof = build.dir.join("helper-proof");

            make()?.publish(&proof).map_err(|e| e.to_string())?;
            let manifest: wire::Manifest = wire::decode(&fs::read(proof.join("manifest.json"))?)?;
            let subject: wire::SubjectRecord = wire::decode(&fs::read(
                proof.join(format!("subjects/{}.json", key(&manifest.nodes[0].subject))),
            )?)?;
            assert!(subject.machine_bytes.is_some());
            assert_eq!(subject.entry.1, symbol("helper").address & !1);
            let project = build.dir.join("plain-project");
            fs::create_dir(&project)?;
            let digest: String = arch_common::image_sha1(&rom)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            fs::write(
                project.join("manifest.json"),
                serde_json::to_vec(
                    &json!({"version":1,"sha1":digest,"isa":"gba","abi":"aapcs","contracts":[]}),
                )?,
            )?;

            ir_workbench::workspace::Identity::image(p.image()).load_project(&project)?;
            assert!(ReceiptSession::load_program(&project, &p, MxcsrPolicy::Checked).is_err());
            let manifest = build.receipt.join("manifest.json");
            let before = fs::read(&manifest)?;
            assert!(
                verify::retire_package_dirs(
                    Some(&build.receipt),
                    [Some(&build.dir.join("./receipts")), None]
                )
                .is_err()
            );
            assert_eq!(fs::read(manifest)?, before);
            let other = build.dir.join("other");
            fs::create_dir(&other)?;
            fs::copy(proof.join("manifest.json"), other.join("manifest.json"))?;
            verify::retire_package_dirs(None, [Some(&proof), Some(&other)])?;
            assert!(!proof.join("manifest.json").exists() && !other.join("manifest.json").exists());
        }
        let proof = build.dir.join("proof");
        let caller = p.function_by_name("caller")?;
        let contract = gba_contract::interface(caller.pc(), vec![literal, table, stack(64)]);
        let make = || -> Result<_> {
            Ok(caller
                .verification(spec(&caller_spec)?, contract.clone())
                .method(ExactMethod::ExactSatDrat)
                .dependencies(&build.receipt))
        };
        let checked = make()?.publish(&proof).map_err(|e| e.to_string())?;
        assert!(checked.scope().is_closed_total());
        certify_manifest(&proof)?;
        assert!(
            make()?
                .admit(&proof)
                .map_err(|e| e.to_string())?
                .scope()
                .is_closed_total()
        );
        if name == "B" {
            refuse_unmatched_contract(build, &contract, &caller_spec)?;
        }
    }
    for build in &builds {
        let p = build.open()?;
        let symbols = fs::read(&build.elf)?;
        let caller = p.function_by_name("caller")?;
        let literal = |n| gba_contract::readonly(&p, &symbols, n);
        let contract = gba_contract::interface(
            caller.pc(),
            vec![literal("helper"), literal("key"), stack(64)],
        );
        for other in &builds {
            if build.dir != other.dir {
                let refusal = caller
                    .verification(spec(&caller_spec)?, contract.clone())
                    .method(ExactMethod::ExactSatDrat)
                    .dependencies(&other.receipt)
                    .admit(&build.dir.join("proof"))
                    .err()
                    .ok_or("foreign receipt admitted")?;
                assert!(
                    matches!(refusal, Refusal::ImageMismatch),
                    "{} vs {}: {refusal:?}",
                    build.dir.display(),
                    other.dir.display()
                );
            }
        }
    }

    if evidence.is_none() {
        fs::remove_dir_all(root)?;
    }
    Ok(())
}

#[test]
fn diff_three_optimization_indexes() -> Result<()> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let root = std::env::temp_dir().join(format!("multi-opt-diff-{}", std::process::id()));
    fs::create_dir(&root)?;
    let result = (|| {
        let mut indexes = Vec::new();
        for name in BUILDS {
            let build = Build::new(&root, &fixture, name)?;
            let index = build.dir.join("image.index");

            indexes.push(build.index(&index)?);
        }
        let workload = [
            "helper", "caller", "install", "dispatch", "choose", "sample", "bounded",
        ];
        for (a, b) in [(0, 1), (0, 2), (1, 2)] {
            let (left, right) = (&indexes[a], &indexes[b]);
            let d = diff::compare(left, right)?;
            let json = serde_json::to_string(&d)?;
            assert_eq!(json, serde_json::to_string(&diff::compare(left, right)?)?);
            let report: Value = serde_json::from_str(&json)?;
            assert_eq!(report["format"], "custom-ir-index-diff-v3");
            assert_ne!(report["before"]["sha1"], report["after"]["sha1"]);
            assert!(
                report["matched_functions"].as_u64().expect("match count") >= workload.len() as u64
            );

            let summary = serde_json::to_value(diff::Summary::new(&d, left, right, 3))?;
            assert_eq!(summary["format"], "custom-ir-index-diff-summary-v1");
            assert_eq!(summary["matched_functions"], report["matched_functions"]);
            assert_eq!(
                summary["changed_functions"].as_u64(),
                report["changed_functions"]
                    .as_array()
                    .map(|c| c.len() as u64)
            );
            assert!(
                summary["top"].as_array().is_some_and(|top| top.len() <= 3),
                "{summary}"
            );
            for key in ["added_functions", "removed_functions"] {
                for f in report[key].as_array().expect("function delta") {
                    assert!(
                        !workload.contains(&f["name"].as_str().expect("fixture name")),
                        "{json}"
                    );
                }
            }
            let changes = report["changed_functions"]
                .as_array()
                .expect("changed functions");
            let choose = changes
                .iter()
                .find(|f| f["before"]["name"] == "choose")
                .unwrap_or_else(|| panic!("missing switch delta: {json}"));
            assert_eq!(choose["matched_by"], "name");
            assert_ne!(choose["before"]["entry"], choose["after"]["entry"]);
            let sites = &choose["indirect_sites"];
            if a == 0 {
                // -O0's branch tree becomes an eight-target switch in both optimized images.
                assert!(
                    sites["removed"]
                        .as_array()
                        .expect("removed sites")
                        .is_empty(),
                    "{json}"
                );
                let added = sites["added"].as_array().expect("added sites");
                assert_eq!(added.len(), 1, "{json}");
                assert_eq!(added[0]["kind"], "indirect_jump");
                assert_eq!(added[0]["completeness"], "exhaustive");
                assert_eq!(
                    added[0]["targets"].as_array().expect("switch cases").len(),
                    8
                );
            } else {
                // The optimized images both have the switch, but its local target PCs differ.
                let jump = sites["changed"]
                    .as_array()
                    .expect("changed sites")
                    .iter()
                    .find(|s| s["after"]["kind"] == "indirect_jump")
                    .expect("matched switch site");
                for side in ["before", "after"] {
                    assert_eq!(
                        jump[side]["targets"]
                            .as_array()
                            .expect("switch cases")
                            .len(),
                        8,
                        "{json}"
                    );
                }
                assert!(
                    !jump["targets"]["added"]
                        .as_array()
                        .expect("added targets")
                        .is_empty(),
                    "{json}"
                );
                assert!(
                    !jump["targets"]["removed"]
                        .as_array()
                        .expect("removed targets")
                        .is_empty(),
                    "{json}"
                );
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

            let mut out = Vec::new();
            d.text(&mut out)?;
            let text = String::from_utf8(out)?;
            assert!(
                text.contains("~ choose@")
                    && text.contains("IndirectJump")
                    && text.contains("targets=8"),
                "{text}"
            );
        }

        let identical = serde_json::to_string(&diff::compare(&indexes[0], &indexes[0])?)?;
        assert_eq!(
            serde_json::from_str::<Value>(&identical)?["changed_functions"],
            json!([])
        );
        Ok(())
    })();
    let cleanup = fs::remove_dir_all(root);
    result.and_then(|()| Ok(cleanup?))
}
