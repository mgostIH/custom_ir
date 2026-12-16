use arch_common::{Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::{analyze_with_readonly, discover::{DiagnosticKind, EdgeEvidence, Limits}, view::IrView, frame::FrameContract, project::{CodeRange, ObjectKind, Project, RegisterBinding, TargetKind, TargetOrigin, ValueConstraint, ValuePrecondition, Verification, VerifiedSummary}};
use ir_report::{brief, dossier, dossier::Image, dossier::Input, dossier::Supplements};
use ir_core::{ast::Term, memory::MemoryContract, provenance::Address};
use serde_json::{Value, json};
use std::{fmt::Write as _, fs, path::{Path, PathBuf}, sync::atomic::{AtomicUsize, Ordering}};

const ROM: u64 = 0x0800_0000;
const ENTRY: Address = Address { context: THUMB, pc: ROM + 0x100 };
const IMAGE: &[u8] = include_bytes!("../../ir-analysis/tests/fixtures/project/image.gba");
const MANIFEST: &str = include_str!("../../ir-analysis/tests/fixtures/project/manifest.json");
const SUMMARY: &str = include_str!("../../ir-analysis/tests/fixtures/project/facts/summaries.jsonl");
const SPEC: &str = include_str!("../../ir-analysis/tests/fixtures/project/facts/specs/fixture.ir");
const TARGET: Address = Address { context: THUMB, pc: ROM + 0x108 };

fn fixture() -> Result<Project, String> {
    Project::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/project"))
}

#[test]
fn loader_ties_code_and_readonly_to_independent_admission() -> Result<(), String> {
    let project = fixture()?;
    let mut sha1 = String::new();
    for byte in image_sha1(IMAGE) { write!(sha1, "{byte:02x}").expect("valid test fixture"); }
    project.check_image(&sha1, "gba", "aapcs")?;
    assert!(project.check_image(&sha1, "mips", "o32").is_err());
    assert!(project.check_image(&"0".repeat(40), "gba", "aapcs").is_err());
    assert_eq!(project.function_name(ENTRY), Some("overlay_root"));
    assert_eq!(project.annotations.object_name(0x0200_0000, ObjectKind::Global), Some("fixture_state"));
    assert_eq!(project.annotations.struct_name(0x0200_0000, ObjectKind::Global), Some("FixtureState"));
    assert_eq!(project.manifest.frame_contract(), Some(FrameContract::AbiPrivateLocals));
    assert_eq!(project.manifest.memory_contract(), Some(MemoryContract::Normal));
    assert_eq!(project.manifest.selected_rule_packs().expect("declared fixture rule packs").names().collect::<Vec<_>>(), ["core", "idioms", "arch_arm"]);
    assert_eq!(project.summaries[0].verification, Verification::CraneliftDifferential { cases: 1, seed: 0 });
    assert!(project.specs["specs/fixture.ir"].contains("@fixture_return"));

    let allowed = CodeRange { context: THUMB.0, start: ENTRY.pc + 2, end: ENTRY.pc + 4 };
    let wrong_mode = CodeRange { context: ARM.0, ..allowed };
    let beyond_rom = CodeRange { context: THUMB.0, start: ENTRY.pc + 12, end: ENTRY.pc + 16 };
    assert_eq!(project.intersect_code(&[wrong_mode, beyond_rom, allowed]), [allowed]);
    assert!(project.admits_code(ENTRY, 2));
    assert!(!project.admits_code(ENTRY, 11));
    assert!(!project.admits_code(Address { context: ARM, ..ENTRY }, 4));
    assert!(!project.admits_code(Address { pc: ENTRY.pc + 12, ..ENTRY }, 2));
    let fake_data = [0; 4];
    assert!(project.readonly(&[(0x0200_0000, &fake_data), (0x0400_0000, &fake_data)]).is_empty());
    assert!(project.readonly(&[]).is_empty());
    assert_eq!(project.readonly(&[(ROM, IMAGE)]), [(ENTRY.pc + 12, &IMAGE[0x10c..0x110])]);
    let mut no_allowlist = project;
    no_allowlist.manifest.memory.retain(|range| range.kind != ir_analysis::project::MemoryKind::Immutable);
    assert_eq!(no_allowlist.readonly(&[(0x01ff_fffe, &[0; 8])]).iter().map(|(start, bytes)| (*start, bytes.len())).collect::<Vec<_>>(),
        [(0x01ff_fffe, 2), (0x0200_0004, 2)]);
    Ok(())
}

#[test]
fn project_edges_keep_the_fallback_and_annotations_only_label_evidence() -> Result<(), Box<dyn std::error::Error>> {
    let mut project = fixture()?;
    // A root the manifest names far from anything this run looks at.
    let elsewhere = Address { pc: ENTRY.pc + 0x4000, ..ENTRY };
    project.entries.insert(elsewhere, "far_away".into());
    let readonly = project.readonly(&[(ROM, IMAGE)]);
    let branch = Address { pc: ENTRY.pc + 4, ..ENTRY };
    let local = Address { pc: ENTRY.pc + 6, ..ENTRY };
    let external = Address { pc: ENTRY.pc + 8, ..ENTRY };
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let discovery = project.discover(&[ENTRY], &AAPCS, &readonly, limits, |address| {
        let Some(range) = project.manifest.code.iter().find(|range| range.contains(address, 2)) else { return Ok(None); };
        let start = (address.pc - ROM) as usize;
        let end = (range.end - ROM) as usize;
        Gba.lift(Window { address, bytes: &IMAGE[start..end] }).map(Some)
    }, None)?;
    assert!(!discovery.functions.contains_key(&external));
    assert!(discovery.functions[&ENTRY].blocks.iter().any(|block| matches!(block.term, Term::BranchIf { .. })));
    assert!(!discovery.functions[&ENTRY].blocks.iter().any(|block| matches!(block.term, Term::Call { .. })));
    assert!(discovery.diagnostics.iter().any(|diag| diag.source == branch && diag.kind == DiagnosticKind::ResidualIndirect));
    for (target, origin, kind) in [
        (local, TargetOrigin::Human, TargetKind::Branch),
        (external, TargetOrigin::Observed, TargetKind::Entry),
        (external, TargetOrigin::Human, TargetKind::Call),
    ] {
        assert!(discovery.edges().iter().any(|edge| {
            edge.source == branch && edge.target == target
                && edge.evidence == EdgeEvidence::ProjectHint { origin, kind } && !edge.evidence.is_observed()
        }));
    }

    let frame = FrameContract::AbiPrivateLocals;
    let analysis = analyze_with_readonly(&discovery.functions, &AAPCS, 100_000, &discovery.provenance, frame, &readonly)?;
    let input = Input {
        module: "offline project", isa: "gba", abi_name: "aapcs", abi: &AAPCS,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline cartridge", digest: Some(&project.manifest.sha1), mappings: &[], readonly: &readonly },
        discovery: &discovery, view: IrView::Canonical, functions: &discovery.functions, provenance: &discovery.provenance,
        analysis: &analysis, memory: MemoryContract::Normal, frame, limits,
        supplements: Supplements { project: Some(&project), ..Supplements::default() },
    };
    let mut text = Vec::new();
    brief::write(&mut text, &input)?;
    let text = std::str::from_utf8(&text)?;
    assert!(text.contains("\"counter\" width=16b direction=write; conflict with 32b read in analyzed IR"));
    assert!(text.contains("\"FixtureState\""));
    assert!(text.contains("reported_observation target hint independent_entry"));
    // In full, every project root is listed; the compact brief lists what the
    // manifest says of this module and counts the rest.
    assert!(text.contains("\"far_away\"") && !text.contains("elsewhere in the project"));
    let mut compact = Vec::new();
    brief::write_with_verbosity(&mut compact, &input, false)?;
    let compact = std::str::from_utf8(&compact)?;
    assert!(compact.contains("\"overlay_root\"") && !compact.contains("far_away"));
    assert!(compact.contains("elsewhere in the project, not shown: 1 human entries, 0 target hints, 0 human fn names"));
    let mut data = Vec::new();
    dossier::write(&mut data, &input)?;
    let rows = std::str::from_utf8(&data)?.lines().map(serde_json::from_str::<Value>).collect::<Result<Vec<_>, _>>()?;
    assert!(rows.iter().any(|r| r["kind"] == "function" && r["name"] == "overlay_root"));
    let counter = rows.iter().find(|r| r["type"] == "field" && r["name"] == "counter").expect("field annotation");
    assert_eq!(counter["origin"], "human");
    assert_eq!(counter["conflicts"], json!([{"origin":"analyzed_ir","width_bits":32,"direction":"read"}]));
    assert!(rows.iter().any(|r| r["name"] == "referent_value" && r["conflicts"] == json!([])));
    assert!(rows.iter().any(|r| r["kind"] == "project_summary" && r["verified"] == false));
    assert!(rows.iter().any(|r| r["evidence"] == "project_hint" && r["certainty"] == "human" && r["residual_exhaustive"] == false));
    Ok(())
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!("ir-project-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create test directory: {error}"),
            }
        }
    }
    fn write(&self, name: &str, content: impl AsRef<[u8]>) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().expect("valid test fixture")).expect("valid test fixture");
        fs::write(path, content).expect("valid test fixture");
    }
    fn load_error(&self, expected: &str) {
        let error = Project::load(&self.0).expect_err("invalid or ambiguous request");
        assert!(error.contains(expected), "{error:?} did not contain {expected:?}");
    }
}
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[test]
fn rejects_oversized_project_files_and_jsonl_lines() -> std::io::Result<()> {
    let dir = Scratch::new();
    dir.write("manifest.json", MANIFEST);
    fs::OpenOptions::new().write(true).open(dir.0.join("manifest.json"))?.set_len(16 * 1024 * 1024 + 1)?;
    dir.load_error("manifest.json: file exceeds");

    dir.write("manifest.json", MANIFEST);
    dir.write("facts/entries.jsonl", b"\n");
    fs::OpenOptions::new().write(true).open(dir.0.join("facts/entries.jsonl"))?.set_len(16 * 1024 * 1024 + 2)?;
    dir.load_error("facts/entries.jsonl:2: JSONL line exceeds");
    Ok(())
}

#[test]
fn rejects_invalid_types_ranges_targets_and_annotation_records() {
    let dir = Scratch::new();
    let mut manifest: Value = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["memory"] = json!([{"kind":"immutable","start":0,"end":16}, {"kind":"mutable","start":8,"end":24}]);
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("overlapping memory range");
    manifest = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["code"][0]["context"] = json!(2);
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("invalid decode context");
    manifest["code"][0]["context"] = json!("thumb");
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("invalid type");
    manifest = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["contracts"] = json!(["normal", "precise-faults"]);
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("mutually exclusive contracts");
    manifest = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["rule_packs"] = json!(["arch_mips"]);
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("incompatible rule pack");
    dir.write("manifest.json", MANIFEST);
    assert!(Project::load(&dir.0).expect("valid test fixture").entries.is_empty());
    dir.write("facts/targets.jsonl", r#"{"source":[1,134217988],"target":[1,134217990],"origin":"observed","kind":"branch"}"#);
    dir.load_error("reported observation needs an evidence label");
    dir.write("facts/targets.jsonl", r#"{"source":[1,134217988],"target":[1,134217990],"origin":"human","kind":"branch","exhaustive":true}"#);
    dir.load_error("unknown field `exhaustive`");
    dir.write("facts/targets.jsonl", b"\xff\n");
    dir.load_error("UTF-8");
    dir.write("facts/targets.jsonl", "");
    dir.write("facts/annotations.jsonl", r#"{"type":"field","base":0,"kind":"global","offset":-1,"name":"underflow"}"#);
    dir.load_error("address overflow");
    dir.write("facts/annotations.jsonl", r#"{"type":"global","base":0,"name":"name","size":8}"#);
    dir.load_error("unknown field `size`");
}

#[test]
fn rejects_bad_summary_paths_types_and_symbolic_links() {
    let dir = Scratch::new();
    dir.write("manifest.json", MANIFEST);
    dir.write("facts/summaries.jsonl", SUMMARY.replace("specs/fixture.ir", "specs/../outside.ir"));
    dir.load_error("specs/*.ir");
    dir.write("facts/summaries.jsonl", SUMMARY.replace("cranelift_differential", "verified"));
    dir.load_error("unknown variant");
    dir.write("facts/summaries.jsonl", SUMMARY);
    dir.load_error("specs");
    #[cfg(unix)] {
        dir.write("outside/fixture.ir", "fn @outside() -> () { bb0: ret }");
        std::os::unix::fs::symlink(dir.0.join("outside"), dir.0.join("facts/specs")).expect("valid test fixture");
        dir.load_error("symbolic link");
    }
}

#[test]
fn binds_a_self_contained_receipt_and_checks_actual_image_and_target_bytes() -> Result<(), String> {
    let project = fixture()?;
    let fetch = |address, len| {
        assert_eq!((address, len), (TARGET, 2));
        Ok(&IMAGE[0x108..0x10a])
    };
    let bound = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, fetch)?;
    assert_eq!(bound.len(), 1);
    assert_eq!(bound.get(&TARGET).expect("bound target").record, project.summaries[0]);
    drop(project);
    assert_eq!(bound.get(&TARGET).expect("owned spec").spec.name, "fixture_return");
    assert!(bound.get(&ENTRY).is_none());

    let project = fixture()?;
    let mut different_image = IMAGE.to_vec();
    different_image[0] ^= 1;
    let wrong_image = project.bind_summaries(&different_image, "gba", "aapcs", &AAPCS, |_, _| {
        panic!("no target lookup on wrong image");
    }).expect_err("invalid summary must be rejected");
    assert!(wrong_image.contains("project SHA-1 mismatch"));
    let wrong_abi = project.bind_summaries(IMAGE, "mips", "o32", &AAPCS, |_, _| {
        panic!("no target lookup on wrong ISA/ABI");
    }).expect_err("invalid summary must be rejected");
    assert!(wrong_abi.contains("project ISA/ABI mismatch"));
    let wrong_bytes = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| Ok(&IMAGE[0x100..0x102])).expect_err("invalid summary must be rejected");
    assert!(wrong_bytes.contains("target SHA-1 mismatch"));
    let truncated = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| Ok(&IMAGE[0x108..0x109])).expect_err("invalid summary must be rejected");
    assert!(truncated.contains("target length mismatch"));
    let extended = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| Ok(&IMAGE[0x108..0x10c])).expect_err("invalid summary must be rejected");
    assert!(extended.contains("target length mismatch"));
    let copy = IMAGE[0x108..0x10a].to_vec();
    let detached = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| Ok(&copy)).expect_err("invalid summary must be rejected");
    assert!(detached.contains("not a slice of the bound image"));
    Ok(())
}

#[test]
fn rejects_stale_receipt_metadata_and_specs_before_target_lookup() -> Result<(), String> {
    let dir = Scratch::new();
    dir.write("manifest.json", MANIFEST);
    dir.write("facts/summaries.jsonl", SUMMARY);
    dir.write("facts/specs/fixture.ir", format!("{SPEC}\n// same signature, different bytes\n"));
    dir.load_error("spec SHA-1 mismatch");
    dir.write("facts/specs/fixture.ir", SPEC);

    let mut value: Value = serde_json::from_str(SUMMARY).expect("valid fixture receipt");
    value["contract"]["domain"] = json!("Edited projection");
    dir.write("facts/summaries.jsonl", value.to_string());
    dir.load_error("receipt SHA-1 mismatch");
    for (field, changed) in [("body_len", json!(4)), ("verification", json!({"kind":"cranelift_differential","cases":2,"seed":0}))] {
        let mut value: Value = serde_json::from_str(SUMMARY).expect("valid fixture receipt");
        value[field] = changed;
        dir.write("facts/summaries.jsonl", value.to_string());
        dir.load_error("receipt SHA-1 mismatch");
    }

    dir.write("facts/summaries.jsonl", SUMMARY);
    let mut manifest: Value = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["sha1"] = json!("0".repeat(40));
    dir.write("manifest.json", manifest.to_string());
    dir.load_error("summary image SHA-1 mismatch");

    let mut project = fixture()?;
    project.summaries[0].contract.test_domain.push_str("; stale");
    let error = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| {
        panic!("no target lookup after contract edits");
    }).expect_err("invalid summary must be rejected");
    assert!(error.contains("receipt SHA-1 mismatch"));
    Ok(())
}

#[test]
fn sealing_checks_the_interface_and_exact_artifact_digests_are_checked_on_load() -> Result<(), String> {
    let project = fixture()?;
    let fixture = &project.summaries[0];
    let seal = |contract, verification, footprint, spec_text| VerifiedSummary::seal(
        TARGET.into(), IMAGE, &IMAGE[0x108..0x10a], fixture.spec.clone(), spec_text,
        contract, verification, footprint, &AAPCS,
    );
    assert_eq!(seal(fixture.contract.clone(), fixture.verification.clone(), fixture.footprint.clone(), SPEC)?, *fixture);

    let mut contract = fixture.contract.clone();
    contract.clobbers.push(13);
    let error = seal(contract, fixture.verification.clone(), fixture.footprint.clone(), SPEC).expect_err("invalid summary must be rejected");
    assert!(error.contains("also declared as a result, write or clobber"));
    let mut contract = fixture.contract.clone();
    contract.parameters.push(RegisterBinding { register: 0, width: 32 });
    contract.preconditions.push(ValuePrecondition {
        register: 0, width: 32, constraint: ValueConstraint::UnsignedRange { min: 0, max: 1 << 32 },
    });
    let mut footprint = fixture.footprint.clone();
    footprint.register_reads.push(0);
    let error = seal(contract.clone(), fixture.verification.clone(), footprint.clone(), SPEC).expect_err("invalid summary must be rejected");
    assert!(error.contains("invalid summary precondition range"));
    contract.preconditions.clear();
    let error = seal(contract, fixture.verification.clone(), footprint, SPEC).expect_err("invalid summary must be rejected");
    assert!(error.contains("spec signature does not match"));

    // Test only artifact binding; even genuine artifact digests cannot prove
    // that the CNF represents this machine program or its projection.
    let cnf = b"p cnf 1 2\n1 0\n-1 0\n";
    let drat = b"0\n";
    let digest = |bytes: &[u8]| image_sha1(bytes).iter().map(|b| format!("{b:02x}")).collect::<String>();
    let cnf_sha1 = digest(cnf);
    let drat_sha1 = digest(drat);
    let receipt = seal(fixture.contract.clone(), Verification::ExactSatDrat {
        cnf_sha1: cnf_sha1.clone(), drat_sha1: drat_sha1.clone(),
    }, fixture.footprint.clone(), SPEC)?;
    let dir = Scratch::new();
    dir.write("manifest.json", MANIFEST);
    dir.write("facts/specs/fixture.ir", SPEC);
    dir.write("facts/summaries.jsonl", serde_json::to_string(&receipt).expect("valid fixture receipt"));
    let cnf_path = format!("facts/proofs/{cnf_sha1}.cnf");
    dir.load_error(&cnf_path);
    dir.write(&cnf_path, b"wrong artifact");
    dir.load_error("proof SHA-1 mismatch");
    dir.write(&cnf_path, cnf);
    dir.write(&format!("facts/proofs/{drat_sha1}.drat"), drat);
    let project = Project::load(&dir.0)?;
    let bound = project.bind_summaries(IMAGE, "gba", "aapcs", &AAPCS, |_, _| Ok(&IMAGE[0x108..0x10a]))?;
    assert_eq!(bound.get(&TARGET).expect("bound exact receipt").record, receipt);
    Ok(())
}

#[test]
fn declared_contracts_need_their_manifest_contract_and_a_body_they_can_name() -> Result<(), String> {
    let dir = Scratch::new();
    let contract = json!({"address": [1, TARGET.pc], "evidence": "firmware call", "reads": [0, 1], "writes": [0, 1, 3],
        "must_write": [0], "memory_reads": {"ranges": [{"walk": 0}, {"register": 1, "start": -4, "end": 0}]},
        "memory_writes": "none", "returns": [{"register": 0, "remainder_by": 1}]});
    dir.write("manifest.json", MANIFEST);
    dir.write("facts/contracts.jsonl", contract.to_string());
    dir.load_error("declared bodies need the \"declared-callee-contracts\" contract");
    let mut manifest: Value = serde_json::from_str(MANIFEST).expect("valid fixture manifest");
    manifest["contracts"].as_array_mut().expect("fixture contracts").push(json!("declared-callee-contracts"));
    dir.write("manifest.json", manifest.to_string());
    let width = |id| Gba.register(id).map(|register| register.width);
    let project = Project::load(&dir.0)?;
    let bodies = project.declared_bodies(&arch_gba::AAPCS, &width)?;
    assert_eq!(bodies.keys().copied().collect::<Vec<_>>(), [TARGET]);
    assert!(matches!(bodies[&TARGET].blocks.last().expect("declared body").term, Term::Return(_)));

    let rejected = |edit: &dyn Fn(&mut Value), expected: &str| {
        let mut bad = contract.clone();
        edit(&mut bad);
        dir.write("facts/contracts.jsonl", bad.to_string());
        dir.load_error(expected);
    };
    rejected(&|c| c["must_write"] = json!([2]), "must_write names a register outside writes");
    rejected(&|c| c["returns"] = json!([{"register": 0, "remainder_by": 2}]), "not in reads");
    rejected(&|c| c["returns"] = json!([{"register": 0, "max": 9, "remainder_by": 1}]), "exactly one of max and remainder_by");
    rejected(&|c| c["returns"] = json!([{"register": 3, "max": 9}]), "on a must_write register");
    rejected(&|c| c["memory_reads"] = json!({"ranges": [{"register": 0, "start": 0, "end": 65537}]}), "is not 1 to 65536 bytes");
    rejected(&|c| c["memory_reads"] = json!({"ranges": [{"walk": 2}]}), "not in reads");
    rejected(&|c| c["memory_writes"] = json!({"ranges": []}), "use \"none\" for no access");
    rejected(&|c| c["address"] = json!([1, TARGET.pc + 1]), "unaligned code address");
    rejected(&|c| c["preserves"] = json!([4]), "unknown field `preserves`");
    rejected(&|c| c["evidence"] = json!("x".repeat(1025)), "evidence exceeds 1024 bytes");
    dir.write("facts/contracts.jsonl", format!("{contract}\n{contract}"));
    dir.load_error("duplicate declared contract address");

    // What only the machine can check fails when the bodies are built.
    for (edit, expected) in [(json!({"reads": [0, 1, 99]}), "unknown register 99"),
        (json!({"reads": [0, 1, 16], "memory_writes": {"ranges": [{"walk": 16}]}}), "register 16 is not address-wide")]
    {
        let mut bad = contract.clone();
        for (key, value) in edit.as_object().expect("edit") { bad[key] = value.clone(); }
        dir.write("facts/contracts.jsonl", bad.to_string());
        let error = Project::load(&dir.0)?.declared_bodies(&arch_gba::AAPCS, &width).expect_err("unbuildable body");
        assert!(error.contains(expected), "{error}");
    }
    Ok(())
}
