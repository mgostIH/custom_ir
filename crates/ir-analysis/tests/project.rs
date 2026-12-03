use arch_common::{Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::{
    analyze_with_readonly, brief,
    discover::{DiagnosticKind, EdgeEvidence, Limits},
    dossier::{self, Image, Input, IrView, Supplements},
    frame::FrameContract,
    project::{CodeRange, ObjectKind, Project, SummaryMode, TargetKind, TargetOrigin},
};
use ir_core::{ast::Term, memory::MemoryContract, provenance::Address};
use serde_json::{Value, json};
use std::{fmt::Write as _, fs, path::{Path, PathBuf}, sync::atomic::{AtomicUsize, Ordering}};

const ROM: u64 = 0x0800_0000;
const ENTRY: Address = Address { context: THUMB, pc: ROM + 0x100 };
const IMAGE: &[u8] = include_bytes!("fixtures/project/image.gba");
const MANIFEST: &str = include_str!("fixtures/project/manifest.json");
const SUMMARY: &str = include_str!("fixtures/project/facts/summaries.jsonl");

fn fixture() -> Result<Project, String> {
    Project::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"))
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
    assert_eq!(project.summaries[0].mode, SummaryMode::Bounded);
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
    let project = fixture()?;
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
        module: "offline project", abi_name: "aapcs", abi: &AAPCS,
        image: Image { origin: "offline cartridge", digest: Some(&project.manifest.sha1), mappings: &[], readonly: &readonly },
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
    dir.write("facts/summaries.jsonl", SUMMARY.replace("bounded", "verified"));
    dir.load_error("unknown variant");
    dir.write("facts/summaries.jsonl", SUMMARY);
    dir.load_error("specs");
    #[cfg(unix)] {
        dir.write("outside/fixture.ir", "fn @outside() -> () { bb0: ret }");
        std::os::unix::fs::symlink(dir.0.join("outside"), dir.0.join("facts/specs")).expect("valid test fixture");
        dir.load_error("symbolic link");
    }
}
