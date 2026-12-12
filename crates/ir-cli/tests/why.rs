use std::{fs, path::{Path, PathBuf}};

use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "only the executable fixture and its CLI runner are needed")]
mod fixture;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self((0..).map(|id| parent.join(format!("custom-ir-why-{}-{id}", std::process::id())))
            .find(|dir| match fs::create_dir(dir) {
                Ok(()) => true,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(error) => panic!("create test workspace: {error}"),
            }).expect("temporary directory"))
    }
}
impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

fn path(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

fn cli(args: &[&str]) -> Vec<u8> {
    let run = fixture::invoke(args);
    assert!(run.status.success(), "{args:?}\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    run.stdout
}

fn why(args: &[&str]) -> Value {
    serde_json::from_slice(&cli(&[&["why", "--format", "json"][..], args].concat())).expect("why JSON")
}

#[test]
fn invalid_selector_shape_precedes_loading_the_image() {
    for (selector, error) in [
        (["--kind", "guarded-return", "--value", "rax"], "requires the smt-proof kind and a site"),
        (["--kind", "l3-projection", "--site", "return"], "return is only for bounds"),
        (["--kind", "smt-proof", "--site", "0xG"], "invalid why site"),
    ] {
        let result = fixture::invoke(&[&["why", "--elf", "unopened-fixture.elf", "--symbol", "root"][..], &selector].concat());
        assert!(!result.status.success());
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains(error), "{stderr}");
    }
}

#[test]
fn call_pc_selects_the_call_not_the_x86_stack_guard() {
    let scratch = Scratch::new();
    let image = scratch.0.join("call.elf");
    fs::write(&image, fixture::image()).expect("image");
    let common = ["--elf", path(&image), "--symbol", "opaque_call"];
    // The CALL's stack-address checks and its architectural call share this PC.
    let report = why(&[common.as_slice(), &["--kind", "l3-projection", "--site", "0x401334"]].concat());
    let rows = report["observations"].as_array().expect("observations");
    assert_eq!(rows.len(), 2, "{report}");
    assert!(rows.iter().all(|row| row["pc"] == "0x401334" && row["callee"] == "consume"), "{report}");

    let report = why(&[common.as_slice(), &["--kind", "smt-proof", "--site", "0x401328"]].concat());
    assert_eq!(report["pruning_policy"]["mode"], "independent_check_subject");
    assert_eq!(report["pruning_policy"]["max_candidate_sites"], 1);
    assert_eq!(report["pruning_policy"]["composes_project_receipts"], false);
    assert!(report["pruning_policy"]["limits"]["max_ticks"].is_number());
    assert_eq!(report["observations"][0]["pc"], "0x401328");
}

#[test]
fn open_graph_does_not_prove_machine_bounds() {
    let scratch = Scratch::new();
    let image_path = scratch.0.join("open.elf");
    let code = [
        0xb8, 7, 0, 0, 0, // mov eax,7
        0x85, 0xff,       // test edi,edi
        0x75, 0x06,       // jne .open
        0xb8, 9, 0, 0, 0, // mov eax,9
        0xc3,             // ret
        0xb8, 8, 0, 0, 0, // .open: mov eax,8
        0xff, 0xe7,       // jmp rdi
    ];
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&image_path, image).expect("image");
    let report = why(&["--elf", path(&image_path), "--entry", "0x401150", "--kind", "smt-proof",
        "--site", "0x40115e", "--value", "rax", "--private-stack"]);
    let row = &report["observations"][0];
    assert!(report["contract"]["open_cfg_at"].is_number(), "{report}");
    assert_eq!(row["decision"], "open_cfg", "{report}");
    assert!(row["outer"].is_null(), "{report}");
    assert_eq!(row["site_reachability"]["status"], "witnessed", "{report}");
}

#[test]
fn l3_why_uses_the_real_presentation_support_inputs() {
    let scratch = Scratch::new();
    let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let elf_path = scratch.0.join("pokeemerald.elf");
    let rom_path = scratch.0.join("pokeemerald.gba");
    fs::copy(input.join("B.elf"), &elf_path).expect("paired ELF");
    fs::copy(input.join("B.gba"), &rom_path).expect("paired ROM");
    let elf = fs::read(&elf_path).expect("ELF bytes");
    let elf = object::File::parse(elf.as_slice()).expect("ELF header");
    let readonly = |name| {
        let symbol = elf.symbol_by_name(name).expect("fixture symbol");
        json!({"kind":"read_only", "base":symbol.address() & !1, "from_rom":symbol.size()})
    };
    let verify = ["verify", "--elf", path(&elf_path), "--rom", path(&rom_path), "--symbol", "helper"];
    let mut contract: Value = serde_json::from_slice(&cli(&[verify.as_slice(), &["--scaffold-contract"]].concat())).expect("contract");
    contract["regions"] = json!([readonly("helper"), readonly("key")]);
    let contract_path = scratch.0.join("contract.json");
    fs::write(&contract_path, contract.to_string()).expect("contract file");
    let project = scratch.0.join("project");
    cli(&[verify.as_slice(), &["--spec", path(&input.join("helper.ir")), "--contract", path(&contract_path),
        "--require", "exact-total", "--export-summary", path(&project)]].concat());

    let args = ["--real", "--checkout", path(&scratch.0), "--symbol", "caller", "--project", path(&project)];
    let live = cli(&[&["inspect"][..], args.as_slice(), &["--use-summaries", "--format", "dossier"]].concat());
    let header: Value = serde_json::from_slice(live.split(|&byte| byte == b'\n').next().expect("header")).expect("dossier header");
    let live = &header["l3_auxiliary_inputs"];
    let report = why(&[args.as_slice(), &["--kind", "l3-projection"]].concat());
    let projections = report["projections"].as_array().expect("projections");
    let strict = projections.iter().find(|row| row["projection"] == "no_private_stack").expect("strict projection");
    assert_eq!(strict["support"]["scanned"], 0, "{report}");
    let private = &projections.iter().find(|row| row["projection"] == "abi_private").expect("private projection")["support"];
    assert!(private["scanned"].as_u64().unwrap_or_default() > 0, "{report}");
    assert_eq!(private["scanned"], live["scanned"]);
    assert_eq!(private["diagnostic"], live["diagnostic"]);
    for key in ["max_functions", "max_blocks_per_function", "max_indirect_targets"] {
        assert_eq!(private["limits"][key], live[key], "{key}");
    }
    let reg_sets = |value: &Value, key: &str| value.as_array().expect("support sets").iter()
        .map(|row| row[key].clone()).collect::<Vec<_>>();
    let actual = reg_sets(&private["direct"], "register_ids");
    assert!(!actual.is_empty(), "{report}");
    assert_eq!(actual, reg_sets(&live["read_sets"], "regs"));
    assert!(report["observations"].as_array().expect("calls").iter().any(|row|
        row["projection"] == "abi_private" && row["callee"] == "helper" && row["decision"] == "eligible"), "{report}");
}

#[test]
fn bounds_separate_baseline_facts_from_unsat_refinement() {
    let scratch = Scratch::new();
    let image_path = scratch.0.join("constant.elf");
    let code = [0xb8, 7, 0, 0, 0, 0xc3]; // mov eax,7; ret
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&image_path, image).expect("image");
    let report = why(&["--elf", path(&image_path), "--entry", "0x401150", "--kind", "smt-proof",
        "--site", "return", "--value", "rax", "--private-stack"]);
    let row = &report["observations"][0];
    assert_eq!(row["decision"], "complete_bounds", "{report}");
    assert_eq!(row["projection_origin"], "exact_bounded_path", "{report}");
    assert_eq!(row["proof_class"], "value_analysis_interval", "{report}");
    assert_eq!(row["solver_calls"], 1);
    assert_eq!(row["unsat_refinement"], false);
    assert_eq!(row["witnessed_values"], json!([7]));
}
