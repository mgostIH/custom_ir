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
        (["--kind", "smt-proof", "--site", "0x1000/ctx"], "invalid why site"),
        (["--kind", "smt-proof", "--site", "0x1000/ctx-1"], "invalid why site"),
        (["--kind", "smt-proof", "--site", "0x1000/ctx+1"], "invalid why site"),
        (["--kind", "smt-proof", "--site", "0x1000/ctx1/ctx0"], "invalid why site"),
        (["--kind", "smt-proof", "--entry", "0x1000/ctx4294967296"], "invalid entry address"),
        (["--kind", "smt-proof", "--entry", "0x1000/ctxABC"], "invalid entry address"),
        (["--kind", "l3-projection", "--function", "08000001/ctx0"], "invalid why function coordinate"),
        (["--kind", "l3-projection", "--function", "name@0x1000/ctx+1"], "invalid why function coordinate"),
        (["--kind", "l3-projection", "--function", "+08000001/ctx0"], "invalid why function coordinate"),
        (["--kind", "l3-projection", "--symbol", "+1000/ctx+1"], "invalid why function coordinate"),
        (["--kind", "l3-projection", "--symbol", "0x1000/ctx+1"], "invalid why function coordinate"),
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
    let scoped = why(&[common.as_slice(), &["--kind", "smt-proof", "--site", "0x401328/ctx0"]].concat());
    assert_eq!(scoped["observations"], report["observations"]);
    let wrong = fixture::invoke(&["why", "--elf", path(&image), "--function", "opaque_call", "--smt-prune", "--site", "0x401328/ctx1"]);
    assert!(!wrong.status.success() && String::from_utf8_lossy(&wrong.stderr).contains("invalid instruction context"));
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
    assert_eq!(report["contract"]["open_cfg_at"], json!([0,0x401164]), "{report}");
    assert_eq!(row["decision"], "open_cfg", "{report}");
    assert!(row["outer"].is_null(), "{report}");
    assert!(row.get("projection_origin").is_none() && row.get("unreachability_evidence").is_none(), "{report}");
    assert!(row["lifted_cfg"]["property"]["projection_origin"].is_string(), "{report}");
    assert_eq!(row["site_reachability"]["status"], "witnessed", "{report}");
    let scoped = why(&["--elf", path(&image_path), "--entry", "0x401150/ctx0", "--bounds", "0x40115e/ctx0:rax", "--private-stack"]);
    assert_eq!(scoped["observations"], report["observations"]);
}

#[test]
fn l3_call_selection_is_undetermined_when_target_enumeration_is_capped() {
    let scratch = Scratch::new();
    let image = scratch.0.join("unbounded-targets.elf");
    let mut bytes = fixture::image();
    bytes[0x1150..0x1152].copy_from_slice(&[0xff, 0xe7]); // jmp rdi
    fs::write(&image, bytes).expect("ELF");
    let report = why(&["--elf", path(&image), "--entry", "0x401150", "--l3-projection", "--site", "0x401159"]);
    assert_eq!(report["discovery_solver"]["budget_exhausted"], false, "{report}");
    assert!(report["discovery_solver"]["calls"].as_u64().unwrap_or_default()
        > ir_analysis::discover::DEFAULT_INDIRECT_TARGETS as u64, "{report}");
    for projection in report["projections"].as_array().expect("projections") {
        assert_eq!(projection["site_status"], "undetermined", "{report}");
    }
}

#[test]
fn why_reports_the_checked_v3_binding_and_keeps_declarations_separate() {
    let scratch = Scratch::new();
    let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let elf_path = scratch.0.join("pokeemerald.elf");
    let rom_path = scratch.0.join("pokeemerald.gba");
    fs::copy(input.join("B.elf"), &elf_path).expect("paired ELF");
    fs::copy(input.join("B.gba"), &rom_path).expect("paired ROM");
    let elf = fs::read(&elf_path).expect("ELF bytes");
    let elf = gba_image::parse_elf(&elf).expect("ELF header");
    let project = scratch.0.join("project");
    let verify = ["verify","--elf",path(&elf_path),"--rom",path(&rom_path),"--symbol","helper"];
    let mut contract:Value = serde_json::from_slice(&cli(&[&verify[..],&["--scaffold-contract"]].concat())).expect("scaffold");
    let region = |name| {
        let sym = elf.symbol_by_name(name).expect("ROM symbol");
        json!({"kind":"read_only","base":sym.address() & !1,"from_rom":sym.size()})
    };
    contract["regions"]=json!([region("helper"),region("key")]);
    let config=scratch.0.join("contract.json");
    fs::write(&config,contract.to_string()).expect("contract");
    cli(&[&verify[..],&["--spec",path(&input.join("helper.ir")),"--contract",path(&config),"--require","exact-total","--export-summary",path(&project)]].concat());
    let args = ["--real", "--checkout", path(&scratch.0), "--symbol", "caller", "--project", path(&project)];
    let report = why(&[args.as_slice(), &["--kind", "l3-projection"]].concat());
    assert_eq!(report["projections"].as_array().expect("both recoveries").len(),2);
    let rows = report["observations"].as_array().expect("calls");
    let binding = rows.iter().find(|r| r["projection"]=="abi_private" && !r["receipt"].is_null()).expect("bound private call");
    let strict = rows.iter().find(|r| r["projection"]=="no_private_stack" && r["pc"]==binding["pc"]).expect("same strict call");
    assert_eq!(strict["decision"],"refused");
    assert!(strict["reason"].as_str().expect("reason").contains("ABI-private"));
    assert_eq!(binding["receipt"]["trust"],"Closed","{report}");
    assert!(!binding["receipt"]["obligations"].as_array().expect("obligations").is_empty());
    assert_eq!(binding["binding"],"Original");
    let selected=why(&[args.as_slice(), &["--guarded-return","--site",&format!("bb{}",binding["binding_block"])]].concat());
    assert_eq!(binding["invocation"],selected["observations"][0]["invocation"]);
    assert_eq!(binding["pc"],selected["observations"][0]["pc"],"Thumb BL uses the first halfword");
    let by_block = why(&[args.as_slice(), &["--l3-projection","--site",&format!("bb{}",binding["block"])]].concat());
    assert_eq!(by_block["selected_source"]["pc"],binding["pc"]);
    let old = scratch.0.join("declarations");
    let rom = fs::read(&rom_path).expect("ROM");
    let digest=arch_common::image_sha1(&rom).iter().map(|b|format!("{b:02x}")).collect::<String>();
    fs::create_dir_all(old.join("facts")).expect("project");
    fs::write(old.join("manifest.json"), json!({"version":1,"isa":"gba","abi":"aapcs","sha1":digest}).to_string()).expect("manifest");
    let project=old;
    let args = ["--real", "--checkout", path(&scratch.0), "--symbol", "caller", "--project", path(&project)];
    let live = cli(&[&["inspect"][..], args.as_slice(), &["--format", "dossier"]].concat());
    let header: Value = serde_json::from_slice(live.split(|&byte| byte == b'\n').next().expect("header")).expect("dossier header");
    assert_eq!(header["l3_auxiliary_inputs"], Value::Null);
    let report = why(&[args.as_slice(), &["--kind", "l3-projection"]].concat());
    let source = report["observations"][0]["pc"].as_str().expect("live observation PC");
    let at = u64::from_str_radix(source.strip_prefix("0x").expect("hex prefix"), 16).expect("source PC");
    let qualified = format!("{source}/ctx1");
    let text = cli(&[&["why"][..], &args, &["--l3-projection", "--site", &qualified]].concat());
    assert!(String::from_utf8_lossy(&text).contains(&format!("@ {qualified}")));
    let tagged = why(&[args.as_slice(), &["--l3-projection", "--site", &format!("{:#x}", at | 1)]].concat());
    assert_eq!(tagged["selected_source"], json!({"pc":source,"context":1}));
    assert_eq!(tagged["observations"][0]["pc"], source);
    let projections = report["projections"].as_array().expect("projections");
    let strict = projections.iter().find(|row| row["projection"] == "no_private_stack").expect("strict projection");
    let private = projections.iter().find(|row| row["projection"] == "abi_private").expect("private projection");
    for projection in [strict, private] {
        let support = &projection["support"];
        assert!(support["scanned"].as_u64().is_some_and(|count| count > 0), "{report}");
        assert!(support["diagnostic"].is_null(), "{report}");
        assert!(support["direct"][0]["register_ids"].is_array(), "{report}");
        assert!(support["limits"]["max_functions"].is_number(), "{report}");
    }
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory, DECLARED_CALLEE_CONTRACTS};
    let manifest = project.join("manifest.json");
    let mut settings: Value = serde_json::from_slice(&fs::read(&manifest).expect("manifest")).expect("project settings");
    settings["contracts"] = json!([DECLARED_CALLEE_CONTRACTS]);
    fs::write(manifest, settings.to_string()).expect("declare callee contract");
    let helper = elf.symbol_by_name("helper").expect("helper symbol").address() & !1;
    fs::write(project.join("facts/contracts.jsonl"), serde_json::to_string(&CalleeContract {
        address: ir_analysis::Pc(arch_common::registers::gba::THUMB.0, helper), evidence: "Declared fixture effects".into(),
        reads: vec![], writes: vec![0], must_write: vec![], memory_reads: DeclaredMemory::Unknown,
        memory_writes: DeclaredMemory::Unknown, returns: vec![], noreturn: false, allocator: None,
    }).expect("declaration")).expect("write declaration");
    let live = cli(&[&["inspect"][..], args.as_slice(), &["--format", "dossier"]].concat());
    let header: Value = serde_json::from_slice(live.split(|&byte| byte == b'\n').next().expect("header")).expect("dossier header");
    let report = why(&[args.as_slice(), &["--kind", "l3-projection"]].concat());
    let rows = report["observations"].as_array().expect("calls");
    let helper_calls: Vec<_> = rows.iter().filter(|row| row["callee"] == "helper").collect();
    assert_eq!(helper_calls.len(), 2, "{report}");
    assert!(helper_calls.iter().all(|row| row["decision"] == "refused" && row["receipt"].is_null()), "{report}");
    assert_eq!(header["l3_callees"], Value::Null);
    assert!(helper_calls.iter().all(|row| row["continuation_observation"]["register_ids"].is_array()), "{report}");
}

#[test]
fn l3_pc_and_block_select_the_same_private_only_tail_call() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("boot.z64");
    let mut bytes = vec![0; 0x1000];
    bytes[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    bytes[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // Preserve the saved link across a non-frame store only under AbiPrivate.
    let words: [u32; 7] = [0x67bd_fff0, 0xffbf_0008, 0xfc80_0000, 0xdfbf_0008, 0x67bd_0010, 0x0800_0500, 0];
    bytes.extend(words.into_iter().flat_map(u32::to_be_bytes));
    fs::write(&rom, bytes).expect("boot ROM");
    let args = ["--n64", path(&rom), "--entry", "0xffffffff80000400", "--l3-projection", "--site"];
    let by_pc = why(&[args.as_slice(), &["0xffffffff80000414"]].concat());
    let short = why(&[args.as_slice(), &["0x80000414/ctx0"]].concat());
    assert_eq!(by_pc["observations"], short["observations"]);
    assert_eq!(short["observations"][0]["pc"], "0xffffffff80000414");
    let text = cli(&[&["why"][..], &args, &["0x80000414/ctx0"]].concat());
    assert!(String::from_utf8_lossy(&text).contains("@ 0xffffffff80000414/ctx0"));
    let bounds = |site| why(&[&args[..4], &["--bounds", site]].concat());
    let stack = bounds("0x80000414/ctx0:sp");
    assert_eq!(stack["observations"][0]["pc"], "0xffffffff80000414");
    assert_eq!(stack["observations"], bounds("0xffffffff80000414/ctx0:$sp")["observations"]);
    assert_eq!(by_pc["projections"][0]["site_status"], "absent", "{by_pc}");
    assert_eq!(by_pc["projections"][1]["site_status"], "matched", "{by_pc}");
    let observations = by_pc["observations"].as_array().expect("observations");
    assert_eq!(observations.len(), 1, "{by_pc}");
    assert_eq!(observations[0]["projection"], "abi_private");
    let block = format!("bb{}", observations[0]["block"]);
    let by_block = why(&[args.as_slice(), &[block.as_str()]].concat());
    assert_eq!(by_block["projections"], by_pc["projections"]);
    assert_eq!(by_block["observations"], by_pc["observations"]);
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
