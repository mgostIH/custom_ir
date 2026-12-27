use std::{
    fs,
    path::{Path, PathBuf},
};

use ir_sdk::{
    Base, Elf64, FuncRef, Gba, MxcsrPolicy, N64, Program, Target,
    index::why::{
        self,
        Kind::{self, *},
        Request, Settings,
    },
    verify::ReceiptSession,
};
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[path = "index_support/gba_contract.rs"]
mod gba_contract;
fn render<T: Target>(
    f: FuncRef<'_, T, Base>,
    kind: Kind,
    site: Option<&str>,
    value: Option<&str>,
    s: &Settings<'_>,
    fmt: ir_sdk::ReportFormat,
) -> Result<Vec<u8>, String> {
    let report = why::machine(
        f,
        Request {
            kind,
            site,
            value,
            verify: false,
        },
        s,
    )?;
    let mut out = Vec::new();
    why::write(&mut out, report, fmt, None)?;
    Ok(out)
}
fn report_of<T: Target>(
    f: FuncRef<'_, T, Base>,
    kind: Kind,
    site: Option<&str>,
    value: Option<&str>,
    s: &Settings<'_>,
) -> Value {
    serde_json::from_slice(
        &render(f, kind, site, value, s, ir_sdk::ReportFormat::Json).expect("report"),
    )
    .expect("JSON")
}
fn explanation<T: Target>(f: FuncRef<'_, T, Base>, kind: Kind, site: &str) -> Value {
    report_of(f, kind, Some(site), None, &Default::default())
}
fn bounds_for<T: Target>(f: FuncRef<'_, T, Base>, site: &str, operand: &str) -> Value {
    report_of(
        f,
        Smt,
        Some(site),
        Some(operand),
        &Settings {
            private_stack: true,
            ..Default::default()
        },
    )
}
fn elf_bounds(path: &Path, site: &str) -> Value {
    let p = Program::<Elf64>::open_elf(path).expect("image");
    bounds_for(p.function(0x401150).expect("function"), site, "rax")
}
use serde_json::{Value, json};

#[path = "index_support/eval_elf.rs"]
#[allow(dead_code, reason = "only executable fixture image needed")]
mod fixture;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self(
            (0..)
                .map(|id| parent.join(format!("custom-ir-why-{}-{id}", std::process::id())))
                .find(|dir| match fs::create_dir(dir) {
                    Ok(()) => true,
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
                    Err(error) => panic!("create test workspace: {error}"),
                })
                .expect("temporary directory"),
        )
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn invalid_selector_shape_precedes_loading_the_image() {
    for site in [
        "0xG",
        "0x1000/ctx",
        "0x1000/ctx-1",
        "0x1000/ctx+1",
        "0x1000/ctx1/ctx0",
        "0x1000/ctx4294967296",
        "0x1000/ctxABC",
        "+08000001/ctx0",
        "name@0x1000/ctx+1",
    ] {
        let r = Request {
            kind: Smt,
            site: Some(site),
            value: None,
            verify: false,
        };
        assert!(r.validate().is_err(), "{site}");
    }
    for (kind, site, value) in [
        (GuardedReturn, None, Some("rax")),
        (L3, Some("return"), None),
        (IndirectSite, None, None),
    ] {
        assert!(
            Request {
                kind,
                site,
                value,
                verify: false
            }
            .validate()
            .is_err()
        );
    }
}

#[test]
fn call_pc_selects_the_call_not_the_x86_stack_guard() {
    let scratch = Scratch::new();
    let image = scratch.0.join("call.elf");
    fs::write(&image, fixture::image()).expect("image");
    let p = Program::<Elf64>::open_elf(&image).expect("elf");
    let f = p.function_by_name("opaque_call").expect("opaque_call");
    // The CALL's stack-address checks and its architectural call share this PC.
    let report = explanation(f, L3, "0x401334");
    let rows = report["observations"].as_array().expect("observations");
    assert_eq!(rows.len(), 2, "{report}");
    assert!(
        rows.iter()
            .all(|row| row["pc"] == "0x401334" && row["callee"] == "consume"),
        "{report}"
    );

    let report = explanation(f, Smt, "0x401328");
    assert_eq!(
        report["pruning_policy"]["mode"],
        "independent_check_subject"
    );
    assert_eq!(report["pruning_policy"]["max_candidate_sites"], 1);
    assert_eq!(report["pruning_policy"]["composes_project_receipts"], false);
    assert!(report["pruning_policy"]["limits"]["max_ticks"].is_number());
    assert_eq!(report["observations"][0]["pc"], "0x401328");
    let scoped = explanation(f, Smt, "0x401328/ctx0");
    assert_eq!(scoped["observations"], report["observations"]);
    assert!(
        matches!(why::machine(f,Request{kind:Smt,site:Some("0x401328/ctx1"),value:None,verify:false},&Default::default()),Err(e) if e.contains("invalid instruction context"))
    );
}

#[test]
fn open_graph_does_not_prove_machine_bounds() {
    let scratch = Scratch::new();
    let image_path = scratch.0.join("open.elf");
    let code = [
        0xb8, 7, 0, 0, 0, // mov eax,7
        0x85, 0xff, // test edi,edi
        0x75, 0x06, // jne .open
        0xb8, 9, 0, 0, 0,    // mov eax,9
        0xc3, // ret
        0xb8, 8, 0, 0, 0, // .open: mov eax,8
        0xff, 0xe7, // jmp rdi
    ];
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&image_path, image).expect("image");
    let report = elf_bounds(&image_path, "0x40115e");
    let row = &report["observations"][0];
    assert_eq!(
        report["contract"]["open_cfg_at"],
        json!([0, 0x401164]),
        "{report}"
    );
    assert_eq!(row["decision"], "open_cfg", "{report}");
    assert!(row["outer"].is_null(), "{report}");
    assert!(
        row.get("projection_origin").is_none() && row.get("unreachability_evidence").is_none(),
        "{report}"
    );
    assert!(
        row["lifted_cfg"]["property"]["projection_origin"].is_string(),
        "{report}"
    );
    assert_eq!(row["site_reachability"]["status"], "witnessed", "{report}");
    let scoped = elf_bounds(&image_path, "0x40115e/ctx0");
    assert_eq!(scoped["observations"], report["observations"]);
}

#[test]
fn l3_call_selection_is_undetermined_when_target_enumeration_is_capped() {
    let scratch = Scratch::new();
    let image = scratch.0.join("unbounded-targets.elf");
    let mut bytes = fixture::image();
    bytes[0x1150..0x1152].copy_from_slice(&[0xff, 0xe7]); // jmp rdi
    fs::write(&image, bytes).expect("ELF");
    let p = Program::<Elf64>::open_elf(&image).expect("image");
    let report = explanation(p.function(0x401150).expect("entry"), L3, "0x401159");
    assert_eq!(
        report["discovery_solver"]["budget_exhausted"], false,
        "{report}"
    );
    assert!(
        report["discovery_solver"]["calls"]
            .as_u64()
            .unwrap_or_default()
            > ir_analysis::discover::DEFAULT_INDIRECT_TARGETS as u64,
        "{report}"
    );
    for projection in report["projections"].as_array().expect("projections") {
        assert_eq!(projection["site_status"], "undetermined", "{report}");
    }
}

#[test]
fn why_reports_the_checked_v3_binding_and_keeps_declarations_separate() {
    let scratch = Scratch::new();
    let input =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    let elf_path = scratch.0.join("pokeemerald.elf");
    let rom_path = scratch.0.join("pokeemerald.gba");
    fs::copy(input.join("B.elf"), &elf_path).expect("paired ELF");
    fs::copy(input.join("B.gba"), &rom_path).expect("paired ROM");
    let project = scratch.0.join("project");
    let p = Program::<Gba>::open_gba(&rom_path, Some(&elf_path)).expect("image");
    let helper = p.function_by_name("helper").expect("helper");
    let caller = p.function_by_name("caller").expect("caller");
    let symbols = fs::read(&elf_path).expect("symbols");
    let contract = gba_contract::interface(
        helper.pc(),
        ["helper", "key"]
            .map(|n| gba_contract::readonly(&p, &symbols, n))
            .into(),
    );
    helper
        .verification(
            ir_core::text::parse(&fs::read_to_string(input.join("helper.ir")).expect("fixture"))
                .expect("spec"),
            contract,
        )
        .publish(&project)
        .expect("sealed receipts");
    let receipts =
        ReceiptSession::load_program(&project, &p, MxcsrPolicy::Checked).expect("reopen");
    let checked = Settings {
        receipts: Some(receipts.as_session()),
        ..Default::default()
    };
    let report = report_of(caller, L3, None, None, &checked);
    assert_eq!(
        report["projections"]
            .as_array()
            .expect("both recoveries")
            .len(),
        2
    );
    let rows = report["observations"].as_array().expect("calls");
    let binding = rows
        .iter()
        .find(|r| r["projection"] == "abi_private" && !r["receipt"].is_null())
        .expect("bound private call");
    let strict = rows
        .iter()
        .find(|r| r["projection"] == "no_private_stack" && r["pc"] == binding["pc"])
        .expect("same strict call");
    assert_eq!(strict["decision"], "refused");
    assert!(
        strict["reason"]
            .as_str()
            .expect("reason")
            .contains("ABI-private")
    );
    assert_eq!(binding["receipt"]["trust"], "Closed", "{report}");
    assert!(
        !binding["receipt"]["obligations"]
            .as_array()
            .expect("obligations")
            .is_empty()
    );
    assert_eq!(binding["binding"], "Original");
    let selected = report_of(
        caller,
        GuardedReturn,
        Some(&format!("bb{}", binding["binding_block"])),
        None,
        &checked,
    );
    assert_eq!(
        binding["invocation"],
        selected["observations"][0]["invocation"]
    );
    assert_eq!(
        binding["pc"], selected["observations"][0]["pc"],
        "Thumb BL uses the first halfword"
    );
    let by_block = report_of(
        caller,
        L3,
        Some(&format!("bb{}", binding["block"])),
        None,
        &checked,
    );
    assert_eq!(by_block["selected_source"]["pc"], binding["pc"]);
    let old = scratch.0.join("declarations");
    let rom = fs::read(&rom_path).expect("ROM");
    let digest = arch_common::image_sha1(&rom)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    fs::create_dir_all(old.join("facts")).expect("project");
    fs::write(
        old.join("manifest.json"),
        json!({"version":1,"isa":"gba","abi":"aapcs","sha1":digest}).to_string(),
    )
    .expect("manifest");
    let project = old;
    let load = || {
        ir_workbench::workspace::Identity::image(p.image())
            .load_project(&project)
            .expect("project")
    };
    let bare = load();
    let settings = Settings {
        project: Some(&bare),
        ..Default::default()
    };
    let report = report_of(caller, L3, None, None, &settings);
    let source = report["observations"][0]["pc"]
        .as_str()
        .expect("live observation PC");
    let at =
        u64::from_str_radix(source.strip_prefix("0x").expect("hex prefix"), 16).expect("source PC");
    let qualified = format!("{source}/ctx1");
    let text = render(
        caller,
        L3,
        Some(&qualified),
        None,
        &settings,
        ir_sdk::ReportFormat::Text,
    )
    .expect("text");
    assert!(String::from_utf8_lossy(&text).contains(&format!("@ {qualified}")));
    let tagged = report_of(caller, L3, Some(&format!("{:#x}", at | 1)), None, &settings);
    assert_eq!(tagged["selected_source"], json!({"pc":source,"context":1}));
    assert_eq!(tagged["observations"][0]["pc"], source);
    let projections = report["projections"].as_array().expect("projections");
    let strict = projections
        .iter()
        .find(|row| row["projection"] == "no_private_stack")
        .expect("strict projection");
    let private = projections
        .iter()
        .find(|row| row["projection"] == "abi_private")
        .expect("private projection");
    for projection in [strict, private] {
        let support = &projection["support"];
        assert!(
            support["scanned"].as_u64().is_some_and(|count| count > 0),
            "{report}"
        );
        assert!(support["diagnostic"].is_null(), "{report}");
        assert!(support["direct"][0]["register_ids"].is_array(), "{report}");
        assert!(support["limits"]["max_functions"].is_number(), "{report}");
    }
    use ir_analysis::project::contracts::{
        CalleeContract, DECLARED_CALLEE_CONTRACTS, DeclaredMemory,
    };
    let manifest = project.join("manifest.json");
    let mut settings: Value =
        serde_json::from_slice(&fs::read(&manifest).expect("manifest")).expect("project settings");
    settings["contracts"] = json!([DECLARED_CALLEE_CONTRACTS]);
    fs::write(manifest, settings.to_string()).expect("declare callee contract");
    let helper = p.function_by_name("helper").expect("helper").pc();
    fs::write(
        project.join("facts/contracts.jsonl"),
        serde_json::to_string(&CalleeContract {
            address: ir_analysis::Pc(arch_common::registers::gba::THUMB.0, helper),
            evidence: "Declared fixture effects".into(),
            reads: vec![],
            writes: vec![0],
            must_write: vec![],
            memory_reads: DeclaredMemory::Unknown,
            memory_writes: DeclaredMemory::Unknown,
            returns: vec![],
            noreturn: false,
            allocator: None,
        })
        .expect("declaration"),
    )
    .expect("write declaration");
    let declared = load();
    let report = report_of(
        caller,
        L3,
        None,
        None,
        &Settings {
            project: Some(&declared),
            ..Default::default()
        },
    );
    let rows = report["observations"].as_array().expect("calls");
    let helper_calls: Vec<_> = rows
        .iter()
        .filter(|row| row["callee"] == "helper")
        .collect();
    assert_eq!(helper_calls.len(), 2, "{report}");
    assert!(
        helper_calls
            .iter()
            .all(|row| row["decision"] == "refused" && row["receipt"].is_null()),
        "{report}"
    );
    assert!(
        helper_calls
            .iter()
            .all(|row| row["continuation_observation"]["register_ids"].is_array()),
        "{report}"
    );
}

#[test]
fn l3_pc_and_block_select_the_same_private_only_tail_call() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("boot.z64");
    let mut bytes = vec![0; 0x1000];
    bytes[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    bytes[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // Preserve the saved link across a non-frame store only under AbiPrivate.
    let words: [u32; 7] = [
        0x67bd_fff0,
        0xffbf_0008,
        0xfc80_0000,
        0xdfbf_0008,
        0x67bd_0010,
        0x0800_0500,
        0,
    ];
    bytes.extend(words.into_iter().flat_map(u32::to_be_bytes));
    fs::write(&rom, bytes).expect("boot ROM");
    let p = Program::<N64>::open_n64(&rom).expect("rom");
    let f = p.fr0_function(0xffff_ffff_8000_0400).expect("entry");
    let by_pc = explanation(f, L3, "0xffffffff80000414");
    let short = explanation(f, L3, "0x80000414/ctx0");
    assert_eq!(by_pc["observations"], short["observations"]);
    assert_eq!(short["observations"][0]["pc"], "0xffffffff80000414");
    let text = render(
        f,
        L3,
        Some("0x80000414/ctx0"),
        None,
        &Default::default(),
        ir_sdk::ReportFormat::Text,
    )
    .expect("text");
    assert!(String::from_utf8_lossy(&text).contains("@ 0xffffffff80000414/ctx0"));
    let bounds = |operand: &str| {
        let (site, v) = operand.split_once(':').expect("site");
        report_of(f, Smt, Some(site), Some(v), &Default::default())
    };
    let stack = bounds("0x80000414/ctx0:sp");
    assert_eq!(stack["observations"][0]["pc"], "0xffffffff80000414");
    assert_eq!(
        stack["observations"],
        bounds("0xffffffff80000414/ctx0:$sp")["observations"]
    );
    assert_eq!(by_pc["projections"][0]["site_status"], "absent", "{by_pc}");
    assert_eq!(by_pc["projections"][1]["site_status"], "matched", "{by_pc}");
    let observations = by_pc["observations"].as_array().expect("observations");
    assert_eq!(observations.len(), 1, "{by_pc}");
    assert_eq!(observations[0]["projection"], "abi_private");
    let block = format!("bb{}", observations[0]["block"]);
    let by_block = explanation(f, L3, &block);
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
    let report = elf_bounds(&image_path, "return");
    let row = &report["observations"][0];
    assert_eq!(row["decision"], "complete_bounds", "{report}");
    assert_eq!(row["projection_origin"], "exact_bounded_path", "{report}");
    assert_eq!(row["proof_class"], "value_analysis_interval", "{report}");
    assert_eq!(row["solver_calls"], 1);
    assert_eq!(row["unsat_refinement"], false);
    assert_eq!(row["witnessed_values"], json!([7]));
}

fn elf(code: &[u8]) -> Vec<u8> {
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(code);
    image
}

#[test]
fn incomplete_machine_cfgs_do_not_prove_universal_observations() {
    let scratch = Scratch::new();
    let image = scratch.0.join("incomplete.elf");
    for (open, tail) in [
        ("synthetic lift exit", &[0x0f, 0x05][..]), // syscall
        (
            "direct call into retained code",
            &[0xe8, 0xf6, 0xff, 0xff, 0xff, 0xc3],
        ), // call 0x401159; ret
    ] {
        let mut code = vec![
            0xb8, 7, 0, 0, 0, // mov eax,7
            0x85, 0xff, 0x75, 0x03, // test edi,edi; jne .open
            0xb0, 9, 0xc3, // mov al,9 (0x401159); ret (0x40115b)
            0xb0, 8, // .open: mov al,8
        ];
        code.extend(tail);
        fs::write(&image, elf(&code)).expect("image");

        let why = elf_bounds(&image, "0x40115b");
        assert_eq!(why["contract"]["open_cfg_reason"], open, "{why}");
        assert_eq!(why["observations"][0]["decision"], "open_cfg", "{why}");
        assert!(why["observations"][0]["outer"].is_null(), "{why}");
    }
}

#[test]
fn an_unadmitted_direct_thunk_is_open_even_when_the_modeled_path_proves_the_claim() {
    let scratch = Scratch::new();
    let image = scratch.0.join("thunk.elf");
    let mut bytes = elf(&[
        0xb8, 7, 0, 0, 0, // mov eax,7
        0x85, 0xff, 0x75, 0x03, // test edi,edi; jne .open
        0xb0, 9, 0xc3, // mov al,9 (0x401159); ret (0x40115b)
        0xb0, 8, 0xe8, 0x0d, 0, 0, 0, 0xc3, // .open: mov al,8; call 0x401170; ret
    ]);
    // Outside the selected ELF function: jump into its observed instruction.
    bytes[0x1170..0x1175].copy_from_slice(&[0xe9, 0xe4, 0xff, 0xff, 0xff]);
    fs::write(&image, bytes).expect("ELF");

    let why = elf_bounds(&image, "0x40115b");
    assert_eq!(
        why["contract"]["open_cfg_target"],
        json!([0, 0x401170]),
        "{why}"
    );
    assert_eq!(why["observations"][0]["decision"], "open_cfg", "{why}");
    assert!(why["observations"][0]["outer"].is_null(), "{why}");
}

const ROOT: u32 = 0x0800_0100;
fn cartridge_fixture_with_code(dir: &Path, caller: &[u8], callee: &[u8]) -> Vec<u8> {
    let pool = ROOT + caller.len() as u32;
    let load = pool + 4;
    let mut text_bytes = caller.to_vec();
    text_bytes.extend([0x30, 0x01, 0x00, 0x04]); // $d literal
    text_bytes.extend_from_slice(callee);
    write_cartridge_fixture(
        dir,
        &text_bytes,
        &[
            ("$t", ROOT, 0, 0),
            ("$d", pool, 0, 0),
            ("$t.2", load, 0, 0),
            ("arbitrary_root", ROOT | 1, caller.len() as u32, 0x12),
            ("odd_load", load | 1, callee.len() as u32, 0x12),
            ("pool_name", pool, 4, 0x11),
        ],
    )
}
fn write_cartridge_fixture(
    dir: &Path,
    text_bytes: &[u8],
    symbols: &[(&str, u32, u32, u8)],
) -> Vec<u8> {
    let (elf, rom) = cartridge::cartridge(text_bytes, symbols);
    fs::write(dir.join("pokeemerald.elf"), elf).expect("write fixture ELF");
    fs::write(dir.join("pokeemerald.gba"), &rom).expect("write fixture cartridge");
    rom
}
#[test]
fn why_reports_a_machine_reentry_source_with_original_calls()
-> Result<(), Box<dyn std::error::Error>> {
    // Cover both an explicit re-entry edge and a visit inside a callee.
    check_reentry_diagnostic(false)?;
    check_reentry_diagnostic(true)
}

fn check_reentry_diagnostic(helper_reenters: bool) -> Result<(), Box<dyn std::error::Error>> {
    let dir = Scratch::new();
    let caller: &[u8] = if helper_reenters {
        &[
            0x00, 0x29, 0x02, 0xd0, 0x00, 0xf0, 0x05, 0xf8, 0xfe, 0xe7, 0x01, 0x30, 0x70, 0x47,
        ] // cmp r1,#0; beq suffix; bl helper; b .; suffix: adds r0,#1; bx lr
    } else {
        &[
            0x00, 0xf0, 0x06, 0xf8, // bl unconditionally summarized helper
            0x01, 0x30, // adds r0,#1, also the local call target
            0xff, 0xf7, 0xfd, 0xff, // bl -6 (0x08000104)
            0xfe, 0xe7, // b .
        ]
    };
    let helper = if helper_reenters {
        [0x04, 0x20, 0xf9, 0xe7] // movs r0,#4; b caller+10, which returns 5
    } else {
        [0x05, 0x20, 0x70, 0x47]
    };
    cartridge_fixture_with_code(&dir.0, caller, &helper);

    let p = Program::<Gba>::open_gba(
        dir.0.join("pokeemerald.gba"),
        Some(&dir.0.join("pokeemerald.elf")),
    )?;
    let helper = p.function_by_name("odd_load")?;
    let mut c = gba_contract::interface(helper.pc(), vec![]);
    c.spec_args.clear();
    let proof = dir.0.join("proof");
    helper
        .verification(
            ir_core::text::parse("fn @constant() -> bv32 { entry: ret 5:bv32 }")
                .map_err(|e| e.to_string())?,
            c,
        )
        .publish(&proof)
        .map_err(|e| e.to_string())?;
    let f = p.function_by_name("arbitrary_root")?;
    let site = if helper_reenters {
        "0x800010c"
    } else {
        "0x8000106"
    };
    let plain = bounds_for(f, site, "r0");
    let receipts = ReceiptSession::load_program(&proof, &p, MxcsrPolicy::Checked)
        .map_err(|e| e.to_string())?;
    let projected = report_of(
        f,
        Smt,
        Some(site),
        Some("r0"),
        &Settings {
            private_stack: true,
            receipts: Some(receipts.as_session()),
            ..Default::default()
        },
    );
    assert_eq!(
        projected["contract"]["checked_applications"], true,
        "{projected}"
    );
    if helper_reenters {
        let row = &projected["observations"][0];
        assert_eq!(
            projected["contract"]["open_cfg_reason"],
            "receipt has no transitive control proof excluding re-entry",
            "{projected}"
        );
        assert_eq!(row["decision"], "open_cfg", "{projected}");
        assert!(
            row["outer"].is_null() && row["lifted_cfg"]["property"]["outer"].is_object(),
            "{projected}"
        );
        assert_eq!(row["status"], "unknown");
        assert_eq!(row["lifted_cfg"]["status"], "proved");
        assert_eq!(row["reasons"][0]["kind"], "receipt_without_closed_control");
        return Ok(());
    }
    assert_eq!(
        plain["contract"]["open_cfg_at"],
        json!([1, 0x08000106]),
        "{plain}"
    );
    assert_eq!(
        plain["contract"]["open_cfg_target"],
        json!([1, 0x08000104]),
        "{plain}"
    );
    for report in [plain, projected] {
        assert_eq!(
            report["observations"][0]["decision"], "open_cfg",
            "{report}"
        );
    }
    Ok(())
}

#[test]
fn cartridge_numeric_consumers_bind_nonempty_symbol_extents()
-> Result<(), Box<dyn std::error::Error>> {
    use ir_sdk::index::{
        IndexBuildRequest, IndexOutput,
        audit::{self, ArithmeticRequest, Audit},
    };
    let dir = Scratch::new();
    // push {lr}; movs r0,7; bl odd_load; pop {pc}; pool; adds r0,1; bx lr
    cartridge_fixture_with_code(
        &dir.0,
        &[0x00, 0xb5, 0x07, 0x20, 0x00, 0xf0, 0x03, 0xf8, 0x00, 0xbd],
        &[0x01, 0x30, 0x70, 0x47],
    );
    let index = dir.0.join("scoped.idx");

    let p = Program::<Gba>::open_gba(
        dir.0.join("pokeemerald.gba"),
        Some(&dir.0.join("pokeemerald.elf")),
    )?;
    let mut req = IndexBuildRequest::new(&p);
    req.output = Some(IndexOutput::new(&index));
    let mut altered = req.build()?.artifact;
    let audit = |path: &Path| -> Result<Value, Box<dyn std::error::Error>> {
        let mut session = ir_sdk::index::open_index(path)?;
        let functions = ["odd_load".into()];
        let request = ArithmeticRequest {
            functions: &functions,
            max_functions: None,
            per_function_ticks: None,
            max_ticks: None,
            divisions_only: false,
            include_trap_guards: false,
        };
        Ok(serde_json::to_value(audit::audit(
            &mut session,
            Audit::Arithmetic {
                image: p.image(),
                request,
            },
            100,
        )?)?)
    };
    assert_eq!(audit(&index)?["numeric_admitted"], true);
    let aligned = dir.0.join("aligned.index");
    altered
        .header
        .semantic_contract
        .assumptions
        .assume_aligned_loads = true;

    altered.write(fs::File::create(&aligned)?)?;
    let audit = audit(&aligned)?;
    assert_eq!(audit["numeric_admitted"], false, "{audit}");
    assert_eq!(audit["return_ranges"], json!([]));
    assert_eq!(audit["range_inspections"], json!([]));
    Ok(())
}
