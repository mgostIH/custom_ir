use std::fs::{self, File};
use std::path::Path;

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

use super::eval_elf;
use super::{TempDir, boot_payload, cli_output, path_text};

fn report(args: &[&str]) -> Value {
    let run = eval_elf::invoke(args);
    serde_json::from_slice(&run.stdout).unwrap_or_else(|e| panic!("{args:?}: {e}: {run:?}"))
}

#[test]
fn check_inline_and_guest_queries() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("guest.elf"), dir.join("guest.index"));
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let ir = "fn @identity(%arg: bv8) -> bv8 { entry:\nret %arg\n}";

    let path = dir.join("identity.ir");
    fs::write(&path, ir).expect("inline IR");
    for (kind, guest, inline) in [
        ("reach", "0x401355", "entry"),
        ("bounds", "return:rax", "entry:p0"),
        ("assert", "return:rax <= 31", "entry:arg <=u 255"),
        ("depends_on", "return:rax:rcx", "entry:%arg:p0"),
    ] {
        let flag = format!("--{}", kind.replace('_', "-"));
        let local = report(&[
            "check",
            "--ir",
            path_text(&path),
            &flag,
            inline,
            "--format",
            "json",
        ]);
        let machine = report(&[
            "check",
            "--elf",
            elf,
            "--symbol",
            "masked_result",
            &flag,
            guest,
            "--format",
            "json",
        ]);
        for doc in [local, machine] {
            assert_ne!(doc["verdict"], "error", "{doc}");
            assert!(doc["observations"][0]["verdict"].is_string(), "{doc}");
        }
    }
    let cli_sink = cli_output(&[
        "check",
        "--elf",
        elf,
        "--symbol",
        "masked_result",
        "--sink",
        "indirect",
        "--private-stack",
        "--format",
        "json",
    ]);
    assert!(cli_sink.contains("indirect"));
}

#[test]
fn check_isa_safety_and_trace_inspect_parity() {
    let dir = TempDir::new();
    let elf = dir.join("session.elf");
    let trace = dir.join("session-trace.json");
    let bytes = eval_elf::image();
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&elf, bytes).expect("write fixture");
    fs::write(&trace, json!({"trace_version": 1, "image_sha1": sha, "module_base": 0, "records": [
        {"kind": "hit", "rva": "0x401320", "count": 142},
        {"kind": "observation", "entry_rva": "0x401350", "reg_ranges": {"rdi": [0, 0]}, "non_null_regs": []}
    ]}).to_string()).expect("write trace");
    let elf_s = path_text(&elf);
    let base = [
        "inspect",
        "--elf",
        elf_s,
        "--symbol",
        "opaque_call",
        "--root-only",
        "--format",
        "pseudo",
        "--trace",
        path_text(&trace),
    ];
    let ordinary = cli_output(&base);
    let pruned = cli_output(&[&base[..], &["--smt-prune"]].concat());
    assert!(ordinary.contains("consume("));
    assert!(pruned.contains("sat-smt pruned: branch @0x") && !pruned.contains("consume("));
    assert!(pruned.contains("/* trace: hit 142× */"));
    let cli_isa = cli_output(&[
        "check",
        "--isa-safety",
        "--elf",
        elf_s,
        "--symbol",
        "masked_result",
        "--format",
        "json",
    ]);
    let cli_isa_text = cli_output(&[
        "check",
        "--isa-safety",
        "--elf",
        elf_s,
        "--symbol",
        "masked_result",
        "--format",
        "text",
    ]);
    let cli_isa_ir_text = cli_output(&[
        "check",
        "--isa-safety",
        "--elf",
        elf_s,
        "--symbol",
        "masked_result",
        "--format",
        "text",
        "--emit-ir",
    ]);
    let cli_isa_ir_json = cli_output(&[
        "check",
        "--isa-safety",
        "--elf",
        elf_s,
        "--symbol",
        "masked_result",
        "--format",
        "json",
        "--emit-ir",
    ]);
    assert!(cli_isa_text.contains("Declared premises:") && cli_isa_ir_text.contains("fn @"));
    assert!(!cli_isa.contains("fn @") && cli_isa_ir_json.contains("fn @"));
    let invalid = report(&[
        "check",
        "--elf",
        elf_s,
        "--symbol",
        "masked_result",
        "--reach",
        "bb999999",
        "--format",
        "json",
    ]);
    assert_eq!(invalid["verdict"], "error", "{invalid}");
    let rom = dir.join("boot.z64");
    fs::write(&rom, boot_payload(&[0x03e0_0008, 0])).expect("ROM");
    let program = ir_sdk::Program::<ir_sdk::N64>::open_n64(&rom).expect("N64");
    let entry = program.fr0_function(0xffff_ffff_8000_4200).expect("boot");
    let err = ir_sdk::check::check_isa_safety_image(
        program.image(),
        entry.address(),
        Default::default(),
        ir_sdk::IsaEmitPolicy::OmitIr,
    );
    assert!(err.is_err_and(|e| e.to_string().contains("x86-64 ELF or PE")));
}
#[test]
fn why_qualified_pcs_and_conditional_caller_ranges_match_cli() {
    use ir_index::{Completeness, FlowLoss, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let source = dir.join("interworking.index");
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &"a".repeat(40),
                "gba",
                arch_common::abi::AAPCS.name,
                ir_index::ImagePlacement::Cartridge { load_base: 0x1000 },
            ),
            ..Default::default()
        },
        functions: ["arm_body", "thumb_body"]
            .into_iter()
            .enumerate()
            .map(|(ctx, name)| {
                let entry = Pc(ctx as u32, 0x1000);
                let src = Some(Pc(entry.0, 0x1010));
                let kind = if ctx == 0 {
                    SiteKind::IndirectJump
                } else {
                    SiteKind::TrampolineCall
                };
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = entry;
                f.edit_identity().name = name.into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 2;
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                    block: Some(0),
                    source: src,
                    kind,
                    origin: SiteOrigin::Field,
                    completeness: Completeness::Open,
                    location: Some(0x30004a0),
                    reason: None,
                    targets: vec![],
                    evidence: Default::default(),
                }]);
                f.edit_joined().flow_losses = vec![FlowLoss {
                    source: src,
                    block: Some(0),
                    kind,
                    owner: entry,
                    at_block: Some(0),
                    instruction: None,
                    blocker: ir_analysis::codeptr::flow::Blocker::MutableRegistrationLookup,
                    coordinate: Some(0x30004a0),
                    receiver: None,
                    field: None,
                    publications: 0,
                    callee: None,
                    store: Some(Pc(entry.0, 0x1004)),
                    stack_interval: Some((0, 4)),
                    budget: None,
                }];
                f
            })
            .collect(),
        ..Default::default()
    };
    index
        .write(File::create(&source).expect("fixture index"))
        .expect("write fixture");
    let src_s = path_text(&source);
    let cli_why = cli_output(&[
        "why",
        "--indirect-site",
        "--index",
        src_s,
        "--site",
        "0x1010/ctx1",
        "--format",
        "json",
    ]);
    assert!(cli_why.contains("1010") || cli_why.contains("4112"));
    let (elf_p, idx_p) = (dir.join("ranges.elf"), dir.join("ranges.index"));
    let (elf_s, idx_s) = (path_text(&elf_p), path_text(&idx_p));
    let mut image = eval_elf::image();
    image[0x10c0..0x10cd].copy_from_slice(&[
        0x85, 0xf6, 0x74, 4, 0x48, 0x89, 0xf0, 0xc3, 0x31, 0xd2, 0xf7, 0xf6, 0xc3,
    ]);
    fs::write(elf_s, image).expect("image");
    eval_elf::build_index(elf_s, idx_s);
    for (flag, query) in [("--reach", "0x4010c8"), ("--bounds", "return:rax")] {
        let out = eval_elf::invoke(&[
            "check",
            "--elf",
            elf_s,
            "--symbol",
            "decrypt",
            flag,
            query,
            "--index",
            idx_s,
            "--use-caller-ranges",
            "--format",
            "json",
        ]);
        let cli = String::from_utf8(out.stdout).expect("CLI UTF-8");
        assert!(cli.contains("caller"), "{cli}");
    }
}

#[test]
fn unreachable_loop_bounds_retain_cutpoint_evidence() {
    let ir = "fn @looping(%x: bv4) -> bv4 {
        entry: jump header(0:bv4)
        header(%i: bv4):
          %more: bv1 = ult %i, 8:bv4
          br_if %more, body, done
        body:
          %square: bv4 = mul %x, %x
          %low: bv4 = and %square, 3:bv4
          %impossible: bv1 = eq %low, 2:bv4
          br_if %impossible, dead, next
        next:
          %increment: bv4 = add %i, 1:bv4
          jump header(%increment)
        dead: ret %i
        done: ret %i
    }";
    let dir = TempDir::new();
    let input = dir.join("loop.ir");
    fs::write(&input, ir).expect("loop");
    let report = report(&[
        "check",
        "--ir",
        path_text(&input),
        "--bounds",
        "dead:%i",
        "--synthesize",
        "--format",
        "json",
    ]);
    let row = &report["observations"][0];
    assert_eq!(row["verdict"], "unreachable", "{report}");
    assert_eq!(row["evidence_kind"], "cutpoint_induction_unreachable");
}

#[test]
fn replayed_reach_seeds_bind_the_image_and_recheck_the_concrete_prefix() {
    let dir = TempDir::new();
    let (elf, seed) = (dir.join("seed.elf"), dir.join("seed.json"));
    let (elf, seed) = (path_text(&elf), path_text(&seed));
    let mut bytes = eval_elf::image();
    // cmp byte ptr [rdi], 42; jne other; mov eax, 1; ret; other: ret
    bytes[0x10c0..0x10cc].copy_from_slice(&[0x80, 0x3f, 42, 0x75, 6, 0xb8, 1, 0, 0, 0, 0xc3, 0xc3]);
    fs::write(elf, bytes).expect("seed image");
    let args = [
        "check",
        "--elf",
        elf,
        "--entry",
        "0x4010c0",
        "--ram",
        "--reach",
        "0x4010ca",
        "--emit-seed",
        seed,
        "--format",
        "json",
    ];
    let cli = cli_output(&args);
    let report: Value = serde_json::from_str(&cli).expect("check");
    let bytes = fs::read(seed).expect("seed");
    let mut payload: Value = serde_json::from_slice(&bytes).expect("seed JSON");
    assert_eq!(report["seed"], payload);
    assert_eq!(payload["provenance"], "smt-replayed-witness");
    assert_eq!(payload["replayed"], true);
    let addr = u64::from_str_radix(
        payload["registers"]["rdi"]
            .as_str()
            .expect("rdi")
            .trim_start_matches("0x"),
        16,
    )
    .expect("address");
    assert_eq!(payload["memory"][addr.to_string()], 42);
    let replay = ["eval", "--elf", elf, "--seed", seed, "--format", "json"];
    let result: Value = serde_json::from_str(&cli_output(&replay)).expect("replay");
    assert_eq!(result["verdict"], "reached");
    assert_eq!(result["witness"], report["observations"][0]["witness"]);
    assert!(!eval_elf::invoke(&args).status.success());
    assert_eq!(fs::read(seed).expect("existing seed"), bytes);
    assert!(
        !fs::read_dir(&dir.0)
            .expect("files")
            .flatten()
            .any(|e| e.path().extension().is_some_and(|s| s == "tmp"))
    );
    payload["memory"][addr.to_string()] = json!(41);
    fs::write(seed, payload.to_string()).expect("modified seed");
    assert!(
        !eval_elf::invoke(&replay).status.success(),
        "changed branch must not report replay"
    );
    fs::remove_file(seed).expect("delete seed");
    for query in ["bb0", "return"] {
        let cli = cli_output(&[
            "check",
            "--elf",
            elf,
            "--symbol",
            "masked_result",
            "--private-stack",
            "--reach",
            query,
            "--emit-seed",
            seed,
            "--format",
            "json",
        ]);
        let result: Value = serde_json::from_str(&cli_output(&replay)).expect("replay");
        assert_eq!(
            result["witness"],
            serde_json::from_str::<Value>(&cli).expect("check")["observations"][0]["witness"]
        );
        fs::remove_file(seed).expect("delete seed");
    }
    for (function, query, cap) in [
        ("opaque", "bb2", "8192"),
        ("masked_result", "0x401355", "1"),
    ] {
        let cli = eval_elf::invoke(&[
            "check",
            "--elf",
            elf,
            "--symbol",
            function,
            "--private-stack",
            "--reach",
            query,
            "--max-steps",
            cap,
            "--emit-seed",
            seed,
            "--format",
            "json",
        ]);
        assert!(
            !cli.status.success() && !Path::new(seed).exists(),
            "{cli:?}"
        );
        let report: Value = serde_json::from_slice(&cli.stdout).expect("report");
        assert!(report.get("seed").is_none());
        assert_eq!(
            report["observations"][0]["verdict"],
            if cap == "1" { "unknown" } else { "unreachable" }
        );
    }
}

#[test]
fn bound_reports_reject_mismatched_mxcsr_and_n64_immutability_contracts() {
    let dir = TempDir::new();
    let elf = dir.join("image.elf");
    let elf_idx = dir.join("image.index");
    let assumed_idx = dir.join("assumed.index");
    let (elf, elf_idx, assumed_idx) = (
        path_text(&elf),
        path_text(&elf_idx),
        path_text(&assumed_idx),
    );
    fs::write(elf, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(elf, elf_idx);
    cli_output(&[
        "inspect",
        "--elf",
        elf,
        "--assume-default-mxcsr",
        "--index-all",
        "--index-out",
        assumed_idx,
    ]);
    for (index, request_mxcsr) in [(elf_idx, true), (assumed_idx, false)] {
        for format in ["pseudo", "ir-json"] {
            let mut args = vec![
                "inspect",
                "--elf",
                elf,
                "--symbol",
                "masked_result",
                "--index",
                index,
                "--format",
                format,
            ];
            if request_mxcsr {
                args.push("--assume-default-mxcsr");
            }
            let result = eval_elf::invoke(&args);
            let text = String::from_utf8_lossy(&result.stderr);
            assert!(
                !result.status.success() && text.contains("assume_default_mxcsr"),
                "{result:?}"
            );
        }
    }
    let rom = dir.join("boot.z64");
    let index = dir.join("immutable.index");
    let (rom, index) = (path_text(&rom), path_text(&index));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0])).expect("N64 fixture");
    cli_output(&[
        "n64",
        "--n64",
        rom,
        "--immutable-boot-payload",
        "--index-all",
        "--index-out",
        index,
    ]);
    for flags in [
        ["--format", "pseudo"],
        ["--format", "ir-json"],
        ["--slice-to", "return"],
    ] {
        let result = eval_elf::invoke(
            &[
                &[
                    "inspect",
                    "--n64",
                    rom,
                    "--entry",
                    "0x80004200",
                    "--index",
                    index,
                ][..],
                &flags,
            ]
            .concat(),
        );
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("immutable boot payload"),
            "{result:?}"
        );
    }
}

#[test]
fn bound_n64_checks_preserve_unaligned_hex_project_names_and_reject_wrong_seed_entry() {
    let dir = TempDir::new();
    let rom = dir.join("named.z64");
    let project = dir.join("project");
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007, 0x03e0_0008, 0x2402_0009]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&rom, bytes).expect("boot ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(
        project.join("manifest.json"),
        json!({"version": 1, "sha1": sha, "isa": "mips", "abi": "o32"}).to_string(),
    )
    .expect("manifest");
    let entries = [
        ("0x0001", 0xffff_ffff_8000_4200u64, 7),
        ("0x1", 0xffff_ffff_8000_4208, 9),
    ];
    let facts = entries.map(|(name, pc, _)| json!({"address": [0, pc], "name": name}).to_string());
    fs::write(project.join("facts/entries.jsonl"), facts.join("\n")).expect("entries");
    let check = |name: &str, formula: &str| {
        eval_elf::invoke(&[
            "check",
            "--n64",
            path_text(&rom),
            "--project",
            path_text(&project),
            "--symbol",
            name,
            "--assert",
            formula,
            "--format",
            "json",
        ])
    };
    for (name, pc, value) in entries {
        let result = check(name, &format!("return:reg2=={value}"));
        let report: Value = serde_json::from_slice(&result.stdout).expect("report");
        assert_eq!(report["subject"]["entry"], name, "{report}");
        assert_eq!(
            report["subject"]["entry_address"],
            json!([0, pc]),
            "{report}"
        );
        assert_eq!(report["verdict"], "holds", "{report}");
    }
    for target in ["missing@0x80004200", "0x1@0x80004200"] {
        let result = check(target, "return:reg2==7");
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("no matching project entry"),
            "{result:?}"
        );
    }
    let qualified = check("0x0001@0x80004200/ctx0", "return:reg2==7");
    assert!(qualified.status.success(), "{qualified:?}");
    let seed = dir.join("mips.seed");
    let (rom, seed) = (path_text(&rom), path_text(&seed));
    let failure = eval_elf::invoke(&[
        "check",
        "--n64",
        rom,
        "--entry",
        "0x80004200",
        "--project",
        path_text(&project),
        "--reach",
        "bb0",
        "--emit-seed",
        seed,
    ]);
    assert!(!failure.status.success() && !Path::new(seed).exists());
    cli_output(&[
        "check",
        "--n64",
        rom,
        "--entry",
        "0x80004200",
        "--reach",
        "bb0",
        "--emit-seed",
        seed,
    ]);
    for entry in ["0x80004200", "0xffffffff80004200"] {
        let out = cli_output(&[
            "eval", "--n64", rom, "--entry", entry, "--seed", seed, "--format", "json",
        ]);
        assert_eq!(
            serde_json::from_str::<Value>(&out).expect("replayed")["verdict"],
            "reached"
        );
    }
    assert!(
        !eval_elf::invoke(&[
            "eval",
            "--n64",
            rom,
            "--entry",
            "0x80004208",
            "--seed",
            seed
        ])
        .status
        .success()
    );
}

#[test]
fn ordinary_machine_queries_scope_proofs_but_keep_counterexamples() {
    let dir = TempDir::new();
    let path = dir.join("jump.elf");
    let mut image = eval_elf::image();
    let code = [0xb8, 7, 0, 0, 0, 0xff, 0xe7]; // mov eax,7; jmp rdi
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&path, image).expect("ELF fixture");
    let elf = path_text(&path);
    for (flag, query, expected) in [
        ("--bounds", "bb0:rax", 2),
        ("--assert", "bb0:rax == 7", 2),
        ("--assert", "bb0:rax != 7", 1),
    ] {
        let cli = eval_elf::invoke(&[
            "check", "--elf", elf, "--symbol", "opaque", flag, query, "--format", "json",
        ]);
        let text = String::from_utf8(cli.stdout).expect("check report");
        assert_eq!(cli.status.code(), Some(expected), "{text}");
        let report: Value = serde_json::from_str(&text).expect("JSON");
        let row = &report["observations"][0];
        if expected == 2 {
            assert_eq!(row["verdict"], "unknown", "{report}");
            assert_eq!(row["evidence_kind"], "inconclusive_open_cfg");
            if flag == "--bounds" {
                assert!(row["outer"].is_null());
                assert_eq!(
                    row["lifted_cfg"]["property"]["outer"]["unsigned"],
                    json!([7, 7])
                );
            }
        } else {
            assert_eq!(row["replayed"], true);
            assert_eq!(row["witness"]["values"], json!(["0x7"]));
        }
    }
}

#[test]
fn open_loop_retains_instruction_replay_but_scopes_universal_results() {
    let dir = TempDir::new();
    let path = dir.join("open.elf");
    let elf = path_text(&path);
    let mut image = eval_elf::image();
    let code = [
        0xb8, 0, 0, 0, 0, // mov eax,0
        0x88, 0x06, // loop: mov [rsi],al (retained pre-effect PC)
        0x83, 0xc0, 1, 0x83, 0xf8, 3, // add eax,1; cmp eax,3
        0x72, 0xf6, // jb loop
        0x85, 0xff, 0x75, 0x01, // test edi,edi; jne open
        0xc3, // ret
        0xff, 0xe7, // open: jmp rdi
    ];
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&path, image).expect("ELF fixture");
    let base = [
        "check",
        "--elf",
        elf,
        "--symbol",
        "opaque",
        "--ram",
        "--format",
        "json",
        "--synthesize",
    ];
    let listing = cli_output(&[&base[..], &["--emit-ir"]].concat());
    let listing: Value = serde_json::from_str(&listing).expect("IR report");
    let text = listing["report"].as_str().expect("emitted IR");
    let start = text.find("\nfn ").expect("function") + 1;
    let end = start + text[start..].find("\n}").expect("function end") + 2;
    let f = ir_core::text::parse(&text[start..end]).expect("lifted function");
    let (n, header) = f
        .blocks
        .iter()
        .enumerate()
        .find(|(_, b)| !b.params.is_empty())
        .unwrap_or_else(|| panic!("missing loop parameter: {text}"));
    let v = header.params[0].id.0;
    for (flag, query, code) in [
        ("--assert", format!("bb{n}:%{v} == %{v}"), 2),
        ("--bounds", format!("bb{n}:%{v}"), 2),
        ("--assert", format!("bb{n}:%{v} != %{v}"), 1),
        ("--reach", "0x401155".to_owned(), 0),
    ] {
        let cli = eval_elf::invoke(&[&base[..], &[flag, &query, "--require-reachable"]].concat());
        let text = String::from_utf8(cli.stdout).expect("CLI UTF-8");
        assert_eq!(
            cli.status.code(),
            Some(code),
            "{text} {}",
            String::from_utf8_lossy(&cli.stderr)
        );
        let report: Value = serde_json::from_str(&text).expect("check report");
        let row = &report["observations"][0];
        assert_eq!(row["site_reachability"], "witnessed", "{row} {listing}");
        let steps = row["tactics"].as_array().expect("tactics");
        if code == 2 {
            assert_eq!(row["verdict"], "unknown", "{row}");
            assert_eq!(row["scope"], "machine");
            assert_eq!(row["status"], "unknown");
            assert_eq!(row["lifted_cfg"]["status"], "proved");
            assert!(
                row["reason"]
                    .as_str()
                    .expect("reason")
                    .contains("unresolved indirect jump")
            );
            assert!(
                steps
                    .iter()
                    .any(|s| s["tactic"] != "entry_replay" && s["contributed"] == false),
                "{row}"
            );
            if flag == "--bounds" {
                assert!(
                    row["outer"].is_null() && row["lifted_cfg"]["property"]["outer"].is_object()
                );
                assert!(row["projection_exact"].is_null());
            }
        } else {
            assert_eq!(
                row["verdict"],
                if code == 1 { "refuted" } else { "reachable" }
            );
            assert!(
                steps
                    .iter()
                    .any(|s| s["tactic"] == "entry_replay" && s["contributed"] == true),
                "{row}"
            );
        }
    }
}
