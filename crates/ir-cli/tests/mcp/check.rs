use std::fs::{self, File};
use std::path::Path;

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, boot_payload, cli_output, output, path_text};

#[test]
fn check_inline_and_guest_queries_report_metadata_correctly() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("guest.elf"), dir.join("guest.index"));
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let ir = "fn @identity(%arg: bv8) -> bv8 { entry:\nret %arg\n}";

    // Inline IR works on bare `custom-ir mcp` without any image or index.
    let mut bare = Client::start(&[]);
    let bare_res = bare.tool("check", json!({"kind": "reach", "ir": ir, "query": "entry"}), false);
    assert!(bare_res["metadata"].is_null(), "{bare_res}");
    assert!(output(&bare_res).contains("reachable"), "{bare_res}");
    let bad_isa_ir = bare.request("tools/call", json!({"name": "check", "arguments": {"kind": "isa_safety", "ir": ir}}));
    assert_eq!(bad_isa_ir["error"]["code"], -32602, "{bad_isa_ir}");
    let bad_emit = bare.request("tools/call", json!({"name": "check", "arguments": {"kind": "reach", "ir": ir, "query": "entry", "emit_ir": true}}));
    assert_eq!(bad_emit["error"]["code"], -32602, "{bad_emit}");
    bare.finish();

    let mut mcp = Client::start(&["--elf", elf, "--index", archive]);
    let active = mcp.initialize("2025-11-25");
    for (kind, guest, inline) in [
        ("reach", "0x401355", "entry"),
        ("bounds", "return:rax", "entry:p0"),
        ("assert", "return:rax <= 31", "entry:arg <=u 255"),
        ("depends_on", "return:rax:rcx", "entry:%arg:p0"),
    ] {
        let in_res = mcp.tool("check", json!({"kind": kind, "ir": ir, "query": inline, "include_contracts": true}), false);
        assert_eq!(in_res.get("metadata"), Some(&Value::Null), "{kind}: {in_res}");
        let g_res = mcp.tool("check", json!({"kind": kind, "target": "masked_result", "query": guest, "private_stack": true}), false);
        assert!(g_res["metadata"].is_object(), "{kind}: {g_res}");
        assert_eq!(g_res["metadata"]["sha1"], active["sha1"], "{kind}: {g_res}");
        assert!(g_res["metadata"].get("contracts").is_none(), "{kind}: {g_res}");
    }
    let bad_cr = mcp.request("tools/call", json!({"name": "check", "arguments": {"kind": "reach", "ir": ir, "query": "entry", "options": {"use_caller_ranges": true}}}));
    assert_eq!(bad_cr["error"]["code"], -32602, "{bad_cr}");
    // CLI == MCP parity for sink.
    let cli_sink = cli_output(&["check", "--elf", elf, "--symbol", "masked_result", "--sink", "indirect", "--private-stack", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("check", json!({"kind": "sink", "target": "masked_result", "query": "indirect", "private_stack": true, "format": "json"}), false), &cli_sink);
    // Missing query error.
    let missing_q = mcp.request("tools/call", json!({"name": "check", "arguments": {"kind": "reach", "target": "masked_result"}}));
    assert_eq!(missing_q["error"]["code"], -32602, "{missing_q}");
    assert!(missing_q["error"]["message"].as_str().unwrap_or_default().contains("missing required field 'query'"), "{missing_q}");
    mcp.finish();
}

#[test]
fn check_isa_safety_and_trace_inspect_parity() {
    let dir = TempDir::new();
    let elf = dir.join("session.elf");
    let trace = dir.join("session-trace.json");
    let bytes = eval_elf::image();
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&elf, bytes).expect("write fixture");
    fs::write(&trace, json!({"trace_version": 1, "image_sha1": sha, "module_base": 0, "records": [
        {"kind": "hit", "rva": "0x401320", "count": 142},
        {"kind": "observation", "entry_rva": "0x401350", "reg_ranges": {"rdi": [0, 0]}, "non_null_regs": []}
    ]}).to_string()).expect("write trace");
    let elf_s = path_text(&elf);
    let mut client = Client::start(&["--elf", elf_s, "--trace", path_text(&trace), "--max-output-bytes", "262144"]);
    let ordinary = client.tool("inspect", json!({"target": "opaque_call"}), false);
    let pruned = client.tool("inspect", json!({"target": "opaque_call", "smt_prune": true}), false);
    assert!(output(&ordinary).contains("consume("), "{}", output(&ordinary));
    assert!(output(&pruned).contains("sat-smt pruned: branch @0x") && !output(&pruned).contains("consume("), "{}", output(&pruned));
    assert!(output(&pruned).contains("/* trace: hit 142× */"));

    let isa_json = client.tool("check", json!({"kind": "isa_safety", "target": "masked_result", "format": "json"}), false);
    let cli_isa = cli_output(&["check", "--isa-safety", "--elf", elf_s, "--symbol", "masked_result", "--format", "json"]);
    assert_tool_bytes(&isa_json, &cli_isa);
    let isa_text = client.tool("check", json!({"kind": "isa_safety", "target": "masked_result", "format": "text"}), false);
    let cli_isa_text = cli_output(&["check", "--isa-safety", "--elf", elf_s, "--symbol", "masked_result", "--format", "text"]);
    assert_tool_bytes(&isa_text, &cli_isa_text);
    assert!(output(&isa_text).contains("Declared premises:"), "{}", output(&isa_text));
    let isa_ir_text = client.tool("check", json!({"kind": "isa_safety", "target": "masked_result", "format": "text", "emit_ir": true}), false);
    let cli_isa_ir_text = cli_output(&["check", "--isa-safety", "--elf", elf_s, "--symbol", "masked_result", "--format", "text", "--emit-ir"]);
    assert_tool_bytes(&isa_ir_text, &cli_isa_ir_text);
    assert!(output(&isa_ir_text).contains("fn @"), "{}", output(&isa_ir_text));
    let isa_ir_json = client.tool("check", json!({"kind": "isa_safety", "target": "masked_result", "format": "json", "emit_ir": true}), false);
    let cli_isa_ir_json = cli_output(&["check", "--isa-safety", "--elf", elf_s, "--symbol", "masked_result", "--format", "json", "--emit-ir"]);
    assert_tool_bytes(&isa_ir_json, &cli_isa_ir_json);
    for bad_steps in [0, 8193] {
        let reply = client.request("tools/call", json!({"name": "check", "arguments": {
            "kind": "isa_safety", "target": "masked_result", "max_steps": bad_steps
        }}));
        assert_eq!(reply["error"]["code"], -32602, "{bad_steps}: {reply}");
        assert!(reply["error"]["message"].as_str().is_some_and(|s| s.contains("max_steps")), "{reply}");
    }

    let bad_q = client.tool("check", json!({"kind": "reach", "target": "masked_result", "query": "bb999999", "format": "json"}), true);
    let invalid: Value = serde_json::from_str(output(&bad_q)).expect("structured query error");
    assert_eq!(invalid["verdict"], "error", "{invalid}");
    client.finish();

    // isa_safety rejects non-x86 images cleanly.
    let rom = dir.join("boot.z64");
    fs::write(&rom, boot_payload(&[0x03e0_0008, 0])).expect("ROM");
    let mut n64 = Client::start(&["--n64", path_text(&rom)]);
    let err = n64.tool("check", json!({"kind": "isa_safety", "target": "0x80004200"}), true);
    assert!(output(&err).contains("x86-64 ELF or PE"), "{err}");
    n64.finish();
}

#[test]
fn why_qualified_pcs_and_conditional_caller_ranges_match_cli() {
    use ir_index::{Completeness, FlowLoss, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let source = dir.join("interworking.index");
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name,
                ir_index::ImagePlacement::Cartridge { load_base: 0x1000 }),
            ..Default::default()
        },
        functions: ["arm_body", "thumb_body"].into_iter().enumerate().map(|(ctx, name)| {
            let entry = Pc(ctx as u32, 0x1000);
            let src = Some(Pc(entry.0, 0x1010));
            let kind = if ctx == 0 { SiteKind::IndirectJump } else { SiteKind::TrampolineCall };
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = entry;
            f.edit_identity().name = name.into();
            f.edit_identity().blocks = 1;
            f.edit_identity().ops = 2;
            f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            f.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                block: Some(0), source: src, kind, origin: SiteOrigin::Field,
                completeness: Completeness::Open, location: Some(0x30004a0), reason: None, targets: vec![], evidence: Default::default(),
            }]);
            f.edit_joined().flow_losses = vec![FlowLoss {
                source: src, block: Some(0), kind, owner: entry, at_block: Some(0), instruction: None,
                blocker: ir_analysis::codeptr::flow::Blocker::MutableRegistrationLookup, coordinate: Some(0x30004a0),
                receiver: None, field: None, publications: 0, callee: None, store: Some(Pc(entry.0, 0x1004)),
                stack_interval: Some((0, 4)), budget: None,
            }];
            f
        }).collect(),
        ..Default::default()
    };
    index.write(File::create(&source).expect("fixture index")).expect("write fixture");
    let src_s = path_text(&source);
    let mut mcp = Client::start(&["--index", src_s]);
    let cli_why = cli_output(&["why", "--indirect-site", "--index", src_s, "--site", "0x1010/ctx1", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("explain_why", json!({"kind": "indirect_site", "site": "0x1010/ctx1", "format": "json"}), false), &cli_why);
    mcp.finish();

    // Conditional caller ranges via check(kind="reach"|"bounds", use_caller_ranges=true).
    let (elf_p, idx_p) = (dir.join("ranges.elf"), dir.join("ranges.index"));
    let (elf_s, idx_s) = (path_text(&elf_p), path_text(&idx_p));
    let mut image = eval_elf::image();
    image[0x10c0..0x10cd].copy_from_slice(&[0x85, 0xf6, 0x74, 4, 0x48, 0x89, 0xf0, 0xc3, 0x31, 0xd2, 0xf7, 0xf6, 0xc3]);
    fs::write(elf_s, image).expect("image");
    eval_elf::build_index(elf_s, idx_s);
    let mut client = Client::start(&["--index", idx_s, "--elf", elf_s]);
    for (flag, kind, query) in [("--reach", "reach", "0x4010c8"), ("--bounds", "bounds", "return:rax")] {
        let out = eval_elf::invoke(&["check", "--elf", elf_s, "--symbol", "decrypt", flag, query, "--index", idx_s, "--use-caller-ranges", "--format", "json"]);
        let cli = String::from_utf8(out.stdout).expect("CLI UTF-8");
        assert_tool_bytes(&client.tool("check", json!({"kind": kind, "target": "decrypt", "query": query, "format": "json", "use_caller_ranges": true}), false), &cli);
    }
    client.finish();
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
    let mut mcp = Client::start(&[]);
    let body = mcp.tool("check", json!({"kind": "bounds", "ir": ir, "query": "dead:%i", "synthesize": true, "format": "json"}), false);
    let report: Value = serde_json::from_str(output(&body)).expect("check report");
    let row = &report["observations"][0];
    assert_eq!(row["verdict"], "unreachable", "{report}");
    assert_eq!(row["evidence_kind"], "cutpoint_induction_unreachable");
    mcp.finish();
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
    let mut mcp = Client::start(&["--elf", elf]);
    let args = ["check", "--elf", elf, "--entry", "0x4010c0", "--ram", "--reach", "0x4010ca", "--emit-seed", seed, "--format", "json"];
    let cli = cli_output(&args);
    let body = mcp.tool("check", json!({"kind": "reach", "target": "0x4010c0", "query": "0x4010ca", "ram": true, "emit_seed": true}), false);
    assert_tool_bytes(&body, &cli);
    let report: Value = serde_json::from_str(&cli).expect("check");
    let bytes = fs::read(seed).expect("seed");
    let mut payload: Value = serde_json::from_slice(&bytes).expect("seed JSON");
    assert_eq!(report["seed"], payload);
    assert_eq!(payload["provenance"], "smt-replayed-witness");
    assert_eq!(payload["replayed"], true);
    let addr = u64::from_str_radix(payload["registers"]["rdi"].as_str().expect("rdi").trim_start_matches("0x"), 16).expect("address");
    assert_eq!(payload["memory"][addr.to_string()], 42);
    let replay = ["eval", "--elf", elf, "--seed", seed, "--format", "json"];
    let result: Value = serde_json::from_str(&cli_output(&replay)).expect("replay");
    assert_eq!(result["verdict"], "reached");
    assert_eq!(result["witness"], report["observations"][0]["witness"]);
    assert!(!eval_elf::invoke(&args).status.success());
    assert_eq!(fs::read(seed).expect("existing seed"), bytes);
    assert!(!fs::read_dir(&dir.0).expect("files").flatten().any(|e| e.path().extension().is_some_and(|s| s == "tmp")));
    payload["memory"][addr.to_string()] = json!(41);
    fs::write(seed, payload.to_string()).expect("modified seed");
    assert!(!eval_elf::invoke(&replay).status.success(), "changed branch must not report replay");
    fs::remove_file(seed).expect("delete seed");
    for query in ["bb0", "return"] {
        let cli = cli_output(&["check", "--elf", elf, "--symbol", "masked_result", "--private-stack", "--reach", query, "--emit-seed", seed, "--format", "json"]);
        let body = mcp.tool("check", json!({"kind": "reach", "target": "masked_result", "query": query, "private_stack": true, "emit_seed": true}), false);
        assert_tool_bytes(&body, &cli);
        let result: Value = serde_json::from_str(&cli_output(&replay)).expect("replay");
        assert_eq!(result["witness"], serde_json::from_str::<Value>(&cli).expect("check")["observations"][0]["witness"]);
        fs::remove_file(seed).expect("delete seed");
    }
    for (function, query, cap) in [("opaque", "bb2", "8192"), ("masked_result", "0x401355", "1")] {
        let cli = eval_elf::invoke(&["check", "--elf", elf, "--symbol", function, "--private-stack", "--reach", query, "--max-steps", cap, "--emit-seed", seed, "--format", "json"]);
        assert!(!cli.status.success() && !Path::new(seed).exists(), "{cli:?}");
        let body = mcp.tool("check", json!({"kind": "reach", "target": function, "query": query, "private_stack": true, "max_steps": cap.parse::<usize>().expect("cap"), "emit_seed": true}), false);
        assert_tool_bytes(&body, &String::from_utf8(cli.stdout).expect("json"));
        let report: Value = serde_json::from_str(output(&body)).expect("report");
        assert!(report.get("seed").is_none());
        assert_eq!(report["observations"][0]["verdict"], if cap == "1" { "unknown" } else { "unreachable" });
    }
    for (kind, args) in [
        ("reach", json!({"emit_seed": seed})),
        ("reach", json!({"emit_seed": null})),
        ("reach", json!({"emit_seed": true, "format": "text"})),
        ("bounds", json!({"emit_seed": false})),
    ] {
        let mut args = args;
        args["kind"] = json!(kind);
        args["target"] = json!("masked_result");
        args["query"] = json!("bb0");
        let r = mcp.request("tools/call", json!({"name": "check", "arguments": args}));
        assert_eq!(r["error"]["code"], -32602, "{kind}: {r}");
    }
    mcp.finish();
}

#[test]
fn bound_reports_reject_mismatched_mxcsr_and_n64_immutability_contracts() {
    let dir = TempDir::new();
    let elf = dir.join("image.elf");
    let elf_idx = dir.join("image.index");
    let assumed_idx = dir.join("assumed.index");
    let (elf, elf_idx, assumed_idx) = (path_text(&elf), path_text(&elf_idx), path_text(&assumed_idx));
    fs::write(elf, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(elf, elf_idx);
    cli_output(&["inspect", "--elf", elf, "--assume-default-mxcsr", "--index-all", "--index-out", assumed_idx]);
    for (index, request_mxcsr) in [(elf_idx, true), (assumed_idx, false)] {
        let mut mcp = Client::start(&["--elf", elf, "--index", index]);
        for args in [
            json!({"target": "masked_result", "assume_default_mxcsr": request_mxcsr}),
            json!({"target": "masked_result", "format": "ir", "assume_default_mxcsr": request_mxcsr}),
        ] {
            let body = mcp.tool("inspect", args, true);
            let text = output(&body);
            assert!(text.contains("Index contract mismatch:") && text.contains("assume_default_mxcsr"), "{body}");
        }
        mcp.finish();
    }
    let rom = dir.join("boot.z64");
    let index = dir.join("immutable.index");
    let (rom, index) = (path_text(&rom), path_text(&index));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0])).expect("N64 fixture");
    cli_output(&["n64", "--n64", rom, "--immutable-boot-payload", "--index-all", "--index-out", index]);
    let mut mcp = Client::start(&["--n64", rom, "--index", index]);
    for (tool, args) in [
        ("inspect", json!({"target": "0x80004200"})),
        ("inspect", json!({"target": "0x80004200", "format": "ir"})),
        ("slice", json!({"target": "0x80004200", "direction": "backward", "seed": "return"})),
    ] {
        let body = mcp.tool(tool, args, true);
        assert!(output(&body).contains("snapshot immutable boot payload contract differs from the live view"), "{body}");
    }
    mcp.finish();
}

#[test]
fn bound_n64_checks_preserve_unaligned_hex_project_names_and_reject_wrong_seed_entry() {
    let dir = TempDir::new();
    let rom = dir.join("named.z64");
    let project = dir.join("project");
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007, 0x03e0_0008, 0x2402_0009]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("boot ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("manifest.json"), json!({"version": 1, "sha1": sha, "isa": "mips", "abi": "o32"}).to_string()).expect("manifest");
    let entries = [("0x0001", 0xffff_ffff_8000_4200u64, 7), ("0x1", 0xffff_ffff_8000_4208, 9)];
    let facts = entries.map(|(name, pc, _)| json!({"address": [0, pc], "name": name}).to_string());
    fs::write(project.join("facts/entries.jsonl"), facts.join("\n")).expect("entries");
    let mut client = Client::start(&["--n64", path_text(&rom), "--project", path_text(&project)]);
    for (name, pc, value) in entries {
        let body = client.tool("check", json!({
            "kind": "assert", "target": name, "query": format!("return:reg2=={value}"), "format": "json"
        }), false);
        let report: Value = serde_json::from_str(output(&body)).expect("check report");
        assert_eq!(report["subject"]["entry"], name, "{report}");
        assert_eq!(report["subject"]["entry_address"], json!([0, pc]), "{report}");
        assert_eq!(report["verdict"], "holds", "{report}");
    }
    for target in ["missing@0x80004200", "0x1@0x80004200"] {
        let reject = client.tool("check", json!({"kind": "assert", "target": target, "query": "return:reg2==7"}), true);
        assert!(output(&reject).contains("no matching project entry"), "{reject}");
    }
    let qualified = client.tool("check", json!({
        "kind": "assert", "target": "0x0001@0x80004200/ctx0", "query": "return:reg2==7", "format": "json"
    }), false);
    let qualified: Value = serde_json::from_str(output(&qualified)).expect("check report");
    assert_eq!(qualified["verdict"], "holds", "{qualified}");
    let invalid = client.request("tools/call", json!({
        "name": "check", "arguments": {"kind": "reach", "target": "0x0001", "query": "bb0", "emit_seed": true}
    }));
    assert_eq!(invalid["error"]["code"], -32602, "{invalid}");
    let seed = dir.join("mips.seed");
    let (rom, seed) = (path_text(&rom), path_text(&seed));
    let failure = eval_elf::invoke(&["check", "--n64", rom, "--entry", "0x80004200", "--project", path_text(&project), "--reach", "bb0", "--emit-seed", seed]);
    assert!(!failure.status.success() && !Path::new(seed).exists());
    cli_output(&["check", "--n64", rom, "--entry", "0x80004200", "--reach", "bb0", "--emit-seed", seed]);
    for entry in ["0x80004200", "0xffffffff80004200"] {
        let out = cli_output(&["eval", "--n64", rom, "--entry", entry, "--seed", seed, "--format", "json"]);
        assert_eq!(serde_json::from_str::<Value>(&out).expect("replayed")["verdict"], "reached");
    }
    assert!(!eval_elf::invoke(&["eval", "--n64", rom, "--entry", "0x80004208", "--seed", seed]).status.success());
    client.finish();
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
    let mut mcp = Client::start(&["--elf", elf]);
    for (kind, flag, query, expected) in [
        ("bounds", "--bounds", "bb0:rax", 2),
        ("assert", "--assert", "bb0:rax == 7", 2),
        ("assert", "--assert", "bb0:rax != 7", 1),
    ] {
        let cli = eval_elf::invoke(&["check", "--elf", elf, "--symbol", "opaque", flag, query, "--format", "json"]);
        let text = String::from_utf8(cli.stdout).expect("check report");
        assert_eq!(cli.status.code(), Some(expected), "{text}");
        let body = mcp.tool("check", json!({"kind": kind, "target": "opaque", "query": query, "format": "json"}), false);
        assert_tool_bytes(&body, &text);
        let report: Value = serde_json::from_str(&text).expect("JSON");
        let row = &report["observations"][0];
        if expected == 2 {
            assert_eq!(row["verdict"], "unknown", "{report}");
            assert_eq!(row["evidence_kind"], "inconclusive_open_cfg");
            if flag == "--bounds" {
                assert!(row["outer"].is_null());
                assert_eq!(row["lifted_cfg"]["property"]["outer"]["unsigned"], json!([7, 7]));
            }
        } else {
            assert_eq!(row["replayed"], true);
            assert_eq!(row["witness"]["values"], json!(["0x7"]));
        }
    }
    mcp.finish();
}

#[test]
fn open_loop_retains_instruction_replay_but_scopes_universal_results() {
    let dir = TempDir::new();
    let path = dir.join("open.elf");
    let elf = path_text(&path);
    let mut image = eval_elf::image();
    let code = [
        0xb8, 0, 0, 0, 0,             // mov eax,0
        0x88, 0x06,                   // loop: mov [rsi],al (retained pre-effect PC)
        0x83, 0xc0, 1, 0x83, 0xf8, 3, // add eax,1; cmp eax,3
        0x72, 0xf6,                   // jb loop
        0x85, 0xff, 0x75, 0x01,       // test edi,edi; jne open
        0xc3,                         // ret
        0xff, 0xe7,                   // open: jmp rdi
    ];
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(&path, image).expect("ELF fixture");
    let mut mcp = Client::start(&["--elf", elf]);
    let base = ["check", "--elf", elf, "--symbol", "opaque", "--ram", "--format", "json", "--synthesize"];
    let listing = cli_output(&[&base[..], &["--emit-ir"]].concat());
    let listing: Value = serde_json::from_str(&listing).expect("IR report");
    let text = listing["report"].as_str().expect("emitted IR");
    let start = text.find("\nfn ").expect("function") + 1;
    let end = start + text[start..].find("\n}").expect("function end") + 2;
    let f = ir_core::text::parse(&text[start..end]).expect("lifted function");
    let (n, header) = f.blocks.iter().enumerate().find(|(_, b)| !b.params.is_empty())
        .unwrap_or_else(|| panic!("missing loop parameter: {text}"));
    let v = header.params[0].id.0;
    for (kind, flag, query, code) in [
        ("assert", "--assert", format!("bb{n}:%{v} == %{v}"), 2),
        ("bounds", "--bounds", format!("bb{n}:%{v}"), 2),
        ("assert", "--assert", format!("bb{n}:%{v} != %{v}"), 1),
        ("reach", "--reach", "0x401155".to_owned(), 0),
    ] {
        let cli = eval_elf::invoke(&[&base[..], &[flag, &query, "--require-reachable"]].concat());
        let text = String::from_utf8(cli.stdout).expect("CLI UTF-8");
        assert_eq!(cli.status.code(), Some(code), "{text} {}", String::from_utf8_lossy(&cli.stderr));
        let body = mcp.tool("check", json!({
            "kind": kind, "target": "opaque", "query": query, "synthesize": true, "ram": true,
            "require_reachable": true, "format": "json"
        }), false);
        assert_tool_bytes(&body, &text);
        let report: Value = serde_json::from_str(&text).expect("check report");
        let row = &report["observations"][0];
        assert_eq!(row["site_reachability"], "witnessed", "{row} {listing}");
        let steps = row["tactics"].as_array().expect("tactics");
        if code == 2 {
            assert_eq!(row["verdict"], "unknown", "{row}");
            assert_eq!(row["scope"], "machine");
            assert_eq!(row["status"], "unknown");
            assert_eq!(row["lifted_cfg"]["status"], "proved");
            assert!(row["reason"].as_str().expect("reason").contains("unresolved indirect jump"));
            assert!(steps.iter().any(|s| s["tactic"] != "entry_replay" && s["contributed"] == false), "{row}");
            if flag == "--bounds" {
                assert!(row["outer"].is_null() && row["lifted_cfg"]["property"]["outer"].is_object());
                assert!(row["projection_exact"].is_null());
            }
        } else {
            assert_eq!(row["verdict"], if code == 1 { "refuted" } else { "reachable" });
            assert!(steps.iter().any(|s| s["tactic"] == "entry_replay" && s["contributed"] == true), "{row}");
        }
    }
    mcp.finish();
}
