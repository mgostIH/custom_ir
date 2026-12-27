use std::fs::{self, File};

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, boot_payload, cli_output, output, path_text, symbol_index};

const EXACT_12: [&str; 12] = [
    "find_symbols", "query_index", "disasm", "read_image", "inspect", "explain_why",
    "slice", "annotate", "eval", "compare", "check", "patch",
];

#[test]
fn slim_12_tool_surface_permissions_and_byte_budget() {
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let index = dir.join("fixture.index");
    let ov = dir.join("overlay.json");
    let (elf_s, idx_s, ov_s) = (path_text(&elf), path_text(&index), path_text(&ov));
    fs::write(elf_s, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(elf_s, idx_s);

    // Removed live runtime flags must be rejected cleanly.
    for (bad, needle) in [
        (&["mcp", "--allow-live-runtime"][..], "unknown option"),
        (&["mcp", "--rom", elf_s][..], "use --n64 PATH"),
    ] {
        let res = eval_elf::invoke(bad);
        assert!(!res.status.success(), "{bad:?} must be rejected");
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert!(stderr.contains(needle), "{bad:?}: {stderr}");
    }

    // Bare: 10 tools (hides annotate and patch).
    let mut bare = Client::start(&[]);
    let bare_list = bare.request("tools/list", json!({}));
    let bare_bytes = serde_json::to_vec(&bare_list["result"]).expect("bare encode").len();
    assert!(bare_bytes <= 16_000, "bare tools/list exceeded 16000B: {bare_bytes}");
    let bare_names: Vec<_> = bare_list["result"]["tools"].as_array().expect("bare tools")
        .iter().map(|t| t["name"].as_str().expect("name")).collect();
    assert_eq!(bare_names.len(), 10, "{bare_names:?}");
    assert!(!bare_names.contains(&"annotate"));
    assert!(!bare_names.contains(&"patch"));
    bare.finish();

    // Target only: 11 tools (shows patch, hides annotate).
    let mut target_only = Client::start(&["--elf", elf_s]);
    let t_names: Vec<_> = target_only.request("tools/list", json!({}))["result"]["tools"]
        .as_array().expect("tools").iter().map(|t| t["name"].as_str().expect("name").to_owned()).collect();
    assert_eq!(t_names.len(), 11, "{t_names:?}");
    assert!(t_names.contains(&"patch".to_owned()));
    assert!(!t_names.contains(&"annotate".to_owned()));
    target_only.finish();

    // Index + writable overlay (no target): 11 tools (shows annotate, hides patch).
    let mut no_target = Client::start(&["--index", idx_s, "--overlay", ov_s, "--writable-overlay"]);
    let nt_names: Vec<_> = no_target.request("tools/list", json!({}))["result"]["tools"]
        .as_array().expect("tools").iter().map(|t| t["name"].as_str().expect("name").to_owned()).collect();
    assert_eq!(nt_names.len(), 11, "{nt_names:?}");
    assert!(nt_names.contains(&"annotate".to_owned()));
    assert!(!nt_names.contains(&"patch".to_owned()));
    no_target.finish();

    // Full: all 12 tools in exact order, <= 16_000 B compact JSON.
    let mut full = Client::start(&["--index", idx_s, "--elf", elf_s, "--overlay", ov_s, "--writable-overlay"]);
    let full_list = full.request("tools/list", json!({}));
    let full_bytes = serde_json::to_vec(&full_list["result"]).expect("full encode").len();
    eprintln!("MCP tools/list compact bytes: bare={bare_bytes}, full={full_bytes}");
    assert!(full_bytes <= 16_000, "full tools/list exceeded 16000B: {full_bytes}");
    let tools = full_list["result"]["tools"].as_array().expect("tools");
    let full_names: Vec<_> = tools.iter().map(|t| t["name"].as_str().expect("name")).collect();
    assert_eq!(full_names, EXACT_12);
    for tool in tools {
        assert_eq!(tool["inputSchema"]["additionalProperties"], false, "{}", tool["name"]);
    }

    // Retired tool names must all return -32602 "unknown tool".
    for retired in [
        "audit", "trace_audit", "trace_diff", "learn_machine", "scaffold_machine",
        "runtime_probe", "runtime_plan_probes", "runtime_diff_exec", "runtime_diverge",
        "runtime_session_start", "proof_lemma", "proof_propose", "proof_compare", "export_lean",
        "read_image_bytes", "search_image", "disasm_around_pc", "eval_function", "eval_snapshot",
        "eval_call_sites", "decompile_pseudo", "export_ir", "slice_function", "specialize_function",
        "opt_ir", "eval_ir", "compare_functions", "challenge_observation", "concolic_explore",
        "check_reach", "check_bounds", "check_assert", "check_depends_on", "check_sink",
        "annotate_symbol", "define_struct", "add_site_note", "overlay_apply_batch",
        "workspace_status", "workspace_undo", "workspace_reload", "workspace_refresh",
        "workspace_premise_accept", "workspace_premise_revoke", "assumption_add", "assumption_list",
        "patch_create", "patch_apply_inline", "patch_load", "patch_export", "patch_list",
        "patch_inspect", "patch_impact", "patch_drop", "index_stats", "query_function",
        "query_call_sites", "query_field_deps", "query_field_accesses", "query_layout",
        "query_touches", "open_breakdown", "index_scorecard",
    ] {
        let reply = full.request("tools/call", json!({"name": retired, "arguments": {}}));
        assert_eq!(reply["error"]["code"], -32602, "{retired}: {reply}");
        assert_eq!(reply["error"]["message"], "unknown tool", "{retired}: {reply}");
    }

    // target/selector alias parity and strict validation.
    for (name, primary, alias, function, extra) in [
        ("inspect", "target", "selector", "masked_result", json!({})),
        ("slice", "target", "selector", "masked_result", json!({"direction": "backward", "seed": "return"})),
        ("explain_why", "target", "selector", "masked_result", json!({"kind": "smt_proof"})),
        ("check", "target", "selector", "masked_result", json!({"kind": "reach", "query": "return", "private_stack": true})),
        ("query_index", "selector", "target", "decrypt", json!({"option": "function", "format": "json"})),
    ] {
        let mut a = extra.clone();
        a[primary] = json!(function);
        let mut b = extra.clone();
        b[alias] = json!(function);
        assert_eq!(full.tool(name, a.clone(), false), full.tool(name, b, false), "{name}");
        for (k, v) in [(alias, json!(function)), (alias, Value::Null), ("unknown", json!(1))] {
            let mut bad = a.clone();
            bad[k] = v;
            assert_eq!(full.request("tools/call", json!({"name": name, "arguments": bad}))["error"]["code"], -32602, "{name}");
        }
        for empty in ["", "  ", "\u{0085}"] {
            let mut bad = a.clone();
            bad[primary] = json!(empty);
            assert_eq!(full.request("tools/call", json!({"name": name, "arguments": bad}))["error"]["code"], -32602, "{name}");
        }
    }
    full.finish();
}

#[test]
fn elf_project_identity_precedes_every_address_fact_and_cannot_be_waived_by_an_overlay() {
    let dir = TempDir::new();
    let (elf, project, overlay) = (dir.join("image.elf"), dir.join("project"), dir.join("other.json"));
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("facts/entries.jsonl"), "invalid address fact").expect("facts");
    ir_index::overlay::Overlay::new(&"0".repeat(40)).expect("foreign overlay").write_atomic(&overlay).expect("write overlay");
    let (elf, overlay) = (path_text(&elf), path_text(&overlay));
    let common = ["--elf", elf, "--project", path_text(&project)];
    let presentation = ["--overlay", overlay, "--allow-sha1-mismatch", "--format", "pseudo"];
    let archive = dir.join("never.index");
    for (digest, isa, abi, base, expected) in [
        ("0".repeat(40), "x86", "sysv", 0, "project SHA-1 mismatch"),
        (sha.clone(), "gba", "aapcs", 0, "project ISA/ABI mismatch"),
        (sha.clone(), "x86", "win64", 0, "project ISA/ABI mismatch"),
        (sha.clone(), "x86", "sysv", 4096, "project loader placement mismatch"),
    ] {
        fs::write(project.join("manifest.json"), json!({"version":1,"sha1":digest,"isa":isa,"abi":abi,"load_base":base})
            .to_string()).expect("manifest");
        let args = [&["mcp"][..], &common].concat();
        let result = eval_elf::invoke(&args);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success() && error.contains(expected), "{args:?}: {error}");
        assert!(result.stdout.is_empty() && !archive.exists(), "{args:?}");
    }
    let display = eval_elf::invoke(&[&["inspect", "--elf", elf, "--symbol", "decrypt"][..], &presentation].concat());
    assert!(display.status.success(), "{display:?}");
    let rejected = eval_elf::invoke(&["mcp", "--elf", elf, "--overlay", overlay]);
    assert!(!rejected.status.success() && String::from_utf8_lossy(&rejected.stderr).contains("image_sha1 mismatch"));
}

#[test]
fn query_only_startup_pins_one_generation_without_a_receipt_store() {
    let dir = TempDir::new();
    let (elf, index, project) = (dir.join("image.elf"), dir.join("image.index"), dir.join("project"));
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    let (elf, index) = (path_text(&elf), path_text(&index));
    eval_elf::build_index(elf, index);
    fs::create_dir(&project).expect("project");
    fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"x86","abi":"sysv",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"absent"}}).to_string()).expect("manifest");
    let project = path_text(&project);
    let query = cli_output(&["query", index, "--project", project, "--function", "decrypt"]);
    let mut client = Client::start(&["--index", index, "--project", project]);
    let init = |client: &mut Client| client.request("initialize", json!({"protocolVersion":"2025-11-25"}));
    let first = init(&mut client);
    let id = &first["result"]["_meta"]["custom-ir/workspace"]["generation"];
    assert!(id.as_u64().is_some_and(|id| id > 0));
    fs::remove_dir_all(project).expect("unlink project");
    assert_eq!(init(&mut client)["result"]["_meta"]["custom-ir/workspace"]["generation"], *id);
    assert_eq!(output(&client.tool("query_index", json!({"option":"function","selector":"decrypt","format":"text"}), false)), query);
    client.finish();
}

#[test]
fn accepts_tool_request_metadata() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    let mut client = Client::start(&["--index", path_text(&archive)]);
    let response = client.request("tools/call", json!({
        "name":"query_index", "arguments":{"option":"stats"}, "_meta":{"progressToken":"tok-1"}
    }));
    assert_eq!(response["result"]["isError"], false, "{response}");
    let stats = client.tool("query_index", json!({"option":"stats"}), false);
    assert_eq!(stats["metadata"]["sha1"], header.semantic_contract.sha1);
    client.finish();
}

#[test]
fn errors_do_not_discard_the_session_and_explicit_cache_never_falls_back() {
    let dir = TempDir::new();
    let first = dir.join("first.index");
    let second = dir.join("second.index");
    let cache = dir.join("first.qidx");
    let header = symbol_index(&first, 'a', &["ambiguous", "ambiguous", "_ZN2ns6Widget5buildEv"]);
    symbol_index(&second, 'b', &["replacement"]);
    ir_index::WorkspaceSession::write_query_cache(&first, &cache).expect("valid cache for first index");
    let mut client = Client::start(&["--index", path_text(&first), "--cache", path_text(&cache)]);
    client.initialize("2025-11-25");
    client.raw(b"");
    client.raw(&vec![b' '; 1 << 20]);
    assert_eq!(client.request("ping", json!({}))["result"], json!({}));
    client.raw(b"{");
    assert_eq!(client.receive()["error"]["code"], -32700);
    client.raw(&vec![b'x'; (1 << 20) + 32]);
    assert_eq!(client.receive()["error"]["code"], -32700);
    client.send(&json!({"jsonrpc":"2.0", "id":[], "method":"ping"}));
    let invalid = client.receive();
    assert_eq!(invalid["id"], Value::Null);
    assert_eq!(invalid["error"]["code"], -32600);
    assert_eq!(client.request("unknown", json!({}))["error"]["code"], -32601);
    client.raw(br#"{"jsonrpc":"2.0","id":77,"method":"tools/call","params":{"name":"find_symbols","arguments":{"pattern":"a","p\u0061ttern":"b"}}}"#);
    let dup = client.receive();
    assert_eq!(dup["id"], 77);
    assert_eq!(dup["error"]["code"], -32602);
    for params in [
        json!({"name":"no_such_tool"}),
        json!({"name":"find_symbols", "arguments":{"pattern":false}}),
        json!({"name":"query_index", "arguments":{"option":"--write-query-cache", "arg":cache}}),
        json!({"name":"query_index", "arguments":{"option":"--indirect-sites", "arg":null}}),
        json!({"name":"query_index", "arguments":{"option":"function", "selector":"missing", "format":null}}),
        json!({"name":"find_symbols", "arguments":{"pattern":"missing", "json":null}}),
        json!({"name":"find_symbols", "arguments":{"pattern":"missing", "include_contracts":null}}),
    ] {
        assert_eq!(client.request("tools/call", params)["error"]["code"], -32602);
    }
    let metadata = json!({"sha1":header.semantic_contract.sha1,"isa":"x86","abi":"sysv",
        "view":"canonical","observed_vptr_stability":false,
        "contracts_sha256":ir_index::display::contracts_sha256(&header).expect("contract digest"),"contracts_count":1});
    assert_eq!(
        client.tool("query_index", json!({"option":"stats","include_contracts":true}), false)["metadata"]["contracts"],
        json!(["test index contract"])
    );
    for (selector, message) in [("missing", "missing"), ("ambiguous", "ambiguous")] {
        let failed = client.tool("query_index", json!({"option":"function","selector":selector}), true);
        assert!(output(&failed).contains(message), "{failed}");
        assert_eq!(failed["metadata"], metadata);
    }
    let found = client.tool("find_symbols", json!({"pattern":"ns::Widget::build", "json":true}), false);
    let matches: Value = serde_json::from_str(output(&found)).expect("matches JSON");
    assert_eq!(matches["functions"][0]["demangled"], "ns::Widget::build");
    assert_eq!(found["metadata"], metadata);
    client.finish();

    let failed = super::helpers::binary().args(["mcp", "--index", path_text(&second), "--cache", path_text(&cache)])
        .output().expect("start with mismatched cache");
    assert!(!failed.status.success());
    assert!(failed.stdout.is_empty());
}

#[test]
fn startup_image_is_bound_and_read_image_unifies_bytes_and_search() {
    let dir = TempDir::new();
    let path = dir.join("initial.gba");
    let mut bytes = vec![0; 0x200];
    bytes[0x100..0x106].copy_from_slice(b"Bound\0");
    fs::write(&path, bytes).expect("guest image");
    let mut no_image = Client::start(&[]);
    let read = json!({"address": "0x08000100", "length": 6});
    let absent = no_image.tool("read_image", read.clone(), true);
    assert!(output(&absent).contains("no guest image was bound at MCP startup"));
    no_image.finish();
    let archive = dir.join("calls.index");
    let caller = Pc(0, 0x1000);
    let callee = Pc(0, 0x2000);
    let args = vec![ir_index::CallSiteArg { register: 1, value: ir_index::CallArgValue::Const { v: 17 } }];
    let index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "gba", "aapcs",
            ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM }), contracts: vec![] },
        functions: vec![{
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = caller;
            f.edit_identity().name = "caller".into();
            f.edit_joined().calls = vec![ir_index::CallEdge {
                source: Pc(0, 0x1020), target: callee, kind: ir_index::EdgeKind::Direct, args, reads: None, location: None,
            }];
            f
        }, {
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = callee;
            f.edit_identity().name = "callee".into();
            f
        }],
        ..Default::default()
    };
    index.write(File::create(&archive).expect("archive")).expect("write fixture");
    let mut client = Client::start(&["--real", path_text(&path), "--index", path_text(&archive)]);
    client.initialize("2025-11-25");
    fs::write(&path, vec![0x41; 0x200]).expect("replace backing file after image load");
    let response: Value = serde_json::from_str(output(&client.tool("read_image", read, false))).expect("preview JSON");
    assert_eq!(response["utf8"], "Bound");
    assert_eq!(response["hex"], "426f756e6400");
    assert_eq!(response["immutable"], true);
    let searched: Value = serde_json::from_str(output(&client.tool("read_image", json!({"text": "Bound", "format": "json"}), false))).expect("search JSON");
    assert_eq!(searched["literals"][0]["match_address"], 0x0800_0100, "{searched}");
    // Explicit ignore_case: false is accepted on bytes and pointer searches; only true is rejected.
    let bytes_false: Value = serde_json::from_str(output(&client.tool("read_image", json!({"mode": "search", "bytes": "426f", "ignore_case": false, "format": "json"}), false))).expect("bytes search JSON");
    assert_eq!(bytes_false["total_matches"], 1, "{bytes_false}");
    let ptr_false: Value = serde_json::from_str(output(&client.tool("read_image", json!({"mode": "search", "pointer": "0x08000100", "ignore_case": false, "format": "json"}), false))).expect("pointer search JSON");
    assert_eq!(ptr_false["total_matches"], 0, "{ptr_false}");
    for bad in [
        json!({"address":0x0800_0100, "length":6, "text":"Bound"}),
        json!({"mode":"bytes", "text":"Bound"}),
        json!({"mode":"search", "address":0x0800_0100, "length":6}),
        json!({"address":0x0800_0100, "length":6, "path":path}),
        json!({"address":0x0800_0100}),
        json!({"address":0x0800_0100, "length":4097}),
        json!({"address":-1, "length":6}),
        json!({"address":"not an address", "length":6}),
        json!({"address":0x0800_0200, "length":1}),
        json!({"mode":"bytes", "address":0x0800_0100, "length":4, "format":"text"}),
        json!({"mode":"search", "bytes":"426f", "ignore_case":true}),
        json!({"mode":"search", "pointer":"0x08000100", "ignore_case":true}),
        json!({"mode":"search", "pointer":"0x08000100", "referenced":true}),
    ] {
        assert_eq!(client.request("tools/call", json!({"name":"read_image", "arguments":bad}))["error"]["code"], -32602, "{bad}");
    }
    let call_sites = client.tool("query_index", json!({"option":"call_sites", "selector":"callee"}), false);
    let rows: Value = serde_json::from_str(output(&call_sites)).expect("call sites JSON");
    assert_eq!(rows["call_sites"][0]["call_pc"], json!([0, 0x1020]));
    assert_eq!(rows["call_sites"][0]["args"], json!([{"register":1,"value":{"k":"const","v":17}}]));
    assert_eq!(client.tool("query_index", json!({"option":"--call-sites", "arg":"callee", "format":"json"}), false), call_sites);
    client.finish();
}

#[test]
fn mcp_rejects_an_immutable_n64_project_at_startup() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let project = dir.join("project");
    let bytes = boot_payload(&[0x03e0_0008, 0]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("boot ROM");
    fs::create_dir(&project).expect("project directory");
    fs::write(project.join("manifest.json"), json!({
        "version":1,"sha1":sha,"isa":"mips","abi":"o32","contracts":["immutable-boot-ranges"],
        "memory":[{"start":0xffffffff80004200u64,"end":0xffffffff80004208u64,"kind":"immutable"}],
    }).to_string()).expect("immutable project");
    let (rom, project) = (path_text(&rom), path_text(&project));
    cli_output(&["n64", "--n64", rom, "--project", project, "--root-only", "--format", "brief"]);
    let rejected = eval_elf::invoke(&["mcp", "--n64", rom, "--project", project]);
    assert!(!rejected.status.success() && rejected.stdout.is_empty(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("MCP startup --project does not support the N64 immutable-boot-ranges contract"), "{rejected:?}");
}

#[test]
fn readonly_mcp_startup_skips_hypotheses_file() {
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let overlay = dir.join("overlay.json");
    let hyps = ir_index::overlay::stores::hypotheses_path(&overlay);
    let bytes = eval_elf::image();
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&elf, bytes).expect("ELF");
    ir_index::overlay::Overlay::new(&sha).expect("overlay").write_atomic(&overlay).expect("write overlay");
    fs::write(&hyps, "{not valid jsonl\n").expect("corrupt hypotheses");
    let (elf_s, ov_s) = (path_text(&elf), path_text(&overlay));

    let mut readonly = Client::start(&["--elf", elf_s, "--overlay", ov_s]);
    assert_eq!(readonly.request("ping", json!({}))["result"], json!({}));
    readonly.finish();

    let writable = eval_elf::invoke(&["mcp", "--elf", elf_s, "--overlay", ov_s, "--writable-overlay"]);
    assert!(!writable.status.success(), "writable startup must still validate hypotheses.jsonl");
}
