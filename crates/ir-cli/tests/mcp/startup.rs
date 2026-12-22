use std::fs::{self, File};

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Header, Index};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, binary, boot_payload, cli_output, output, path_text, symbol_index};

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
        for (command, extra) in [
            ("inspect", &["--symbol", "decrypt"][..]),
            ("inspect", &presentation[..]),
            ("inspect", &["--index-all", "--index-out", path_text(&archive)][..]),
            ("check", &["--symbol", "decrypt", "--reach", "return"][..]),
            ("why", &["--symbol", "decrypt", "--guarded-return"][..]),
            ("mcp", &[][..]),
        ] {
            let args = [&[command][..], &common, extra].concat();
            let result = eval_elf::invoke(&args);
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(!result.status.success() && error.contains(expected), "{args:?}: {error}");
            assert!(result.stdout.is_empty() && !archive.exists(), "{args:?}");
        }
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
    let query = cli_output(&["query",index,"--project",project,"--function","decrypt"]);
    assert!(query.contains("Function decrypt"));
    assert_eq!(cli_output(&["inspect","--query-index",index,"--project",project,"--function","decrypt"]), query);
    let mut client = Client::start(&["--index",index,"--project",project]);
    let init = |client: &mut Client| client.request("initialize", json!({"protocolVersion":"2025-11-25"}));
    let first = init(&mut client);
    let id = &first["result"]["_meta"]["custom-ir/workspace"]["generation"];
    assert!(id.as_u64().is_some_and(|id| id > 0));
    fs::remove_dir_all(project).expect("unlink project");
    assert_eq!(init(&mut client)["result"]["_meta"]["custom-ir/workspace"]["generation"], *id);
    assert_eq!(output(&client.tool("query_function", json!({"selector":"decrypt","format":"text"}), false)), query);
    client.finish();
}

#[test]
fn function_tools_accept_exactly_one_nonempty_selector_name() {
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let index = dir.join("fixture.index");
    let (elf, index) = (path_text(&elf), path_text(&index));
    fs::write(elf, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    let mut client = Client::start(&["--elf",elf,"--index",index]);
    let listed = client.request("tools/list", json!({}));
    let tools = listed["result"]["tools"].as_array().expect("tools");
    for tool in tools {
        assert_eq!(tool["inputSchema"]["additionalProperties"], false, "{}", tool["name"]);
        let schema = &tool["inputSchema"];
        if let Some(options) = schema["properties"]["options"]["properties"].as_object() {
            for key in options.keys().filter(|k| schema["properties"].get(*k).is_some()) {
                let duplicate = json!({"not":{"required":["options",key],"properties":{"options":{"required":[key]}}}});
                assert!(schema["allOf"].as_array().is_some_and(|a| a.contains(&duplicate)), "{}: {key}", tool["name"]);
            }
        }
    }
    for (name, required) in [("opt_ir", "ir"), ("eval_ir", "ir"), ("learn_machine", "contract")] {
        let schema = &tools.iter().find(|t| t["name"] == name).expect("advertised tool")["inputSchema"];
        assert_eq!(schema["required"], json!([required]));
        assert!(schema.get("oneOf").is_none());
    }
    let contract = &tools.iter().find(|t| t["name"] == "learn_machine").expect("learn tool")["inputSchema"]["properties"]["contract"];
    assert_eq!(contract["additionalProperties"], false);
    assert!(contract["properties"].get("bodies").is_none());
    for field in ["state", "states", "observe", "inputs"] {
        let schema = &contract["properties"][field];
        let cell = if field == "state" { schema } else { &schema["items"] };
        let choices = cell["oneOf"].as_array().expect("coordinate alternatives");
        for (fields, valid) in [
            (vec![], false), (vec!["offset"], false), (vec!["reg"], false),
            (vec!["register","offset"], false), (vec!["address","reg","offset"], false),
            (vec!["address"], true), (vec!["register"], true), (vec!["reg","offset"], true),
        ] {
            let accepted = choices.iter().filter(|choice| {
                choice["required"].as_array().expect("required coordinates").iter()
                    .all(|key| fields.contains(&key.as_str().expect("field name")))
                    && fields.iter().all(|&key| choice["properties"][key] != false)
            }).count() == 1;
            assert_eq!(accepted, valid, "{field} {fields:?}");
        }
    }
    let arities = contract["oneOf"][1]["oneOf"].as_array().expect("matching tuple lengths");
    for states in 1..=4 {
        for initial in 1..=4 {
            let accepts = arities.iter().any(|a| [("states",states), ("initial",initial)].into_iter().all(|(field,n)| {
                let bound = &a["properties"][field];
                bound["minItems"].as_u64().expect("minimum arity") <= n && n <= bound["maxItems"].as_u64().expect("maximum arity")
            }));
            assert_eq!(accepts, states == initial);
        }
    }
    let slice = &tools.iter().find(|t| t["name"] == "slice_function").expect("slice tool")["inputSchema"]["properties"];
    for field in ["target", "selector", "seed"] {
        assert_eq!(slice[field]["pattern"], slice["target"]["pattern"], "{field}");
        assert!(slice[field]["pattern"].as_str().expect("nonblank pattern").contains(r"\u0085"));
        assert!(slice[field].get("maxLength").is_none());
        assert!(slice[field]["description"].as_str().expect("selector description").contains("1024 UTF-8 bytes"));
    }
    for (name, primary, alias, function, extra) in [
        ("query_function", "selector", "target", "decrypt", json!({"format":"json"})),
        ("query_call_sites", "target", "selector", "decrypt", json!({})),
        ("eval_call_sites", "target", "selector", "decrypt", json!({"max_sites":2})),
        ("decompile_pseudo", "target", "selector", "masked_result", json!({})),
        ("export_ir", "target", "selector", "masked_result", json!({})),
        ("slice_function", "target", "selector", "masked_result", json!({"direction":"backward","seed":"return"})),
        ("specialize_function", "target", "selector", "masked_result", json!({"regs":{"rdi":"12"}})),
        ("check_reach", "target", "selector", "masked_result", json!({"query":"return","private_stack":true})),
        ("check_bounds", "target", "selector", "masked_result", json!({"query":"return:rax","private_stack":true})),
        ("check_assert", "target", "selector", "masked_result", json!({"query":"return:rax<=31","private_stack":true})),
        ("check_depends_on", "target", "selector", "masked_result", json!({"query":"return:rax:rcx","private_stack":true})),
        ("challenge_observation", "target", "selector", "masked_result",
            json!({"observation":{"kind":"inline","pc":"0x401355","claim":"rax <= 31"}})),
        ("explain_why", "target", "selector", "masked_result", json!({"kind":"smt_proof"})),
    ] {
        let tool = tools.iter().find(|tool| tool["name"] == name).expect("advertised tool");
        let schema = &tool["inputSchema"];
        assert_eq!(schema["additionalProperties"], false);
        let mut alternatives = vec![json!({"required":[primary]}), json!({"required":[alias]})];
        if name.starts_with("check_") { alternatives.push(json!({"required":["ir"]})); }
        if name == "explain_why" {
            assert_eq!(schema["oneOf"][2]["properties"]["kind"]["enum"], json!(["indirect_site","indirect-site"]));
            assert_eq!(schema["oneOf"][2]["required"], json!(["site"]));
        } else { assert_eq!(schema["oneOf"], json!(alternatives)); }
        assert_eq!(schema["required"], match name {
            "slice_function" => json!(["direction", "seed"]),
            "challenge_observation" => json!(["observation"]),
            "explain_why" => json!(["kind"]),
            _ if name.starts_with("check_") => json!(["query"]),
            _ => json!([]),
        });
        for field in [primary, alias] {
            assert_eq!(schema["properties"][field]["type"], "string");
            assert!(schema["properties"][field]["pattern"].as_str().expect("nonblank pattern").contains(r"\u0085"));
        }
        assert!(tool["description"].as_str().expect("description").contains(&format!("either {primary} or {alias}")));

        let mut preferred = extra.clone();
        preferred[primary] = json!(function);
        let mut alternate = extra.clone();
        alternate[alias] = json!(function);
        let expected = client.tool(name, preferred.clone(), false);
        assert_eq!(client.tool(name, alternate, false), expected, "{name}");
        for (field, value) in [(alias, json!(function)), (alias, Value::Null), ("unknown", json!(1))] {
            let mut args = preferred.clone();
            args[field] = value;
            let response = client.request("tools/call", json!({"name":name,"arguments":args}));
            assert_eq!(response["error"]["code"], -32602, "{name}: {response}");
        }
        let response = client.request("tools/call", json!({"name":name,"arguments":extra}));
        assert_eq!(response["error"]["code"], -32602, "{name}: {response}");
        for empty in ["", "  ", "\u{0085}"] {
            preferred[primary] = json!(empty);
            let response = client.request("tools/call", json!({"name":name,"arguments":preferred}));
            assert_eq!(response["error"]["code"], -32602, "{name}: {response}");
        }
    }
    client.finish();
}

#[test]
fn accepts_tool_request_metadata() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    let mut client = Client::start(&["--index", path_text(&archive)]);
    let response = client.request("tools/call", json!({
        "name":"index_stats", "_meta":{"progressToken":"tok-1"}
    }));
    assert_eq!(response["result"]["isError"], false, "{response}");
    let stats = client.tool("index_stats", json!({}), false);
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
    for params in [
        json!({"name":"no_such_tool"}),
        json!({"name":"find_symbols", "arguments":{"pattern":false}}),
        json!({"name":"query_index", "arguments":{"option":"--write-query-cache", "arg":cache}}),
        json!({"name":"open_index", "arguments":{"index_path":second, "cache_path":cache}}),
        json!({"name":"query_index", "arguments":{"option":"--indirect-sites", "arg":null}}),
        json!({"name":"query_function", "arguments":{"selector":"missing", "format":null}}),
        json!({"name":"find_symbols", "arguments":{"pattern":"missing", "json":null}}),
        json!({"name":"find_symbols", "arguments":{"pattern":"missing", "include_contracts":null}}),
    ] {
        assert_eq!(client.request("tools/call", params)["error"]["code"], -32602);
    }
    let metadata = json!({"sha1":header.semantic_contract.sha1,"isa":"x86","abi":"sysv",
        "view":"canonical","observed_vptr_stability":false,
        "contracts_sha256":ir_index::display::contracts_sha256(&header).expect("contract digest"),"contracts_count":1});
    assert_eq!(client.tool("index_stats", json!({}), false)["metadata"]["contracts"], json!(["test index contract"]));
    for (selector, message) in [("missing", "missing"), ("ambiguous", "ambiguous")] {
        let failed = client.tool("query_function", json!({"selector":selector}), true);
        assert!(output(&failed).contains(message), "{failed}");
        assert_eq!(failed["metadata"], metadata);
    }
    let found = client.tool("find_symbols", json!({"pattern":"ns::Widget::build", "json":true}), false);
    let matches: Value = serde_json::from_str(output(&found)).expect("matches JSON");
    assert_eq!(matches["functions"][0]["demangled"], "ns::Widget::build");
    assert_eq!(found["metadata"], metadata);
    client.finish();

    let failed = binary().args(["mcp", "--index", path_text(&second), "--cache", path_text(&cache)])
        .output().expect("start with mismatched cache");
    assert!(!failed.status.success());
    assert!(failed.stdout.is_empty());
}

#[test]
fn startup_image_is_bound_and_call_site_query_is_allowlisted() {
    let dir = TempDir::new();
    let path = dir.join("initial.gba");
    let mut bytes = vec![0; 0x200];
    bytes[0x100..0x106].copy_from_slice(b"Bound\0");
    fs::write(&path, bytes).expect("guest image");
    let mut no_image = Client::start(&[]);
    let read = json!({"address": "0x08000100", "length": 6});
    let absent = no_image.tool("read_image_bytes", read.clone(), true);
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
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = caller;
            fixture.edit_identity().name = "caller".into();
            fixture.edit_joined().calls = vec![ir_index::CallEdge {
            source: Pc(0, 0x1020), target: callee, kind: ir_index::EdgeKind::Direct, args, reads: None, location: None,
        }];
            fixture
        }, {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = callee;
            fixture.edit_identity().name = "callee".into();
            fixture
        }],
        ..Default::default()
    };
    index.write(File::create(&archive).expect("archive")).expect("write fixture");
    let mut client = Client::start(&["--real", path_text(&path), "--index", path_text(&archive)]);
    client.initialize("2025-11-25");
    fs::write(&path, vec![0x41; 0x200]).expect("replace backing file after image load");
    let response: Value = serde_json::from_str(output(&client.tool("read_image_bytes", read, false))).expect("preview JSON");
    assert_eq!(response["utf8"], "Bound");
    assert_eq!(response["hex"], "426f756e6400");
    assert_eq!(response["immutable"], true);
    for args in [
        json!({"address":0x0800_0100, "length":6, "path":path}), json!({"address":0x0800_0100}),
        json!({"address":0x0800_0100, "length":4097}), json!({"address":-1, "length":6}),
        json!({"address":"not an address", "length":6}), json!({"address":0x0800_0200, "length":1}),
    ] {
        assert_eq!(client.request("tools/call", json!({"name":"read_image_bytes", "arguments":args}))["error"]["code"], -32602);
    }
    let call_sites = client.tool("query_call_sites", json!({"target":"callee"}), false);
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
    cli_output(&["n64","--n64",rom,"--project",project,"--root-only","--format","brief"]);
    let rejected = eval_elf::invoke(&["mcp","--n64",rom,"--project",project]);
    assert!(!rejected.status.success() && rejected.stdout.is_empty(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("MCP startup --project does not support the N64 immutable-boot-ranges contract"), "{rejected:?}");
}
