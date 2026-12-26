use std::fs::{self, File};
use std::io::BufReader;
use std::path::Path;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::process::{Command, Stdio};

use ir_index::Index;
use serde_json::{Value, json};

use super::eval_elf;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use super::runtime_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, cli_output, output, path_text};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn assert_runtime_plans(elf: &str, archive: &str) {
    use object::{Object, ObjectSymbol};

    let bytes = fs::read(elf).expect("fixture ELF");
    let file = object::File::parse(&*bytes).expect("ELF symbols");
    let symbol = |name| file.symbols().find(|s| s.name() == Ok(name)).expect("fixture symbol").address();
    let dispatch = symbol("dispatch");
    let mut client = Client::start(&["--index", archive]);
    let default_plan = client.tool("runtime_plan_probes", json!({}), false);
    assert_tool_bytes(&default_plan, &cli_output(&["runtime", "plan", "--index", archive, "--format", "json"]));

    let filtered = cli_output(&["runtime", "plan", "--index", archive, "--target", "dispatch",
        "--open-only", "--max-probes", "1", "--format", "json"]);
    let options = json!({"target":"dispatch","open_only":true,"max_probes":1});
    assert_tool_bytes(&client.tool("runtime_plan_probes", options, false), &filtered);
    let plan: Value = serde_json::from_str(&filtered).expect("filtered plan");
    assert_eq!(plan["probes"], json!([{
        "trigger":{"kind":"Transfer","coord":{"context":0,"addr":dispatch},"transfer_kind":"IndirectCall"},
        "projections":[{"kind":"TransferTarget"}],
        "mode":"Stream"
    }]));
    let text = cli_output(&["runtime", "plan", "--index", archive, "--target", "dispatch",
        "--open-only", "--format", "text"]);
    assert!(text.contains(&format!("indirect call at {dispatch:#x} in dispatch — target (stream)")), "{text}");

    let writes = cli_output(&["runtime", "plan", "--index", archive, "--include-global-writes", "--format", "json"]);
    assert_tool_bytes(&client.tool("runtime_plan_probes", json!({"include_global_writes":true}), false), &writes);
    let plan: Value = serde_json::from_str(&writes).expect("global plan");
    let watch = json!({
        "trigger":{"kind":"MemAccess","span":{"start":symbol("state"),"start_hex":format!("{:#x}", symbol("state")),"len":8},"access":"Write"},
        "projections":[{"kind":"WriteDelta"}],
        "mode":"Stream"
    });
    let default: Value = serde_json::from_str(output(&default_plan)).expect("default plan");
    assert!(!default["probes"].as_array().expect("default probes").contains(&watch));
    assert!(plan["probes"].as_array().expect("probes with writes").contains(&watch), "{plan}");
    client.finish();
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn session_step_rollback_at_event_cap_is_loss_not_seedable_execution() {
    use object::{Object, ObjectSymbol};
    let dir = TempDir::new();
    let elf = dir.join("step.elf");
    runtime_elf::build(&elf, false);
    let bytes = fs::read(&elf).expect("fixture");
    let file = object::File::parse(&*bytes).expect("ELF");
    let site = file.symbols().find(|s| s.name() == Ok("dispatch")).expect("dispatch").address();
    let mut mcp = Client::start(&["--elf", path_text(&elf), "--allow-live-runtime"]);
    let mut call = |tool, args| -> Value {
        serde_json::from_str(output(&mcp.tool(tool, args, false))).expect("session response")
    };
    let start = call("runtime_session_start", json!({"max_events":1}));
    let id = &start["session_id"];
    call("runtime_session_control", json!({"session_id":id,"action":"continue_to_pc","addr":format!("{site:#x}")}));
    let snapshot = call("runtime_session_inspect", json!({"session_id":id}));
    for _ in 0..2 {
        call("runtime_session_control", json!({"session_id":id,"action":"install_transfer_probe","addr":format!("{site:#x}")}));
    }
    let run = call("runtime_session_control", json!({"session_id":id,"action":"step","steps":1}));
    assert_eq!(run["steps"], 1);
    assert_eq!(run["events_drained"], 0);
    let mut request = json!({"session_id":id,"after":snapshot["sequence"]});
    let proposal = call("runtime_session_extract_observations", request.clone());
    assert_eq!(proposal["completeness"]["losses"][0]["reason"], "event_limit");
    request["snapshot_id"] = snapshot["snapshot_id"].clone();
    request["entry"] = json!({"context":0,"addr":format!("{site:#x}")});
    let refused = mcp.tool("runtime_session_extract_observations", request, true);
    assert!(output(&refused).contains("IneligibleSeed"));
    mcp.finish();
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn persistent_session_extracts_untrusted_evidence_after_exit() {
    use object::{Object, ObjectSymbol};
    let dir = TempDir::new();
    let elf = dir.join("session.elf");
    runtime_elf::build(&elf, true);
    let bytes = fs::read(&elf).expect("fixture");
    let file = object::File::parse(&*bytes).expect("ELF");
    let site = file.symbols().find(|s| s.name() == Ok("dispatch")).expect("dispatch").address();
    let mut mcp = Client::start(&["--elf", path_text(&elf), "--allow-live-runtime"]);
    let mut call = |tool, args| -> Value {
        serde_json::from_str(output(&mcp.tool(tool, args, false))).expect("session response")
    };
    let start = call("runtime_session_start", json!({"args":["b"]}));
    let id = &start["session_id"];
    call("runtime_session_control", json!({"session_id":id,"action":"install_transfer_probe","addr":format!("{site:#x}")}));
    let run = call("runtime_session_control", json!({"session_id":id,"action":"continue_to_exit"}));
    assert_eq!(run["terminated"], true);
    let proposal = call("runtime_session_extract_observations", json!({"session_id":id}));
    assert_eq!(proposal["format"], "custom-ir-proof-propose-v2");
    assert_eq!(proposal["epistemic_status"], "untrusted_proposal");
    assert_eq!(proposal["session"], *id);
    assert_eq!(proposal["dispatches"], json!([]));
    // `dispatch` is nested inside `_start` in `runtime_elf.rs`, so static
    // owner attribution soundly refuses both overlapping `@function` extents.
    assert_eq!(proposal["excluded"][0]["reason"], "ambiguous_owner");
    assert_eq!(proposal["excluded"][0]["site"], json!({"context":0,"addr":format!("{site:#x}")}));
    assert_eq!(proposal["interval"]["through"], run["sequence"]);
    assert_eq!(call("proof_propose", proposal.clone()), proposal);
    assert_eq!(call("runtime_session_close", json!({"session_id":id}))["closed"], true);
    mcp.finish();
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_startup_opt_in_and_cli_parity() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("runtime.elf"), dir.join("runtime.index"));
    runtime_elf::build(&elf, false);
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    eval_elf::build_index(elf, archive);
    let other = dir.join("other.elf");
    runtime_elf::build(&other, true);
    let mismatch = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["mcp", "--allow-live-runtime", "--index", archive, "--elf"]).arg(&other)
        .stdin(Stdio::null()).output().expect("mismatched startup");
    assert!(!mismatch.status.success());
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("runtime index does not match"));

    // The analysis base overlaps raw link addresses: a raw RVA must not
    // be implicitly reduced by that base a second time.
    let pie_bytes = fs::read(&other).expect("PIE fixture");
    let entry = {
        use object::{Object, ObjectSymbol};
        object::File::parse(&*pie_bytes).expect("PIE symbols").symbols().find(|s| s.name() == Ok("sample")).expect("sample").address()
    };
    let mut pie = Client::start(&["--elf", path_text(&other), "--base", "0x1000", "--allow-live-runtime"]);
    for selector in [format!("exec:{entry:#x}"), format!("exec:static@{:#x}", entry + 0x1000)] {
        let answer = pie.tool("runtime_probe", json!({"probes":[selector]}), false);
        let recorded: Value = serde_json::from_str(output(&answer)).expect("PIE capture");
        assert_eq!(recorded["events"][0]["payload"]["coord"]["addr"], entry);
    }
    pie.finish();

    assert_runtime_plans(elf, archive);

    let mut disabled = Client::start(&["--index", archive, "--elf", elf]);
    let list = disabled.request("tools/list", json!({}));
    let names = list["result"]["tools"].as_array().expect("published tools");
    assert!(names.iter().any(|t| t["name"] == "runtime_plan_probes"));
    for name in ["runtime_probe", "runtime_diff_exec", "runtime_diverge"] {
        assert!(!names.iter().any(|t| t["name"] == name), "{name} exposed without opt-in");
        let denied = disabled.request("tools/call", json!({"name":name,"arguments":{}}));
        assert_eq!(denied["error"]["code"], -32602);
        assert!(denied["error"]["message"].as_str().expect("diagnostic").contains("--allow-live-runtime"));
    }
    disabled.finish();

    let mut enabled = Client::start(&["--elf", elf, "--index", archive, "--allow-live-runtime"]);
    let planned = cli_output(&["runtime","probe","--elf",elf,"--index",archive,"--plan-all","--format","json","--","b"]);
    assert_tool_bytes(&enabled.tool("runtime_probe", json!({"plan_all":true,"args":["b"]}), false), &planned);
    let probe = cli_output(&["runtime","probe","--elf",elf,"--probe","transfer:dispatch","--watch","state+8:8","--format","json","--","b"]);
    assert_tool_bytes(&enabled.tool("runtime_probe", json!({"probes":["transfer:dispatch"],"watches":["state+8:8"],"args":["b"]}), false), &probe);
    let diverge = cli_output(&["runtime","diverge","--elf",elf,"--probe","transfer:dispatch","--format","json","--run-a","a","--run-b","b"]);
    assert_tool_bytes(&enabled.tool("runtime_diverge", json!({"probes":["transfer:dispatch"],"run_a":["a"],"run_b":["b"]}), false), &diverge);
    let diff = cli_output(&["runtime","diff-exec","--elf",elf,"--symbol","sample","--mem-span","rdi:16","--format","json","--","a"]);
    let replay = enabled.tool("runtime_diff_exec", json!({"symbol":"sample","mem_span":["rdi:16"],"args":["a"]}), false);
    let canonical = |text: &str| {
        let mut value: Value = serde_json::from_str(text).expect("differential report");
        assert_eq!(value["status"], "ExactMatch");
        // The freshly spawned processes have independently randomized stacks.
        for span in value["checked_spans"].as_array_mut().expect("checked spans") {
            if span["start"].as_u64().expect("runtime start") >= (1 << 40) {
                span["start"] = json!("stack");
                span["start_hex"] = json!("stack");
            }
        }
        value
    };
    assert_eq!(canonical(&diff), canonical(output(&replay)));
    let denied = enabled.request("tools/call", json!({"name":"runtime_probe","arguments":{"elf":"different.elf"}}));
    assert_eq!(denied["error"]["code"], -32602);
    let limit = enabled.tool("runtime_probe", json!({"timeout_ms":10001}), true);
    assert!(output(&limit).contains("timeout_ms must be in"));
    enabled.finish();
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_startup_accepts_independently_placed_pie_index() {
    use object::{Object, ObjectSymbol};

    let dir = TempDir::new();
    let (elf, archive) = (dir.join("fixture-pie"), dir.join("placed.index"));
    runtime_elf::build(&elf, true);
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    let build = eval_elf::invoke(&["inspect", "--elf", elf, "--base", "0x1000", "--index-all", "--index-out", archive]);
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));

    let raw = fs::read(elf).expect("PIE fixture");
    let file = object::File::parse(&*raw).expect("PIE symbols");
    let dispatch = file.symbols().find(|symbol| symbol.name() == Ok("dispatch")).expect("dispatch symbol").address();
    let mut mcp = Client::start(&["--elf", elf, "--index", archive, "--allow-live-runtime"]);
    let answer = mcp.tool("runtime_probe", json!({"plan_all":true, "args":["b"]}), false);
    let recording: Value = serde_json::from_str(output(&answer)).expect("PIE capture");
    assert!(recording["events"].as_array().expect("events").iter().any(|event| {
        let payload = &event["payload"];
        payload["kind"] == "Transfer" && payload["src"]["addr"] == dispatch
    }), "{recording}");
    mcp.finish();

    let placed = Index::read(BufReader::new(File::open(archive).expect("placed index"))).expect("read index");
    for (name, sha1, isa) in [
        ("wrong-digest.index", "0".repeat(40), "x86"),
        ("wrong-isa.index", placed.header.semantic_contract.sha1.clone(), "mips"),
    ] {
        // Keep only the header: x86-specific machine facts would invalidate
        // the wrong-ISA archive before it reached live target binding.
        let mut wrong = Index { header: placed.header.clone(), ..Index::default() };
        wrong.header.semantic_contract.sha1 = sha1;
        wrong.header.semantic_contract.isa = isa.into();
        let path = dir.join(name);
        wrong.write(File::create(&path).expect("mismatched index")).expect("write index");
        let rejected = eval_elf::invoke(&["mcp", "--elf", elf, "--index", path_text(&path), "--allow-live-runtime"]);
        let stderr = String::from_utf8_lossy(&rejected.stderr);
        assert!(!rejected.status.success() && stderr.contains("runtime index does not match the ELF image or architecture"),
            "{name}: {stderr}");
    }
}

#[test]
fn overlay_tools_are_opt_in_image_bound_and_reflect_updates_live() {
    let dir = TempDir::new();
    let elf = dir.join("presentation.elf");
    let archive = dir.join("presentation.index");
    let sidecar = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let bytes = fs::read(archive).expect("index bytes");
    let annotate = json!({"kind":"function","target":"decrypt","name":"decoded_name","param_names":{"rdi":"encoded"}});
    let writes = ["annotate_symbol", "define_struct", "add_site_note"];
    let mut unbound = Client::start(&["--index", archive]);
    let listed = unbound.request("tools/list", json!({}));
    let tools = listed["result"]["tools"].as_array().expect("tools");
    assert!(tools.iter().any(|tool| tool["name"] == "decompile_pseudo"));
    for name in writes {
        assert!(!tools.iter().any(|tool| tool["name"] == name));
        assert_eq!(unbound.request("tools/call", json!({"name":name,"arguments":annotate}))["error"]["code"], -32602);
    }
    let hidden = unbound.tool("decompile_pseudo", json!({"target":"decrypt"}), true);
    assert!(output(&hidden).contains("no guest image was bound at MCP startup"));
    unbound.finish();
    let no_overlay = eval_elf::invoke(&["mcp", "--elf", elf, "--writable-overlay"]);
    assert!(!no_overlay.status.success());

    let mut client = Client::start(&["--elf", elf, "--index", archive, "--overlay", sidecar, "--writable-overlay"]);
    for name in writes {
        let listed = client.request("tools/list", json!({}));
        assert!(listed["result"]["tools"].as_array().expect("tools").iter().any(|tool| tool["name"] == name));
    }
    let before = client.tool("decompile_pseudo", json!({"target":"decrypt"}), false);
    assert!(output(&before).contains("fn decrypt("));
    fs::remove_file(elf).expect("remove original image after startup");
    client.tool("annotate_symbol", annotate.clone(), false);
    client.tool("define_struct", json!({"name":"Example","size":8,
        "fields":[{"offset":4,"width":32,"name":"payload"},{"offset":0,"width":32,"name":"kind"}]}), false);
    client.tool("add_site_note", json!({"function":"decoded_name","pc":"0x4010c0","decoded_string":"café"}), false);
    assert!(output(&client.tool("find_symbols", json!({"pattern":"decoded_name"}), false)).contains("decrypt"));
    let listing = client.tool("decompile_pseudo", json!({"target":"decoded_name","strict":true}), false);
    for needle in ["fn decoded_name(", "encoded", "café", "struct Example", "payload"] {
        assert!(output(&listing).contains(needle), "{listing}");
    }
    client.tool("annotate_symbol", json!({"kind":"function","target":"read_frame","name":"decrypt_suffix"}), false);
    let exact = client.tool("decompile_pseudo", json!({"target":"decrypt"}), false);
    assert!(output(&exact).contains("fn decoded_name("), "{exact}");
    client.tool("annotate_symbol", json!({"kind":"function","target":"read_frame","name":"decrypt"}), false);
    let ambiguous = client.tool("decompile_pseudo", json!({"target":"decrypt"}), true);
    assert!(output(&ambiguous).contains("ambiguous function"), "{ambiguous}");
    client.tool("add_site_note", json!({"function":"decoded_name","pc":"0x4010c0","decoded_string":"café\u{1b}[2J\u{7}\u{85}*/"}), false);
    let safe = client.tool("decompile_pseudo", json!({"target":"decoded_name"}), false);
    assert!(!output(&safe).contains(['\u{1b}', '\u{7}', '\u{85}']), "{safe}");
    assert!(output(&safe).contains(r"café\u{1b}[2J\u{7}\u{85}* /"), "{safe}");
    client.tool("annotate_symbol", json!({"kind":"function","target":"read_frame","name":"0x4010c0","param_types":{"rdi":"Example"}}), false);
    let numeric = client.tool("decompile_pseudo", json!({"target":"0x4010c0"}), false);
    assert!(output(&numeric).contains("fn decoded_name("), "{numeric}");
    let field = client.tool("decompile_pseudo", json!({"target":"read_frame"}), false);
    assert!(output(&field).contains("(overlay alt, non-authoritative): kind@+0x0:bv32"), "{field}");
    client.tool("annotate_symbol", json!({"kind":"function","target":"read_frame","name":"f() { injected(); } */"}), false);
    let quoted = client.tool("decompile_pseudo", json!({"target":"read_frame"}), false);
    assert!(output(&quoted).contains("fn \"f() { injected(); } * /\"("), "{quoted}");
    let accepted = fs::read(sidecar).expect("published overlay");
    let note = json!({"function":"decoded_name","pc":"0x4010c0","comment":null});
    for (name, arguments) in [
        ("annotate_symbol", json!({"kind":"global","target":"0x403000","name":"x","path":sidecar})),
        ("define_struct", json!({"name":"Example","fields":[{"offset":0,"width":32,"name":"x","comment":null}]})),
        ("add_site_note", note),
        ("decompile_pseudo", json!({"target":"decoded_name","elf":elf})),
        ("decompile_pseudo", json!({"target":"decoded_name","strict":null})),
    ] {
        assert_eq!(client.request("tools/call", json!({"name":name,"arguments":arguments}))["error"]["code"], -32602);
    }
    assert_eq!(fs::read(sidecar).expect("unchanged overlay"), accepted);
    assert_eq!(fs::read(archive).expect("unchanged index"), bytes);
    client.finish();

    let mut readonly = Client::start(&["--index", archive, "--overlay", sidecar]);
    assert!(output(&readonly.tool("find_symbols", json!({"pattern":"decoded_name"}), false)).contains("[overlay:agent]"));
    assert_eq!(readonly.request("tools/call", json!({"name":"annotate_symbol","arguments":annotate}))["error"]["code"], -32602);
    readonly.finish();
}

#[test]
fn set_struct_validates_layout_before_journaling_and_respects_revision() {
    use ir_index::overlay::{Overlay, OverlayProvenance};
    let dir = TempDir::new();
    let elf = dir.join("layout.elf");
    let path = dir.join("overlay.json");
    let sidecar = path_text(&path);
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let help = cli_output(&["overlay", "set-struct", "--help"]);
    assert!(help.contains("--field OFFSET:WIDTH:NAME[:TYPE]"));
    cli_output(&["overlay", "init", "--elf", path_text(&elf), "--output", sidecar]);
    let read = || Overlay::read(&path).expect("canonical overlay");
    let rev = read().revision.to_string();
    let base = ["overlay", "set-struct", "--overlay", sidecar, "--name", "Packet"];
    let valid = ["--size", "0x10", "--field", "0x8:64:payload: net::Header* ", "--field", "0:32:kind"];
    let saved = fs::read(&path).expect("initial bytes");
    cli_output(&[&base[..], &valid, &["--dry-run", "--revision", &rev]].concat());
    assert_eq!(fs::read(&path).expect("unchanged"), saved);
    cli_output(&[&base[..], &valid, &["--revision", &rev]].concat());
    let committed = read();
    let def = &committed.structs["Packet"];
    let size = def.size.as_ref().expect("explicit size");
    assert_eq!((size.value, size.provenance), (16, OverlayProvenance::Analyst));
    assert_eq!(def.fields.len(), 2);
    assert_eq!((def.fields[0].name.as_str(), def.fields[0].width, def.fields[0].offset), ("kind", 32, 0));
    assert_eq!(def.fields[1].type_hint.as_deref(), Some("net::Header*"));
    assert_eq!(def.fields[1].offset, 8);
    assert_eq!(def.fields[1].provenance, OverlayProvenance::Analyst);
    let saved = fs::read(&path).expect("committed bytes");
    let unchanged = cli_output(&[&base[..], &["--size", "16", "--field", "0:32:kind", "--field", "8:64:payload:net::Header*"]].concat());
    assert!(unchanged.contains("unchanged"), "{unchanged}");
    for args in [
        &[][..], &["--field", "0:8"], &["--field", "-1:8:x"], &["--field", "0:0:x"], &["--field", "0:7:x"],
        &["--field", "0:65536:x"], &["--field", "9223372036854775807:8:x"], &["--field", "0:8:x:"],
        &["--field", "0:8: "], &["--field", "0:8:x:  "], &["--size", "0", "--field", "0:8:x"],
        &["--size", "4", "--field", "1:32:x"], &["--field", "8:16:b", "--field", "7:16:a"],
        &["--field", "0:8:x", "--field", "1:8:x"], &["--field", "0:8:x", "--field", "0:8:y"],
        &["--field", "1:8:x", "--revision", &rev], &["--conflict", "fail", "--field", "0:8:x"],
    ] {
        let result = eval_elf::invoke(&[&base[..], args].concat());
        assert!(!result.status.success(), "accepted invalid edit: {args:?}");
        assert_eq!(fs::read(&path).expect("atomic rejection"), saved, "{args:?}");
    }
    let next = committed.revision.to_string();
    cli_output(&[&base[..], &["--revision", &next, "--field", "0:8:a", "--field", "1:8:b"]].concat());
    assert!(read().structs["Packet"].size.is_none());
    cli_output(&["overlay", "undo", "--overlay", sidecar]);
    assert_eq!(&read().structs["Packet"], def);
}

#[test]
fn annotate_symbol_persists_typed_locals_returns_and_globals_as_one_transaction_per_call() {
    use ir_index::overlay::{LocalAnchor, Overlay, OverlayProvenance};
    let dir = TempDir::new();
    let elf = dir.join("locals.elf");
    let archive = dir.join("locals.index");
    let path = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&path));
    fs::write(elf, eval_elf::image()).expect("fixture");
    eval_elf::build_index(elf, archive);
    let mut client = Client::start(&["--elf", elf, "--index", archive, "--overlay", sidecar, "--writable-overlay"]);
    let list = client.request("tools/list", json!({}));
    let tool = list["result"]["tools"].as_array().expect("tools").iter()
        .find(|t| t["name"] == "annotate_symbol").expect("writable annotations");
    let props = &tool["inputSchema"]["properties"];
    assert_eq!(props["return_hint"]["properties"]["type_hint"]["type"], "string");
    assert_eq!(props["locals"]["items"]["required"], json!(["anchor","name"]));
    assert_eq!(props["type_hint"]["type"], "string");
    let param = json!({"anchor":{"kind":"abi-param","reg":"rdi"},"name":"encoded_buf","type_hint":"Buffer",
        "comment":"input", "enum_ref":"Kind"});
    let stack = json!({"anchor":{"kind":"frame","entry_sp_offset":-16,"width_bits":32},"name":"counter","body_id":"Aa01"});
    let function = json!({"kind":"function","target":"decrypt","return_hint":{"name":"done","type_hint":"u32","enum_ref":"Status"},
        "locals":[param,stack]});
    let global = json!({"kind":"global","target":"0x403000","type_hint":"Packet","provenance":"analyst"});
    let read = || Overlay::read(&path).expect("read overlay");
    client.tool("annotate_symbol", function.clone(), false);
    let first = read();
    let note = &first.functions["0x4010c0"];
    let ret = note.return_hint.as_ref().expect("return hint");
    assert_eq!(ret.value.name.as_deref(), Some("done"));
    assert_eq!(ret.value.type_hint.as_deref(), Some("u32"));
    assert_eq!(ret.value.enum_ref.as_deref(), Some("Status"));
    assert_eq!(ret.provenance, OverlayProvenance::Agent);
    assert_eq!(note.locals.len(), 2);
    assert_eq!(note.locals[0].name.value, "encoded_buf");
    assert_eq!(note.locals[0].type_hint.as_ref().expect("type").value, "Buffer");
    assert_eq!(note.locals[0].comment.as_ref().expect("comment").value, "input");
    assert_eq!(note.locals[0].enum_ref.as_deref(), Some("Kind"));
    assert!(matches!(note.locals[1].anchor, LocalAnchor::Frame(f) if f.entry_sp_offset == -16 && f.width_bits == 32));
    let listing = client.tool("decompile_pseudo", json!({"target":"decrypt"}), false);
    assert!(output(&listing).contains("return hint: name=done type=u32 enum=Status") && output(&listing).contains("encoded_buf: bv64"), "{listing}");
    client.tool("annotate_symbol", global.clone(), false);
    let second = read();
    assert_eq!(second.revision, first.revision + 1);
    let ty = second.globals["0x403000"].type_hint.as_ref().expect("type");
    assert_eq!(ty.value, "Packet");
    assert_eq!(ty.provenance, OverlayProvenance::Analyst);
    assert_eq!(&second.functions["0x4010c0"], note);
    let saved = fs::read(&path).expect("before invalid edits");
    for arguments in [
        json!({"kind":"function","target":"decrypt","type_hint":"Packet"}),
        json!({"kind":"global","target":"0x403000","return_hint":{"name":"x"}}),
        json!({"kind":"global","target":"0x403000","locals":[param]}),
        json!({"kind":"global","target":"0x403000","type_hint":" "}),
        json!({"kind":"function","target":"decrypt","return_hint":{}}),
        json!({"kind":"function","target":"decrypt","return_hint":{"name":null}}),
        json!({"kind":"function","target":"decrypt","locals":[]}),
        json!({"kind":"function","target":"decrypt","locals":[{"anchor":{"kind":"frame","entry_sp_offset":-8,"width_bits":0},"name":"x"}]}),
        json!({"kind":"function","target":"decrypt","locals":[{"anchor":{"kind":"abi-param","reg":"rdi"},"name":"x","body_id":"!bad"}]}),
        json!({"kind":"function","target":"decrypt","locals":[stack,{"anchor":stack["anchor"],"name":"dup","body_id":"aa01"}]}),
        json!({"kind":"function","target":"decrypt","locals":[{"anchor":param["anchor"],"name":"x","bogus":true}]}),
    ] {
        let result = client.request("tools/call", json!({"name":"annotate_symbol","arguments":arguments}));
        assert_eq!(result["error"]["code"], -32602, "{result}");
        assert_eq!(fs::read(&path).expect("unchanged"), saved);
    }
    client.tool("workspace_undo", json!({"expected_revision":second.revision}), false);
    assert_eq!(read().functions, first.functions);
    assert!(read().globals.is_empty());
    let changed = json!({"kind":"function","target":"decrypt","locals":[{"anchor":stack["anchor"],"name":"replaced","body_id":"AA01"}]});
    cli_output(&["overlay", "set-global", "--overlay", sidecar, "--addr", "0x403000", "--name", "outside"]);
    let stale = client.request("tools/call", json!({"name":"annotate_symbol","arguments":changed}));
    assert_eq!(stale["error"]["code"], -32602, "{stale}");
    assert_eq!(read().functions, first.functions);
    client.tool("workspace_reload", json!({}), false);
    client.tool("annotate_symbol", changed, false);
    let updated = read();
    assert_eq!(updated.functions["0x4010c0"].locals.len(), 2);
    assert_eq!(updated.functions["0x4010c0"].locals[1].name.value, "replaced");
    client.tool("workspace_undo", json!({}), false);
    assert_eq!(read().functions, first.functions);
    client.finish();

    let mut readonly = Client::start(&["--elf", elf, "--index", archive, "--overlay", sidecar]);
    let listing = readonly.tool("decompile_pseudo", json!({"target":"decrypt"}), false);
    assert!(output(&listing).contains("encoded_buf: bv64") && output(&listing).contains("return hint: name=done"), "{listing}");
    for arguments in [function, global] {
        assert_eq!(readonly.request("tools/call", json!({"name":"annotate_symbol","arguments":arguments}))["error"]["code"], -32602);
    }
    readonly.finish();
    assert_eq!(read().functions, first.functions);
}

#[test]
fn annotate_symbol_schema_requires_each_anchor_kinds_coordinates() {
    let dir = TempDir::new();
    let elf = dir.join("coordinates.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let mut client = Client::start(&["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"]);
    let list = client.request("tools/list", json!({}));
    let tool = list["result"]["tools"].as_array().expect("tools").iter()
        .find(|t| t["name"] == "annotate_symbol").expect("writable annotations");
    let variants = tool["inputSchema"]["properties"]["locals"]["items"]["properties"]["anchor"]["oneOf"]
        .as_array().expect("distinct anchor shapes");
    assert_eq!(variants.len(), 3);
    let args = |anchor: &Value| json!({"kind":"function","target":"0x4010c0","locals":[{"anchor":anchor,"name":"input"}]});
    for anchor in [
        json!({"kind":"frame","entry_sp_offset":-16,"width_bits":64}),
        json!({"kind":"abi-param","reg":"rdi"}),
        json!({"kind":"machine-origin","window_pc":0x4010c0,"window_ctx":0,"local_site":0,"phase":0,"op_ordinal":1,"width_bits":8}),
    ] {
        let variant = variants.iter().find(|v| v["properties"]["kind"]["const"] == anchor["kind"]).expect("anchor kind");
        assert_eq!(variant["additionalProperties"], false);
        let fields = anchor.as_object().expect("anchor");
        let props = variant["properties"].as_object().expect("variant properties");
        let required = variant["required"].as_array().expect("required coordinates");
        assert_eq!(required.len(), fields.len());
        assert_eq!(props.len(), fields.len() + usize::from(anchor["kind"] == "frame"));
        if anchor["kind"] == "frame" { assert!(props.contains_key("scope_end_offset")); }
        client.tool("annotate_symbol", args(&anchor), false);
        for key in fields.keys() {
            assert!(props.contains_key(key) && required.iter().any(|v| v == key), "{key} in {variant}");
            let mut missing = anchor.clone();
            missing.as_object_mut().expect("anchor").remove(key);
            let result = client.request("tools/call", json!({"name":"annotate_symbol","arguments":args(&missing)}));
            assert_eq!(result["error"]["code"], -32602, "{missing}: {result}");
        }
    }
    client.finish();
}

#[test]
fn annotate_symbol_refuses_duplicate_persisted_unbound_keys() {
    use ir_index::overlay::Overlay;
    let dir = TempDir::new();
    let elf = dir.join("legacy.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let startup = ["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"];
    let mut client = Client::start(&startup);
    let anchor = json!({"kind":"frame","entry_sp_offset":-16,"width_bits":32});
    client.tool("overlay_apply_batch", json!({"ops":[{"op":"set-function","key":"0x4010c0","locals":[{
        "anchor":anchor,"name":{"value":"original","provenance":"analyst"}
    }]}]}), false);
    client.finish();
    // SetFunction coalesces identical keys, but a legacy sidecar can contain both.
    let mut overlay = Overlay::read(&path).expect("seeded overlay");
    let locals = &mut overlay.functions.get_mut("0x4010c0").expect("function").locals;
    let mut duplicate = locals[0].clone();
    duplicate.name.value = "second".into();
    locals.push(duplicate);
    overlay.write_replace_atomic(&path).expect("duplicate unbound keys");
    let saved = fs::read(&path).expect("ambiguous overlay");
    let mut client = Client::start(&startup);
    let update = json!({"kind":"function","target":"0x4010c0","locals":[{"anchor":anchor,"name":"updated"}]});
    let response = client.request("tools/call", json!({"name":"annotate_symbol","arguments":update}));
    assert_eq!(response["error"]["code"], -32602, "{response}");
    assert!(response["error"]["message"].as_str().is_some_and(|s| s.contains("ambiguous existing local")), "{response}");
    assert_eq!(fs::read(&path).expect("rejected overlay"), saved);
    client.finish();
}

#[test]
fn annotate_symbol_updates_the_original_digest_spelling_and_refuses_ambiguous_keys() {
    use ir_index::overlay::Overlay;
    let dir = TempDir::new();
    let elf = dir.join("legacy.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let mut client = Client::start(&["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"]);
    let anchor = json!({"kind":"frame","entry_sp_offset":-16,"width_bits":32});
    // Batch accepts durable keys verbatim, unlike annotate_symbol's input normalization.
    let seed = |id: &str| json!({"ops":[{"op":"set-function","key":"0x4010c0","locals":[{
        "anchor":anchor,"body_id":id,"name":{"value":"original","provenance":"analyst"}
    }]}]});
    client.tool("overlay_apply_batch", seed("AA01"), false);
    let read = || Overlay::read(&path).expect("canonical overlay");
    assert_eq!(read().functions["0x4010c0"].locals[0].body_id.as_deref(), Some("AA01"));
    let update = json!({"kind":"function","target":"0x4010c0",
        "locals":[{"anchor":anchor,"body_id":"aa01","name":"updated"}]});
    client.tool("annotate_symbol", update.clone(), false);
    let after = read();
    let locals = &after.functions["0x4010c0"].locals;
    assert_eq!(locals.len(), 1);
    assert_eq!(locals[0].body_id.as_deref(), Some("AA01"));
    assert_eq!(locals[0].name.value, "updated");

    client.tool("overlay_apply_batch", seed("aa01"), false);
    let ambiguous = read();
    assert_eq!(ambiguous.functions["0x4010c0"].locals.iter().map(|l| l.body_id.as_deref()).collect::<Vec<_>>(),
        [Some("AA01"), Some("aa01")]);
    let saved = fs::read(&path).expect("ambiguous overlay");
    let response = client.request("tools/call", json!({"name":"annotate_symbol","arguments":update}));
    assert_eq!(response["error"]["code"], -32602, "{response}");
    assert!(response["error"]["message"].as_str().is_some_and(|s| s.contains("ambiguous existing local")), "{response}");
    assert_eq!(fs::read(&path).expect("rejected overlay"), saved);
    client.finish();
}

#[test]
fn mcp_new_overlay_rejects_reopening_at_another_load_base() {
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let overlay = dir.join("overlay.json");
    let mut image = eval_elf::image();
    image[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    fs::write(&elf, image).expect("write PIE fixture");
    let (elf, overlay) = (path_text(&elf), path_text(&overlay));
    let mut client = Client::start(&["--elf", elf, "--base", "0x100000", "--overlay", overlay, "--writable-overlay"]);
    client.tool("annotate_symbol", json!({"kind":"global","target":"0x503000","name":"data"}), false);
    client.finish();

    for (base, success) in [("0x100000", true), ("0x200000", false)] {
        let reopen = eval_elf::invoke(&["mcp", "--elf", elf, "--base", base, "--overlay", overlay, "--writable-overlay"]);
        let stderr = String::from_utf8_lossy(&reopen.stderr);
        assert_eq!(reopen.status.success(), success, "{stderr}");
        if !success { assert!(stderr.contains("overlay image_base mismatch"), "{stderr}"); }
    }
}

#[test]
fn mcp_new_index_only_overlay_rejects_reopening_at_another_load_base() {
    let dir = TempDir::new();
    let index = dir.join("original.index");
    let rebased = dir.join("rebased.index");
    let overlay = dir.join("overlay.json");
    for (path, base) in [(&index, "0x100000"), (&rebased, "0x200000")] {
        let snapshot = ir_index::Index {
            header: ir_index::Header {
                semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "x86", "win64", ir_index::ImagePlacement::Pe32Plus {
                    load_base: u64::from_str_radix(base.trim_start_matches("0x"), 16).expect("fixture base"),
                    loader: ir_index::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
                }),
                contracts: vec![format!("Windows x86-64 PE32+ at base {base}: fixture")],
            },
            ..Default::default()
        };
        snapshot.write(fs::File::create(path).expect("index")).expect("write index");
    }
    let overlay = path_text(&overlay);
    let mut client = Client::start(&["--index", path_text(&index), "--overlay", overlay, "--writable-overlay"]);
    client.tool("annotate_symbol", json!({"kind":"global","target":"0x101000","name":"data"}), false);
    client.finish();

    for (index, success) in [(&index, true), (&rebased, false)] {
        let reopen = eval_elf::invoke(&["mcp", "--index", path_text(index), "--overlay", overlay, "--writable-overlay"]);
        let stderr = String::from_utf8_lossy(&reopen.stderr);
        assert_eq!(reopen.status.success(), success, "{stderr}");
        if !success { assert!(stderr.contains("overlay image_base mismatch"), "{stderr}"); }
    }
}

#[test]
fn evaluated_annotations_round_trip_without_becoming_proof_premises() {
    use ir_index::overlay::{HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, Overlay, OverlayProvenance, stores};

    let dir = TempDir::new();
    let elf = dir.join("round-trip.elf");
    let archive = dir.join("round-trip.index");
    let sidecar = dir.join("overlay.json");
    let hypotheses = dir.join("hypotheses.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let run = |args: &[&str]| {
        let output = eval_elf::invoke(args);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stdout).expect("CLI UTF-8 output")
    };
    run(&["overlay", "init", "--output", sidecar, "--elf", elf]);
    run(&["eval", "--elf", elf, "--entry", "decrypt", "--reg", "rdi=0x402000", "--reg", "rsi=6",
        "--reg", "rdx=0x5a", "--buf", "rcx=6", "--write-overlay", sidecar]);
    run(&["eval", "--elf", elf, "--index", archive, "--eval-call-sites", "decrypt", "--max-sites", "2",
        "--write-overlay", sidecar]);
    let result = run(&["query", archive, "--overlay", sidecar, "--function", "decrypt"]);
    assert!(result.contains("[overlay:evaluated-constant]") && result.contains("Alpha"), "{result}");
    assert!(run(&["query", archive, "--overlay", sidecar, "--call-sites", "decrypt"]).contains("second!"));
    let listing = run(&["inspect", "--elf", elf, "--symbol", "decrypt", "--overlay", sidecar, "--format", "pseudo"]);
    assert!(listing.contains("fn decrypt(") && listing.contains("Alpha"), "{listing}");
    let brief = run(&["inspect", "--elf", elf, "--symbol", "decrypt", "--overlay", sidecar, "--format", "brief"]);
    assert!(brief.contains("[overlay:evaluated-constant]") && brief.contains("Alpha"));

    let c_header = dir.join("layout.h");
    fs::write(&c_header, "struct Face { unsigned tag; uint8_t bytes[12]; };\n")
        .expect("write synthetic header");
    run(&["overlay", "import-c", "--header", path_text(&c_header), "--overlay", sidecar]);
    let layout = run(&["query", archive, "--overlay", sidecar, "--global-struct", "Face"]);
    assert!(layout.contains("struct Face (16 bytes) [overlay:imported]") && layout.contains("bv96 bytes [overlay:imported]"), "{layout}");
    assert!(!run(&["query", archive, "--overlay", sidecar, "--global-struct", "0xface"]).contains("struct Face"));

    let other = dir.join("other.json");
    Overlay::new(&"0".repeat(40)).expect("other digest").write_atomic(&other).expect("other overlay");
    let wrong = eval_elf::invoke(&["query", archive, "--overlay", path_text(&other), "--function", "decrypt"]);
    assert!(!wrong.status.success() && String::from_utf8_lossy(&wrong.stderr).contains("image_sha1 mismatch"));
    assert!(run(&["query", archive, "--overlay", path_text(&other), "--allow-sha1-mismatch", "--function", "decrypt"])
        .contains("Function decrypt"));

    let plain = run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive,
        "--format", "pseudo", "--pseudo-strict"]);
    assert!(plain.contains("fn first_caller(") && plain.contains("indexed callees") && !plain.contains("fn decrypt("), "{plain}");
    assert!(plain.contains("Image contract:") && plain.contains("frame=AbiPrivateLocals")
        && plain.contains("recorded effect flags") && plain.contains("must-write before read"));
    assert_eq!(plain, run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--query-index", archive,
        "--format", "pseudo", "--pseudo-strict"]));
    let formatted = run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive, "--format", "pseudo"]);
    assert_ne!(formatted, plain, "--pseudo-strict must retain L1 statements the default listing rewrites");

    let overlay = Overlay::read(Path::new(sidecar)).expect("evaluated overlay");
    let mut overlay = Overlay::new(&overlay.image_sha1).expect("image digest");
    overlay.write_atomic(&hypotheses).expect("publish hypotheses overlay");
    let hyp_path = stores::hypotheses_path(&hypotheses);
    stores::write_hypotheses_atomic(&hyp_path, &[HypothesisRecord {
        format_version: HYPOTHESES_VERSION,
        id: "fake-effects".into(), entry: "0x401000".into(), kind: "effects".into(),
        entry_mode_unknown: false,
        claim: json!({"unknown_call":false,"must_return":true}),
        evidence_refs: Vec::new(),
        legacy_status: Some(HypothesisStatus::DeclaredContract),
        provenance: OverlayProvenance::Analyst, notes: None,
    }]).expect("publish hypotheses store");
    assert_eq!(plain, run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive,
        "--format", "pseudo", "--pseudo-strict", "--overlay", path_text(&hypotheses)]));
}

#[test]
fn n64_mcp_writes_sign_extended_function_global_and_site_keys() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let path = dir.join("overlay.json");
    let mut image = vec![0; 0x1008];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x03e0_0008)] {
        image[offset..offset+4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, image).expect("N64 fixture");
    let mut client = Client::start(&["--n64", path_text(&rom), "--overlay", path_text(&path), "--writable-overlay"]);
    let bad = client.request("tools/call", json!({"name":"annotate_symbol","arguments":{
        "kind":"function","target":"0x80004200/ctx2","name":"bootstrap"}}));
    assert_eq!(bad["error"]["code"], -32602);
    client.tool("annotate_symbol", json!({"kind":"function","target":"0x80004200/ctx0","name":"bootstrap"}), false);
    client.tool("annotate_symbol", json!({"kind":"global","target":"0x80004204","name":"constant"}), false);
    client.tool("add_site_note", json!({"function":"bootstrap","pc":"0x80004204/ctx0","comment":"delay slot"}), false);
    client.finish();
    let overlay = ir_index::overlay::Overlay::read(&path).expect("published overlay");
    assert_eq!(overlay.functions["0xffffffff80004200"].name_str(), Some("bootstrap"));
    assert_eq!(overlay.globals["0xffffffff80004204"].name_str(), Some("constant"));
    assert_eq!(overlay.site_notes["0xffffffff80004200@0xffffffff80004204"].comment_str(), Some("delay slot"));
}

#[test]
fn mips_numeric_annotations_use_indexed_contexts_and_reject_ambiguity() {
    use ir_index::{PublishedSummary, Header, Index};
    use ir_analysis::Pc;
    let dir = TempDir::new();
    let index = dir.join("context.index");
    let path = dir.join("overlay.json");
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "mips", "o32", Default::default()),
            ..Default::default() },
        functions: [(1, 0xffff_ffff_8000_4200), (0, 0xffff_ffff_8000_4210), (1, 0xffff_ffff_8000_4210)]
            .into_iter().map(|(ctx, addr)| {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(ctx, addr);
                fixture
            }).collect(),
        ..Default::default()
    };
    snapshot.write(fs::File::create(&index).expect("index")).expect("write index");
    let mut client = Client::start(&["--index", path_text(&index), "--overlay", path_text(&path), "--writable-overlay"]);
    client.tool("annotate_symbol", json!({"kind":"function","target":"0x80004200","name":"unique_context"}), false);
    client.tool("add_site_note", json!({"function":"unique_context","pc":"0x80004204","comment":"inherited"}), false);
    client.tool("add_site_note", json!({"function":"unique_context","pc":"0x80004208/ctx2","comment":"explicit"}), false);
    let ambiguous = client.request("tools/call", json!({"name":"annotate_symbol","arguments":{
        "kind":"function","target":"0x80004210","name":"ambiguous_context"}}));
    assert!(ambiguous["error"]["message"].as_str().is_some_and(|text| text.contains("ambiguous")), "{ambiguous}");
    client.finish();
    let overlay = ir_index::overlay::Overlay::read(&path).expect("published overlay");
    assert_eq!(overlay.functions["0xffffffff80004200/ctx1"].name_str(), Some("unique_context"));
    assert_eq!(overlay.site_notes["0xffffffff80004200/ctx1@0xffffffff80004204/ctx1"].comment_str(), Some("inherited"));
    assert_eq!(overlay.site_notes["0xffffffff80004200/ctx1@0xffffffff80004208/ctx2"].comment_str(), Some("explicit"));
}

#[cfg(unix)]
#[test]
fn gba_live_mcp_session_starts_inspects_and_closes() {
    let cli_bin = std::path::Path::new(env!("CARGO_BIN_EXE_custom-ir"));
    let adapter = std::env::var_os("CUSTOM_IR_MGBA_ADAPTER")
        .map(std::path::PathBuf::from)
        .or_else(|| cli_bin.parent().map(|d| d.join("ir-mgba-adapter")));
    let Some(adapter) = adapter.filter(|p| p.is_file()) else {
        eprintln!("skipping gba_live_mcp_session_starts_inspects_and_closes: ir-mgba-adapter not built");
        return;
    };
    let dir = TempDir::new();
    let rom_path = dir.join("synthetic.gba");
    let mut rom = vec![0u8; 0x200];
    rom[0..4].copy_from_slice(&0xea00_002eu32.to_le_bytes()); // b 0x0800_00c0
    rom[0xa0..0xac].copy_from_slice(b"IRMGBA_MCP  ");
    rom[0xb2] = 0x96;
    rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes()); // b .
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    fs::write(&rom_path, &rom).expect("write synthetic rom");

    // Detect the no-libmgba stub before launching MCP so real startup failures still fail hard.
    let probe = std::process::Command::new(&adapter)
        .args(["--rom", path_text(&rom_path), "--max-steps", "1"])
        .stdin(std::process::Stdio::null())
        .output();
    if let Ok(out) = &probe {
        let stderr = String::from_utf8_lossy(&out.stderr);
        if stderr.contains("without libmgba") || stderr.contains("mGBA support is not compiled") || stderr.contains("not available") {
            eprintln!("skipping gba_live_mcp_session_starts_inspects_and_closes: {stderr}");
            return;
        }
    }

    let mut client = Client::start(&["--rom", path_text(&rom_path), "--allow-live-runtime"]);
    let listed = client.request("tools/list", json!({}));
    let names: std::collections::BTreeSet<_> = listed["result"]["tools"]
        .as_array()
        .expect("tools")
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    assert!(names.contains("runtime_session_start"), "{names:?}");
    assert!(names.contains("runtime_session_inspect"), "{names:?}");
    assert!(names.contains("runtime_session_close"), "{names:?}");
    assert!(!names.contains("runtime_probe"), "Linux-only tool should be hidden on GBA startup");

    let start_resp = client.tool("runtime_session_start", json!({"backend": "gba", "max_steps": 1000}), false);
    let started: Value = serde_json::from_str(output(&start_resp)).expect("session start json");
    let sid = started["session_id"].as_u64().unwrap_or_else(|| panic!("expected session_id: {started}"));
    assert_eq!(started["backend"], "gba");
    assert_eq!(started["arch"]["isa"], "gba");
    assert_eq!(started["arch"]["abi"], "aapcs");
    assert_eq!(started["arch"]["endian"], "le");

    let insp_resp = client.tool("runtime_session_inspect", json!({"session_id": sid, "registers": ["r0", "pc"]}), false);
    let insp: Value = serde_json::from_str(output(&insp_resp)).expect("inspect json");
    assert!(insp["registers"].is_object(), "{insp}");

    let close_resp = client.tool("runtime_session_close", json!({"session_id": sid}), false);
    let closed: Value = serde_json::from_str(output(&close_resp)).expect("close json");
    assert_eq!(closed["closed"], true, "{closed}");
    client.finish();

    // At the minimum supported 256-byte cap, gba_scope is omitted so session_id is never truncated.
    let mut small = Client::start(&["--rom", path_text(&rom_path), "--allow-live-runtime", "--max-output-bytes", "256"]);
    let start_small = small.tool("runtime_session_start", json!({"backend": "gba", "max_steps": 1000}), false);
    let started_small: Value = serde_json::from_str(output(&start_small)).expect("compact gba start json");
    let small_sid = started_small["session_id"].as_u64().unwrap_or_else(|| panic!("expected untruncated session_id: {started_small}"));
    assert!(started_small.get("gba_scope").is_none(), "gba_scope should be omitted to protect session_id at cap=256");
    let close_small = small.tool("runtime_session_close", json!({"session_id": small_sid}), false);
    assert_eq!(serde_json::from_str::<Value>(output(&close_small)).expect("close")["closed"], true);
    small.finish();
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn workspace_refresh_and_premise_lifecycle_stay_honest_across_mcp_and_cli() {
    let dir = TempDir::new();
    let (elf, archive, overlay) = (
        dir.join("ws.elf"),
        dir.join("ws.index"),
        dir.join("ws.overlay.json"),
    );
    runtime_elf::build(&elf, false);
    eval_elf::build_index(path_text(&elf), path_text(&archive));

    // Seed one workspace-wide default_mxcsr proposal in assumptions.jsonl.
    let asm_path = ir_index::overlay::stores::assumptions_path(&overlay);
    let prop = ir_index::overlay::AssumptionProposal {
        format_version: ir_index::overlay::ASSUMPTIONS_VERSION,
        id: "asm-mxcsr".into(),
        entry: None,
        statement: "default_mxcsr".into(),
        rationale: Some("test premise".into()),
        provenance: ir_index::overlay::OverlayProvenance::Analyst,
    };
    fs::write(&asm_path, ir_index::overlay::stores::encode_jsonl(&[prop], "assumptions").expect("encode")).expect("write");

    let mut mcp = Client::start(&[
        "--index", path_text(&archive),
        "--elf", path_text(&elf),
        "--overlay", path_text(&overlay),
        "--writable-overlay",
    ]);
    let mut call = |tool, args| -> String {
        output(&mcp.tool(tool, args, false)).to_string()
    };

    // Missing provenance -> semantic_rebuild.
    let r0: Value = serde_json::from_str(&call("workspace_refresh", json!({}))).expect("refresh json");
    assert_eq!(r0["action"], "semantic_rebuild");
    assert_eq!(r0["semantic_swapped"], false);

    // Accept twice: first reports rebuild required, second is an unchanged no-op.
    let a1 = call("workspace_premise_accept", json!({"proposal_id": "asm-mxcsr"}));
    assert!(a1.contains("semantic_rebuild required"), "{a1}");
    let a2 = call("workspace_premise_accept", json!({"proposal_id": "asm-mxcsr"}));
    assert!(a2.contains("unchanged") && !a2.contains("semantic_rebuild required"), "{a2}");

    // Revoke twice: first reports rebuild required, second is an unchanged no-op.
    let rv1 = call("workspace_premise_revoke", json!({"premise": "default_mxcsr"}));
    assert!(rv1.contains("semantic_rebuild required"), "{rv1}");
    let rv2 = call("workspace_premise_revoke", json!({"premise": "default_mxcsr"}));
    assert!(rv2.contains("unchanged") && !rv2.contains("semantic_rebuild required"), "{rv2}");

    // Publish matching provenance for the real archive; CLI plan says up_to_date,
    // while MCP refresh honestly reports "unverified" (never falsely "up_to_date").
    let sha1 = {
        let bytes = fs::read(&elf).expect("elf");
        ir_image::hex_digest(arch_common::image_sha1(&bytes))
    };
    let parsed_idx = ir_index::WorkspaceSession::open(&archive).expect("open archive");
    let placement_json = serde_json::to_vec(&parsed_idx.header().semantic_contract.placement).expect("placement json");
    let placement_digest: String = arch_common::sha256::digest(&placement_json).iter().map(|b| format!("{b:02x}")).collect();
    let inputs = ir_workbench::workspace::refresh::SemanticInputs {
        image_sha1: sha1.clone(),
        placement_digest,
        project_semantic_sha256: "none".into(),
        accepted_premises: Default::default(),
        schema_version: ir_index::CURRENT_SCHEMA_VERSION,
        qidx_version: ir_index::QIDX_VERSION,
    };
    let archive_sha256 = ir_workbench::workspace::refresh::file_sha256(&archive).expect("sha256");
    let prov = ir_workbench::workspace::refresh::BuildProvenance::from_inputs(&inputs, archive_sha256, None, 0);
    let ws_dir = archive.parent().expect("workspace dir");
    ir_workbench::workspace::refresh::write_build_provenance_atomic(ws_dir, &prov).expect("write prov");

    let r1: Value = serde_json::from_str(&call("workspace_refresh", json!({}))).expect("refresh json");
    assert_eq!(r1["action"], "unverified", "{r1}");
    mcp.finish();

    let cli_out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args([
            "workspace", "plan",
            "--dir", path_text(ws_dir),
            "--index", path_text(&archive),
            "--image-sha1", &sha1,
        ])
        .output()
        .expect("workspace plan");
    assert!(cli_out.status.success(), "{}", String::from_utf8_lossy(&cli_out.stderr));
    let plan: Value = serde_json::from_slice(&cli_out.stdout).expect("plan json");
    assert_eq!(plan["action"], "up_to_date", "{plan}");
}

#[cfg(unix)]
#[test]
fn gdb_mcp_coop_pe_n64_gpio_stderr_and_mutation_gates() {
    use std::collections::BTreeMap;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::Duration;

    fn frame(payload: &[u8]) -> Vec<u8> {
        let sum = payload.iter().fold(0u8, |a, &b| a.wrapping_add(b));
        let mut out = Vec::with_capacity(payload.len() + 4);
        out.push(b'$');
        out.extend_from_slice(payload);
        out.extend_from_slice(format!("#{sum:02x}").as_bytes());
        out
    }

    fn hex_enc(bytes: &[u8]) -> String {
        let mut s = String::with_capacity(bytes.len() * 2);
        for b in bytes {
            s.push_str(&format!("{b:02x}"));
        }
        s
    }

    fn hex_dec(s: &str) -> Vec<u8> {
        s.as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap_or("00"), 16).unwrap_or(0))
            .collect()
    }

    struct Stub {
        mem: BTreeMap<u64, u8>,
        regs: Vec<u8>,
        no_ack: bool,
        threads: Vec<String>,
        thread_pos: usize,
        qoffsets: Option<String>,
        selected: Option<String>,
    }

    fn start_stub(stub: Arc<Mutex<Stub>>) -> (String, thread::JoinHandle<()>) {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind stub");
        let addr = listener.local_addr().expect("local_addr").to_string();
        let h = thread::spawn(move || {
            let Ok((mut stream, _)) = listener.accept() else { return };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
            loop {
                let mut b = [0u8; 1];
                loop {
                    match stream.read_exact(&mut b) {
                        Ok(()) if b[0] == b'$' => break,
                        Ok(()) => continue,
                        Err(_) => return,
                    }
                }
                let mut pkt = Vec::new();
                loop {
                    if stream.read_exact(&mut b).is_err() {
                        return;
                    }
                    if b[0] == b'#' {
                        break;
                    }
                    pkt.push(b[0]);
                }
                let mut csum = [0u8; 2];
                if stream.read_exact(&mut csum).is_err() {
                    return;
                }
                let no_ack = stub.lock().expect("lock").no_ack;
                if !no_ack && (stream.write_all(b"+").is_err() || stream.flush().is_err()) {
                    return;
                }
                let cmd = String::from_utf8_lossy(&pkt).into_owned();
                if cmd == "D" || cmd == "k" {
                    if cmd == "D" {
                        let _ = stream.write_all(&frame(b"OK"));
                        let _ = stream.flush();
                    }
                    break;
                }
                let mut st = stub.lock().expect("lock");
                let reply = if cmd.starts_with("qSupported") {
                    "PacketSize=400;swbreak+;hwbreak+;QStartNoAckMode+".into()
                } else if cmd == "QStartNoAckMode" {
                    st.no_ack = true;
                    "OK".into()
                } else if cmd == "qC" {
                    format!("QC{}", st.threads.first().map_or("1", String::as_str))
                } else if cmd == "qOffsets" {
                    st.qoffsets.clone().unwrap_or_default()
                } else if cmd == "qfThreadInfo" {
                    st.thread_pos = 0;
                    if st.threads.is_empty() {
                        String::new()
                    } else {
                        st.thread_pos = st.threads.len();
                        format!("m{}", st.threads.join(","))
                    }
                } else if cmd == "qsThreadInfo" {
                    "l".into()
                } else if let Some(tid) = cmd.strip_prefix("Hg") {
                    st.selected = Some(tid.to_string());
                    "OK".into()
                } else if cmd == "g" {
                    hex_enc(&st.regs)
                } else if let Some(hex) = cmd.strip_prefix('G') {
                    st.regs = hex_dec(hex);
                    "OK".into()
                } else if let Some(rest) = cmd.strip_prefix('P') {
                    let _ = rest;
                    "E01".into()
                } else if let Some(rest) = cmd.strip_prefix('m') {
                    let (a_s, l_s) = rest.split_once(',').unwrap_or(("0", "0"));
                    let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                    let l = usize::from_str_radix(l_s, 16).unwrap_or(0);
                    let mut out = Vec::with_capacity(l);
                    let mut ok = true;
                    for i in 0..l {
                        if let Some(&byte) = st.mem.get(&(a + i as u64)) {
                            out.push(byte);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok { hex_enc(&out) } else { "E0e".into() }
                } else if let Some(rest) = cmd.strip_prefix('M') {
                    let (hdr, data_hex) = rest.split_once(':').unwrap_or(("", ""));
                    let (a_s, _) = hdr.split_once(',').unwrap_or(("0", "0"));
                    let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                    for (i, byte) in hex_dec(data_hex).into_iter().enumerate() {
                        st.mem.insert(a + i as u64, byte);
                    }
                    "OK".into()
                } else if cmd.starts_with('Z') || cmd.starts_with('z') {
                    "OK".into()
                } else {
                    String::new()
                };
                drop(st);
                if stream.write_all(&frame(reply.as_bytes())).is_err() || stream.flush().is_err() {
                    return;
                }
            }
        });
        (addr, h)
    }

    // Locate sibling ir-gdb-adapter (built alongside custom-ir).
    let bin = Path::new(env!("CARGO_BIN_EXE_custom-ir"));
    let gdb_adapter = bin.parent().expect("bin dir").join("ir-gdb-adapter");
    if !gdb_adapter.exists() {
        eprintln!("skipping gdb_mcp_coop_pe_n64_gpio_stderr_and_mutation_gates: missing {}", gdb_adapter.display());
        return;
    }

    let dir = TempDir::new();

    // 1. GBA ROM GPIO hole + stderr surfacing + allow_unverified + extraction refusal.
    let rom_path = dir.join("gpio.gba");
    let mut rom = vec![0u8; 0x200];
    rom[0x0..0x4].copy_from_slice(&0xea00_002eu32.to_le_bytes());
    rom[0xb2] = 0x96;
    rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes());
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    fs::write(&rom_path, &rom).expect("write rom");
    let mut gba_mem = BTreeMap::new();
    for (i, &b) in rom.iter().enumerate() {
        gba_mem.insert(0x0800_0000 + i as u64, b);
    }
    // Live GPIO/RTC registers differing from ROM bytes must still pass.
    gba_mem.insert(0x0800_00c4, 0x03);
    gba_mem.insert(0x0800_00c6, 0x05);
    gba_mem.insert(0x0800_00c8, 0x01);
    let gba_stub = Arc::new(Mutex::new(Stub {
        mem: gba_mem,
        regs: vec![0u8; 25 * 4],
        no_ack: false,
        threads: vec!["1".into()],
        thread_pos: 0,
        qoffsets: None,
        selected: None,
    }));
    let (gba_addr, gba_h) = start_stub(Arc::clone(&gba_stub));
    let mut gba_mcp = Client::start(&["--rom", path_text(&rom_path), "--allow-live-runtime"]);
    let ok_start = gba_mcp.tool("runtime_session_start", json!({"backend": "gdb", "gdb_endpoint": gba_addr}), false);
    let ok_json: Value = serde_json::from_str(output(&ok_start)).expect("gba gdb start json");
    assert_eq!(ok_json["evidence_level"], "verified_at_stop", "{ok_json}");
    let gba_sid = ok_json["session_id"].as_u64().expect("gba sid");
    gba_mcp.tool("runtime_session_close", json!({"session_id": gba_sid}), false);
    let _ = gba_h.join();

    // Flip byte at 0x08000104 -> stderr mismatch diagnostic surfaced, then allow_unverified attaches Unverified.
    gba_stub.lock().expect("lock").mem.insert(0x0800_0104, 0xfe);
    gba_stub.lock().expect("lock").no_ack = false;
    let (gba_addr2, gba_h2) = start_stub(Arc::clone(&gba_stub));
    let fail_start = gba_mcp.tool("runtime_session_start", json!({"backend": "gdb", "gdb_endpoint": gba_addr2}), true);
    let fail_msg = output(&fail_start);
    assert!(fail_msg.contains("do not match") && fail_msg.contains("adapter stderr:"), "expected adapter stderr mismatch diagnostic: {fail_msg}");
    let _ = gba_h2.join();

    gba_stub.lock().expect("lock").no_ack = false;
    let (gba_addr3, gba_h3) = start_stub(Arc::clone(&gba_stub));
    let unv_start = gba_mcp.tool("runtime_session_start", json!({"backend": "gdb", "gdb_endpoint": gba_addr3, "allow_unverified": true}), false);
    let unv_json: Value = serde_json::from_str(output(&unv_start)).expect("unverified start json");
    assert_eq!(unv_json["evidence_level"], "unverified", "{unv_json}");
    let unv_sid = unv_json["session_id"].as_u64().expect("unv sid");
    let refused_extract = gba_mcp.tool("runtime_session_extract_observations", json!({"session_id": unv_sid}), true);
    assert!(output(&refused_extract).contains("Unverified") || output(&refused_extract).contains("unverified"), "{}", output(&refused_extract));
    gba_mcp.tool("runtime_session_close", json!({"session_id": unv_sid}), false);
    gba_mcp.finish();
    let _ = gba_h3.join();

    // 2. MCP --pe GDB startup + write_memory, write_regs, list_threads, select_thread, interrupt, install_watch.
    let pe_path = dir.join("coop.exe");
    let mut pe = super::pe_fixture::PeBuilder::new(true);
    pe.entry = super::pe_fixture::ENTRY_RVA;
    let code = vec![0x90u8; 0x20];
    pe.section(".text", super::pe_fixture::ENTRY_RVA, 0x200, super::pe_fixture::CODE, code);
    let pe_bytes = pe.build();
    fs::write(&pe_path, &pe_bytes).expect("write pe");
    let parsed_pe = ir_image::pe::Executable::load(&pe_bytes, None).expect("parse pe");
    let mut pe_mem = BTreeMap::new();
    let mut text_va = 0u64;
    for m in parsed_pe.mappings() {
        if m.len > 0 {
            if text_va == 0 {
                text_va = m.guest.pc;
            }
            let start = m.file_offset as usize;
            for i in 0..m.len as usize {
                pe_mem.insert(m.guest.pc + i as u64, pe_bytes[start + i]);
            }
        }
    }
    let pe_stub = Arc::new(Mutex::new(Stub {
        mem: pe_mem,
        regs: vec![0u8; 560],
        no_ack: false,
        threads: vec!["1".into(), "2".into()],
        thread_pos: 0,
        qoffsets: None,
        selected: None,
    }));
    let (pe_addr, pe_h) = start_stub(Arc::clone(&pe_stub));
    let mut pe_mcp = Client::start(&["--pe", path_text(&pe_path), "--allow-live-runtime"]);
    let pe_start = pe_mcp.tool("runtime_session_start", json!({"backend": "gdb", "gdb_endpoint": pe_addr}), false);
    let pe_json: Value = serde_json::from_str(output(&pe_start)).expect("pe start json");
    let pe_sid = pe_json["session_id"].as_u64().expect("pe sid");
    assert_eq!(pe_json["evidence_level"], "verified_at_stop", "{pe_json}");
    assert_eq!(pe_json["code_generation"], 0, "{pe_json}");

    let th: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "list_threads"}), false))).expect("threads");
    assert_eq!(th["threads"].as_array().expect("arr").len(), 2, "{th}");
    let sel: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "select_thread", "thread_id": "2"}), false))).expect("sel");
    assert_eq!(sel["thread_id"], "2");
    assert_eq!(pe_stub.lock().expect("lock").selected.as_deref(), Some("2"));

    let intr: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "interrupt"}), false))).expect("intr");
    assert_eq!(intr["stop_reason"], "interrupted", "{intr}");

    let wr: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "write_regs", "registers": {"rax": "0x1234"}}), false))).expect("wr");
    assert_eq!(wr["code_generation"], 0, "{wr}");

    let wp: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "install_watch", "addr": "0x70000000", "len": 4, "access": "w"}), false))).expect("wp");
    assert!(wp["probe_id"].as_u64().is_some(), "{wp}");
    let rwp: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "install_watch", "addr": "0x70000004", "len": 4, "access": "r"}), false))).expect("rwp");
    assert!(rwp["probe_id"].as_u64().is_some(), "{rwp}");

    // Writable data mutation keeps code_generation == 0 and blocks unpatched proposal extraction.
    let dm: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "write_memory", "addr": "0x70000010", "hex": "deadbeef"}), false))).expect("dm");
    assert_eq!(dm["mutation_scope"], "data_only", "{dm}");
    assert_eq!(dm["code_generation"], 0, "{dm}");
    let mut_extract = pe_mcp.tool("runtime_session_extract_observations", json!({"session_id": pe_sid}), true);
    assert!(output(&mut_extract).contains("Mutated") || output(&mut_extract).contains("mutat") || output(&mut_extract).contains("Mutation"), "{}", output(&mut_extract));

    // Exec-span mutation bumps code_generation and sets diverged.
    let cm: Value = serde_json::from_str(output(&pe_mcp.tool("runtime_session_control", json!({"session_id": pe_sid, "action": "write_memory", "addr": format!("{text_va:#x}"), "hex": "c3"}), false))).expect("cm");
    assert_eq!(cm["mutation_scope"], "code", "{cm}");
    assert_eq!(cm["evidence_level"], "diverged", "{cm}");
    assert_eq!(cm["code_generation"], 1, "{cm}");
    pe_mcp.tool("runtime_session_close", json!({"session_id": pe_sid}), false);
    pe_mcp.finish();
    let _ = pe_h.join();

    // 3. MCP --n64 GDB startup.
    let n64_path = dir.join("coop.z64");
    let n64_bytes = super::boot_payload(&[0x03e0_0008, 0, 0, 0]);
    fs::write(&n64_path, &n64_bytes).expect("write n64");
    let n64_parsed = ir_image::n64::Image::parse(n64_bytes.clone()).expect("parse n64");
    let boot_len = n64_parsed.normalized.len().min(ir_image::n64::BOOT_START + 0x10_0000) - ir_image::n64::BOOT_START;
    let mut n64_mem = BTreeMap::new();
    for i in 0..boot_len {
        n64_mem.insert(n64_parsed.entry.pc + i as u64, n64_parsed.normalized[ir_image::n64::BOOT_START + i]);
    }
    let n64_stub = Arc::new(Mutex::new(Stub {
        mem: n64_mem,
        regs: vec![0u8; 38 * 4],
        no_ack: false,
        threads: vec!["1".into()],
        thread_pos: 0,
        qoffsets: None,
        selected: None,
    }));
    let (n64_addr, n64_h) = start_stub(Arc::clone(&n64_stub));
    let mut n64_mcp = Client::start(&["--n64", path_text(&n64_path), "--allow-live-runtime"]);
    let n64_start = n64_mcp.tool("runtime_session_start", json!({"backend": "gdb", "gdb_endpoint": n64_addr}), false);
    let n64_json: Value = serde_json::from_str(output(&n64_start)).expect("n64 start json");
    let n64_sid = n64_json["session_id"].as_u64().expect("n64 sid");
    assert_eq!(n64_json["arch"]["isa"], "mips", "{n64_json}");
    assert_eq!(n64_json["arch"]["endian"], "be", "{n64_json}");
    n64_mcp.tool("runtime_session_close", json!({"session_id": n64_sid}), false);
    n64_mcp.finish();
    let _ = n64_h.join();
}
