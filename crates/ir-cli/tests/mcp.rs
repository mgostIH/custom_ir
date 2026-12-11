use std::{
    fs::{self, File},
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

use ir_analysis::Pc;
use ir_index::{FunctionSummary, Header, Index};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
mod eval_elf;

#[path = "support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs the baked PE fixture")]
mod pe_fixture;

#[test]
fn cli_and_bound_pseudo_use_the_same_canonical_x86_decode() {
    let dir = TempDir::new();
    for (kind, image, target) in [
        ("--elf", eval_elf::image(), "decrypt"),
        ("--pe", pe_fixture::fixture(false), "entry_probe"),
    ] {
        let image_path = dir.join(&format!("{target}.bin"));
        let index_path = dir.join(&format!("{target}.index"));
        let image_path = path_text(&image_path);
        let index = path_text(&index_path);
        fs::write(image_path, image).expect("write fixture");
        let build = eval_elf::invoke(&["inspect", kind, image_path, "--index-all", "--index-out", index]);
        assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
        let mut mcp = Client::start(&[kind, image_path, "--index", index]);
        mcp.initialize("2025-11-25");
        for strict in [false, true] {
            let mut args = vec!["inspect", kind, image_path, "--symbol", target, "--root-only", "--index", index, "--format", "pseudo"];
            if strict { args.push("--pseudo-strict"); }
            let cli = eval_elf::invoke(&args);
            assert!(cli.status.success(), "{}", String::from_utf8_lossy(&cli.stderr));
            let cli = String::from_utf8(cli.stdout).expect("CLI UTF-8");
            let result = mcp.tool("decompile_pseudo", json!({"target":target,"strict":strict}), false);
            let bound = output(&result);
            assert_eq!(cli, bound);
            assert!(bound.contains("canonical dynamic data spans and near control targets") && bound.contains("bv8"), "{bound}");
        }
        mcp.finish();
    }
}

fn binary() -> Command { Command::new(env!("CARGO_BIN_EXE_custom-ir")) }

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-mcp-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temporary directory: {e}"),
            }
        }
        unreachable!()
    }

    fn join(&self, name: &str) -> PathBuf { self.0.join(name) }
}

impl Drop for TempDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

struct Client {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}

impl Client {
    fn start(args: &[&str]) -> Self {
        let mut child = binary().arg("mcp").args(args).stdin(Stdio::piped()).stdout(Stdio::piped())
            .spawn().expect("spawn custom-ir mcp");
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().expect("stdout"));
        Self { child, input, output }
    }

    fn raw(&mut self, line: &[u8]) {
        let input = self.input.as_mut().expect("stdin");
        input.write_all(line).expect("send line");
        input.write_all(b"\n").expect("end line");
    }

    fn send(&mut self, value: &Value) { self.raw(value.to_string().as_bytes()); }

    fn receive(&mut self) -> Value {
        let mut line = String::new();
        assert_ne!(self.output.read_line(&mut line).expect("read response"), 0, "unexpected EOF");
        let response: Value = serde_json::from_str(&line).expect("JSON-RPC response");
        assert_eq!(response["jsonrpc"], "2.0");
        response
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.send(&json!({"jsonrpc":"2.0", "id":"request", "method":method, "params":params}));
        let response = self.receive();
        assert_eq!(response["id"], "request");
        response
    }

    fn tool(&mut self, name: &str, arguments: Value, is_error: bool) -> Value {
        let response = self.request("tools/call", json!({"name":name, "arguments":arguments}));
        let result = &response["result"];
        assert_eq!(result["isError"], is_error, "{response}");
        let block = &result["content"][0];
        assert_eq!(block["type"], "text");
        serde_json::from_str(block["text"].as_str().expect("tool text")).expect("JSON tool payload")
    }

    fn initialize(&mut self, version: &str) {
        let initialized = self.request("initialize", json!({
            "protocolVersion":version, "capabilities":{}, "clientInfo":{"name":"test", "version":"1"}
        }));
        assert_eq!(initialized["result"]["protocolVersion"], version);
        assert_eq!(initialized["result"]["serverInfo"], json!({"name":"custom-ir", "version":env!("CARGO_PKG_VERSION")}));
        assert_eq!(initialized["result"]["capabilities"], json!({"tools":{}}));
        self.send(&json!({"jsonrpc":"2.0", "method":"notifications/initialized"}));
    }

    fn finish(mut self) {
        drop(self.input.take());
        let mut extra = String::new();
        assert_eq!(self.output.read_line(&mut extra).expect("EOF"), 0, "unexpected response: {extra}");
        assert!(self.child.wait().expect("wait for MCP server").success());
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn path_text(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

fn output(body: &Value) -> &str { body["output"].as_str().expect("query output") }

#[test]
fn check_tools_export_ir_and_smt_prune_in_one_session() {
    let dir = TempDir::new();
    let elf = dir.join("session.elf");
    let trace = dir.join("session-trace.json");
    let bytes = eval_elf::image();
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&elf, bytes).expect("write fixture");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"hit","rva":"0x401320","count":142},
        {"kind":"observation","entry_rva":"0x401350","reg_ranges":{"rdi":[0,0]},"non_null_regs":[]},
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]}
    ]}).to_string()).expect("write trace");
    let elf = path_text(&elf);
    let mut client = Client::start(&["--elf", elf, "--trace", path_text(&trace), "--max-output-bytes", "262144"]);
    client.initialize("2025-11-25");
    let mut check = |tool: &str, query: &str| {
        let response = client.tool(tool, json!({"target":"masked_result","query":query,"private_stack":true}), false);
        assert_eq!(response["truncated"], false);
        let json: Value = serde_json::from_str(output(&response)).expect("check verdict");
        assert_eq!(json["format"], "custom-ir-check-v2");
        json
    };
    let bounds = check("check_bounds", "return:rax");
    assert_eq!(bounds["observations"][0]["verdict"], "complete_bounds", "{bounds}");
    assert_eq!(bounds["observations"][0]["outer"]["unsigned"], json!([0,31]));
    let depends = check("check_depends_on", "return:rax:rcx");
    assert_eq!(depends["observations"][0]["verdict"], "independent", "{depends}");
    // AND has an undefined flag read in L1, so the two-run proof (not the
    // unread-register shortcut) establishes independence.
    assert_eq!(depends["observations"][0]["evidence_kind"], "bounded_proof");
    let refuted = check("check_assert", "return:rax == 0");
    let witness = &refuted["observations"][0];
    assert_eq!(witness["verdict"], "refuted", "{refuted}");
    assert_eq!(witness["replayed"], true);
    assert_ne!(witness["witness"]["values"][0], "0x0");
    let reach = check("check_reach", "0x401355");
    assert_eq!(reach["observations"][0]["verdict"], "reachable", "{reach}");
    let invalid = check("check_reach", "bb999999");
    assert_eq!(invalid["verdict"], "error", "{invalid}");

    let exported = client.tool("export_ir", json!({"target":"masked_result"}), false);
    let ir: Value = serde_json::from_str(output(&exported)).expect("L1 JSON");
    assert_eq!(ir["ir_json_version"], 1);
    assert_eq!(ir["functions"][0]["entry"]["pc"], "0x401350");
    let mappings = ir["contracts"]["image"]["mappings"].as_array().expect("ELF mappings");
    let source = ir["functions"][0]["blocks"].as_array().expect("blocks").iter()
        .flat_map(|b| b["instructions"].as_array().expect("instructions"))
        .flat_map(|inst| inst["provenance"].as_array().expect("provenance"))
        .find(|src| src["pc"] == "0x401352").expect("source for and eax,31");
    let mapping = mappings.iter().find(|m| m["address"]["pc"] == "0x401000"
        && m["address"]["context"] == source["context"]).expect("file-backed executable PT_LOAD");
    let file_offset = mapping["file_offset"].as_u64().expect("file offset") as usize + 0x352;
    assert!(mapping["length"].as_u64().expect("segment length") >= 0x355);
    let raw = fs::read(elf).expect("fixture ELF bytes");
    let instruction = &raw[file_offset..file_offset + 3];
    assert_eq!(source["bytes_hex"], format!("{:02x}{:02x}{:02x}", instruction[0], instruction[1], instruction[2]));
    assert_eq!(instruction, &[0x83, 0xe0, 0x1f]);
    assert_eq!(client.tool("export_ir", json!({"target":"masked_result"}), false), exported);
    let ordinary = client.tool("decompile_pseudo", json!({"target":"opaque_call"}), false);
    let pruned = client.tool("decompile_pseudo", json!({"target":"opaque_call","smt_prune":true}), false);
    assert!(output(&ordinary).contains("consume("), "{}", output(&ordinary));
    assert!(output(&pruned).contains("sat-smt pruned: branch @0x") && !output(&pruned).contains("consume("), "{}", output(&pruned));
    assert!(output(&pruned).contains("/* trace: hit 142× */"));
    let snapshot = client.tool("eval_snapshot", json!({"snapshot_id":"entry"}), false);
    let replay: Value = serde_json::from_str(output(&snapshot)).expect("snapshot result");
    assert_eq!(replay["verdict"]["kind"], "Returned", "{replay}");
    assert_eq!(replay["final_regs"]["rax"], "0x17");
    let cli = eval_elf::invoke(&["inspect","--elf",elf,"--symbol","opaque_call","--root-only","--format","pseudo","--smt-prune",
        "--trace",path_text(&trace)]);
    assert!(cli.status.success(), "{}", String::from_utf8_lossy(&cli.stderr));
    let cli = String::from_utf8(cli.stdout).expect("pseudo UTF-8");
    assert!(cli.contains("sat-smt pruned") && !cli.contains("consume("), "{cli}");
    assert!(cli.contains("/* trace: hit 142× */"), "{cli}");
    for flags in [&["--format", "brief"][..], &["--format", "pseudo", "--pseudo-strict"][..]] {
        let mut args = vec!["inspect","--elf",elf,"--symbol","opaque_call","--smt-prune"];
        args.extend_from_slice(flags);
        let error = eval_elf::invoke(&args);
        assert!(!error.status.success() && String::from_utf8_lossy(&error.stderr).contains("--smt-prune requires"), "{error:?}");
    }

    for (name, arguments) in [
        ("check_bounds", json!({"target":"masked_result","query":"return:rax","project":elf})),
        ("check_bounds", json!({"target":"masked_result","query":"rax","block":null})),
        ("check_reach", json!({"target":"","query":"bb0"})),
        ("check_reach", json!({"target":"masked_result","query":"bb0","max_ticks":u64::MAX})),
        ("decompile_pseudo", json!({"target":"opaque_call","strict":true,"smt_prune":true})),
    ] {
        assert_eq!(client.request("tools/call", json!({"name":name,"arguments":arguments}))["error"]["code"], -32602);
    }
    client.finish();

    let mut no_image = Client::start(&[]);
    let error = no_image.tool("check_reach", json!({"target":"masked_result","query":"bb0"}), true);
    assert!(output(&error).contains("no guest image was bound at MCP startup"));
    no_image.finish();
}

#[test]
fn ir_json_locates_indexed_sites_by_machine_address_in_cli_and_mcp() {
    use ir_index::{CodePtrConditions, Completeness, DispatchSlot, IndirectEvidence, IndirectRecord, SiteKind, SiteOrigin};

    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let index = dir.join("fixture.index");
    let (elf, index) = (path_text(&elf), path_text(&index));
    let mut bytes = eval_elf::image();
    bytes[0x1180..0x1184].copy_from_slice(&[0xff, 0xd7, 0xc3, 0x90]); // call rdi; ret; nop
    fs::write(elf, bytes).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    let mut archive = Index::read(BufReader::new(File::open(index).expect("index"))).expect("read index");
    let root = Pc(0, 0x401180);
    let site = IndirectRecord {
        block: Some(93), source: Some(root), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated, location: Some(0x402008), reason: None, targets: vec![Pc(0, 0x401140)],
        evidence: IndirectEvidence { conditions: CodePtrConditions { open_call_preservation: true, ..Default::default() },
            slot: Some(DispatchSlot { offset: 48, vptr: Some(8) }), ..Default::default() },
    };
    let mut unmatched = site.clone();
    unmatched.source = Some(Pc(1, root.1));
    archive.functions.iter_mut().find(|f| f.entry == root).expect("indexed body").indirect_sites = Some(vec![site, unmatched]);
    archive.write(File::create(index).expect("index")).expect("write corroboration");

    let cli = eval_elf::invoke(&["inspect","--elf",elf,"--entry","0x401180","--root-only","--index",index,"--format","ir-json"]);
    assert!(cli.status.success(), "{}", String::from_utf8_lossy(&cli.stderr));
    let report: Value = serde_json::from_slice(&cli.stdout).expect("ir-json");
    let function = &report["functions"][0];
    let sites = &function["indexed_indirect_sites"];
    assert_eq!(sites[0], json!({
        "block":93,"source":[0,0x401180],"kind":"computed_call","origin":"table_run","completeness":"corroborated",
        "location":0x402008,"targets":[[0,0x401140]],"evidence":{
            "conditions":{"open_call_preservation":true},"slot":{"offset":48,"vptr":8}
        }
    }));
    assert_eq!(sites[1]["source"], json!([1,0x401180]));
    let attached: Vec<_> = function["blocks"].as_array().expect("blocks").iter()
        .filter(|b| b.get("indexed_indirect_sites").is_some()).collect();
    assert_eq!(attached.len(), 1);
    assert_eq!(attached[0]["terminator"]["op"], "call");
    assert_eq!(attached[0]["terminator_provenance"], json!([{"context":0,"pc":"0x401180","bytes_hex":"ffd7"}]));
    assert_eq!(attached[0]["indexed_indirect_sites"], json!([sites[0]]));
    assert!(function["live_indirect_edges"].as_array().expect("live edges").is_empty());

    let mut client = Client::start(&["--elf",elf,"--index",index]);
    let export = client.tool("export_ir", json!({"target":"0x401180"}), false);
    let exported: Value = serde_json::from_str(output(&export)).expect("MCP ir-json");
    assert_eq!(exported["module"], "ELF64");
    assert_eq!(exported["functions"], report["functions"]);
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
    for (name, primary, alias, function, extra) in [
        ("query_function", "selector", "target", "decrypt", json!({"format":"json"})),
        ("query_call_sites", "target", "selector", "decrypt", json!({})),
        ("eval_call_sites", "target", "selector", "decrypt", json!({"max_sites":2})),
        ("decompile_pseudo", "target", "selector", "masked_result", json!({})),
        ("export_ir", "target", "selector", "masked_result", json!({})),
        ("check_reach", "target", "selector", "masked_result", json!({"query":"return","private_stack":true})),
        ("check_bounds", "target", "selector", "masked_result", json!({"query":"return:rax","private_stack":true})),
        ("check_assert", "target", "selector", "masked_result", json!({"query":"return:rax<=31","private_stack":true})),
        ("check_depends_on", "target", "selector", "masked_result", json!({"query":"return:rax:rcx","private_stack":true})),
    ] {
        let tool = tools.iter().find(|tool| tool["name"] == name).expect("advertised tool");
        let schema = &tool["inputSchema"];
        assert_eq!(schema["additionalProperties"], false);
        assert_eq!(schema["oneOf"], json!([{"required":[primary]},{"required":[alias]}]));
        assert_eq!(schema["required"], if name.starts_with("check_") { json!(["query"]) } else { json!([]) });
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
fn lifecycle_and_queries_match_between_archive_and_qidx() {
    let dir = TempDir::new();
    let archive = dir.join("thumb.index");
    let cache = dir.join("thumb.qidx");
    let (source, cache) = (path_text(&archive), path_text(&cache));
    let built = binary().args(["inspect", "--fixture", "thumb", "--index-all", "--index-out", source])
        .output().expect("build fixture index");
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let cached = binary().args(["query", source, "--write-query-cache", cache]).output().expect("build query cache");
    assert!(cached.status.success(), "{}", String::from_utf8_lossy(&cached.stderr));
    let index = Index::read(BufReader::new(File::open(&archive).expect("archive"))).expect("archive index");
    let metadata = serde_json::to_value(&index.header).expect("header JSON");
    assert_ne!(metadata["contracts"], json!([]));
    let cli_score = binary().args(["scorecard", source]).output().expect("scorecard command");
    assert!(cli_score.status.success());

    let run = |args: &[&str]| {
        let mut client = Client::start(args);
        client.initialize("2024-11-05");
        client.send(&json!({"jsonrpc":"2.0", "method":"no/such/notification"}));
        assert_eq!(client.request("ping", json!({}))["result"], json!({}));
        let listed = client.request("tools/list", json!({}));
        let tools = listed["result"]["tools"].as_array().expect("list tools");
        let schema = |name| &tools.iter().find(|t| t["name"] == name).expect("tool listed")["inputSchema"];
        assert_eq!(schema("open_index")["required"], json!(["index_path"]));
        assert_eq!(schema("find_symbols")["properties"]["json"]["type"], "boolean");
        assert_eq!(schema("query_function")["properties"]["format"]["enum"], json!(["text", "json"]));
        assert!(schema("query_index")["properties"]["option"]["enum"].as_array().expect("options").contains(&json!("--callers")));

        let stats = client.tool("index_stats", json!({}), false);
        assert!(output(&stats).contains("delegation-truncated functions: 0"));
        let found = client.tool("find_symbols", json!({"pattern":"inspect_fixture", "json":true}), false);
        let matches: Value = serde_json::from_str(output(&found)).expect("matches JSON");
        let entry = matches["functions"][0]["id"].as_str().expect("fixture function");
        let function = client.tool("query_function", json!({"selector":entry, "format":"json"}), false);
        let row: Value = serde_json::from_str(output(&function)).expect("function JSON");
        assert_eq!(row["function"]["entry"], matches["functions"][0]["entry"]);
        let query = client.tool("query_index", json!({"option":"--address", "arg":entry, "format":"json"}), false);
        assert_eq!(function, query);
        assert_eq!(client.tool("query_function", json!({"selector":entry, "format":"json"}), false), function);
        let score = client.tool("index_scorecard", json!({}), false);
        assert_eq!(output(&score).as_bytes(), cli_score.stdout);
        client.finish();
        let results = [stats, found, function, query, score];
        for result in &results {
            assert_eq!(result["metadata"], metadata);
            assert_eq!(result["truncated"], false);
            assert_eq!(result["original_bytes"], output(result).len());
        }
        results
    };
    assert_eq!(run(&["--index", source]), run(&["--index", source, "--cache", cache]));
}

fn symbol_index(path: &Path, image: char, names: &[&str]) -> Header {
    let index = Index {
        header: Header {
            sha1: image.to_string().repeat(40), isa: "x86".into(), abi: "sysv".into(), view: "canonical".into(),
            contracts: vec!["test index contract".into()],
        },
        functions: names.iter().enumerate().map(|(i, name)| FunctionSummary {
            entry: Pc(0, 0x1000 * (i as u64 + 1)), name: (*name).into(), blocks: 1, ..Default::default()
        }).collect(),
        ..Default::default()
    };
    index.write(File::create(path).expect("fixture file")).expect("write fixture index");
    index.header
}

#[test]
fn accepts_tool_request_metadata() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    let mut client = Client::start(&[]);
    let response = client.request("tools/call", json!({
        "name":"open_index", "arguments":{"index_path":archive}, "_meta":{"progressToken":"tok-1"}
    }));
    assert_eq!(response["result"]["isError"], false, "{response}");
    let stats = client.tool("index_stats", json!({}), false);
    assert_eq!(stats["metadata"]["sha1"], header.sha1);
    client.finish();
}

#[test]
fn scorecard_uses_the_archive_bound_at_open() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let cache = dir.join("source.qidx");
    let replacement = dir.join("replacement.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    symbol_index(&replacement, 'b', &["replacement", "extra"]);
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("build QIDX v4 cache");

    let mut archival = Client::start(&[]);
    let mut seekable = Client::start(&[]);
    archival.tool("open_index", json!({"index_path":archive}), false);
    seekable.tool("open_index", json!({"index_path":archive, "cache_path":cache}), false);
    fs::rename(&replacement, &archive).expect("replace archive path");
    for mut client in [archival, seekable] {
        let body = client.tool("index_scorecard", json!({}), false);
        let score: Value = serde_json::from_str(output(&body)).expect("scorecard JSON");
        assert_eq!(body["metadata"]["sha1"], header.sha1);
        assert_eq!(score["index"]["sha1"], header.sha1);
        assert_eq!(score["index"]["function_count"], 1);
        client.finish();
    }
}

#[test]
fn scorecard_rejects_changes_to_the_validated_qidx_source() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let cache = dir.join("source.qidx");
    let header = symbol_index(&archive, 'a', &["original"]);
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("build QIDX v4 cache");
    let mut client = Client::start(&[]);
    client.tool("open_index", json!({"index_path":archive, "cache_path":cache}), false);
    symbol_index(&archive, 'b', &["changed in place"]);
    let failed = client.tool("index_scorecard", json!({}), true);
    assert_eq!(failed["metadata"]["sha1"], header.sha1);
    assert!(output(&failed).contains("query cache source SHA-256 mismatch"));
    client.finish();
}

#[test]
fn find_symbols_treats_double_dash_as_a_pattern_in_both_formats() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    symbol_index(&archive, 'a', &["with--dashes", "unmatched"]);
    let mut client = Client::start(&["--index", path_text(&archive)]);
    let text = client.tool("find_symbols", json!({"pattern":"--"}), false);
    assert!(output(&text).contains("with--dashes"));
    assert!(!output(&text).contains("unmatched"));
    let body = client.tool("find_symbols", json!({"pattern":"--", "json":true}), false);
    let matches: Value = serde_json::from_str(output(&body)).expect("matches JSON");
    assert_eq!(matches["pattern"], "--");
    let functions = matches["functions"].as_array().expect("function matches");
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0]["name"], "with--dashes");
    client.finish();
}

#[test]
fn errors_do_not_discard_the_session_and_explicit_cache_never_falls_back() {
    let dir = TempDir::new();
    let first = dir.join("first.index");
    let second = dir.join("second.index");
    let cache = dir.join("first.qidx");
    let header = symbol_index(&first, 'a', &["ambiguous", "ambiguous", "_ZN2ns6Widget5buildEv"]);
    let next = symbol_index(&second, 'b', &["replacement"]);
    ir_index::WorkspaceSession::write_query_cache(&first, &cache).expect("valid cache for first index");
    let mut client = Client::start(&[]);
    client.initialize("2025-11-25");
    client.raw(b"");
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
        json!({"name":"open_index", "arguments":{"index_path":first, "cache_path":null}}),
        json!({"name":"query_index", "arguments":{"option":"--indirect-sites", "arg":null}}),
        json!({"name":"query_function", "arguments":{"selector":"missing", "format":null}}),
        json!({"name":"find_symbols", "arguments":{"pattern":"missing", "json":null}}),
    ] {
        assert_eq!(client.request("tools/call", params)["error"]["code"], -32602);
    }
    let none = client.tool("index_stats", json!({}), true);
    assert!(none["metadata"].is_null());
    assert!(output(&none).contains("no active index"));
    let opened = client.tool("open_index", json!({"index_path":first, "cache_path":cache}), false);
    let metadata = serde_json::to_value(header).expect("header JSON");
    assert_eq!(opened["metadata"], metadata);
    for (selector, message) in [("missing", "missing"), ("ambiguous", "ambiguous")] {
        let failed = client.tool("query_function", json!({"selector":selector}), true);
        assert!(output(&failed).contains(message), "{failed}");
        assert_eq!(failed["metadata"], metadata);
    }
    let mismatch = client.tool("open_index", json!({"index_path":second, "cache_path":cache}), true);
    assert_eq!(mismatch["metadata"], metadata);
    let found = client.tool("find_symbols", json!({"pattern":"ns::Widget::build", "json":true}), false);
    let matches: Value = serde_json::from_str(output(&found)).expect("matches JSON");
    assert_eq!(matches["functions"][0]["demangled"], "ns::Widget::build");
    assert_eq!(found["metadata"], metadata);
    let replaced = client.tool("open_index", json!({"index_path":second}), false);
    assert_eq!(replaced["metadata"]["sha1"], next.sha1);
    let function = client.tool("query_function", json!({"selector":"replacement"}), false);
    assert_eq!(function["metadata"], replaced["metadata"]);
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
        header: Header { isa: "gba".into(), abi: "aapcs".into(), sha1: "a".repeat(40), view: "canonical".into(), contracts: vec![] },
        functions: vec![FunctionSummary { entry: caller, name: "caller".into(), calls: vec![ir_index::CallEdge {
            source: Pc(0, 0x1020), target: callee, kind: ir_index::EdgeKind::Direct, args, reads: None, location: None,
        }], ..Default::default() }, FunctionSummary { entry: callee, name: "callee".into(), ..Default::default() }],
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
fn truncates_tool_text_at_a_utf8_boundary_without_losing_metadata() {
    let dir = TempDir::new();
    let archive = dir.join("unicode.index");
    symbol_index(&archive, 'c', &["café"]);
    let source = path_text(&archive);
    let args = json!({"pattern":"café"});
    let mut normal = Client::start(&["--index", source]);
    normal.initialize("2025-06-18");
    let full = normal.tool("find_symbols", args.clone(), false);
    normal.finish();
    let leading = output(&full).find('é').expect("non-ASCII output");
    let cap = (leading + 1).to_string();
    let mut limited = Client::start(&["--index", source, "--max-output-bytes", &cap]);
    limited.initialize("2025-06-18");
    let truncated = limited.tool("find_symbols", args, false);
    assert_eq!(truncated["truncated"], true);
    assert_eq!(truncated["original_bytes"], output(&full).len());
    assert_eq!(truncated["metadata"], full["metadata"]);
    assert_eq!(output(&truncated), &output(&full)[..leading]);
    assert_eq!(limited.request("ping", json!({}))["result"], json!({}));
    limited.finish();
}

#[test]
fn evaluation_uses_only_the_startup_image_and_matching_active_index() {
    let dir = TempDir::new();
    let elf = dir.join("evaluate.elf");
    let index = dir.join("evaluate.index");
    let cache = dir.join("evaluate.qidx");
    let (elf_path, index_path, cache_path) = (path_text(&elf), path_text(&index), path_text(&cache));
    let mut image = eval_elf::image();
    fs::write(&elf, &image).expect("ELF fixture");
    eval_elf::build_index(elf_path, index_path);
    ir_index::WorkspaceSession::write_query_cache(&index, &cache).expect("cache fixture");
    let request = json!({"entry":"decrypt",
        "regs":{"rdi":eval_elf::RODATA,"rsi":6,"rdx":"0x5a"},
        "buffers":{"rcx":6},"inspect_mem":["rcx:6"]});
    let batch = json!({"target":"decrypt","max_sites":2});

    let mut missing = Client::start(&["--index", index_path]);
    for (tool, args) in [("eval_function", &request), ("eval_call_sites", &batch)] {
        let result = missing.tool(tool, args.clone(), true);
        assert!(output(&result).contains("no guest image was bound at MCP startup"));
    }
    missing.finish();
    let mut client = Client::start(&["--elf", elf_path, "--index", index_path, "--cache", cache_path]);
    client.initialize("2025-11-25");
    let listed = client.request("tools/list", json!({}));
    for name in ["eval_function", "eval_call_sites"] {
        let tool = listed["result"]["tools"].as_array().expect("tools")
            .iter().find(|tool| tool["name"] == name).expect("eval tool listed");
        assert_eq!(tool["inputSchema"]["additionalProperties"], false);
    }
    let mut no_index = Client::start(&["--elf", elf_path]);
    let error = no_index.tool("eval_call_sites", batch.clone(), true);
    assert!(output(&error).contains("no active index"));
    assert!(!no_index.tool("eval_function", request.clone(), false)["truncated"].as_bool().expect("not truncated"));
    no_index.finish();
    let mut limited = Client::start(&["--elf", elf_path, "--index", index_path, "--max-output-bytes", "125"]);
    let prefix = limited.tool("eval_function", request.clone(), false);
    assert_eq!(prefix["truncated"], true);
    assert_eq!(output(&prefix).len(), 125);
    limited.finish();

    let last = image.len() - 1;
    image[last] ^= 1;
    fs::write(&elf, image).expect("replace backing image after startup");
    let metadata = client.tool("eval_function", request.clone(), false);
    let response: Value = serde_json::from_str(output(&metadata)).expect("function JSON");
    assert_eq!(prefix["original_bytes"], output(&metadata).len());
    assert!(output(&metadata).starts_with(output(&prefix)));
    assert_eq!(response["verdict"]["kind"], "Returned", "{response}");
    assert_eq!(response["entry"], json!([0, eval_elf::DECRYPT]));
    assert_eq!(response["image_sha1"], metadata["metadata"]["sha1"]);
    assert_eq!(response["buffers"]["rcx"]["preview"]["hex"], "416c70686100");
    assert_eq!(response["inspected_memory"][0]["preview"]["utf8"], "Alpha");

    let run: Value = serde_json::from_str(output(&client.tool("eval_call_sites", batch.clone(), false))).expect("batch JSON");
    assert_eq!(run["image_sha1"], response["image_sha1"]);
    assert_eq!(run["summary"]["returned"], 2);
    assert_eq!(run["summary"]["omitted"], 1);
    assert_eq!(run["call_sites"][1]["call_pc"], json!([0, 0x401057]));
    assert_eq!(run["call_sites"][1]["preview"]["utf8"], "second!");
    for (name, args) in [
        ("eval_function", json!({"entry":"decrypt","path":elf})),
        ("eval_function", json!({"entry":"decrypt","regs":null})),
        ("eval_function", json!({"entry":"decrypt","buffers":{"rcx":null}})),
        ("eval_function", json!({"entry":"decrypt","buffers":{"rcx":65537}})),
        ("eval_function", json!({"entry":"decrypt","inspect_mem":["rdi:4097"]})),
        ("eval_function", json!({"entry":"decrypt","stop_at":null})),
        ("eval_function", json!({"entry":"decrypt","smt_concretize":null})),
        ("eval_function", json!({"entry":"decrypt","include_initial_data":null})),
        ("eval_function", json!({"entry":"decrypt","max_steps":1000001})),
        ("eval_call_sites", json!({"target":"decrypt","elf":elf})),
        ("eval_call_sites", json!({"target":"decrypt","force":null})),
        ("eval_call_sites", json!({"target":"decrypt","max_steps":null})),
        ("eval_call_sites", json!({"target":"decrypt","max_total_steps":10000001})),
        ("eval_call_sites", json!({"target":"decrypt","max_sites":257})),
    ] {
        let response = client.request("tools/call", json!({"name":name,"arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    client.finish();

    let mut mismatch = Client::start(&["--elf", elf_path, "--index", index_path]);
    for (tool, args) in [("eval_function", request), ("eval_call_sites", batch)] {
        let result = mismatch.tool(tool, args, true);
        assert!(output(&result).contains("does not match the index"), "{result}");
    }
    mismatch.finish();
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
    assert!(output(&field).contains("->kind"), "{field}");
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
                isa: "x86".into(), abi: "win64".into(), sha1: "a".repeat(40),
                view: "canonical".into(),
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
    use ir_index::overlay::{HypothesisEntry, HypothesisStatus, Overlay, OverlayProvenance};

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
    assert!(layout.contains("struct Face [overlay:analyst]") && layout.contains("bv96 bytes"));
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
    overlay.hypotheses.push(HypothesisEntry {
        id: "fake-effects".into(), entry: "0x401000".into(), kind: "effects".into(),
        claim: json!({"unknown_call":false,"must_return":true}), status: HypothesisStatus::DeclaredContract,
        provenance: OverlayProvenance::Analyst, notes: None,
    });
    overlay.write_atomic(&hypotheses).expect("publish hypotheses");
    assert_eq!(plain, run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive,
        "--format", "pseudo", "--pseudo-strict", "--overlay", path_text(&hypotheses)]));
}

#[test]
fn pseudo_selector_ranks_startup_image_exact_match_above_index_substring() {
    let dir = TempDir::new();
    let elf_path = dir.join("selector.elf");
    let index_path = dir.join("selector.index");
    let (elf, archive) = (path_text(&elf_path), path_text(&index_path));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let bytes = fs::read(archive).expect("read index");
    let mut snapshot = ir_index::Index::read(bytes.as_slice()).expect("parse index");
    for row in &mut snapshot.functions {
        if row.name == "decrypt" { row.name = "decoded".into(); }
        if row.name == "read_frame" { row.name = "decrypt_worker".into(); }
    }
    snapshot.write(fs::File::create(archive).expect("open archive")).expect("write index");
    let mut client = Client::start(&["--elf", elf, "--index", archive]);
    let result = client.tool("decompile_pseudo", json!({"target":"decrypt"}), false);
    assert!(output(&result).contains("fn decrypt("), "{result}");
    let alias = client.tool("decompile_pseudo", json!({"target":"load_frame_alias"}), false);
    assert!(output(&alias).contains("fn read_frame("), "{alias}");
    client.finish();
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
    client.tool("annotate_symbol", json!({"kind":"function","target":"0x80004200/ctx2","name":"bootstrap"}), false);
    client.tool("annotate_symbol", json!({"kind":"global","target":"0x80004204","name":"constant"}), false);
    client.tool("add_site_note", json!({"function":"bootstrap","pc":"0x80004204/ctx3","comment":"delay slot"}), false);
    client.finish();
    let overlay = ir_index::overlay::Overlay::read(&path).expect("published overlay");
    assert_eq!(overlay.functions["0xffffffff80004200/ctx2"].name.as_deref(), Some("bootstrap"));
    assert_eq!(overlay.globals["0x80004204"].name.as_deref(), Some("constant"));
    assert_eq!(overlay.site_notes["0xffffffff80004200/ctx2@0xffffffff80004204/ctx3"].comment.as_deref(), Some("delay slot"));
}

#[test]
fn mips_numeric_annotations_use_indexed_contexts_and_reject_ambiguity() {
    use ir_index::{FunctionSummary, Header, Index};
    use ir_analysis::Pc;
    let dir = TempDir::new();
    let index = dir.join("context.index");
    let path = dir.join("overlay.json");
    let snapshot = Index {
        header: Header { isa: "mips".into(), abi: "o32".into(), sha1: "a".repeat(40),
            view: "canonical".into(), ..Default::default() },
        functions: [(1, 0xffff_ffff_8000_4200), (0, 0xffff_ffff_8000_4210), (1, 0xffff_ffff_8000_4210)]
            .into_iter().map(|(ctx, addr)| FunctionSummary { entry: Pc(ctx, addr), ..Default::default() }).collect(),
        ..Default::default()
    };
    snapshot.write(fs::File::create(&index).expect("index")).expect("write index");
    let mut client = Client::start(&["--index", path_text(&index), "--overlay", path_text(&path), "--writable-overlay"]);
    client.tool("annotate_symbol", json!({"kind":"function","target":"0x80004200","name":"unique_context"}), false);
    let ambiguous = client.request("tools/call", json!({"name":"annotate_symbol","arguments":{
        "kind":"function","target":"0x80004210","name":"ambiguous_context"}}));
    assert!(ambiguous["error"]["message"].as_str().is_some_and(|text| text.contains("ambiguous")), "{ambiguous}");
    client.finish();
    let overlay = ir_index::overlay::Overlay::read(&path).expect("published overlay");
    assert_eq!(overlay.functions["0xffffffff80004200/ctx1"].name.as_deref(), Some("unique_context"));
}

#[test]
fn mcp_snapshot_and_trace_are_startup_bound() {
    let dir = TempDir::new();
    let image = dir.join("fixture.elf");
    let trace = dir.join("capture.json");
    let wrong_index = dir.join("wrong.jsonl");
    let bytes = eval_elf::image();
    let digest: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&image, bytes).expect("image");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":digest,"module_base":0,"records":[
        {"kind":"hit","rva":"0x401180","count":142},
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]}
    ]}).to_string()).expect("trace");
    Index { header: Header { isa: "x86".into(), abi: "sysv".into(), sha1: "0".repeat(40), view: "canonical".into(),
        ..Default::default() }, ..Default::default() }.write(File::create(&wrong_index).expect("index")).expect("write index");
    let args = ["--elf", path_text(&image), "--trace", path_text(&trace)];
    let startup = eval_elf::invoke(&[&["mcp"][..], &args, &["--index", path_text(&wrong_index)]].concat());
    assert!(!startup.status.success());
    let mut mcp = Client::start(&args);
    mcp.initialize("2025-11-25");
    let failure = mcp.tool("open_index", json!({"index_path":path_text(&wrong_index)}), true);
    assert!(output(&failure).contains("trace image_sha1 mismatch"));
    let result = mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","regs":{"rdi":"0x25"}}), false);
    let replay: Value = serde_json::from_str(output(&result)).expect("snapshot result");
    assert_eq!(replay["final_regs"]["rax"], "0x25");
    for args in [json!({"snapshot_id":"entry","path":path_text(&trace)}), json!({"snapshot_id":null}),
        json!({"snapshot_id":"entry","stop_at":null})] {
        let response = mcp.request("tools/call", json!({"name":"eval_snapshot","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    let pseudo = mcp.tool("decompile_pseudo", json!({"target":"input_dependent", "strict":true}), false);
    assert!(output(&pseudo).contains("/* trace: hit 142× */"));
    mcp.finish();
}
