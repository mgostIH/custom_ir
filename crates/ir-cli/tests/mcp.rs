use ir_index::IndirectReason;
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

#[path = "support/contract_matrix.rs"]
mod contract_matrix;

#[path = "support/guest_coordinates.rs"]
mod guest_coordinates;

#[path = "support/schema_coverage.rs"]
mod schema_coverage;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "support/runtime_elf.rs"]
mod runtime_elf;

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
        "trigger":{"kind":"MemAccess","span":{"start":symbol("state"),"len":8},"access":"Write"},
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
            if span["start"].as_u64().expect("runtime start") >= (1 << 40) { span["start"] = json!("stack"); }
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

        let flags = ["inspect", kind, image_path, "--symbol", target, "--root-only", "--assume-default-mxcsr"];
        let mut mcp = Client::start(&[kind, image_path]);
        for (tool, format) in [("decompile_pseudo", "pseudo"), ("export_ir", "ir-json")] {
            let cli = cli_output(&[&flags[..], &["--format", format]].concat());
            assert_tool_bytes(&mcp.tool(tool, json!({"target":target,"assume_default_mxcsr":true}), false), &cli);
            assert!(cli.contains("default-mxcsr") || cli.contains("default MXCSR"), "{cli}");
        }
        mcp.finish();
    }
}

#[test]
fn decompile_views_and_root_scope_match_cli_bytes() {
    let dir = TempDir::new();
    let path = dir.join("caller.elf");
    let image = path_text(&path);
    fs::write(image, eval_elf::image()).expect("write fixture");
    let mut mcp = Client::start(&["--elf", image]);
    let target = "first_caller";
    for view in ["canonical", "guided", "clean"] {
        for root_only in [true, false] {
            let mut args = vec!["inspect", "--elf", image, "--symbol", target, "--format", "pseudo", "--view", view];
            if root_only { args.push("--root-only"); }
            let cli = cli_output(&args);
            assert_eq!(cli.contains("fn decrypt("), !root_only, "{cli}");
            let result = mcp.tool("decompile_pseudo", json!({"target":target,"view":view,"root_only":root_only}), false);
            assert_tool_bytes(&result, &cli);
            if root_only {
                assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":target,"view":view}), false), &cli);
            }
        }
    }
    let args = ["inspect", "--elf", image, "--symbol", target, "--format", "pseudo", "--root-only", "--mem2reg"];
    let promoted = cli_output(&args);
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":target,"mem2reg":true}), false), &promoted);
    let exported = cli_output(&["inspect","--elf",image,"--symbol",target,"--format","ir-json","--mem2reg","--max-functions","1"]);
    assert_tool_bytes(&mcp.tool("export_ir", json!({"target":target,"root_only":false,
        "options":{"view":"clean","mem2reg":true,"max_functions":1}}), false), &exported);
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":target,"options":{"view":"clean","mem2reg":true}}), false), &promoted);
    for (flags, extra) in [
        (&["--view","canonical"][..], json!({"view":"canonical"})),
        (&["--view","guided"], json!({"view":"guided"})),
        (&["--pseudo-strict"], json!({"strict":true})),
    ] {
        let cli = eval_elf::invoke(&[&args[..], flags].concat());
        assert!(!cli.status.success());
        let reply = mcp.request("tools/call", json!({"name":"decompile_pseudo",
            "arguments":{"target":target,"mem2reg":true,"options":extra}}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
        let message = reply["error"]["message"].as_str().expect("diagnostic");
        assert!(message.contains("mem2reg") && String::from_utf8_lossy(&cli.stderr).contains(message), "{cli:?} {reply}");
    }
    for arguments in [json!({"target":target,"view":"other"}), json!({"target":target,"view":null}),
        json!({"target":target,"root_only":null}), json!({"target":target,"root_only":"true"})] {
        let reply = mcp.request("tools/call", json!({"name":"decompile_pseudo","arguments":arguments}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
    }
    mcp.finish();
}

#[test]
fn executable_specialization_never_admits_synthetic_import_bytes() {
    use pe_fixture::{CODE, ENTRY_RVA, IMAGE_BASE, ImportModule, ImportSymbol, PeBuilder, READ_WRITE};
    let dir = TempDir::new();
    let file = dir.join("slot.exe");
    let file = path_text(&file);
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.imports = vec![ImportModule { name: "Fixture.DLL", symbols: &[ImportSymbol::Name("Acquire")] }];
    // mov rax,[rip+0x10f9]; ret. The aligned slot is in writable .rdata.
    pe.section(".text", ENTRY_RVA, 0x200, CODE, vec![0x48,0x8b,5,0xf9,0x10,0,0,0xc3]);
    let mut image = pe.build();
    let section = image.windows(8).position(|w| w == b".rdata\0\0").expect("section header");
    image[section + 36..section + 40].copy_from_slice(&READ_WRITE.to_le_bytes());
    fs::write(file, image).expect("PE fixture");
    let target = format!("{:#x}", IMAGE_BASE + u64::from(ENTRY_RVA));
    let mut client = Client::start(&["--pe",file]);
    for initial in [false, true] {
        let mut flags = vec!["inspect","--pe",file,"--entry",&target,"--specialize","--closed-image","--format","ir"];
        if initial { flags.push("--include-initial-data"); }
        let ir = cli_output(&flags);
        let tool = client.tool("specialize_function", json!({"target":target,"closed_image":true,
            "include_initial_data":initial,"format":"ir"}), false);
        assert_tool_bytes(&tool, &ir);
        let residual = dir.join("slot.ir");
        fs::write(&residual, ir).expect("IR");
        let mut args = vec!["eval","--pe",file,"--entry",&target,"--format","json"];
        if initial { args.push("--include-initial-data"); }
        let native: Value = serde_json::from_str(&cli_output(&args)).expect("native result");
        args.extend(["--ir",path_text(&residual)]);
        let replay: Value = serde_json::from_str(&cli_output(&args)).expect("replay result");
        assert_eq!(native["verdict"]["kind"], "UnmappedRead");
        assert_eq!(replay["verdict"], native["verdict"]);
    }
    client.finish();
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

    fn initialize(&mut self, version: &str) -> Value {
        let mut initialized = self.request("initialize", json!({
            "protocolVersion":version, "capabilities":{}, "clientInfo":{"name":"test", "version":"1"}
        }));
        assert_eq!(initialized["result"]["protocolVersion"], version);
        assert_eq!(initialized["result"]["serverInfo"], json!({"name":"custom-ir", "version":env!("CARGO_PKG_VERSION")}));
        assert_eq!(initialized["result"]["capabilities"], json!({"tools":{}}));
        self.send(&json!({"jsonrpc":"2.0", "method":"notifications/initialized"}));
        initialized["result"]["_meta"]["custom-ir/index"].take()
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
fn compare_inline_matches_cli_bytes_and_refuses_paths() {
    let dir = TempDir::new();
    let left = dir.join("a.ir");
    let right = dir.join("b.ir");
    let a = "fn @f(%x:bv8) -> bv8 { entry:\n %y:bv8 = and %x, 7:bv8\n ret %y\n}";
    let b = a.replace("7:bv8", "15:bv8");
    fs::write(&left, a).expect("left");
    let mut mcp = Client::start(&[]);
    let list = mcp.request("tools/list", json!({}));
    let schema = list["result"]["tools"].as_array().expect("tools").iter()
        .find(|t| t["name"] == "compare_functions").expect("comparison schema");
    for side in ["left_ir", "right_ir"] {
        let description = schema["inputSchema"]["properties"][side]["description"].as_str().expect("description");
        assert!(description.contains("2048 instructions") && description.contains("256 blocks"), "{description}");
        assert!(description.contains("1024 bits") && description.contains("256 lanes"), "{description}");
    }
    for (rhs, flag, value, option, status, verdict) in [
        (a, "--observe", "events", "observe", 0, "Equivalent"),
        (&b, "--observe", "return", "observe", 1, "Divergent"),
        (&b, "--assert", "return:%y<=7", "assert", 1, "RightFailed"),
        (a, "--assert", "return:%y<=7", "assert", 0, "Agreement"),
        (a, "--bounds", "return:%y", "bounds", 0, "Agreement"),
        (&b, "--bounds", "return:%y", "bounds", 1, "DifferentBounds"),
        (a, "--assert", "return:%missing", "assert", 2, "Unknown"),
        (a, "--bounds", "bb0", "bounds", 2, "Unknown"),
    ] {
        fs::write(&right, rhs).expect("right");
        for format in ["json", "text"] {
            let cli = binary().args(["compare","--left-ir",path_text(&left),"--right-ir",path_text(&right),
                flag,value,"--format",format]).output().expect("CLI");
            assert_eq!(cli.status.code(), Some(status), "{cli:?}");
            let tool = mcp.tool("compare_functions", json!({"left_ir":a,"right_ir":rhs,"options":{(option):value,"format":format}}), false);
            assert_tool_bytes(&tool, std::str::from_utf8(&cli.stdout).expect("CLI output"));
            if format == "json" {
                let report: Value = serde_json::from_slice(&cli.stdout).expect("comparison");
                assert_eq!(report["verdict"], verdict, "{report}");
                if value == "bb0" {
                    assert_eq!(report["contract"]["query"], "--bounds", "{report}");
                    assert_eq!(report["contract"]["expression"], "bb0", "{report}");
                    for side in ["left", "right"] {
                        assert_eq!(report[side]["verdict"], "error", "{report}");
                        assert!(report[side]["error"].as_str().is_some_and(|s| s.contains("BLOCK")), "{report}");
                    }
                }
            }
        }
    }
    let narrow = "fn @g() -> () { entry:\n %v:bv8 = read_reg[3, bv8]\n ret\n}";
    let wide = narrow.replace("bv8", "bv16");
    let mismatch = mcp.tool("compare_functions", json!({
        "left_ir":narrow,"right_ir":wide,"options":{"reach":"entry","format":"json"}
    }), false);
    let report: Value = serde_json::from_str(output(&mismatch)).expect("report");
    assert_eq!(report["blocker"]["kind"], "contract", "{report}");
    let repeated = |n| format!("fn @many() -> () {{ entry:\n{}ret\n}}", "write_reg[0, bv8] 1:bv8\n".repeat(n));
    let at_cap = mcp.tool("compare_functions", json!({
        "left_ir":repeated(2048),"right_ir":repeated(1),"options":{"registers":["reg0"],"format":"json"}
    }), false);
    assert_eq!(serde_json::from_str::<Value>(output(&at_cap)).expect("report")["verdict"], "Equivalent");
    for arguments in [
        json!({"left_ir":a,"right_ir":a,"format":"json","options":{"format":"text"}}),
        json!({"left_ir":a,"right_ir":a,"path":left}),
        json!({"left_ir":path_text(&left),"right_ir":a}),
        json!({"left_ir":a,"right_ir":a,"options":{"left_elf":left}}),
        json!({"left_ir":a,"right_ir":a,"options":{"max_blocks":257}}),
        json!({"left_ir":a,"right_ir":a,"options":{"assert":null,"format":"json"}}),
        json!({"left_ir":a,"right_ir":a,"options":{"observe":null}}),
        json!({"left_ir":a,"right_ir":a,"options":["ram"]}),
        json!({"left_ir":a,"right_ir":"x".repeat(262145)}),
        json!({"left_ir":a,"right_ir":repeated(2049)}),
    ] {
        let reply = mcp.request("tools/call", json!({"name":"compare_functions","arguments":arguments}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
    }
    mcp.finish();
}

#[test]
fn finite_loop_comparison_and_return_union_match_cli() {
    let dir = TempDir::new();
    let left = dir.join("loop.ir");
    let right = dir.join("flat.ir");
    let rolled = "fn @rolled() -> bv32 {
        entry:
          %x:bv32 = read_reg[1, bv32]
          jump header(0:bv32, %x)
        header(%i:bv32, %v:bv32):
          %more:bv1 = ult %i, 8:bv32
          br_if %more, next, done
        next:
          %new:bv32 = add %v, 3:bv32
          %j:bv32 = add %i, 1:bv32
          jump header(%j, %new)
        done: ret %v
    }";
    fs::write(&left, rolled).expect("loop");
    let mut mcp = Client::start(&[]);
    for (delta, status) in [(24, 0), (25, 1)] {
        let flat = format!("fn @flat() -> bv32 {{ entry:
          %x:bv32 = read_reg[1, bv32]
          %byte:bv32 = and %x, 255:bv32
          %y:bv32 = add %byte, {delta}:bv32
          ret %y
        }}");
        fs::write(&right, &flat).expect("flat");
        for format in ["json", "text"] {
            let cli = binary().args(["compare","--left-ir",path_text(&left),"--right-ir",path_text(&right),
                "--zero-extend","reg1:8","--format",format]).output().expect("CLI");
            assert_eq!(cli.status.code(), Some(status), "{cli:?}");
            let cli = std::str::from_utf8(&cli.stdout).expect("CLI output");
            for args in [json!({"left_ir":rolled,"right_ir":flat,"zero_extend":["reg1:8"],"format":format}),
                json!({"left_ir":rolled,"right_ir":flat,"options":{"zero_extend":["reg1:8"],"format":format}})] {
                assert_tool_bytes(&mcp.tool("compare_functions", args, false), cli);
            }
            if status == 0 { assert!(cli.contains("specialized_complete_paths"), "{cli}"); }
            if status == 1 { assert!(cli.contains("reg1 = 0x") && cli.contains("ir-eval"), "{cli}"); }
        }
        if status == 0 {
            let unrestricted = mcp.tool("compare_functions", json!({"left_ir":rolled,"right_ir":flat,"format":"json"}), false);
            let report: Value = serde_json::from_str(output(&unrestricted)).expect("comparison");
            assert_eq!(report["verdict"], "Divergent", "{report}");
        }
    }
    let exits = "fn @two(%p:bv1) -> () {
        entry: br_if %p, return, b
        return: write_reg[0, bv8] 7:bv8
           ret
        b: write_reg[0, bv8] 129:bv8
           ret
    }";
    fs::write(&left, exits).expect("two returns");
    for (query, expected) in [("return:reg0", json!([7,129])), ("return: reg0", json!([7,129])), ("bb1:reg0", json!([7,7]))] {
        let cli = cli_output(&["check","--ir",path_text(&left),"--bounds",query,"--require-reachable","--format","json"]);
        let report: Value = serde_json::from_str(&cli).expect("bounds");
        assert_eq!(report["observations"][0]["outer"]["unsigned"], expected);
        if query.starts_with("return") {
            assert_eq!(report["observations"][0]["outer"]["signed"], json!([-127,7]));
            assert_eq!(report["observations"][0]["outer"]["known_bits_zero_one"], json!([120,1]));
        }
        let tool = mcp.tool("check_bounds", json!({"ir":exits,"query":query,"options":{"require_reachable":true,"format":"json"}}), false);
        assert_tool_bytes(&tool, &cli);
    }
    mcp.finish();
}

#[test]
fn compare_inline_admits_boundary_widths_and_lane_counts_only() {
    let mut mcp = Client::start(&[]);
    let vector = |width, lane| format!("fn @map(%x:bv{width}) -> bv{width} {{
        entry:
          %v:bv{width} = lane_map[bv{lane}, xor] %x, 0:bv{width}
          ret %v
    }}");
    let good = vector(1024, 4);
    let body = mcp.tool("compare_functions", json!({
        "left_ir":good,"right_ir":"fn @id(%x:bv1024) -> bv1024 { entry: ret %x }","options":{"format":"json"}
    }), false);
    assert_eq!(serde_json::from_str::<Value>(output(&body)).expect("comparison")["verdict"], "Equivalent");
    for (side, bad, limit) in [("left_ir", vector(1025, 5), "1024"), ("right_ir", vector(257, 1), "256")] {
        let mut args = json!({"left_ir":good,"right_ir":good});
        args[side] = bad.into();
        let reply = mcp.request("tools/call", json!({"name":"compare_functions","arguments":args}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
        let message = reply["error"]["message"].as_str().expect("limit");
        assert!(message.contains(side) && message.contains(limit), "{reply}");
    }
    mcp.finish();
}

#[test]
fn compare_binary_requires_closed_machine_control() {
    let dir = TempDir::new();
    let image = dir.join("pair.bin");
    for (flag, target, bytes, expected) in [
        ("elf", "masked_result", eval_elf::image(), "Equivalent"),
        ("pe", "entry_probe", pe_fixture::fixture(false), "Unknown"),
    ] {
        fs::write(&image, bytes).expect("image");
        let run = binary().args(["compare",&format!("--left-{flag}"),path_text(&image),"--left-symbol",target,
            &format!("--right-{flag}"),path_text(&image),"--right-symbol",target,"--format","json"]).output().expect("CLI");
        let report: Value = serde_json::from_slice(&run.stdout).unwrap_or_else(|_| panic!("{run:?}"));
        assert_eq!(report["verdict"], expected, "{report}");
        if expected == "Unknown" { assert_eq!(report["blocker"]["kind"], "open_cfg", "{report}"); }
    }
}

#[test]
fn compare_preserves_hex_symbol_identity_and_unchanged_abi_result() {
    let dir = TempDir::new();
    let path = dir.join("typed.elf");
    let mut image = eval_elf::image();
    let at = image.windows(14).position(|w| w == b"masked_result\0").expect("symbol");
    image[at..at + 9].copy_from_slice(b"0x401000\0");
    fs::write(&path, image).expect("image");
    let file = path_text(&path);
    let compare = |symbol: &str, entry: &str, extra: &[&str]| {
        let run = binary().args(["compare","--left-elf",file,"--left-symbol",symbol,
            "--right-elf",file,"--right-entry",entry,"--format","json"]).args(extra).output().expect("CLI");
        serde_json::from_slice::<Value>(&run.stdout).unwrap_or_else(|_| panic!("{run:?}"))
    };
    let report = compare("0x401000", "0x401350", &[]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    assert_eq!(report["subjects"][0]["label"], report["subjects"][1]["label"]);
    let report = compare("0x401000", "0x401350", &["--assert", "return:rax<=31"]);
    assert_eq!(report["verdict"], "Agreement", "{report}");
    assert_eq!(report["left"]["subject"]["entry"], "0x401000");
    for extra in [&[][..], &["--register", "rax"]] {
        let report = compare("consume", "0x401140", extra);
        assert_eq!(report["verdict"], "Equivalent", "{report}");
        assert_eq!(report["contract"]["abi_register_widths"]["0"], 64);
    }
    let report = compare("consume", "0x401140", &["--register","rbx","--register","xmm0","--register","cf"]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    assert_eq!(report["contract"]["abi_register_widths"], json!({"3":64,"32":128,"17":1}));
    let report = compare("consume", "0x401140", &["--private-stack","rsp:64:8"]);
    assert_eq!(report["contract"]["private_stack"]["single_canonical_half"], true);
    // No half of the 48-bit canonical space can hold 2^47 frame bytes plus the return slot.
    let impossible = compare("consume", "0x401140", &["--private-stack","rsp:140737488355328:8"]);
    assert_eq!(impossible["blocker"]["kind"], "contract", "{impossible}");
}

#[test]
fn compare_property_queries_report_the_independent_check_memory_host() {
    let dir = TempDir::new();
    let path = dir.join("properties.elf");
    let mut image = eval_elf::image();
    // Left reads a noncanonical address, right stores into a loader-immutable byte.
    // The independent check host admits both and observes the subsequent result.
    let left = [0x48,0xb8,0,0,0,0,0,0x80,0,0,0x0f,0xb6,0x00,0xb8,7,0,0,0,0xc3];
    let right = [0xc6,0x05,0x19,0x0c,0,0,1,0xb8,7,0,0,0,0xc3];
    image[0x1380..0x1386].copy_from_slice(&[0xb8,7,0,0,0,0xc3]);
    image[0x13c0..0x13c0 + left.len()].copy_from_slice(&left);
    image[0x13e0..0x13e0 + right.len()].copy_from_slice(&right);
    fs::write(&path, image).expect("image");
    let file = path_text(&path);
    // The store may alias the saved return address under frame analysis.
    // Check its concrete reachability, not an unproved machine-return classification.
    for (flag, query, rhs) in [
        ("--assert","return:rax==7","0x401380"), ("--bounds","return:rax","0x401380"), ("--reach","bb0","0x4013e0")
    ] {
        let args = ["compare","--left-elf",file,"--left-entry","0x4013c0","--right-elf",file,"--right-entry",rhs,flag,query];
        let read = |format| {
            let run = binary().args(args).args(["--format",format]).output().expect("CLI");
            assert!(run.status.success(), "{run:?}");
            String::from_utf8(run.stdout).expect("UTF-8")
        };
        let report: Value = serde_json::from_str(&read("json")).expect("comparison");
        assert_eq!(report["verdict"], "Agreement", "{report}");
        if flag == "--reach" {
            assert_eq!(report["right"]["observations"][0]["site_reachability"], "witnessed");
            assert!(report["left"]["observations"][0]["witness"]["memory"].get("140737488355328").is_some(), "{report}");
        }
        let host = &report["contract"]["host"];
        assert_eq!(host["model"], "check_byte_ram");
        assert_eq!(host["canonical_48"], false);
        assert!(host["immutable_store"].as_str().is_some_and(|s| s.contains("unchanged")));
        let text = read("text");
        let contract = text.lines().find_map(|line| line.strip_prefix("contract: ")).expect("text contract");
        assert_eq!(serde_json::from_str::<Value>(contract).expect("contract"), report["contract"]);
    }
}

#[test]
fn compare_elf_uses_the_loader_for_dynamic_and_folded_reads() {
    let dir = TempDir::new();
    let path = dir.join("reads.elf");
    let mut image = eval_elf::image();
    let shared = [0x48, 0x81, 0xff, 0, 0x20, 0x40, 0, 0x75, 1, 0xc3, 0x31, 0xc0, 0xc3];
    // Both return zero unless RDI == 0x402000. Read through RDI vs RIP-relative.
    let dynamic = [&[0x0f, 0xb6, 0x07][..], &shared].concat();
    let folded = [&[0x0f, 0xb6, 0x05, 0x59, 0x0c, 0, 0][..], &shared].concat();
    image[0x1380..0x1380 + dynamic.len()].copy_from_slice(&dynamic);
    image[0x13a0..0x13a0 + folded.len()].copy_from_slice(&folded);
    // The invalid read precedes a different result, not a modeled RAM fault.
    let invalid = [0x48,0xb8,0,0,0,0,0,0x80,0,0,0x0f,0xb6,0x00,0xc3];
    image[0x13c0..0x13c0 + invalid.len()].copy_from_slice(&invalid);
    fs::write(&path, image).expect("image");
    let compare = |left: &str, extra: &[&str]| {
        let run = binary().args(["compare","--left-elf",path_text(&path),"--left-entry",left,
            "--right-elf",path_text(&path),"--right-entry","0x4013a0","--format","json"]).args(extra).output().expect("CLI");
        serde_json::from_slice::<Value>(&run.stdout).unwrap_or_else(|_| panic!("{run:?}"))
    };
    let report = compare("0x401380", &[]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    let report = compare("0x401380", &["--left-table","402000:1"]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    let report = compare("0x4013c0", &[]);
    assert_eq!(report["blocker"]["kind"], "contract", "{report}");
}

#[test]
fn compare_distinguishes_inductive_enclosures_from_exact_bounds() {
    let scan = "fn @scan(%skip:bv1) -> bv8 {
        entry: br_if %skip, exit(2:bv8), header(0:bv8)
        header(%i:bv8):
          %more:bv1 = ult %i, 8:bv8
          br_if %more, next, exit(%i)
        next:
          %new:bv8 = add %i, 1:bv8
          jump header(%new)
        exit(%ret:bv8): ret %ret
    }";
    let mut mcp = Client::start(&[]);
    for format in ["json","text"] {
        let tool = mcp.tool("compare_functions", json!({"left_ir":scan,"right_ir":scan.replace("8:bv8","9:bv8"),
            "options":{"bounds":"exit:%ret","format":format}}), false);
        let body = output(&tool);
        assert!(body.contains("DifferentOuterBounds") && body.contains("inductive_projection"), "{body}");
    }
    mcp.finish();
}

#[test]
fn check_tools_report_index_metadata_only_for_guest_queries() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("guest.elf"), dir.join("guest.index"));
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let ir = "fn @identity(%arg: bv8) -> bv8 { entry:\nret %arg\n}";
    let mut mcp = Client::start(&["--elf", elf, "--index", archive]);
    let active = mcp.initialize("2025-11-25");
    let schema = mcp.request("tools/list",json!({}));
    for tool in ["check_reach","check_bounds"] {
        let check = schema["result"]["tools"].as_array().expect("tools").iter().find(|v| v["name"] == tool).expect("check");
        assert!(check["inputSchema"]["allOf"].as_array().expect("restrictions").iter().any(|r|
            r["if"]["required"] == json!(["ir"]) && r["then"]["properties"]["use_caller_ranges"]["const"] == false
                && r["then"]["properties"]["options"]["properties"]["use_caller_ranges"]["const"] == false));
        let query = if tool == "check_reach" { "entry" } else { "entry:p0" };
        let plain = mcp.tool(tool,json!({"ir":ir,"query":query}),false);
        assert_eq!(mcp.tool(tool,json!({"ir":ir,"query":query,"use_caller_ranges":false}),false),plain);
        let invalid = mcp.request("tools/call",json!({"name":tool,"arguments":{"ir":ir,"query":query,"options":{"use_caller_ranges":true}}}));
        assert_eq!(invalid["error"]["code"],-32602);
    }
    for (tool, guest, inline) in [
        ("check_reach", "0x401355", "entry"),
        ("check_bounds", "return:rax", "entry:p0"),
        ("check_assert", "return:rax <= 31", "entry:arg <=u 255"),
        ("check_depends_on", "return:rax:rcx", "entry:%arg:p0"),
    ] {
        let inline = mcp.tool(tool, json!({"ir":ir,"query":inline,"include_contracts":true}), false);
        assert_eq!(inline.get("metadata"), Some(&Value::Null), "{tool}: {inline}");
        let guest = mcp.tool(tool, json!({"target":"masked_result","query":guest,"private_stack":true}), false);
        assert!(guest["metadata"].is_object(), "{tool}: {guest}");
        assert_eq!(guest["metadata"]["sha1"], active["sha1"], "{tool}: {guest}");
        assert!(guest["metadata"].get("contracts").is_none(), "{tool}: {guest}");
    }
    mcp.finish();
}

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
        assert_eq!(json["format"], "custom-ir-check-v3");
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
    let response = client.tool("check_reach", json!({"target":"masked_result","query":"bb999999","format":"json"}), true);
    let invalid: Value = serde_json::from_str(output(&response)).expect("structured query error");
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
    for (name, args, expected) in [
        ("eval_snapshot", json!({"snapshot_id":"entry","max_steps":0}), "max_steps"),
        ("eval_function", json!({"entry":"callee","memory":["2000=az"]}), "--mem bytes"),
    ] {
        let response = no_image.request("tools/call", json!({"name":name,"arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
        assert!(response.to_string().contains(expected), "{response}");
    }
    let missing = no_image.tool("eval_snapshot", json!({"snapshot_id":"entry"}), true);
    assert!(output(&missing).contains("no trace and guest image"), "{missing}");
    let snapshot = eval_elf::invoke(&["eval","--snapshot","missing","--snapshot-id","entry","--max-steps","0"]);
    assert!(!snapshot.status.success(), "{snapshot:?}");
    assert!(String::from_utf8_lossy(&snapshot.stderr).contains("max_steps must be"), "{snapshot:?}");
    let error = no_image.tool("check_reach", json!({"target":"masked_result","query":"bb0"}), true);
    assert!(output(&error).contains("no guest image was bound at MCP startup"));
    no_image.finish();
}

#[test]
fn why_qualified_pcs_disambiguate_interworking_and_round_trip_through_mcp() {
    use ir_index::{Completeness, FlowLoss, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let source = dir.join("interworking.index");
    let index = Index { header: Header {
        semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "gba", arch_gba::AAPCS.name,
            ir_index::ImagePlacement::Cartridge { load_base: 0x1000 }),
        ..Default::default()
    }, functions: ["arm_body", "thumb_body"].into_iter().enumerate().map(|(ctx, name)| {
        let entry = Pc(ctx as u32, 0x1000);
        let source = Some(Pc(entry.0, 0x1010));
        let kind = if ctx == 0 { SiteKind::IndirectJump } else { SiteKind::TrampolineCall };
        let coordinate = Some(0x30004a0);
        FunctionSummary { entry, name: name.into(), blocks: 1, ops: 2,
            diagnostics: if ctx == 0 { vec!["return-site-encoding 0x1010/ctx0 conditional_link_bit=1".into()] } else { vec![] },
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            indirect_sites: Some(vec![IndirectRecord { block: Some(0), source, kind, origin: SiteOrigin::Field,
                completeness: Completeness::Open, location: coordinate, reason: None, targets: vec![], evidence: Default::default() }]),
            flow_losses: vec![FlowLoss { source, block: Some(0), kind, owner: entry, at_block: Some(0), instruction: None,
                blocker: ir_analysis::codeptr::flow::Blocker::MutableRegistrationLookup, coordinate,
                receiver: None, field: None, publications: 0, callee: None, store: Some(Pc(entry.0, 0x1004)),
                stack_interval: Some((0, 4)), budget: None }],
            ..Default::default() }
    }).collect(), ..Default::default() };
    index.write(File::create(&source).expect("fixture index")).expect("write fixture");
    let source = path_text(&source);
    let mut mcp = Client::start(&["--index", source]);
    for format in ["text", "json"] {
        let cli = cli_output(&["why", source, "--entry", "0x1000/ctx1", "--site", "0x1010/ctx1", "--format", format]);
        for (flag, target, site) in [("--function", "thumb_body", "bb0"), ("--symbol", "thumb_body", "0x1010"),
            ("--function", "0x1000/ctx1", "0x1011"), ("--function", "thumb_body@0x1000/ctx1", "bb0")] {
            assert_eq!(cli, cli_output(&["why", source, flag, target, "--site", site, "--format", format]));
        }
        let upper = cli_output(&["why", source, "--site", "0X1010/ctx1", "--format", format]);
        assert_eq!(cli, upper);
        let targetless = json!({"kind":"indirect_site","site":"0X1010/ctx1","format":format});
        assert_tool_bytes(&mcp.tool("explain_why", targetless, false), &upper);
        let args = json!({"kind":"indirect_site","target":"0x1000/ctx1","site":"0x1010/ctx1","format":format});
        assert_tool_bytes(&mcp.tool("explain_why", args, false), &cli);
        let query = cli_output(&["query", source, "--function", "thumb_body", "--format", format]);
        assert_tool_bytes(&mcp.tool("query_function", json!({"selector":"thumb_body","format":format}), false), &query);
        if format == "json" {
            let why: Value = serde_json::from_str(&cli).expect("why JSON");
            let mut query: Value = serde_json::from_str(&query).expect("query JSON");
            let function: FunctionSummary = serde_json::from_value(query["function"].take()).expect("structured query row");
            let loss = &why["observations"][0]["frontier"];
            assert_eq!(loss, &json!(function.flow_losses[0]));
            assert_eq!(loss["owner"], json!([1,0x1000]));
            assert_eq!(loss["coordinate"], 0x30004a0);
        } else {
            for text in [cli, query] {
                for field in ["owner=0x1000/ctx1", "source=0x1010/ctx1", "store=0x1004/ctx1", "coordinate=0x30004a0"] {
                    assert!(text.contains(field), "{text}");
                }
                assert!(!text.contains("0x4/ctx0"), "stack interval was printed as a PC: {text}");
            }
        }
    }
    let arm = cli_output(&["why", source, "--site", "0x1010/ctx0"]);
    assert!(arm.contains("arm_body") && arm.contains("native_return_encoding")
        && arm.contains("Thumb mode (incoming link bit 1)") && !arm.contains("restored"), "{arm}");
    let arm: Value = serde_json::from_str(&cli_output(&["why", source, "--site", "0x1010/ctx0", "--format", "json"])).expect("ARM explanation");
    assert_eq!(arm["observations"][0]["site"]["kind"], "indirect_jump");
    assert!(arm["observations"][0]["missing_premise"].as_str().expect("conditional mode premise").contains("link bit 1"));
    for target in ["0x1000/ctx+1", "thumb_body@0x1000/ctx+1", "08000001/ctx0", "0x1000/ctx1/ctx0",
        "+1000/ctx+1", "+08000001/ctx0", "+1000", "thumb_body@+1000/ctx1", "-0x1000/ctx0"] {
        for flag in ["--function", "--symbol", "--entry"] {
            let run = eval_elf::invoke(&["why", source, flag, target, "--site", "bb0"]);
            let message = if flag == "--entry" { "invalid entry address" } else { "invalid why function coordinate" };
            assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains(message), "{flag} {target}: {run:?}");
        }
        let args = json!({"kind":"indirect_site","target":target,"site":"bb0"});
        assert_eq!(mcp.request("tools/call",json!({"name":"explain_why","arguments":args}))["error"]["code"], -32602);
    }
    for (entry, site, message) in [("0x1000", "bb0", "ambiguous function"),
        ("0x1000/ctx1", "0x1010/ctx0", "no indexed indirect site"),
        ("0x1000/ctx1", "0x1011/ctx1", "conflicting instruction context"),
        ("0x1000/ctx1", "0x1011/ctx0", "conflicting instruction context")] {
        let run = eval_elf::invoke(&["why", source, "--entry", entry, "--site", site]);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains(message), "{run:?}");
    }
    mcp.finish();
}

#[test]
fn why_machine_return_keeps_frontier_without_fallback_and_escapes_receiver() {
    use ir_index::{Completeness, FlowLoss, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (path, trace) = (dir.join("return.index"), dir.join("return.trace"));
    let sha = "a".repeat(40);
    let entry = Pc(0, 0x1000);
    let pc = Pc(0, 0x1010);
    let kind = SiteKind::IndirectJump;
    let receiver = "entry:r1\n    value-flow-open kind=fake";
    let index = Index { header: Header {
        semantic_contract: ir_index::SemanticContract::new(&sha, "x86", "sysv", Default::default()),
        ..Default::default()
    }, functions: vec![FunctionSummary {
        entry, name: "returning".into(), blocks: 1, ops: 2, machine_returns: 1, machine_return_sites: vec![pc],
        diagnostics: vec![format!("return-site-encoding {pc} return-reject escaping_return_slot")],
        transitive_globals: ir_index::GlobalFootprint::unknown(),
        indirect_sites: Some(vec![IndirectRecord { block: Some(0), source: Some(pc), kind, origin: SiteOrigin::Unclassified,
            completeness: Completeness::Open, location: None, reason: None, targets: vec![], evidence: Default::default() }]),
        flow_losses: vec![FlowLoss { source: Some(pc), block: Some(0), kind, owner: entry, at_block: Some(0), instruction: None,
            blocker: ir_analysis::codeptr::flow::Blocker::UnresolvedReceiver, coordinate: None,
            receiver: Some(receiver.into()), field: None, publications: 0, callee: None, store: None,
            stack_interval: None, budget: None }],
        ..Default::default()
    }], ..Default::default() };
    index.write(File::create(&path).expect("fixture index")).expect("write fixture");
    fs::write(&trace, json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"edge","src_rva":pc.1,"dst_rva":0x1050,"edge_kind":"indirect_jump","count":1}
    ]}).to_string()).expect("return trace");
    let (path, trace) = (path_text(&path), path_text(&trace));
    for args in [&["--function", "returning"][..], &["--open-breakdown", "--by-loss"]] {
        let text = cli_output(&[&["query", path][..], args].concat());
        assert!(text.contains(r#"receiver="entry:r1\n    value-flow-open kind=fake""#) && !text.contains(receiver), "{text}");
    }
    for flags in [&[][..], &["--trace", trace, "--trace-base", "0x0"]] {
        let args = [&["why", path, "--site", "0x1010"][..], flags].concat();
        let text = cli_output(&args);
        assert!(text.contains("machine_return") && text.contains("Frontier:") && !text.contains("Required:"), "{text}");
        let report: Value = serde_json::from_str(&cli_output(&[args.as_slice(), &["--format", "json"]].concat())).expect("why JSON");
        let row = &report["observations"][0];
        assert!(row["missing_premise"].is_null(), "{row}");
        assert_eq!(row["frontier"]["receiver"], receiver);
        if !flags.is_empty() { assert_eq!(row["trace_consistency"], "open"); }
    }
}

#[test]
fn why_indirect_site_uses_only_bound_index_and_matches_cli() {
    let dir = TempDir::new();
    let (elf, index, cache) = (dir.join("call.elf"), dir.join("call.index"), dir.join("call.qidx"));
    let (elf, index, cache) = (path_text(&elf), path_text(&index), path_text(&cache));
    let mut bytes = eval_elf::image();
    bytes[0x1180..0x1184].copy_from_slice(&[0xff, 0xd7, 0xc3, 0x90]);
    fs::write(elf, bytes).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    ir_index::WorkspaceSession::write_query_cache(index, cache).expect("cache");
    let mut client = Client::start(&["--index",index,"--cache",cache]);
    let report = cli_output(&["why","--indirect-site","--index",index,"--entry","0x401180","--site","0x401180","--format","json"]);
    let parsed: Value = serde_json::from_str(&report).expect("site explanation");
    let row = &parsed["observations"][0];
    assert_eq!(row["site"]["completeness"], "open");
    assert_eq!(row["frontier"]["source"], json!([0,0x401180]));
    assert!(row["missing_premise"].is_string());
    let block = format!("bb{}", row["block"]);
    for (selector, format) in [("0x401180", "text"), (&*block, "json")] {
        let cli = cli_output(&["why","--kind","indirect-site","--index",index,"--entry","0x401180","--site",selector,"--format",format]);
        let tool = client.tool("explain_why", json!({"target":"0x401180","kind":"indirect_site","site":selector,"format":format}), false);
        assert_tool_bytes(&tool, &cli);
        if format == "json" { assert_eq!(cli, report); }
    }
    for format in ["json", "text"] {
        let cli = cli_output(&["why","--indirect-site","--index",index,"--site","0x401180","--format",format]);
        for kind in ["indirect_site","indirect-site"] {
            let args = json!({"kind":kind,"site":"0x401180","options":{"format":format}});
            assert_tool_bytes(&client.tool("explain_why", args, false), &cli);
        }
    }
    let bad = client.request("tools/call", json!({"name":"explain_why","arguments":{"kind":"indirect_site","site":block}}));
    assert_eq!(bad["error"]["code"], -32602);
    client.finish();
    let mut bound = Client::start(&["--index",index,"--elf",elf]);
    for format in ["json", "text"] {
        let cli = cli_output(&["why","--elf",elf,"--index",index,"--indirect-site","--site","0x401180","--format",format]);
        let args = json!({"kind":"indirect_site","site":"0x401180","format":format});
        assert_tool_bytes(&bound.tool("explain_why", args, false), &cli);
        if format == "json" { assert_eq!(cli, report); }
    }
    bound.finish();

    let trace_path = dir.join("v2.ndjson");
    let capture = path_text(&trace_path);
    fs::write(capture, json!({"trace_version":2,"image_sha1":parsed["image_sha1"],"module_base":0,"records":[
        {"kind":"edge","src_rva":"0x401180","dst_rva":"0x401190","edge_kind":"indirect_call","count":1},
        {"kind":"call_sample","site_rva":"0x401180","callee_rva":"0x401180","regs":{"rdi":"0x401180"}},
        {"kind":"vptr_sample","site_rva":"0x401180","receiver_addr":8192,"vptr_value":8}
    ]}).to_string()).expect("v2");
    let mut traced = Client::start(&["--index",index,"--elf",elf,"--trace",capture]);
    for format in ["json", "text"] {
        let cli = cli_output(&["why","--indirect-site","--index",index,"--trace",capture,"--site","0x401180","--format",format]);
        let args = json!({"kind":"indirect_site","site":"0x401180","format":format});
        assert_tool_bytes(&traced.tool("explain_why", args, false), &cli);
        let audit = cli_output(&["trace-audit",index,capture,"--format",format]);
        assert_tool_bytes(&traced.tool("trace_audit", json!({"format":format}), false), &audit);
        if format == "json" {
            let report: Value = serde_json::from_str(&cli).expect("open site");
            let runtime = &report["observations"][0];
            assert_eq!(runtime["site"], row["site"]);
            assert_eq!(runtime["frontier"], row["frontier"]);
            assert_eq!(runtime["missing_premise"], row["missing_premise"]);
            assert_eq!(runtime["trace_consistency"], "open");
            assert_eq!(runtime["observed_targets"], json!([0x401180,0x401190]));
            assert_eq!(runtime["vptr_samples"][0]["vptr"]["external"], 8);
            assert_eq!(runtime["call_samples"][0]["regs"]["rdi"], 0x401180);
            assert_eq!(serde_json::from_str::<Value>(&audit).expect("audit")["open_sites"][0]["frontier"], row["frontier"]);
        }
    }
    for (name, args) in [("trace_audit",json!({"trace":capture})),
        ("explain_why",json!({"kind":"indirect_site","site":"0x401180","trace":capture}))] {
        assert_eq!(traced.request("tools/call",json!({"name":name,"arguments":args}))["error"]["code"], -32602);
    }
    traced.finish();

    let mut archive = Index::read(BufReader::new(File::open(index).expect("index"))).expect("read index");
    let function = archive.functions.iter_mut().find(|f| f.entry == Pc(0, 0x401180)).expect("indexed body");
    function.indirect_sites.as_mut().expect("sites")[0].block = None;
    function.flow_losses[0].block = None;
    archive.write(File::create(index).expect("index")).expect("write folded site");
    let folded = cli_output(&["why","--indirect-site","--index",index,"--site","0x401180","--format","text"]);
    assert!(folded.contains("folded @ 0x401180/ctx0:"));
    let mut client = Client::start(&["--index",index]);
    let args = json!({"kind":"indirect_site","site":"0x401180","format":"text"});
    assert_tool_bytes(&client.tool("explain_why", args, false), &folded);
    client.finish();
}

#[test]
fn trace_diff_subtracts_keys_after_rebasing_and_merges_sample_channels_once() {
    let dir = TempDir::new();
    let (a, b, x) = (dir.join("a"), dir.join("b"), dir.join("x"));
    let sha = "1".repeat(40);
    let common = [
        json!({"kind":"hit","rva":42,"count":1}),
        json!({"kind":"edge","src_rva":42,"dst_rva":88,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"vptr_sample","site_rva":42,"receiver_addr":15,"vptr_rva":166}),
        json!({"kind":"mem_range","pc_rva":42,"min_addr":16,"max_addr":19,"stride":1,"write":false}),
    ];
    let mut records = common.to_vec();
    records.extend([
        json!({"kind":"hit","rva":44,"count":2}),
        json!({"kind":"hit","rva":45,"count":1}),
        json!({"kind":"call_sample","site_rva":44,"callee_rva":89,"regs":{"rax":7}}),
        json!({"kind":"edge","src_rva":44,"dst_rva":89,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"vptr_sample","site_rva":42,"receiver_addr":15,"vptr_value":166}),
        json!({"kind":"mem_range","pc_rva":42,"min_addr":16,"max_addr":19,"stride":1,"write":true}),
    ]);
    let doc = json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":4096,"records":records});
    let exclude = json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":8192,"records":common});
    let mut ndjson = format!("{}\n",json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":12288}));
    for record in records.iter().filter(|v| v["rva"] != 45 && v["kind"] != "edge") {
        ndjson.push_str(&format!("{record}\n"));
    }
    fs::write(&a, doc.to_string()).expect("A");
    fs::write(&b, &ndjson).expect("B");
    fs::write(&x, exclude.to_string()).expect("exclude");
    let (a, b, x) = (path_text(&a), path_text(&b), path_text(&x));
    let mut mcp = Client::start(&[]);
    let run = |first, second, format| cli_output(&["trace-diff","--include",first,second,"--exclude",x,"--min-hits","2","--format",format]);
    for format in ["json","text"] {
        let cli = run(a,b,format);
        assert_eq!(cli, run(b,a,format));
        assert_tool_bytes(&mcp.tool("trace_diff", json!({"include":[doc,ndjson],"exclude":[exclude],"min_hits":2,"format":format}), false), &cli);
        if format == "json" {
            let v: Value = serde_json::from_str(&cli).expect("trace difference");
            assert_eq!(v["functions"],json!([{"pc":89,"context":0,"hits":2}]));
            assert_eq!(v["block_pcs"],json!([{"pc":44,"context":0,"hits":4}]));
            assert_eq!(v["indirect_edges"],json!([]));
            assert_eq!(v["call_samples"][0]["hits"],2);
            assert_eq!(v["call_samples"][0]["target"]["pc"],89);
            assert_eq!(v["vptr_samples"][0]["vptr"],json!({"external":166}));
            assert_eq!(v["mem_ranges"][0]["write"],true);
            for k in ["call_samples","vptr_samples","mem_ranges"] { assert_eq!(v[k].as_array().expect("group").len(),1); }
        }
    }
    for args in [json!({"include":[a]}),json!({"include":[{"path":b}]}),json!({"include":[doc],"index":a}),
        json!({"include":[doc],"exclude":[x]}),json!({"include":[doc],"min_hits":0})] {
        assert_eq!(mcp.request("tools/call",json!({"name":"trace_diff","arguments":args}))["error"]["code"], -32602);
    }
    for (field, value) in [("arch",json!("gba")),("image_sha1",json!("2".repeat(40))),("module_base",json!(u64::MAX)),
        ("records",json!([{"kind":"hit","rva":42,"count":0}]))] {
        let mut bad = exclude.clone();
        bad[field] = value;
        fs::write(x,bad.to_string()).expect("invalid exclusion");
        let cli = eval_elf::invoke(&["trace-diff","--include",a,"--exclude",x]);
        assert!(!cli.status.success() && cli.stdout.is_empty(), "{field}: {cli:?}");
        mcp.tool("trace_diff",json!({"include":[doc],"exclude":[bad]}),true);
    }
    mcp.finish();
}

#[test]
fn trace_diff_rejects_a_report_over_the_transport_budget() {
    let hits: Vec<_> = (0..2200).map(|pc| json!({"kind":"hit","rva":pc,"count":1})).collect();
    let trace = json!({"trace_version":2,"image_sha1":"a".repeat(40),"module_base":0,"arch":"x86","records":hits});
    let mut client = Client::start(&[]);
    let error = client.tool("trace_diff", json!({"include":[trace],"format":"json"}), true);
    assert_eq!(error["truncated"], false);
    assert_eq!(error["output"], "trace-diff aggregate output budget exceeded");
    client.finish();
}

#[test]
fn folded_machine_calls_do_not_change_trace_keys_or_pass_a_false_threshold() {
    let dir = TempDir::new();
    let (index, trace, excluded) = (dir.join("index"), dir.join("trace"), dir.join("excluded"));
    let sha = "e".repeat(40);
    let owner = Pc(0,0x100);
    let pc = Pc(0,0x108);
    let target = Pc(0,0x200);
    let site = ir_index::IndirectRecord { source:Some(pc),block:Some(0),kind:ir_index::SiteKind::ComputedCall,
        origin:ir_index::SiteOrigin::Constant,completeness:ir_index::Completeness::Exhaustive,
        location:None,reason:None,targets:vec![target],
        evidence:ir_index::IndirectEvidence { derivation:Some(ir_index::TargetDerivation::FoldedCall),..Default::default() } };
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha,"x86","sysv",
        ir_index::ImagePlacement::Elf64 { mode:ir_index::ElfPlacement::PositionIndependent,load_base:0,
            relro:ir_index::RelroModel::NotAssumed,pltgot:ir_index::PltGotModel::BoundPltMutableResolverSlots }), ..Default::default() },
        functions: vec![FunctionSummary { entry:owner,name:"owner".into(),blocks:2,ops:3,
            calls:vec![ir_index::CallEdge { source:pc,target,kind:ir_index::EdgeKind::Direct,reads:None,location:None,args:vec![] }],
            call_facts:ir_index::trace::CallFacts { direct:vec![(0,target,Some(pc))],..Default::default() },
            indirect_sites:Some(vec![site.clone(),ir_index::IndirectRecord { source:None,block:Some(1),evidence:Default::default(),..site }]),
            transitive_globals:ir_index::GlobalFootprint::unknown(),..Default::default() },
            FunctionSummary { entry:target,name:"callee".into(),blocks:1,ops:1,..Default::default() }], ..Default::default() };
    archive.write(File::create(&index).expect("index")).expect("folded index");
    let sample = json!({"kind":"call_sample","site_rva":pc.1,"callee_rva":target.1,"regs":{"rdi":42}});
    let sample_only = json!({"trace_version":2,"arch":"x86","image_sha1":sha,"module_base":0,"records":[sample]});
    let mut capture = sample_only.clone();
    capture["records"].as_array_mut().expect("observations").push(json!({"kind":"edge","src_rva":pc.1,"dst_rva":target.1,
        "edge_kind":"indirect_call","owner_rva":owner.1,"count":1}));
    fs::write(&trace,capture.to_string()).expect("capture");
    fs::write(&excluded,sample_only.to_string()).expect("exclusion");
    let (index,trace,excluded) = (path_text(&index),path_text(&trace),path_text(&excluded));
    let mut mcp = Client::start(&["--index",index]);
    let plain: Value = serde_json::from_str(&cli_output(&["trace-diff","--include",trace,"--format","json"])).expect("plain");
    for (min, subtract) in [(1,false),(2,false),(1,true)] {
        let n = min.to_string();
        let mut args = vec!["trace-diff","--index",index,"--include",trace,"--format","json","--min-hits",&n];
        let mut params = json!({"include":[capture],"format":"json","min_hits":min});
        if subtract { args.extend(["--exclude",excluded]); params["exclude"] = json!([sample_only]); }
        let cli = cli_output(&args);
        assert_tool_bytes(&mcp.tool("trace_diff",params,false), &cli);
        let report: Value = serde_json::from_str(&cli).expect("folded");
        if min == 1 && !subtract {
            assert_eq!(report["indirect_edges"], plain["indirect_edges"]);
            assert_eq!(report["indirect_edges"][0]["hits"],1);
            assert_eq!(report["functions"][0]["static"]["call_sites"],2);
            assert_eq!(report["functions"][0]["static"]["unsourced_call_sites"],1);
            assert_eq!(report["functions"][1]["hits"],1);
        } else {
            assert_eq!(report["call_samples"],json!([]));
            assert_eq!(report["indirect_edges"].as_array().expect("typed calls").len(),usize::from(subtract));
            assert!(!report["functions"].as_array().expect("functions").iter().any(|f| f["pc"] == target.1));
        }
    }
    capture["records"][1]["edge_kind"] = json!("direct_call");
    fs::write(trace,capture.to_string()).expect("explicit direct call");
    let cli = cli_output(&["trace-diff","--index",index,"--include",excluded,"--exclude",trace,"--format","json"]);
    assert_tool_bytes(&mcp.tool("trace_diff",json!({"include":[sample_only],"exclude":[capture],"format":"json"}),false), &cli);
    let diff: Value = serde_json::from_str(&cli).expect("sample minus direct");
    for key in ["functions","indirect_edges","call_samples"] { assert_eq!(diff[key],json!([])); }
    mcp.finish();
}

#[test]
fn trace_feedback_is_presentation_only_and_identical_in_mcp() {
    use ir_index::{Completeness, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (index, trace, snap) = (dir.join("index"), dir.join("trace"), dir.join("snapshot"));
    let sha = "c".repeat(40);
    let pc = |rva: u64| Pc(0, 0x5000 + rva);
    let mut sites = Vec::new();
    let mut records = vec![json!({"kind":"hit","rva":0,"count":7})];
    for (offset, completeness) in [(16,Completeness::Corroborated),(32,Completeness::Open),(48,Completeness::Exhaustive)] {
        let mut site = IndirectRecord { block: None, source: Some(pc(offset)), kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field, completeness, location: None, reason: None,
            targets: if completeness == Completeness::Open { vec![] } else { vec![pc(256)] }, evidence: Default::default() };
        if offset == 16 { site.evidence.conditions.stack_frame = true; }
        sites.push(site);
        records.push(json!({"kind":"edge","src_rva":offset,"dst_rva":if offset == 48 { 272 } else { 256 },
            "edge_kind":"indirect_call","owner_rva":0,"count":1}));
    }
    records.push(json!({"kind":"edge","src_rva":48,"dst_rva":280,"edge_kind":"indirect_call","count":1}));
    let loss = ir_index::FlowLoss { source:Some(pc(32)),block:None,kind:SiteKind::ComputedCall,
        blocker:ir_analysis::codeptr::flow::Blocker::UnknownAddressStore,owner:pc(0),at_block:Some(0),instruction:Some(0),
        receiver:None,field:None,publications:0,coordinate:None,callee:None,store:Some(pc(8)),stack_interval:None,budget:None };
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "x86", "sysv",
        ir_index::ImagePlacement::Elf64 { mode:ir_index::ElfPlacement::PositionIndependent,load_base:0x5000,
            relro:ir_index::RelroModel::NotAssumed,pltgot:ir_index::PltGotModel::BoundPltMutableResolverSlots }), ..Default::default() },
        functions: vec![FunctionSummary { entry:pc(0),name:"owner".into(),blocks:1,ops:3,indirect_sites:Some(sites),
            calls:vec![ir_index::CallEdge { source:pc(16),target:pc(256),kind:ir_index::EdgeKind::IndirectField,
                args:vec![],location:None,reads:None }],
            flow_losses:vec![loss],
            transitive_globals:ir_index::GlobalFootprint::unknown(),..Default::default() },
            FunctionSummary { entry:pc(128),name:"supplement_only".into(),blocks:1,ops:1,..Default::default() },
            FunctionSummary { entry:pc(256),name:"method".into(),blocks:1,ops:2,inputs:vec![7],method_slots:vec![(0x6000,0)],
                param_fields:vec![ir_index::ParamField { site:(0,0),register:7,offset:8,width:32,write:false,
                    arithmetic:Default::default(),source:Some(pc(260)),type_hint:Some(ir_index::FieldType::Ptr),
                    guarded:false,guards:vec![] }, ir_index::ParamField { site:(0,1),register:7,offset:16,width:32,write:true,
                    arithmetic:Default::default(),source:Some(pc(264)),type_hint:None,guarded:false,guards:vec![] }],
                field_deps:vec![ir_index::FieldDep { write:ir_index::FieldRef::Parameter(1),read:Some(ir_index::FieldRef::Parameter(0)),
                    effect:ir_index::Mutation::AffineDec,amount:2 }], ..Default::default() }], ..Default::default() };
    archive.write(File::create(&index).expect("archive")).expect("write fixture");
    let original = fs::read(&index).expect("original");
    records.push(json!({"kind":"hit","rva":260,"count":9}));
    for base in [0x8000,0x9000] {
        records.push(json!({"kind":"vptr_sample","site_rva":16,"receiver_addr":base,"vptr_rva":4096,"vptr_offset":0}));
        records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":base+8,"max_addr":base+11,"write":base==0x9000}));
    }
    records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":32768,"max_addr":32784,"stride":16,"write":false}));
    let capture = json!({"trace_version":2,"arch":"x86_64","image_sha1":sha,"module_base":65536,"truncated":true,"records":records});
    fs::write(&trace,capture.to_string()).expect("capture");
    let snapshot = json!({"trace_version":2,"image_sha1":sha,"module_base":65536,"truncated":true,"records":[
        {"kind":"snapshot","entry_rva":128,"id":"s","regs":{},"memory":[
            {"addr":"0x8008","bytes_hex":"1122","writable":true},{"addr":"0x800a","bytes_hex":"3344","writable":false},
            {"addr":"0x9008","bytes_hex":"aabbccdd","writable":true}]}]});
    fs::write(&snap,snapshot.to_string()).expect("snapshot");
    let (index,trace,snap) = (path_text(&index),path_text(&trace),path_text(&snap));
    let mut mcp = Client::start(&["--index",index,"--trace",trace,"--snapshot",snap]);
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","supplement_only","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("coverage")["candidates"],json!([]));
    assert_tool_bytes(&mcp.tool("query_touches",json!({"landmarks":["supplement_only"],"hops":0,"format":"json"}),false), &touches);
    let diff = cli_output(&["trace-diff","--index",index,"--include",trace,"--format","json"]);
    assert_tool_bytes(&mcp.tool("trace_diff",json!({"include":[capture],"format":"json"}),false), &diff);
    let diff: Value = serde_json::from_str(&diff).expect("diff");
    assert_eq!(diff["functions"][0]["pc"],0x5000);
    let facts = &diff["functions"][0]["static"];
    assert_eq!(facts["name"],"owner");
    assert_eq!(facts["indirect_sites"],3);
    assert_eq!(facts["call_sites"],3);
    let dep = &diff["functions"][1]["static"]["field_deps"][0];
    assert_eq!(dep["effect"],"AffineDec");
    assert_eq!(dep["amount"],2);
    assert_eq!(dep["may_wrap"],true);
    assert_eq!(dep["read"]["offset"],8);
    assert_eq!(dep["write"]["offset"],16);
    assert_eq!(dep["write_site"],json!([[0,1],32,pc(264)]));
    for field in ["direct_globals","transitive_globals","callback_stores","writer_accounting","field_writers"] { assert!(!facts[field].is_null()); }
    for (field, bad) in [("arch",json!("gba")),("image_sha1",json!("e".repeat(40)))] {
        let mut wrong = capture.clone();
        wrong[field] = bad;
        mcp.tool("trace_diff",json!({"include":[wrong]}),true);
        let invalid = dir.join("wrong.trace");
        fs::write(&invalid,wrong.to_string()).expect("wrong image");
        let file = path_text(&invalid);
        for cmd in [vec!["why","--indirect-site","--index",index,"--site","0x5010","--trace",file,"--verify"],
            vec!["query",index,"--layout","method","--trace",file],vec!["trace-diff","--include",file,"--index",index]] {
            let r = eval_elf::invoke(&cmd);
            assert!(!r.status.success() && r.stdout.is_empty(),"{field}: {r:?}");
        }
    }
    for format in ["text","json"] {
        for (site,kind) in [("0x5010","CorroboratedWithPremise"),("0x5020","BlockedBy"),("0x5030","StaticConflict")] {
            let cli = cli_output(&["why","--indirect-site","--index",index,"--site",site,"--trace",trace,"--verify","--format",format]);
            assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":site,"verify":true,"format":format}),false), &cli);
            assert!(cli.contains(kind),"{cli}");
            if format == "text" { assert!(cli.contains("trace_truncated: true"),"{cli}"); continue; }
            let row = &serde_json::from_str::<Value>(&cli).expect("why")["observations"][0];
            assert_eq!(row["trace_truncated"],true);
            let verdicts = &row["verification"]["verdicts"];
            assert_eq!(verdicts[0]["kind"],kind);
            match site {
                "0x5010" => {
                    assert_eq!(verdicts[0]["premise"],json!({"stack_frame":true}));
                    assert_eq!(row["site"]["completeness"],"corroborated");
                    assert_eq!(verdicts[1]["kind"],"BlockedBy");
                }
                "0x5020" => {
                    assert_eq!(verdicts[0]["blocker"],"unknown_address_store");
                    assert_eq!(verdicts[0]["pc"],json!(pc(8)));
                    assert_eq!(row["site"]["completeness"],"open");
                }
                _ => {
                    assert_eq!(verdicts[0]["target"],json!(pc(272)));
                    assert_eq!(verdicts[1]["kind"],"BlockedBy");
                    assert_eq!(verdicts[1]["blocker"],"unwitnessed_owner");
                }
            }
        }
        let cli = cli_output(&["query",index,"--layout","method","--trace",trace,"--snapshot",snap,"--format",format]);
        assert_tool_bytes(&mcp.tool("query_layout",json!({"selector":"method","format":format}),false), &cli);
        assert!(cli.contains("observed-runtime") && cli.contains("11223344") && cli.contains("aabbccdd"),"{cli}");
        if format == "json" {
            let mut report = serde_json::from_str::<Value>(&cli).expect("layout");
            assert_eq!(report["runtime"]["truncated"],true);
            let mut field = report["fields"][0].take();
            let live = field.as_object_mut().expect("field").remove("runtime").expect("runtime");
            assert_eq!(live["provenance"],"observed-runtime");
            assert_eq!(live["hits"],9);
            assert_eq!(live["instances"],2);
            assert_eq!(live["read_ranges"],1);
            assert_eq!(live["write_ranges"],1);
            let unchanged = cli_output(&["query",index,"--layout","method","--format","json"]);
            assert_eq!(field,serde_json::from_str::<Value>(&unchanged).expect("static")["fields"][0]);
            let complete = dir.join("complete.trace");
            let mut primary = capture.clone();
            primary["truncated"] = json!(false);
            fs::write(&complete,primary.to_string()).expect("complete capture");
            let primary = path_text(&complete);
            let supplemental = cli_output(&["query",index,"--layout","method","--trace",primary,"--snapshot",snap,"--format","json"]);
            assert_eq!(serde_json::from_str::<Value>(&supplemental).expect("layout")["runtime"]["truncated"],true);
            let verification = cli_output(&["why","--indirect-site","--index",index,"--site","0x5010",
                "--trace",primary,"--verify","--format","json"]);
            assert_eq!(serde_json::from_str::<Value>(&verification).expect("why")["observations"][0]["trace_truncated"],false);
        }
    }
    for (name,args) in [("query_layout",json!({"selector":"method","snapshot":snap})),
        ("explain_why",json!({"kind":"indirect_site","site":"0x5010","verify":true,"trace":trace}))] {
        assert_eq!(mcp.request("tools/call",json!({"name":name,"arguments":args}))["error"]["code"],-32602);
    }
    mcp.finish();
    assert_eq!(fs::read(index).expect("after"),original);
    for key in ["module_base","image_sha1","arch","bytes_hex"] {
        let mut bad = snapshot.clone();
        match key {
            "bytes_hex" => bad["records"][0]["memory"][1][key] = json!("ab1"),
            "module_base" => bad[key] = json!(0),
            "image_sha1" => bad[key] = json!("d".repeat(40)),
            _ => bad[key] = json!("mips"),
        }
        fs::write(snap,bad.to_string()).expect("bad snapshot");
        assert!(!eval_elf::invoke(&["query",index,"--layout","method","--trace",trace,"--snapshot",snap]).status.success());
    }
}

#[test]
fn v2_premise_discrepancies_are_identical_through_the_sandbox() {
    use ir_index::{CallEdge, CallSiteArg, CallArgValue, Completeness, DispatchSlot, EdgeKind, FieldWriter, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (index, trace) = (dir.join("dispatch.index"), dir.join("dispatch.json"));
    let sha = "a".repeat(40);
    let pc = |addr| Pc(0, addr);
    let mut sites: Vec<_> = [Completeness::Corroborated, Completeness::Exhaustive].into_iter().enumerate().map(|(i, completeness)| {
        let mut site = IndirectRecord { block: None, source: Some(pc(0x1010 + i as u64 * 4)), kind: SiteKind::ComputedCall,
            origin: SiteOrigin::TableRun, completeness, location: None, reason: None, targets: vec![pc(0x1100), pc(0x1104)], evidence: Default::default() };
        site.evidence.slot = Some(DispatchSlot { offset: 4, vptr: Some(8) });
        site.evidence.installation_witnesses_coalesced = completeness == Completeness::Corroborated;
        site.evidence.writers.push(FieldWriter { function: pc(0x1000), source: Some(pc(0x1004)), block: 0, instruction: 0,
            target: pc(0x1100), base: 0x2004, stride: 0, count: Some(1), parameter: None, conditions: Default::default() });
        site
    }).collect();
    sites.push(IndirectRecord { block:None,source:Some(pc(0x1020)),kind:SiteKind::TrampolineCall,
        origin:SiteOrigin::Constant, completeness:Completeness::Exhaustive, location:None, reason:None,
        targets:vec![Pc(1,0x1140)],evidence:Default::default() });
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "gba", arch_gba::AAPCS.name,
        ir_index::ImagePlacement::Cartridge { load_base: 0x1000 }), ..Default::default() },
        functions: vec![FunctionSummary { entry: pc(0x1000), name: "owner".into(), blocks: 1, ops: 4,
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            calls: vec![CallEdge { source: pc(0x1010), target: pc(0x1104), kind: EdgeKind::IndirectTableRun,
                location: None, reads: None, args: vec![] },
                CallEdge { source: pc(0x1014), target: pc(0x1104), kind: EdgeKind::StaticCall,
                    location: None, reads: None, args: vec![] },
                CallEdge { source: pc(0x1020), target: pc(0x1100), kind: EdgeKind::Direct, location: None, reads: None,
                args: vec![CallSiteArg { register: 1, value: CallArgValue::Const { v: 42 } }] }],
            indirect_sites: Some(sites), ..Default::default() },
            FunctionSummary { entry: pc(0x1100), name: "callee".into(), blocks: 1, ops: 1, inputs: vec![1],
                method_slots: vec![(0x4000,1)], ..Default::default() }],
        ..Default::default() };
    archive.write(File::create(&index).expect("archive")).expect("index");
    let (index, trace) = (path_text(&index), path_text(&trace));
    for bad in [false, true] {
        let mut records = vec![json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":if bad { 41 } else { 42 }}})];
        for site in [16,20] {
            records.extend([json!({"kind":"vptr_sample","site_rva":site,"receiver_addr":"0x9000","vptr_rva":4096,"vptr_offset":8}),
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":4096,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                // A retained local method slot, without a displayed writer.
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":12288,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                // Generic and wrong-displacement probes do not contradict slot 8.
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"vptr_offset":0,"edge_kind":"indirect_call","count":1}),
                // Missing table B in the writer prefix is not an exclusion.
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":8192,"vptr_offset":8,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"call_sample","site_rva":site,"callee_rva":if bad { 264 } else { 256 },"regs":{"r1":7}})]);
        }
        for r in &mut records {
            r["owner_rva"] = json!(0);
            r["owner_context"] = json!(0);
            if r["kind"] == "edge" {
                r["src_context"] = json!(0);
                r["dst_context"] = json!(0);
            } else {
                r["site_context"] = json!(0);
                if r["kind"] == "call_sample" { r["callee_context"] = json!(0); }
            }
        }
        fs::write(trace, json!({"trace_version":2,"image_sha1":sha,"module_base":"0x1000","records":records}).to_string()).expect("trace");
        let mut mcp = Client::start(&["--index",index,"--trace",trace]);
        for site in ["0x1010","0x1014"] {
            let cli = cli_output(&["why","--indirect-site","--index",index,"--site",site,"--trace",trace,"--format","json"]);
            assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":site,"format":"json"}),false), &cli);
            let row = &serde_json::from_str::<Value>(&cli).expect("report")["observations"][0];
            assert_eq!(row["trace_consistency"], if bad { "discrepancy" } else { "newly_witnessed" });
            // The displayed writer at 0x2000 alone does not certify immutable contents.
            assert_eq!(row["discrepancies"].as_array().expect("issues").len(), if !bad { 0 } else if site == "0x1010" { 1 } else { 2 });
            assert_eq!(row["site"]["targets"], json!([pc(0x1100),pc(0x1104)]));
        }
        let cli = eval_elf::invoke(&["trace-audit",index,trace,"--format","json"]);
        assert_eq!(cli.status.code(), Some(i32::from(bad)), "{cli:?}");
        let text = String::from_utf8(cli.stdout).expect("json");
        assert_tool_bytes(&mcp.tool("trace_audit",json!({"format":"json"}),bad), &text);
        let audit: Value = serde_json::from_str(&text).expect("audit");
        assert_eq!(audit["counts"]["discrepancies"], if bad { 4 } else { 0 });
        // Neither receiver probe attests to the load. A disagreeing call
        // sample is an additional open witness on the non-exhaustive site.
        assert_eq!(audit["counts"]["newly_witnessed_open"], 2 + usize::from(bad));
        if bad { assert!(text.contains("vptr disagrees") && text.contains("argument r1=")); }
        mcp.finish();
    }
    let records = [json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"dst_rva":256,"edge_kind":"indirect_call","src_context":0,"dst_context":1,"count":1}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":20,"site_context":0,"callee_rva":257,"regs":{"r1":7}}),
        // The transfer was already loaded when a new table was installed.
        json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"src_context":0,"dst_context":0,"dst_rva":260,"vptr_rva":12288,"vptr_offset":8,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":7}}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":32,"site_context":0,"callee_rva":256,"regs":{"r1":41}}),
        json!({"kind":"call_sample","site_rva":32,"site_context":0,"callee_rva":256,"callee_context":0,"regs":{"r1":7}}),
        json!({"kind":"call_sample","site_rva":20,"site_context":1,"callee_rva":256,"regs":{"r1":7}})];
    fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":records}).to_string()).expect("contexts");
    let run = eval_elf::invoke(&["trace-audit",index,trace,"--format","json"]);
    let report: Value = serde_json::from_slice(&run.stdout).expect("context checks");
    assert_eq!(report["counts"]["discrepancies"],3);
    assert!(report.to_string().contains("argument r1=0x29"));
    assert_eq!(report["counts"]["ambiguous"],1);
    assert_eq!(report["counts"]["unmatched_site"],1);
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("touches")["candidates"].as_array().expect("entries").len(),1);
    fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[records[0]]}).to_string()).expect("thumb");
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("touches")["candidates"],json!([]));
    for (sample,expected) in [
        (json!({"kind":"hit","rva":256,"count":1}), 0),
        (json!({"kind":"hit","rva":256,"context":0,"count":1}), 1),
        (json!({"kind":"snapshot","id":"T","entry_rva":256,"regs":{"t":"0x1"},"memory":[]}), 0),
        (json!({"kind":"snapshot","id":"A","entry_rva":257,"regs":{"t":"0x0"},"memory":[]}), 1),
        (json!({"kind":"mem_range","pc_rva":256,"context":1,"min_addr":4,"max_addr":7,"write":false}), 0),
    ] {
        fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[sample]}).to_string()).expect("mode");
        let result = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
        assert_eq!(serde_json::from_str::<Value>(&result).expect("touches")["candidates"].as_array().expect("entries").len(),expected);
    }
}

#[test]
fn unplaced_index_uses_startup_trace_base_and_does_not_compare_relocated_words() {
    use ir_index::{CallEdge, CallSiteArg, CallArgValue, EdgeKind, RegisterFact};
    let dir = TempDir::new();
    let (index,trace) = (dir.join("raw.index"),dir.join("aslr.json"));
    let sha = "b".repeat(40);
    let mut caller = FunctionSummary { name:"caller".into(),entry:Pc(0,0x5000),blocks:1,ops:4,
        transitive_globals: ir_index::GlobalFootprint::unknown(), ..Default::default() };
    caller.calls.push(CallEdge { source:Pc(0,0x5008),target:Pc(0,0x5100),kind:EdgeKind::Direct,location:None,reads:None,
        args:vec![CallSiteArg { register:arch_x86::SYSV.args[0].0,value:CallArgValue::Const { v:0x5200 } }] });
    caller.indirect_sites = Some(vec![ir_index::IndirectRecord { block:None, source:Some(Pc(0,0x5010)),
        kind:ir_index::SiteKind::ComputedCall, origin:ir_index::SiteOrigin::Field, completeness:ir_index::Completeness::Open,
        location:None, reason:None, targets:vec![], evidence:Default::default() }]);
    let callee = FunctionSummary { name:"callee".into(),entry:Pc(0,0x5100),blocks:1,ops:2, outputs:vec![0],
        returns:vec![RegisterFact { register:0,bits:64,unsigned:(0x5200,0x5200),signed:(0x5200,0x5200),known_zero:0,known_one:0 }], ..Default::default() };
    Index { header:Header { semantic_contract:ir_index::SemanticContract::new(&sha,"x86","sysv",ir_index::ImagePlacement::Unmapped),
        ..Default::default() }, functions:vec![caller,callee], ..Default::default() }.write(File::create(&index).expect("index")).expect("write");
    let (index,trace) = (path_text(&index),path_text(&trace));
    for (base, bad) in [(0x9000,false),(0x5000,true)] {
        fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":base,"records":[
            {"kind":"call_sample","owner_rva":0,"site_rva":8,"callee_rva":256,"regs":{"rdi":"0x9200"}},
            {"kind":"call_sample","site_rva":16,"callee_rva":256,"regs":{"rdi":"0x9200"},"return_reg":"0x9200"}]}).to_string()).expect("trace");
        let cli = eval_elf::invoke(&["trace-audit",index,trace,"--base","0x5000","--format","json"]);
        assert_eq!(cli.status.code(),Some(i32::from(bad)),"{cli:?}");
        let mut mcp = Client::start(&["--index",index,"--trace",trace,"--trace-base","0x5000"]);
        let text = String::from_utf8(cli.stdout).expect("report");
        assert_tool_bytes(&mcp.tool("trace_audit",json!({"format":"json"}),bad),&text);
        assert_eq!(text.contains("argument rdi="),bad);
        assert_eq!(text.contains("return 0x9200"),bad);
        let why = cli_output(&["why","--indirect-site","--index",index,"--trace",trace,"--trace-base","5000","--site","0x5010","--format","json"]);
        assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":"0x5010","format":"json"}),false), &why);
        assert_eq!(why.contains("return 0x9200"),bad);
        let touched = cli_output(&["query",index,"--trace",trace,"--trace-base","0x5000","--touches","callee","--format","json"]);
        assert_tool_bytes(&mcp.tool("query_touches",json!({"landmarks":["callee"],"format":"json"}),false), &touched);
        assert_eq!(mcp.request("tools/call",json!({"name":"trace_audit","arguments":{"trace_base":"0x5000"}}))["error"]["code"],-32602);
        mcp.finish();
    }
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
    let function = archive.functions.iter_mut().find(|f| f.entry == root).expect("indexed body");
    function.indirect_sites = Some(vec![site, unmatched]);
    function.flow_losses.clear();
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
    assert_eq!(exported, report);
    assert_tool_bytes(&export, std::str::from_utf8(&cli.stdout).expect("CLI UTF-8"));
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
    let semantic = &index.header.semantic_contract;
    let metadata = json!({"sha1":semantic.sha1,"isa":semantic.isa,"abi":semantic.abi,"view":semantic.view.as_str(),
        "observed_vptr_stability":false,
        "contracts_sha256":ir_index::display::contracts_sha256(&index.header).expect("contract digest"),
        "contracts_count":index.header.contracts.len()});
    let mut full = metadata.clone();
    full["contracts"] = json!(index.header.contracts);
    assert_ne!(full["contracts"], json!([]));
    let cli_score = binary().args(["scorecard", source]).output().expect("scorecard command");
    assert!(cli_score.status.success());

    let run = |args: &[&str]| {
        let mut client = Client::start(args);
        let initialized = client.initialize("2024-11-05");
        assert_eq!(initialized, full);
        client.send(&json!({"jsonrpc":"2.0", "method":"no/such/notification"}));
        assert_eq!(client.request("ping", json!({}))["result"], json!({}));
        let listed = client.request("tools/list", json!({}));
        let tools = listed["result"]["tools"].as_array().expect("list tools");
        let schema = |name| &tools.iter().find(|t| t["name"] == name).expect("tool listed")["inputSchema"];
        assert!(tools.iter().all(|tool| tool["name"] != "open_index"));
        assert_eq!(schema("find_symbols")["properties"]["json"]["type"], "boolean");
        assert_eq!(schema("find_symbols")["properties"]["include_contracts"]["type"], "boolean");
        assert_eq!(schema("query_function")["properties"]["format"]["enum"], json!(["text", "json"]));
        assert!(schema("query_index")["properties"]["option"]["enum"].as_array().expect("options").contains(&json!("--callers")));

        let stats = client.tool("index_stats", json!({}), false);
        assert!(output(&stats).contains("delegation-truncated functions: 0"));
        assert_tool_bytes(&stats, &cli_output(&["query",source,"--stats"]));
        let combined = cli_output(&["query",source,"--stats","--list-functions","--top-globals","1","--format","json"]);
        let separate = cli_output(&["query",source,"--stats","--top-globals","1","--format","json"]);
        assert_eq!(combined, separate + &cli_output(&["query",source,"--list-functions","--format","json"]));
        for format in ["text", "json"] {
            for n in [None, Some(0), Some(1)] {
                let mut args = vec!["query", source, "--stats", "--format", format];
                let mut params = json!({"format":format});
                if let Some(count) = n {
                    args.extend(["--top-globals", if count == 0 { "0" } else { "1" }]);
                    params["top_globals"] = json!(count);
                }
                let report = client.tool("index_stats", params, false);
                assert_tool_bytes(&report, &cli_output(&args));
                assert_eq!(report["metadata"], full);
                if format == "json" {
                    let parsed: Value = serde_json::from_str(output(&report)).expect("single statistics document");
                    assert_eq!(parsed["functions"], index.functions.len());
                    assert_eq!(parsed["top_globals"].as_array().map(Vec::len), n);
                }
            }
        }
        assert_eq!(stats["metadata"], full);
        let found = client.tool("find_symbols", json!({"pattern":"inspect_fixture", "json":true}), false);
        let expanded = client.tool("find_symbols", json!({"pattern":"inspect_fixture", "json":true,"include_contracts":true}), false);
        assert_eq!(expanded["metadata"], full);
        assert_eq!(output(&expanded), output(&found));
        assert_tool_bytes(&found, &cli_output(&["query",source,"--find","inspect_fixture","--format","json"]));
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
        for result in &results[1..] {
            assert_eq!(result["metadata"], metadata);
            assert_eq!(result["truncated"], false);
            assert_eq!(result["original_bytes"], output(result).len());
        }
        results
    };
    assert_eq!(run(&["--index", source]), run(&["--index", source, "--cache", cache]));
}

#[test]
fn list_functions_matches_cli_and_uses_overlay_names_in_archive_and_qidx() {
    let dir = TempDir::new();
    let (source, cache, notes) = (dir.join("functions.index"), dir.join("functions.qidx"), dir.join("overlay.json"));
    let index = Index { header: Header {
        semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "gba", "aapcs", Default::default()),
        ..Header::default()
    }, functions: [(Pc(0, 0x3000), "last"), (Pc(1, 0x1000), "first"), (Pc(0, 0x2000), "middle")]
        .into_iter().map(|(entry, name)| FunctionSummary { entry, name: name.into(), blocks: 1, ..Default::default() }).collect(),
        ..Index::default()
    };
    index.write(File::create(&source).expect("fixture index")).expect("write index");
    ir_index::WorkspaceSession::write_query_cache(&source, &cache).expect("write cache");
    let mut overlay = ir_index::overlay::Overlay::new(&index.header.semantic_contract.sha1).expect("overlay");
    overlay.functions.insert("0x1000/ctx1".into(), ir_index::overlay::FunctionNote {
        name: Some("renamed".into()), ..Default::default()
    });
    overlay.write_atomic(&notes).expect("write overlay");
    let (source, cache, notes) = (path_text(&source), path_text(&cache), path_text(&notes));
    for cache_args in [&[][..], &["--cache", cache][..]] {
        let mut mcp = Client::start(&[&["--index", source, "--overlay", notes][..], cache_args].concat());
        for format in ["text", "json"] {
            let tables = cli_output(&["query", source, "--overlay", notes, "--indirect-tables", "DISPCNT", "--format", format]);
            let query = mcp.tool("query_index", json!({"option":"--indirect-tables","arg":"DISPCNT","format":format}), false);
            assert_tool_bytes(&query, &tables);
            let cli = cli_output(&[&["query", source, "--overlay", notes, "--list-functions", "--format", format][..], cache_args].concat());
            let body = mcp.tool("query_index", json!({"option":"--list-functions","format":format}), false);
            assert_tool_bytes(&body, &cli);
            if format == "json" {
                let rows: Vec<Value> = serde_json::from_str(&cli).expect("list JSON");
                assert_eq!(rows.iter().map(|r| r["name"].as_str().expect("display name")).collect::<Vec<_>>(),
                    ["renamed", "middle", "last"]);
                assert_eq!(rows[0]["entry"], json!([1, 0x1000]));
                assert_eq!(rows[0]["indexed_name"], "first");
            } else {
                assert!(cli.contains("renamed@0x1000/ctx1 [overlay:analyst] (first@0x1000/ctx1)"), "{cli}");
            }
        }
        mcp.finish();
    }
}

#[test]
fn open_breakdown_by_loss_and_why_separate_native_returns_without_image_bytes() {
    let dir = TempDir::new();
    let (elf, source, cache) = (dir.join("transfer.elf"), dir.join("transfer.index"), dir.join("transfer.qidx"));
    let mut bytes = eval_elf::image();
    // Publish SP and store through an unplaced pointer before a native return.
    // The other indirect jump never uses a native return encoding.
    bytes[0x1150..0x1156].copy_from_slice(&[0x48, 0x89, 0x27, 0x89, 0x06, 0xc3]);
    bytes[0x1180..0x1182].copy_from_slice(&[0xff, 0xe0]);
    fs::write(&elf, bytes).expect("ELF");
    eval_elf::build_index(path_text(&elf), path_text(&source));
    fs::remove_file(elf).expect("discard image");
    ir_index::WorkspaceSession::write_query_cache(&source, &cache).expect("cache");
    let (source, cache) = (path_text(&source), path_text(&cache));
    let mut archive = Client::start(&["--index", source]);
    let mut cached = Client::start(&["--index", source, "--cache", cache]);
    for format in ["text", "json"] {
        for (flags, mut args) in [(&["--limit", "0"][..], json!({"witness_limit":0})),
            (&["--limit", "1"][..], json!({"witness_limit":1})), (&["--all-witnesses"][..], json!({"all_witnesses":true}))] {
            let mut query = vec!["query", source, "--open-breakdown", "--by-loss", "--format", format];
            query.extend(flags);
            let cli = cli_output(&query);
            query.extend(["--cache", cache]);
            assert_eq!(cli, cli_output(&query));
            args["by_loss"] = json!(true);
            args["format"] = json!(format);
            for mcp in [&mut archive, &mut cached] {
                assert_tool_bytes(&mcp.tool("open_breakdown", args.clone(), false), &cli);
                let mut generic = args.clone();
                generic["option"] = json!("--open-breakdown");
                assert_tool_bytes(&mcp.tool("query_index", generic, false), &cli);
            }
            assert!(cli.contains("native_return_encoding") && cli.contains("indirect_jump"), "{cli}");
            assert!(cli.contains("return_rejection") && cli.contains("pointer_store_before_load"), "{cli}");
            if format == "json" {
                let report: Value = serde_json::from_str(&cli).expect("loss groups");
                let groups = report["groups"].as_array().expect("groups");
                assert_eq!(groups.iter().map(|g| g["count"].as_u64().expect("count")).sum::<u64>(), report["open_sites"]);
                for g in groups {
                    let examples = g["examples"].as_array().expect("examples");
                    if let Some(cap) = args["witness_limit"].as_u64() { assert!(examples.len() <= cap as usize); }
                    if g["blocker"] == "budget_exhausted" { assert!(g["budget"].is_string()); }
                    else { assert!(g.get("budget").is_none()); }
                }
                if args["all_witnesses"] == true {
                    for (shape, pc) in [("native_return_encoding", 0x401155), ("indirect_jump", 0x401180)] {
                        assert!(groups.iter().any(|g| g["transfer_shape"] == shape && g["examples"].as_array().expect("examples").iter()
                            .any(|w| w["site_pc"] == json!([0, pc]))), "{cli}");
                    }
                }
            }
        }
        let full = cli_output(&["query", source, "--open-breakdown", "--by-loss", "--all-witnesses", "--format", format]);
        let mut limited = Client::start(&["--index", source, "--max-output-bytes", "32"]);
        for tool in ["open_breakdown", "query_index"] {
            let mut args = json!({"format":format, "by_loss":true, "all_witnesses":true});
            if tool == "query_index" { args["option"] = json!("--open-breakdown"); }
            let response = limited.tool(tool, args, false);
            assert_eq!(response["truncated"], true);
            assert_eq!(response["original_bytes"], full.len());
            assert_eq!(output(&response), &full[..32]);
        }
        limited.finish();
        let cli = cli_output(&["why", source, "--site", "0x401155", "--format", format]);
        assert!(cli.contains("return-reject pointer_store_before_load") && cli.contains("seed=pointer_store") && cli.contains("pc=0x401150"), "{cli}");
        assert_tool_bytes(&cached.tool("explain_why", json!({"kind":"indirect_site","site":"0x401155","format":format}), false), &cli);
        let jump = cli_output(&["why", source, "--site", "0x401180", "--format", format]);
        assert_tool_bytes(&archive.tool("explain_why", json!({"kind":"indirect_site","site":"0x401180","format":format}), false), &jump);
        assert!(jump.contains("Establish the receiver") && !jump.contains("native_return_encoding"), "{jump}");
        assert!(!cli.contains("Establish the receiver") && cli.contains("link register"), "{cli}");
        if format == "text" {
            assert!(cli.contains("kind=native_return_encoding") && cli.contains("Required: Prove the return frame"), "{cli}");
        } else {
            let why: Value = serde_json::from_str(&cli).expect("why JSON");
            assert_eq!(why["observations"][0]["site"]["kind"], "indirect_jump");
            assert_eq!(why["observations"][0]["frontier"]["source"], json!([0, 0x401155]));
        }
    }
    archive.finish();
    cached.finish();
}

#[test]
fn open_breakdown_matches_cli_scorecard_and_mcp_in_archive_and_qidx() {
    use ir_index::{Completeness, IndirectRecord, SiteKind, SiteOrigin};

    let dir = TempDir::new();
    let (source, cache) = (dir.join("sites.index"), dir.join("sites.qidx"));
    let entry = Pc(0, 0x1000);
    let index = Index { header: Header {
        semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "x86", "sysv", Default::default()),
        ..Header::default()
    }, functions: vec![FunctionSummary { entry, name: "dispatcher".into(), blocks: 6,
        transitive_globals: ir_index::GlobalFootprint::unknown(),
        indirect_sites: Some((0..6).map(|block| IndirectRecord { block: Some(block),
            source: Some(Pc(0, entry.1 + 4 * u64::from(block))), kind: SiteKind::IndirectJump,
            origin: SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
            reason: Some(IndirectReason::ResidualIndirectJump), targets: Vec::new(), evidence: Default::default() }).collect()),
        ..Default::default()
    }], ..Index::default() };
    index.write(File::create(&source).expect("fixture index")).expect("write index");
    ir_index::WorkspaceSession::write_query_cache(&source, &cache).expect("write cache");
    let (source, cache) = (path_text(&source), path_text(&cache));
    let score: Value = serde_json::from_str(&cli_output(&["scorecard", source])).expect("score JSON");
    let mut mcp_archive = Client::start(&["--index", source]);
    let mut mcp_cache = Client::start(&["--index", source, "--cache", cache]);
    for format in ["text", "json"] {
        for (flags, control, examples) in [
            (&[][..], json!({}), 5),
            (&["--witness-limit", "0"][..], json!({"witness_limit":0}), 0),
            (&["--all-witnesses"][..], json!({"all_witnesses":true}), 6),
        ] {
            let mut args = vec!["query", source, "--open-breakdown", "--format", format];
            args.extend_from_slice(flags);
            let cli = cli_output(&args);
            args.extend(["--cache", cache]);
            assert_eq!(cli, cli_output(&args));
            let mut direct = control;
            direct["format"] = json!(format);
            let mut general = direct.clone();
            general["option"] = json!("--open-breakdown");
            for mcp in [&mut mcp_archive, &mut mcp_cache] {
                let tool = mcp.tool("open_breakdown", direct.clone(), false);
                assert_tool_bytes(&tool, &cli);
                assert_eq!(tool, mcp.tool("query_index", general.clone(), false));
            }
            if format == "json" {
                let breakdown: Value = serde_json::from_str(&cli).expect("breakdown JSON");
                assert_eq!(breakdown["open_sites"], score["totals"]["open_indirect"]);
                let buckets = breakdown["buckets"].as_array().expect("buckets");
                assert_eq!(buckets.iter().map(|b| b["count"].as_u64().expect("count")).sum::<u64>(), 6);
                let selected = buckets[6]["examples"].as_array().expect("opaque examples");
                assert_eq!(selected.len(), examples);
                if examples != 0 { assert_eq!(selected[0]["site_pc"], json!([0, 0x1000])); }
            } else {
                assert!(cli.contains("opaque_external_or_non_vtable: 6 (100.00%)\n"), "{cli}");
                assert_eq!(cli.contains("dispatcher site=0x1000/ctx0"), examples != 0, "{cli}");
                assert_eq!(cli.contains("dispatcher site=0x1014/ctx0"), examples == 6, "{cli}");
            }
        }
    }
    for (name, arguments) in [
        ("open_breakdown", json!({"witness_limit":0,"all_witnesses":true})),
        ("query_index", json!({"option":"--open-breakdown","witness_limit":0,"all_witnesses":true})),
    ] {
        let error = mcp_archive.request("tools/call", json!({"name":name,"arguments":arguments}));
        assert_eq!(error["error"]["code"], -32602);
        assert!(error["error"]["message"].as_str().expect("message").contains("mutually exclusive"), "{error}");
    }
    let unsupported = mcp_archive.tool("query_index", json!({"option":"--list-functions","witness_limit":0}), true);
    assert!(output(&unsupported).contains("does not accept a witness limit"), "{unsupported}");
    mcp_archive.finish();
    mcp_cache.finish();
}

fn symbol_index(path: &Path, image: char, names: &[&str]) -> Header {
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(&image.to_string().repeat(40), "x86", "sysv", Default::default()),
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
fn scorecard_uses_the_archive_bound_at_startup() {
    let dir = TempDir::new();
    let archive = dir.join("source.index");
    let cache = dir.join("source.qidx");
    let replacement = dir.join("replacement.index");
    let header = symbol_index(&archive, 'a', &["original"]);
    symbol_index(&replacement, 'b', &["replacement", "extra"]);
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("build QIDX v6 cache");

    let mut archival = Client::start(&["--index", path_text(&archive)]);
    let mut seekable = Client::start(&["--index", path_text(&archive), "--cache", path_text(&cache)]);
    archival.initialize("2025-11-25");
    seekable.initialize("2025-11-25");
    fs::rename(&replacement, &archive).expect("replace archive path");
    for mut client in [archival, seekable] {
        let body = client.tool("index_scorecard", json!({}), false);
        let score: Value = serde_json::from_str(output(&body)).expect("scorecard JSON");
        assert_eq!(body["metadata"]["sha1"], header.semantic_contract.sha1);
        assert_eq!(score["index"]["sha1"], header.semantic_contract.sha1);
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
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("build QIDX v6 cache");
    let mut client = Client::start(&["--index", path_text(&archive), "--cache", path_text(&cache)]);
    client.initialize("2025-11-25");
    symbol_index(&archive, 'b', &["changed in place"]);
    let failed = client.tool("index_scorecard", json!({}), true);
    assert_eq!(failed["metadata"]["sha1"], header.semantic_contract.sha1);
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
fn eval_function_accepts_only_bounded_inline_guest_bytes() {
    let dir = TempDir::new();
    let rom = dir.join("seed.gba");
    let rom = path_text(&rom);
    let mut gba = vec![0; 0x100];
    gba.extend([0x08,0x68,0x01,0x30,0x08,0x60,0x70,0x47]); // ldr r0,[r1]; adds r0,#1; str r0,[r1]; bx lr
    fs::write(rom, gba).expect("seeded cartridge");
    let mut client = Client::start(&["--real", rom]);
    let entry = "0x08000101";
    let args = ["eval","--real",rom,"--entry",entry,"--format","json","--reg","r1=0x02000000","--inspect-mem","r1:4"];
    let cli = cli_output(&[&args[..], &["--mem","02000000=29000000"]].concat());
    let request = |memory: Value| json!({"entry":entry,"regs":{"r1":"0x02000000"},"inspect_mem":["r1:4"],"memory":memory});
    let body = client.tool("eval_function", request(json!(["02000000=29000000"])), false);
    assert_tool_bytes(&body, &cli);
    let parsed: Value = serde_json::from_str(output(&body)).expect("seeded eval");
    assert_eq!(parsed["final_regs"]["r0"], "0x2a");
    assert_eq!(parsed["inspected_memory"][0]["preview"]["hex"], "2a000000");
    let invalid_memory = |client: &mut Client, regions, reason| {
        let response = client.request("tools/call", json!({"name":"eval_function","arguments":request(regions)}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
        assert!(response["error"]["message"].as_str().is_some_and(|message| message.contains(reason)), "{response}");
    };
    for (regions, reason) in [
        (json!(["file.bin"]), "ADDR=HEX"), (json!(["1000="]), "nonempty"),
        (json!(["0x+10=ff"]), "hexadecimal guest address"), (json!(["1000=aa1"]), "byte pairs"),
        (json!(["1000=zz"]), "byte pairs"),
    ] {
        invalid_memory(&mut client, regions, reason);
    }
    for (regions, reason) in [
        (json!(["08000100=aa"]), "executable code"),
        (json!(["1000=aa","1000=aa"]), "overlapping"), (json!(["1000=aabb","0x1001=ff"]), "overlapping"),
    ] {
        let failure = client.tool("eval_function", request(regions), true);
        assert!(output(&failure).contains(reason), "{failure}");
    }
    for regions in [json!(null), json!({"path":rom}), json!([{"path":rom}]), json!(vec!["1000=aa";257])] {
        let response = client.request("tools/call", json!({"name":"eval_function","arguments":request(regions)}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    let oversized = format!("02000000={}", "zz".repeat(1 << 19));
    client.send(&json!({"jsonrpc":"2.0","id":123,"method":"tools/call","params":{
        "name":"eval_function","arguments":request(json!([oversized]))}}));
    let failure = client.receive();
    assert_eq!(failure["error"]["code"], -32700, "{failure}");
    assert!(failure["id"].is_null());
    let full = format!("02000000={}", "00".repeat(1 << 20));
    invalid_memory(&mut client, json!([full, "03000000=00"]), "1 MiB");
    let body = client.tool("eval_function", request(json!([full])), false);
    let parsed: Value = serde_json::from_str(output(&body)).expect("maximum mapping");
    assert_eq!(parsed["inputs"]["memory"][0]["size"], 1 << 20);
    assert_eq!(parsed["final_regs"]["r0"], "0x1");
    client.finish();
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

    // The backing file was intentionally replaced. Run the CLI against an
    // independent byte-identical copy, to preserve the bound-image assertion.
    let cli_elf = dir.join("evaluate-original.elf");
    fs::write(&cli_elf, eval_elf::image()).expect("original CLI image");
    let cli = cli_output(&["eval","--elf",path_text(&cli_elf),"--index",index_path,"--eval-call-sites","decrypt",
        "--max-sites","2","--format","json"]);
    let batch_output = client.tool("eval_call_sites", batch.clone(), false);
    assert_tool_bytes(&batch_output, &cli);
    let run: Value = serde_json::from_str(output(&batch_output)).expect("batch JSON");
    assert_eq!(run["image_sha1"], response["image_sha1"]);
    assert_eq!(run["summary"]["returned"], 2);
    assert_eq!(run["summary"]["omitted"], 1);
    assert_eq!(run["call_sites"][1]["call_pc"], json!([0, 0x401057]));
    assert_eq!(run["call_sites"][0]["preview"]["utf8"], "Alpha");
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
        entry_mode_unknown: false,
        claim: json!({"unknown_call":false,"must_return":true}), status: HypothesisStatus::DeclaredContract,
        provenance: OverlayProvenance::Analyst, notes: None,
    });
    overlay.write_atomic(&hypotheses).expect("publish hypotheses");
    assert_eq!(plain, run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive,
        "--format", "pseudo", "--pseudo-strict", "--overlay", path_text(&hypotheses)]));
}

#[test]
fn elf_text_aliases_select_the_same_body_live_and_in_both_query_sessions() {
    let dir = TempDir::new();
    let (elf, archive, cache) = (dir.join("alias.elf"), dir.join("alias.index"), dir.join("alias.qidx"));
    let (elf, archive, cache) = (path_text(&elf), path_text(&archive), path_text(&cache));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    let alias = "load_frame_alias";
    let cli = cli_output(&["inspect", "--elf", elf, "--symbol", alias, "--max-functions", "1", "--format", "pseudo"]);
    assert!(cli.contains("fn read_frame("), "{cli}");
    let mut mcp = Client::start(&["--elf", elf]);
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target": alias}), false), &cli);
    let limited = cli_output(&["inspect", "--elf", elf, "--symbol", "first_caller", "--max-functions", "1", "--format", "pseudo"]);
    assert!(limited.contains("FunctionLimit"), "{limited}");
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":"first_caller","max_functions":1}), false), &limited);
    for invalid in [json!(null), json!(0), json!(u64::MAX)] {
        let request = json!({"name":"decompile_pseudo","arguments":{"target":alias,"max_functions":invalid}});
        assert_eq!(mcp.request("tools/call", request)["error"]["code"], -32602);
    }
    mcp.finish();

    eval_elf::build_index(elf, archive);
    let index = Index::read(fs::read(archive).expect("archive").as_slice()).expect("valid index");
    assert!(index.exports.iter().flat_map(|t| &t.symbols).all(|s| s.name.as_deref() != Some(alias)));
    cli_output(&["query", archive, "--write-query-cache", cache]);
    let expected = cli_output(&["query", archive, "--function", "read_frame"]);
    let found = cli_output(&["query", archive, "--find", alias]);
    assert!(found.contains("(alias load_frame_alias)") && !found.contains("(export "), "{found}");
    assert_eq!(found, cli_output(&["query", archive, "--cached-query", cache, "--find", alias]));
    assert_eq!(expected, cli_output(&["query", archive, "--function", alias]));
    assert_eq!(expected, cli_output(&["query", archive, "--cached-query", cache, "--function", alias]));
    let mut mcp = Client::start(&["--index", archive, "--cache", cache]);
    for format in ["text", "json"] {
        let cli = cli_output(&["query", archive, "--indirect-tables", "--format", format, "--witness-limit", "1"]);
        assert_tool_bytes(&mcp.tool("query_index", json!({"option":"--indirect-tables","format":format,"witness_limit":1}), false), &cli);
    }
    mcp.finish();
}

#[test]
fn qualified_coordinates_outrank_literal_aliases_in_query_eval_and_bound_inspection() {
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("qualified.elf"), dir.join("qualified.index"));
    let (elf, archive) = (path_text(&elf), path_text(&archive));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let mut index = Index::read(fs::read(archive).expect("archive").as_slice()).expect("valid index");
    let entry = |name| index.functions.iter().find(|f| f.name == name).expect("fixture function").entry;
    let (wanted, other) = (entry("input_dependent"), entry("masked_result"));
    let selectors = [format!("input_dependent@{:#x}", wanted.1), format!("input_dependent@{wanted}")];
    for name in &selectors { index.function_aliases.push((name.clone(), other)); }
    index.function_aliases.sort_unstable();
    index.write(File::create(archive).expect("archive")).expect("write aliases");
    let mut client = Client::start(&["--elf", elf, "--index", archive]);
    let expected = cli_output(&["query", archive, "--function", "input_dependent"]);
    for selector in selectors {
        assert_eq!(cli_output(&["query", archive, "--function", &selector]), expected);
        let result = cli_output(&["eval", "--elf", elf, "--index", archive, "--entry", &selector, "--reg", "rdi=123", "--format", "json"]);
        assert_eq!(serde_json::from_str::<Value>(&result).expect("eval result")["entry"], json!(wanted));
        let pseudo = client.tool("decompile_pseudo", json!({"target":selector}), false);
        assert!(output(&pseudo).contains("fn input_dependent("), "{pseudo}");
    }
    client.finish();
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
    let bad = client.request("tools/call", json!({"name":"annotate_symbol","arguments":{
        "kind":"function","target":"0x80004200/ctx2","name":"bootstrap"}}));
    assert_eq!(bad["error"]["code"], -32602);
    client.tool("annotate_symbol", json!({"kind":"function","target":"0x80004200/ctx0","name":"bootstrap"}), false);
    client.tool("annotate_symbol", json!({"kind":"global","target":"0x80004204","name":"constant"}), false);
    client.tool("add_site_note", json!({"function":"bootstrap","pc":"0x80004204/ctx0","comment":"delay slot"}), false);
    client.finish();
    let overlay = ir_index::overlay::Overlay::read(&path).expect("published overlay");
    assert_eq!(overlay.functions["0xffffffff80004200"].name.as_deref(), Some("bootstrap"));
    assert_eq!(overlay.globals["0xffffffff80004204"].name.as_deref(), Some("constant"));
    assert_eq!(overlay.site_notes["0xffffffff80004200@0xffffffff80004204"].comment.as_deref(), Some("delay slot"));
}

#[test]
fn mips_numeric_annotations_use_indexed_contexts_and_reject_ambiguity() {
    use ir_index::{FunctionSummary, Header, Index};
    use ir_analysis::Pc;
    let dir = TempDir::new();
    let index = dir.join("context.index");
    let path = dir.join("overlay.json");
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "mips", "o32", Default::default()),
            ..Default::default() },
        functions: [(1, 0xffff_ffff_8000_4200), (0, 0xffff_ffff_8000_4210), (1, 0xffff_ffff_8000_4210)]
            .into_iter().map(|(ctx, addr)| FunctionSummary { entry: Pc(ctx, addr), ..Default::default() }).collect(),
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
    assert_eq!(overlay.functions["0xffffffff80004200/ctx1"].name.as_deref(), Some("unique_context"));
    assert_eq!(overlay.site_notes["0xffffffff80004200/ctx1@0xffffffff80004204/ctx1"].comment.as_deref(), Some("inherited"));
    assert_eq!(overlay.site_notes["0xffffffff80004200/ctx1@0xffffffff80004208/ctx2"].comment.as_deref(), Some("explicit"));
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
    Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"0".repeat(40), "x86", "sysv", Default::default()),
        ..Default::default() }, ..Default::default() }.write(File::create(&wrong_index).expect("index")).expect("write index");
    let args = ["--elf", path_text(&image), "--trace", path_text(&trace)];
    let startup = eval_elf::invoke(&[&["mcp"][..], &args, &["--index", path_text(&wrong_index)]].concat());
    assert!(!startup.status.success());
    let mut mcp = Client::start(&args);
    mcp.initialize("2025-11-25");
    let failure = mcp.request("tools/call", json!({"name":"open_index","arguments":{"index_path":wrong_index}}));
    assert_eq!(failure["error"]["code"], -32602, "{failure}");
    let result = mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","regs":{"rdi":"0x25"}}), false);
    let replay: Value = serde_json::from_str(output(&result)).expect("snapshot result");
    assert_eq!(replay["final_regs"]["rax"], "0x25");
    let expected = cli_output(&["eval","--elf",path_text(&image),"--snapshot",path_text(&trace),"--snapshot-id","entry",
        "--entry","input_dependent","--assume-default-mxcsr","--format","json"]);
    assert_tool_bytes(&mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","entry":"input_dependent",
        "assume_default_mxcsr":true}), false), &expected);
    let mismatch = mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","entry":"decrypt"}), true);
    assert!(output(&mismatch).contains("--entry does not match the captured snapshot entry"));
    for args in [json!({"snapshot_id":"entry","path":path_text(&trace)}), json!({"snapshot_id":null}),
        json!({"snapshot_id":"entry","stop_at":null})] {
        let response = mcp.request("tools/call", json!({"name":"eval_snapshot","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    let pseudo = mcp.tool("decompile_pseudo", json!({"target":"input_dependent", "strict":true}), false);
    assert!(output(&pseudo).contains("/* trace: hit 142× */"));
    mcp.finish();

    let mut bytes = eval_elf::image();
    bytes[16] = 3; // ET_DYN: snapshot determines placement.
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b|format!("{b:02x}")).collect();
    fs::write(&image,bytes).expect("PIE");
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":"0x10000000","records":[
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000401000000000","writable":true}]}]}).to_string()).expect("snapshot");
    let expected = cli_output(&["eval","--elf",path_text(&image),"--snapshot",path_text(&trace),"--snapshot-id","entry","--format","json"]);
    let mut client = Client::start(&args);
    assert_tool_bytes(&client.tool("eval_snapshot",json!({"snapshot_id":"entry"}),false),&expected);
    client.finish();
}

fn cli_output(args: &[&str]) -> String {
    let cli = eval_elf::invoke(args);
    assert!(cli.status.success(), "{args:?}: {}", String::from_utf8_lossy(&cli.stderr));
    String::from_utf8(cli.stdout).expect("CLI UTF-8")
}

fn assert_tool_bytes(tool: &Value, cli: &str) {
    assert_eq!(tool["truncated"], false);
    assert_eq!(tool["original_bytes"], cli.len());
    assert_eq!(output(tool), cli);
}

#[test]
fn audit_cli_and_mcp_share_index_budgets_and_json() {
    let dir = TempDir::new();
    let elf_path = dir.join("synthetic.elf");
    let index_path = dir.join("synthetic.index");
    let cache_path = dir.join("synthetic.qidx");
    let (elf, index, cache) = (path_text(&elf_path), path_text(&index_path), path_text(&cache_path));
    let mut image = eval_elf::image();
    // A second closed conditional, independent of the first function's budget.
    image[0x1370..0x1377].copy_from_slice(&[0x85,0xff,0x74,2,0x31,0xc0,0xc3]);
    fs::write(elf, image).expect("write fixture");
    eval_elf::build_index(elf, index);
    cli_output(&["query", index, "--write-query-cache", cache]);
    let mut mcp = Client::start(&["--index", index, "--cache", cache, "--elf", elf]);
    mcp.initialize("2025-11-25");
    let cases: [(&[&str], Value); 4] = [
        (&["--outlier-callers", "--min-majority", "0.66", "--min-callers", "3"],
            json!({"mode":"outlier_callers","min_majority":0.66,"min_callers":3})),
        (&["--arithmetic-anomalies", "--elf", elf, "--function", "opaque"],
            json!({"mode":"arithmetic_anomalies","functions":["opaque"]})),
        (&["--arithmetic-anomalies", "--elf", elf, "--function", "opaque", "--max-ticks", "1"],
            json!({"mode":"arithmetic_anomalies","functions":["opaque"],"max_ticks":1})),
        (&["--arithmetic-anomalies", "--elf", elf, "--function", "input_dependent"],
            json!({"mode":"arithmetic_anomalies","functions":["input_dependent"]})),
    ];
    let mut reports = Vec::new();
    for (flags, mut request) in cases {
        let cli = cli_output(&[&["audit", index, "--format", "json"][..], flags].concat());
        request["format"] = json!("json");
        assert_tool_bytes(&mcp.tool("audit", request, false), &cli);
        reports.push(serde_json::from_str::<Value>(&cli).expect("audit report"));
    }
    let outliers = reports[0]["outliers"].as_array().expect("outlier rows");
    let text = cli_output(&["audit", index, "--outlier-callers", "--min-callers", "3", "--min-majority", "0.66", "--exclude-pointers"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"outlier_callers", "min_callers":3, "min_majority":0.66,
        "exclude_pointers":true, "format":"text"}), false), &text);
    assert!(text.contains("0x31") && text.contains("scalar"), "{text}");
    assert!(outliers.iter().all(|r| r["register_name"].is_string() && r["argument_group"] == "scalar"));
    assert_eq!(outliers.len(), 2, "{outliers:?}");
    for r in outliers {
        assert_eq!(r["caller"][1], 0x401040);
        assert_eq!(r["call_pc"][1], 0x401057);
        assert_eq!(r["callee"][1], eval_elf::DECRYPT);
        assert_eq!((r["supporting_callers"].as_u64(), r["callers"].as_u64()), (Some(2), Some(3)));
    }
    assert!(outliers.iter().any(|r| r["majority_interval"] == json!([6,6]) && r["site_interval"] == json!([8,8])));
    assert!(outliers.iter().any(|r| r["majority_interval"] == json!([90,90]) && r["site_interval"] == json!([49,49])));
    assert_eq!(reports[1]["dead_edge_count"], 1, "{}", reports[1]);
    assert_eq!(reports[1]["dead_edges"][0]["pc"][1], 0x401158);
    assert_eq!(reports[2]["budget_exhausted"], true);
    assert_eq!(reports[2]["sat_calls"], 0);
    for report in &reports[2..] { assert_eq!(report["dead_edges"], json!([])); }
    assert_eq!(reports[3]["skipped"], json!([]));
    assert_eq!(reports[1]["per_function_ticks"], reports[1]["max_ticks"]);
    for (flags, fields) in [
        (&["--per-function-ticks", "1", "--include-trap-guards"][..], json!({"per_function_ticks":1,"include_trap_guards":true})),
        (&["--divisions-only","--per-function-ticks","1"][..], json!({"divisions_only":true,"per_function_ticks":1})),
    ] {
        let cli = cli_output(&[&["audit",index,"--elf",elf,"--arithmetic-anomalies","--function","opaque",
            "--function","alias_frame","--format","json"][..],flags].concat());
        let mut args = fields;
        args["mode"] = json!("arithmetic_anomalies");
        args["format"] = json!("json");
        args["functions"] = json!(["opaque","alias_frame"]);
        assert_tool_bytes(&mcp.tool("audit", args.clone(), false), &cli);
        let report: Value = serde_json::from_str(&cli).expect("audit");
        assert_eq!(report["sat_calls"], 0, "{report}");
        assert_eq!(report["dead_edges"], json!([]));
        assert_eq!(report["budget_exhausted"], false);
        if args["divisions_only"] == true {
            assert_eq!(report["visited"], 0);
            assert_eq!(report["per_function_budget_hits"], 0);
            assert_eq!(report["checked_branches"], 0);
        } else {
            assert_eq!(report["visited"], 2);
            assert_eq!(report["per_function_budget_hits"], 2);
            assert!(report["omitted_branches"].as_u64().expect("omitted") >= 2);
        }
    }
    let bounded = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf, "--max-functions", "1", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies", "max_functions":1, "format":"json"}), false), &bounded);
    let bounded: Value = serde_json::from_str(&bounded).expect("bounded");
    assert_eq!(bounded["visited"], 1, "{bounded}");
    assert_eq!(bounded["max_lift_attempts"], 4);
    assert!(matches!(bounded["lift_attempts"].as_u64(), Some(1..=4)));
    assert!(bounded["inspected"][0][1].as_u64().expect("inspected body") >= eval_elf::DECRYPT);
    let clean: Value = serde_json::from_str(&cli_output(&["audit",index,"--outlier-callers","--format","json"])).expect("clean");
    assert_eq!(clean["outliers"], json!([]));
    for args in [
        json!({"mode":"outlier_callers","index":index}), json!({"mode":"arithmetic_anomalies","elf":elf}),
        json!({"mode":"arithmetic_anomalies","max_functions":1025}), json!({"mode":"outlier_callers","min_majority":0.5}),
        json!({"mode":"arithmetic_anomalies","per_function_ticks":0}), json!({"mode":"outlier_callers","divisions_only":true}),
        json!({"mode":"arithmetic_anomalies","per_function_ticks":null}), json!({"mode":"blast_radius","include_trap_guards":true}),
        json!({"mode":"outlier_callers","max_results":null}), json!({"mode":"outlier_callers","min_callers":null}),
        json!({"mode":"outlier_callers","min_majority":null}), json!({"mode":"arithmetic_anomalies","max_functions":null}),
        json!({"mode":"arithmetic_anomalies","max_ticks":null}), json!({"mode":"arithmetic_anomalies","min_callers":null}),
        json!({"mode":"outlier_callers","max_ticks":null}),
        json!({"mode":"rom_table_targets","max_oob_indices":null}),
        json!({"mode":"blast_radius","functions":["mutate_initial"],"site":null}),
        json!({"mode":"blast_radius","functions":["mutate_initial"],"index_range":null}),
    ] {
        let reply = mcp.request("tools/call", json!({"name":"audit","arguments":args}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
    }
    mcp.finish();
}

#[test]
fn arithmetic_prefilter_and_failed_lifts_are_independently_bounded() {
    let dir = TempDir::new();
    let (binary, archive) = (dir.join("audit.elf"), dir.join("audit.index"));
    let (elf, file) = (path_text(&binary), path_text(&archive));
    fs::write(elf, eval_elf::image()).expect("image");
    eval_elf::build_index(elf, file);
    let mut index = Index::read(fs::read(file).expect("index").as_slice()).expect("header");
    index.functions = (0..12).map(|i| FunctionSummary {
        entry: Pc(0, 0x1000 + i), name: format!("candidate{i}"), blocks: 1,
        local_unresolved: i < 2, direct_globals: ir_index::GlobalFootprint::unknown(),
        transitive_globals: ir_index::GlobalFootprint::unknown(), ..Default::default()
    }).collect();
    index.write(File::create(file).expect("file")).expect("rows");
    let mut mcp = Client::start(&["--index", file, "--elf", elf]);
    let args = ["audit", file, "--elf", elf, "--arithmetic-anomalies", "--format", "json", "--max-results", "1"];
    for (flags, params, n) in [
        (&["--max-functions", "1"][..], json!({"mode":"arithmetic_anomalies", "max_results":1, "max_functions":1, "format":"json"}), 4),
        (&["--function", "candidate0", "--function", "candidate1"][..], json!({"mode":"arithmetic_anomalies", "max_results":1,
            "functions":["candidate0", "candidate1"], "format":"json"}), 0),
    ] {
        let cli = cli_output(&[args.as_slice(), flags].concat());
        assert_tool_bytes(&mcp.tool("audit", params, false), &cli);
        let r: Value = serde_json::from_str(&cli).expect("audit");
        assert_eq!(r["prefiltered"], 2, "{r}");
        assert_eq!(r["visited"], 0);
        assert_eq!(r["lift_attempts"], n);
        assert_eq!(r["lift_limit_reached"], n == 4);
        assert_eq!(r["skipped"].as_array().expect("skips").len(), 1);
    }
    mcp.finish();
}

#[test]
fn static_x86_coverage_distinguishes_control_flushes_data_escapes_and_loader_gaps() {
    let dir = TempDir::new();
    let (path, archive) = (dir.join("static.elf"), dir.join("static.index"));
    let (elf,index) = (path_text(&path),path_text(&archive));
    let mut image = eval_elf::image();
    // Only the entry is named by the loader. Both helpers consume EDI;
    // the second address additionally escapes via a global store.
    image[0x3510+16..0x3510+24].copy_from_slice(&24u64.to_le_bytes());
    image[0x1000..0x1400].fill(0);
    let code = [
        0x48,0x83,0xec,8,                   // sub rsp,8
        0xbf,7,0,0,0,0xe8,0x32,0,0,0,       // call 0x401040
        0xc7,5,0xe8,0x1f,0,0,0x80,0x10,0x40,0, // [0x403000] = 0x401080
        0xbf,9,0,0,0,0xe8,0x5e,0,0,0,       // call 0x401080
        0x48,0x83,0xc4,8,0xc3,
    ];
    image[0x1000..0x1000+code.len()].copy_from_slice(&code);
    for at in [0x1040,0x1080] { image[at..at+3].copy_from_slice(&[0x89,0xf8,0xc3]); }
    let build = |bytes:&[u8]| {
        fs::write(elf,bytes).expect("image");
        eval_elf::build_index(elf,index);
        Index::read(fs::read(index).expect("index").as_slice()).expect("validated static index")
    };
    let snapshot = build(&image);
    let helper = |pc| snapshot.functions.iter().find(|f| f.entry.1 == pc).expect("discovered helper");
    let direct = helper(0x401040);
    let escaped = helper(0x401080);
    assert_eq!(direct.entry_coverage,Some(ir_index::EntryCoverage::Internal),"{:?}",snapshot.functions);
    assert!(direct.caller_ranges.as_ref().is_some_and(|r| r.callers_closed));
    assert_eq!(escaped.entry_coverage,Some(ir_index::EntryCoverage::AddressTaken));
    assert!(escaped.caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));

    // A second direct call lands just before the helper. Its local
    // fallthrough enters the helper with a different value in EDI.
    let mut overlap = image.clone();
    overlap[0x101e..0x1022].copy_from_slice(&0x19u32.to_le_bytes()); // call 0x40103b
    overlap[0x103b..0x1040].copy_from_slice(&[0xbf,11,0,0,0]);
    let overlapping = build(&overlap);
    let helper = overlapping.functions.iter().find(|f| f.entry.1 == 0x401040).expect("direct helper");
    assert_eq!(helper.entry_coverage,Some(ir_index::EntryCoverage::AddressTaken));
    assert!(helper.caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));
    assert!(helper.unknown_callers);
    // Additional relocation sections (REL/RELA) and non-code callbacks
    // leave the loader inventory open even for an ET_EXEC without PT_DYNAMIC.
    for kind in [4u32,9,14,15,16] {
        let mut bytes = image.clone();
        bytes[60] = 8;
        let section = 0x3400 + 7*64;
        bytes[section+4..section+8].copy_from_slice(&kind.to_le_bytes());
        bytes[section+16..section+24].copy_from_slice(&0x402000u64.to_le_bytes());
        bytes[section+24..section+32].copy_from_slice(&0x2000u64.to_le_bytes());
        bytes[section+32..section+40].copy_from_slice(&8u64.to_le_bytes());
        assert!(build(&bytes).functions.iter().all(|f| f.entry_coverage.is_none()),"section {kind}");
    }
    image[40..48].fill(0);
    image[60..64].fill(0);
    assert!(build(&image).functions.iter().all(|f| f.entry_coverage.is_none()));
}

#[test]
fn numeric_consumers_withhold_static_only_import_bytes_and_mismatched_code_scopes() {
    let dir = TempDir::new();
    let (path, archive) = (dir.join("admission.elf"),dir.join("admission.index"));
    let (elf,index) = (path_text(&path),path_text(&archive));
    for synthetic in [true,false] {
        let image = if synthetic { eval_elf::relro_with_external_function() } else { eval_elf::image() };
        fs::write(elf,image).expect("image");
        eval_elf::build_index(elf,index);
        let mut snapshot = Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        assert!(snapshot.functions.iter().any(|f| f.name == "decrypt" && f.caller_ranges.is_some()));
        if !synthetic {
            snapshot.header.semantic_contract.admission.code_sha256 = Some([7;32]);
            snapshot.write(File::create(index).expect("rewrite")).expect("altered code admission");
        }
        let check = eval_elf::invoke(&["check","--elf",elf,"--symbol","decrypt","--bounds","return:rax",
            "--index",index,"--use-caller-ranges"]);
        assert!(!check.status.success() && String::from_utf8_lossy(&check.stderr).contains("assumptions"),"{check:?}");
        let report:Value = serde_json::from_str(&cli_output(&["audit",index,"--elf",elf,"--arithmetic-anomalies",
            "--function","decrypt","--format","json"])).expect("audit");
        assert_eq!(report["numeric_admitted"],false,"{report}");
        assert_eq!(report["range_inspections"],json!([]));
        assert_eq!(report["return_ranges"],json!([]));
    }
}

#[test]
fn conditional_entry_premises_and_audit_witnesses_match_cli() {
    let dir = TempDir::new();
    let (path, archive) = (dir.join("ranges.elf"), dir.join("ranges.index"));
    let (elf,index) = (path_text(&path),path_text(&archive));
    let mut image = eval_elf::image();
    // All three calls pass 6 or 8 in ESI. Return RSI unless zero; that
    // branch reaches a divide-by-zero only at an unconstrained entry.
    image[0x10c0..0x10cd].copy_from_slice(&[0x85,0xf6,0x74,4,0x48,0x89,0xf0,0xc3,0x31,0xd2,0xf7,0xf6,0xc3]);
    fs::write(elf,image).expect("image");
    eval_elf::build_index(elf,index);
    let mut client = Client::start(&["--index",index,"--elf",elf]);
    client.initialize("2025-11-25");
    for (flag,tool,query) in [("--reach","check_reach","0x4010c8"),("--bounds","check_bounds","return:rax")] {
        for conditional in [false,true] {
            let mut args = vec!["check","--elf",elf,"--symbol","decrypt",flag,query,"--format","json"];
            if conditional { args.extend(["--index",index,"--use-caller-ranges"]); }
            let run = eval_elf::invoke(&args);
            let cli = String::from_utf8(run.stdout).expect("CLI UTF-8");
            assert_tool_bytes(&client.tool(tool,json!({"target":"decrypt","query":query,"format":"json",
                "use_caller_ranges":conditional}),false),&cli);
            let result:Value = serde_json::from_str(&cli).expect("receipt");
            let premise = &result["contract"]["caller_ranges"];
            if conditional {
                assert_eq!(premise["scope"],"observed_callers_only","{result}");
                assert_eq!(premise["callers_closed"],false);
                assert_eq!(premise["sites"],3);
                assert_eq!(premise["image_sha1"],result["subject"]["source"]["sha1"]);
            } else { assert!(premise.is_null()); }
            if flag == "--reach" {
                assert_eq!(result["verdict"],if conditional { "refuted" } else { "holds" },"{result}");
            } else {
                assert_eq!(result["observations"][0]["outer"]["unsigned"] == json!([6,8]),conditional,"{result}");
            }
        }
    }
    let report = cli_output(&["audit",index,"--elf",elf,"--arithmetic-anomalies","--function","decrypt","--format","json"]);
    assert_tool_bytes(&client.tool("audit",json!({"mode":"arithmetic_anomalies","functions":["decrypt"],"format":"json"}),false),&report);
    let report:Value = serde_json::from_str(&report).expect("report");
    assert_eq!(report["div_zeros"][0]["matches_caller_ranges"],false,"{report}");
    assert_eq!(report["div_zeros"][0]["callers_closed"],false);
    assert_eq!(report["conditional_edges"][0]["callers_closed"],false);
    assert_eq!(report["conditional_edge_count"],1);
    assert_eq!(report["conditional_omitted"],0);
    assert_eq!(report["conditional_truncated"],false);
    let mismatched = eval_elf::invoke(&["check","--elf",elf,"--symbol","decrypt","--reach","return","--index",index,
        "--use-caller-ranges","--assume-default-mxcsr"]);
    assert!(!mismatched.status.success() && String::from_utf8_lossy(&mismatched.stderr).contains("assumptions"));
    client.finish();

    // Add a zero-length site and a competing unconstrained witness.
    let mut bytes = fs::read(elf).expect("image");
    bytes[0x100a..0x100e].copy_from_slice(&0u32.to_le_bytes());
    bytes[0x1150..0x1155].copy_from_slice(&[0x31,0xd2,0xf7,0xf7,0xc3]);
    fs::write(elf,bytes).expect("image");
    eval_elf::build_index(elf,index);
    let report = cli_output(&["audit",index,"--elf",elf,"--arithmetic-anomalies","--function","opaque",
        "--function","decrypt","--max-results","1","--format","json"]);
    let report:Value = serde_json::from_str(&report).expect("report");
    assert_eq!(report["div_zero_count"],2,"{report}");
    assert_eq!(report["div_zeros"][0]["matches_caller_ranges"],true,"{report}");
}

#[test]
fn audit_separates_conditional_cap_and_matched_normal_returns() {
    let dir = TempDir::new();
    let (path, archive) = (dir.join("audit.elf"),dir.join("audit.index"));
    let (elf,index) = (path_text(&path),path_text(&archive));
    let mut image = eval_elf::image();
    // Two distinct tests are dead only for the observed ESI values (6,8).
    image[0x10c0..0x10cc].copy_from_slice(&[0x85,0xf6,0x74,6,0x83,0xfe,9,0x73,2,0xc3,0xc3,0xc3]);
    // Direct call to masked_result. Its return is in [0,31]; the comparison
    // against 32 cannot fail on any normal continuation.
    image[0x1000..0x1014].copy_from_slice(&[0x48,0x83,0xec,8,0xe8,0x47,3,0,0,0x48,0x83,0xc4,8,0x83,0xf8,32,0x73,1,0xc3,0xc3]);
    fs::write(elf,image).expect("image");
    eval_elf::build_index(elf,index);
    let run = |function| -> Value { serde_json::from_str(&cli_output(&["audit",index,"--elf",elf,"--arithmetic-anomalies",
        "--function",function,"--max-results","1","--format","json"])).expect("audit") };
    let report = run("decrypt");
    assert_eq!(report["conditional_edge_count"],2,"{report}");
    assert_eq!(report["conditional_omitted"],1);
    assert_eq!(report["conditional_truncated"],true);
    let report = run("first_caller");
    assert_eq!(report["dead_edge_count"],0,"{report}");
    assert_eq!(report["conditional_edge_count"],1,"{report}");
    let edge = &report["conditional_edges"][0];
    assert_eq!(edge["private_stack"],true);
    assert_eq!(edge["return_ranges"],true);
    assert_eq!(edge["normal_continuation_no_reentry"],true);
    assert_eq!(edge["caller_ranges"],false);
    assert_eq!(report["return_ranges"][0][2],json!([0,0x401350]));

    // Keep the normal range, but visit the caller's comparison with EAX=32
    // inside the callee. This direct target is not a call of first_caller.
    let mut image = fs::read(elf).expect("image");
    let callee = [0x48,0x83,0xec,8,0xb8,32,0,0,0,0xe8,0xaf,0xfc,0xff,0xff,
        0x48,0x83,0xc4,8,0x83,0xe0,31,0xc3];
    image[0x1350..0x1350+callee.len()].copy_from_slice(&callee);
    let symbol = image[0x3600..0x3900].as_chunks_mut::<24>().0.iter_mut()
        .find(|s| s[8..16] == 0x401350u64.to_le_bytes()).expect("callee symbol");
    symbol[16..24].copy_from_slice(&(callee.len() as u64).to_le_bytes());
    fs::write(elf,image).expect("reentrant image");
    eval_elf::build_index(elf,index);
    let report = run("first_caller");
    assert_eq!(report["dead_edge_count"],0,"{report}");
    assert_eq!(report["conditional_edges"][0]["normal_continuation_no_reentry"],true,"{report}");
}

#[test]
fn audit_interrupted_divisor_queries_are_omitted() {
    let dir = TempDir::new();
    let (binary, archive) = (dir.join("division.elf"), dir.join("division.index"));
    let (elf, index) = (path_text(&binary), path_text(&archive));
    let mut bytes = eval_elf::image();
    // No square is 5 mod 8: the solver must actually refute the divisor
    // equation rather than returning a candidate from model propagation.
    let code = [0x0f,0xaf,0xff,0x81,0xf7,0x6d,0x24,0x57,0x13,0x31,0xd2,0xf7,0xf7,0xc3];
    bytes[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(elf, bytes).expect("division fixture");
    eval_elf::build_index(elf, index);
    let mut mcp = Client::start(&["--index",index,"--elf",elf]);
    let interrupted = cli_output(&["audit",index,"--arithmetic-anomalies","--elf",elf,"--function","opaque",
        "--divisions-only","--per-function-ticks","4","--format","json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["opaque"],"format":"json",
        "divisions_only":true,"per_function_ticks":4}), false), &interrupted);
    let partial: Value = serde_json::from_str(&interrupted).expect("interrupted query report");
    assert_eq!(partial["sat_calls"], 1, "{partial}");
    assert_eq!(partial["checked_divisions"], 0, "{partial}");
    assert!(partial["omitted_divisions"].as_u64().expect("omitted divisions") > 0, "{partial}");
    assert_eq!(partial["div_zero_count"], 0);
    mcp.finish();
}

#[test]
fn audit_div0_rom_tables_and_blast_radius_cli_and_mcp_parity() {
    let dir = TempDir::new();
    let elf_path = dir.join("planted.elf");
    let index_path = dir.join("planted.index");
    let (elf, index) = (path_text(&elf_path), path_text(&index_path));
    let mut bytes = eval_elf::image();
    // 1. Plant reachable div0 in `opaque` (0x401150, size 22): xor edx,edx; div edi; ret
    bytes[0x1150..0x1155].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    // 2. Plant guarded div in `alias_frame` (0x401370, size 21): test edi,edi; jz +4; xor edx,edx; div edi; ret
    bytes[0x1370..0x1379].copy_from_slice(&[0x85, 0xff, 0x74, 0x04, 0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    // 2b. Plant #DE quotient overflow (NOT div0!) in `opaque_call` (0x401320, size 27):
    //     mov edx, 1; xor eax, eax; mov ecx, 1; div ecx; ret
    bytes[0x1320..0x132f].copy_from_slice(&[0xba, 1, 0, 0, 0, 0x31, 0xc0, 0xb9, 1, 0, 0, 0, 0xf7, 0xf1, 0xc3]);
    // 2c. Plant constant-zero div in `caller_read_frame` (0x4012e0, size 24):
    //     xor edx, edx; xor edi, edi; div edi; ret
    bytes[0x12e0..0x12e7].copy_from_slice(&[0x31, 0xd2, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
    // 3. Plant ROM dispatch table at RODATA+0x40 (0x402040): [consume, input_dependent, DATA(writable!)]
    //    and dispatcher in `decrypt` (0x4010c0, size 25):
    //    cmp edi, 2; jae +12; mov edi, edi; mov rax, [rdi*8 + 0x402040]; call rax; ret
    bytes[0x2040..0x2048].copy_from_slice(&0x401140u64.to_le_bytes());
    bytes[0x2048..0x2050].copy_from_slice(&0x401180u64.to_le_bytes());
    bytes[0x2050..0x2058].copy_from_slice(&0x403000u64.to_le_bytes());
    bytes[0x10c0..0x10d2].copy_from_slice(&[
        0x83, 0xff, 0x02, 0x73, 0x0c, 0x89, 0xff,
        0x48, 0x8b, 0x04, 0xfd, 0x40, 0x20, 0x40, 0x00, 0xff, 0xd0, 0xc3,
    ]);
    // Same dispatch through a mask: no local branch excludes slot 2.
    bytes[0x1000..0x100e].copy_from_slice(&[0x83, 0xe7, 1, 0x48, 0x8b, 0x04, 0xfd,
        0x40, 0x20, 0x40, 0, 0xff, 0xd0, 0xc3]);
    // One observed call with EDI=1 into the masked dispatcher.
    bytes[0x1080..0x108b].copy_from_slice(&[0xbf,1,0,0,0,0xe8,0x76,0xff,0xff,0xff,0xc3]);
    fs::write(elf, bytes).expect("write planted ELF");
    eval_elf::build_index(elf, index);
    let mut mcp = Client::start(&["--index", index, "--elf", elf]);
    mcp.initialize("2025-11-25");

    // A. Planted reachable div0 -> SAT + replayed witness (rdi == 0); guarded div -> 0 findings.
    let cli_div0 = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["opaque"],"format":"json"}), false), &cli_div0);
    let div0: Value = serde_json::from_str(&cli_div0).expect("div0 json");
    assert_eq!(div0["div_zero_count"], 1, "{div0}");
    assert_eq!(div0["div_zeros"][0]["op"], "udiv");
    assert_eq!(div0["div_zeros"][0]["replayed"], true);
    assert_eq!(div0["div_zeros"][0]["entry_registers"]["reg7"], "0x0");
    let divisions = cli_output(&["audit",index,"--arithmetic-anomalies","--elf",elf,"--function","opaque",
        "--divisions-only","--max-functions","128","--format","json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["opaque"],"format":"json",
        "divisions_only":true,"max_functions":128}), false), &divisions);
    let divisions: Value = serde_json::from_str(&divisions).expect("division-only report");
    assert_eq!(divisions["div_zeros"], div0["div_zeros"]);
    assert_eq!(divisions["checked_branches"], 0);
    assert_eq!(divisions["max_lift_attempts"], 2048);
    assert_eq!(divisions["max_calls"], 2048);

    let cli_safe = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "alias_frame", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["alias_frame"],"format":"json"}), false), &cli_safe);
    let safe: Value = serde_json::from_str(&cli_safe).expect("safe div json");
    assert_eq!(safe["checked_divisions"], 1, "{safe}");
    assert_eq!(safe["div_zero_count"], 0, "{safe}");

    // #DE quotient overflow (`EDX:EAX=1:0, ECX=1, div ecx`) must NOT be reported as div0.
    let cli_ovf = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque_call", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["opaque_call"],"format":"json"}), false), &cli_ovf);
    let ovf: Value = serde_json::from_str(&cli_ovf).expect("ovf json");
    assert_eq!(ovf["div_zero_count"], 0, "{ovf}");

    // Constant-zero divisor (`xor edi, edi; div edi`) survives cleanup and replays cleanly.
    let cli_cz = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "caller_read_frame", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies","functions":["caller_read_frame"],"format":"json"}), false), &cli_cz);
    let cz: Value = serde_json::from_str(&cli_cz).expect("const-zero json");
    assert_eq!(cz["div_zero_count"], 1, "{cz}");
    assert_eq!(cz["div_zeros"][0]["op"], "udiv");
    assert_eq!(cz["div_zeros"][0]["replayed"], true);

    // B. Planted ROM-table writable-RAM target at OOB index 2 (0x402050 -> 0x403000 in writable_section).
    let cli_rom = cli_output(&["audit", index, "--rom-table-targets", "--elf", elf,
        "--function", "decrypt", "--max-oob-indices", "4", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"rom_table_targets","functions":["decrypt"],"max_oob_indices":4,"format":"json"}), false), &cli_rom);
    let rom: Value = serde_json::from_str(&cli_rom).expect("rom table json");
    assert_eq!(rom["tables_checked"], 1, "{rom}");
    assert_eq!(rom["ram_target_count"], 1, "{rom}");
    assert_eq!(rom["ram_targets"][0]["table_base"], 0x402040);
    assert_eq!(rom["ram_targets"][0]["in_bounds_range"], json!([0, 1]));
    assert_eq!(rom["ram_targets"][0]["index"], 2);
    assert_eq!(rom["ram_targets"][0]["target_context"], 0);
    assert_eq!(rom["ram_targets"][0]["target"], 0x403000);
    assert_eq!(rom["ram_targets"][0]["region"], "writable_section");
    assert_eq!(rom["ram_targets"][0]["guard"], "guarded_locally");
    let masked = cli_output(&["audit", index, "--rom-table-targets", "--elf", elf, "--function", "first_caller"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"rom_table_targets", "functions":["first_caller"], "format":"text"}), false), &masked);
    assert!(masked.contains("observed_callers_only"), "{masked}");

    for scope in [true,false] {
        let mut mismatched = Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        let contract = &mut mismatched.header.semantic_contract;
        if scope { contract.admission.code_sha256 = Some([7;32]); }
        else { contract.assumptions.assume_aligned_loads = true; }
        let path = dir.join("mismatch.index");
        mismatched.write(File::create(&path).expect("file")).expect("incompatible admission");
        let report: Value = serde_json::from_str(&cli_output(&["audit",path_text(&path),"--rom-table-targets",
            "--elf",elf,"--function","first_caller","--format","json"])).expect("raw table");
        assert_eq!(report["caller_bound_tables"],0,"{report}");
        assert_eq!(report["caller_bounds"],json!([]));
        assert_eq!(report["ram_targets"][0]["target"],0x403000,"{report}");
        assert_eq!(report["ram_targets"][0]["guard"],"unguarded_or_caller_bound");
        assert!(report["ram_targets"][0]["caller_bound"].is_null());
    }

    // Remove the producer's actual bound. The observed caller still passes
    // one, but that cannot create a two-element table or a RAM-target hit.
    let mut unbounded = fs::read(elf).expect("image");
    unbounded[0x1000..0x1003].fill(0x90);
    let unbounded_path = dir.join("unbounded.elf");
    let unbounded_index = dir.join("unbounded.index");
    fs::write(&unbounded_path,unbounded).expect("unbounded dispatcher");
    eval_elf::build_index(path_text(&unbounded_path),path_text(&unbounded_index));
    let raw: Value = serde_json::from_str(&cli_output(&["audit",path_text(&unbounded_index),"--rom-table-targets","--elf",
        path_text(&unbounded_path),"--function","first_caller","--format","json"])).expect("unbounded report");
    assert_eq!(raw["caller_bound_tables"],1,"{raw}");
    assert_eq!(raw["unknown_bound_tables"],1);
    assert_eq!(raw["tables_checked"],0);
    assert_eq!(raw["ram_target_count"],0);

    // C. Blast-radius on `mutate_initial` (writes & reads DATA at 0x403000).
    let cli_blast = cli_output(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"blast_radius","functions":["mutate_initial"],"format":"json"}), false), &cli_blast);
    let blast: Value = serde_json::from_str(&cli_blast).expect("blast json");
    assert_eq!(blast["overlap_count"], 1, "{blast}");
    assert_eq!(blast["overlaps"][0]["global_base"], 0x403000);
    assert_eq!(blast["complete"], blast["writes_considered"]);
    assert_eq!(blast["overlaps"][0]["layout_kind"], "global");
    let site_blast = cli_output(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", "0x401240/ctx0"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"blast_radius","functions":["mutate_initial"],
        "site":"0x401240/ctx0","format":"text"}), false), &site_blast);
    assert_eq!(blast["overlaps"][0]["overlap_inclusive"], json!([0x403000, 0x403000]));
    assert!(blast["overlaps"][0]["downstream_readers"].as_array().expect("readers")
        .iter().any(|r| r["name"] == "mutate_initial"), "{blast}");
    mcp.finish();

    // Restore the dead branch; keep a reachable zero divisor at a second entry.
    let mut image = eval_elf::image();
    image[0x1370..0x1375].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    fs::write(elf, image).expect("mixed obligations");
    eval_elf::build_index(elf, index);
    let mut mcp = Client::start(&["--index", index, "--elf", elf]);
    let limited = cli_output(&["audit", index, "--arithmetic-anomalies", "--elf", elf, "--function", "opaque",
        "--function", "alias_frame", "--max-results", "1", "--format", "json"]);
    assert_tool_bytes(&mcp.tool("audit", json!({"mode":"arithmetic_anomalies", "functions":["opaque","alias_frame"],
        "max_results":1,"format":"json"}), false), &limited);
    let report: Value = serde_json::from_str(&limited).expect("audit");
    assert_eq!(report["visited"], 2, "{report}");
    assert_eq!(report["inspected"].as_array().expect("inspected").len(), 1);
    assert!(report["div_zero_count"].as_u64().is_some_and(|count| count > 0));
    assert!(report["dead_edge_count"].as_u64().is_some_and(|count| count > 0));
    assert_eq!(report["dead_edges"].as_array().expect("edges").len() + report["div_zeros"].as_array().expect("div0").len(), 1);
    mcp.finish();
}

#[test]
fn specialization_respects_truncated_elf_symbols_at_roots_and_leaves() {
    let dir = TempDir::new();
    let path = dir.join("short.elf");
    let mut bytes = eval_elf::image();
    // consume has st_size = 1. Its first instruction now needs two bytes.
    bytes[0x1140..0x1143].copy_from_slice(&[0x31,0xc0,0xc3]);
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8,0xcb,0xfd,0xff,0xff,0xc3]);
    fs::write(&path, bytes).expect("short ELF fixture");
    let elf = path_text(&path);
    let mut client = Client::start(&["--elf", elf]);
    client.initialize("2025-11-25");
    let native = eval_elf::invoke(&["eval","--elf",elf,"--entry","0x401140","--format","json"]);
    assert!(!native.status.success() || serde_json::from_slice::<Value>(&native.stdout).expect("eval")["verdict"]["kind"] != "Returned");
    let root = eval_elf::invoke(&["inspect","--elf",elf,"--function","consume","--specialize","--format","ir"]);
    assert!(!root.status.success(), "{}", String::from_utf8_lossy(&root.stdout));
    client.tool("specialize_function", json!({"target":"consume","format":"ir"}), true);
    let cli = cli_output(&["inspect","--elf",elf,"--entry","0x401370","--specialize",
        "--closed-image","--inline-leaves","--format","ir"]);
    assert!(cli.contains("summarized_calls=0") && cli.contains("    call "), "{cli}");
    let tool = client.tool("specialize_function", json!({"target":"0x401370","format":"ir",
        "closed_image":true,"inline_leaves":true}), false);
    assert_tool_bytes(&tool, &cli);
    client.finish();
}

#[test]
fn slice_and_specialize_match_cli_without_reopening_the_image() {
    let dir = TempDir::new();
    let elf_path = dir.join("guest.elf");
    let bound_path = dir.join("bound.elf");
    for path in [&elf_path, &bound_path] { fs::write(path, eval_elf::image()).expect("ELF fixture"); }
    let elf = path_text(&elf_path);
    let mut mcp = Client::start(&["--elf", path_text(&bound_path), "--max-output-bytes", "4194304"]);
    mcp.initialize("2025-11-25");
    fs::remove_file(bound_path).expect("unlink startup image");
    for format in ["ir", "ir-json"] {
        let cli = eval_elf::invoke(&["inspect","--elf",elf,"--function","masked_result",
            "--specialize","rdi=42","--verbose","--format",format]);
        assert!(!cli.status.success() && String::from_utf8_lossy(&cli.stderr).contains("--verbose"));
        let m = mcp.request("tools/call", json!({"name":"specialize_function","arguments":{
            "target":"masked_result","regs":{"rdi":42},"verbose":true,"format":format}}));
        assert_eq!(m["error"]["code"], -32602, "{m}");
        assert!(m["error"]["message"].as_str().is_some_and(|s| s.contains("verbose")), "{m}");
    }
    for (direction, flag, seed) in [("backward", "--slice-to", "return"), ("forward", "--slice-from", "reg:rdi")] {
        for format in ["text", "json"] {
            let cli = cli_output(&["inspect","--elf",elf,"--function","masked_result",flag,seed,"--format",format,
                "--mem2reg","--assume-default-mxcsr"]);
            let tool = mcp.tool("slice_function", json!({"target":"masked_result","direction":direction,"seed":seed,
                "format":format,"mem2reg":true,"assume_default_mxcsr":true}), false);
            assert_tool_bytes(&tool, &cli);
        }
    }
    for format in ["ir", "pseudo", "ir-json"] {
        let mut flags = vec!["inspect","--elf",elf,"--function","masked_result","--specialize","rdi=42","--format",format,
            "--include-initial-data","--assume-default-mxcsr"];
        if format == "pseudo" { flags.push("--verbose"); }
        let cli = cli_output(&flags);
        let tool = mcp.tool("specialize_function", json!({"selector":"masked_result","regs":{"rdi":42},"format":format,
            "include_initial_data":true,"assume_default_mxcsr":true,"verbose":format == "pseudo"}), false);
        assert_tool_bytes(&tool, &cli);
    }
    let strict = cli_output(&["inspect","--elf",elf,"--symbol","masked_result",
        "--specialize","--format","pseudo","--pseudo-strict"]);
    assert!(strict.contains("write_reg[zf, bv1]") && strict.contains("memory=PreciseFaults"), "{strict}");
    let tool = mcp.tool("specialize_function", json!({"target":"masked_result","format":"pseudo","strict":true}), false);
    assert_tool_bytes(&tool, &strict);
    let compact = cli_output(&["inspect","--elf",elf,"--symbol","masked_result","--specialize","--format","pseudo"]);
    assert!(!compact.contains("zf:bv1") && compact.contains("return "), "{compact}");
    for format in ["ir", "pseudo", "ir-json"] {
        let cli = cli_output(&["inspect","--elf",elf,"--function","inline_decode","--specialize",
            "--closed-image","--inline-leaves","--probe","--format",format]);
        let tool = mcp.tool("specialize_function", json!({"target":"inline_decode","format":format,
            "closed_image":true,"inline_leaves":true,"probe":true}), false);
        assert_tool_bytes(&tool, &cli);
        if format == "ir" {
            assert!(cli.contains("inlined_calls=1") && !cli.contains("call 0:bv32"), "{cli}");
        }
    }
    for format in ["ir", "pseudo", "ir-json"] {
        let mut flags = vec!["inspect","--elf",elf,"--function","inline_decode","--specialize","rsp=0x7fff0000fff8",
            "--closed-image","--saturate","--format",format];
        if format == "pseudo" { flags.push("--smt-prune"); }
        let cli = cli_output(&flags);
        let tool = mcp.tool("specialize_function", json!({"target":"inline_decode","regs":{"rsp":"0x7fff0000fff8"},
            "closed_image":true,"saturate":true,"smt_prune":format=="pseudo","format":format}), false);
        assert_tool_bytes(&tool, &cli);
        if format == "ir" {
            let path = dir.join("residual.ir");
            fs::write(&path, &cli).expect("residual IR");
            assert!(cli.contains("summarized_calls=1") && cli.contains("call 0:bv32"), "{cli}");
            let with_mxcsr = cli_output(&["eval","--elf",elf,"--entry","inline_decode","--ir",path_text(&path),
                "--assume-default-mxcsr","--format","json"]);
            let replay = mcp.tool("eval_ir", json!({"entry":"inline_decode","ir":cli,
                "assume_default_mxcsr":true,"format":"json"}), false);
            assert_tool_bytes(&replay, &with_mxcsr);
            let result: Value = serde_json::from_str(&with_mxcsr).expect("MXCSR replay");
            assert_eq!(result["contracts"]["assume_default_mxcsr"], true);
            assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
            for output_format in ["json", "text"] {
                let eval = cli_output(&["eval","--elf",elf,"--entry","inline_decode","--ir",path_text(&path),
                    "--format",output_format]);
                let replay = mcp.tool("eval_ir", json!({"entry":"inline_decode","ir":cli,"format":output_format}), false);
                assert_tool_bytes(&replay, &eval);
                if output_format == "json" {
                    let result: Value = serde_json::from_str(&eval).expect("replay");
                    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
                    assert_eq!(result["final_regs"]["rax"], "0x7");
                }
            }
        }
    }
    for (flag, reason) in [("strict_flat_memory", "strict flat memory"), ("full_memory", "non-normal memory contract")] {
        let mut args = json!({"target":"masked_result","direction":"backward","seed":"reg:rax","format":"text"});
        args[flag] = json!(true);
        let body = mcp.tool("slice_function", args, false);
        assert!(output(&body).contains(reason), "{}", output(&body));
    }
    mcp.finish();
}

#[test]
fn pc_only_inspection_does_not_load_qidx_source_rows() {
    let dir = TempDir::new();
    let elf_path = dir.join("guest.elf");
    let archive = dir.join("source.index");
    let cache = dir.join("source.qidx");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    cli_output(&["inspect","--elf",elf,"--index-all","--index-out",path_text(&archive)]);
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache).expect("QIDX");
    let mut mcp = Client::start(&["--elf",elf,"--index",path_text(&archive),"--cache",path_text(&cache)]);
    mcp.initialize("2025-11-25");
    // Keep the validated header, but make an eager full load fail.
    let source = fs::read(&archive).expect("archive");
    let first = source.iter().position(|&b| b == b'\n').expect("header line");
    fs::write(&archive, &source[..=first]).expect("truncate archive in place");
    let target = "0x4010c0";
    let slice = mcp.tool("slice_function", json!({"target":target,"direction":"backward","seed":"return"}), false);
    assert_tool_bytes(&slice, &cli_output(&["inspect","--elf",elf,"--entry",target,"--slice-to","return"]));
    let specialize = mcp.tool("specialize_function", json!({"target":target,"regs":{"rdi":42}}), false);
    assert_tool_bytes(&specialize, &cli_output(&["inspect","--elf",elf,"--entry",target,"--specialize","rdi=42"]));
    mcp.tool("export_ir", json!({"target":target}), true);
    mcp.finish();
}

const MBA: &str = "fn @workbench(%a: bv32, %7: bv32) -> bv32 {
entry:
    %x: bv32 = xor %a, %7
    %y: bv32 = and %a, %7
    %twice: bv32 = mul 2:bv32, %y
    %sum: bv32 = add %x, %twice
    %succ: bv32 = add %a, 1:bv32
    %product: bv32 = mul %a, %succ
    %low: bv32 = and %product, 1:bv32
    %odd: bv1 = ne %low, 0:bv32
    br_if %odd, dead, good
dead:
    ret 99:bv32
good:
    ret %sum
}";

#[test]
fn inline_opt_and_eval_match_cli_before_and_after_pruning() {
    let dir = TempDir::new();
    let source = dir.join("original.ir");
    let residual = dir.join("optimized.ir");
    fs::write(&source, MBA).expect("original IR");
    let mut mcp = Client::start(&[]);
    let mut optimized = None;
    let cli = cli_output(&["opt",path_text(&source),"--probe","--validate"]);
    let tool = mcp.tool("opt_ir", json!({"ir":MBA,"probe":true,"validate":true,"format":"ir"}), false);
    assert_tool_bytes(&tool, &cli);
    assert!(cli.contains("// Opt probe: Validated"), "{cli}");
    for format in ["ir", "pseudo", "ir-json"] {
        let cli = cli_output(&["opt",path_text(&source),"--simplify","--cse","--saturate","--smt-prune","--format",format]);
        let tool = mcp.tool("opt_ir", json!({"ir":MBA,"simplify":true,"cse":true,"saturate":true,"smt_prune":true,"format":format}), false);
        assert_tool_bytes(&tool, &cli);
        if format == "ir" {
            let f = ir_core::text::parse(output(&tool)).expect("optimized L1");
            use ir_core::ast::{Binary, Op, Term};
            assert!(f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Binary(Binary::Add)));
            assert!(!f.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. })));
            assert!(!output(&tool).contains("xor"));
            fs::write(&residual, &cli).expect("optimized IR");
            optimized = Some(cli);
        }
    }
    for format in ["ir", "pseudo", "ir-json"] {
        let cli = cli_output(&["opt",path_text(&source),"--specialize","--simplify","--cse","--saturate","--smt-prune","--validate","--format",format]);
        let tool = mcp.tool("opt_ir", json!({"ir":MBA,"specialize":true,"simplify":true,"cse":true,"saturate":true,
            "smt_prune":true,"validate":true,"format":format}), false);
        assert_tool_bytes(&tool, &cli);
        assert!(cli.contains("fixed_point") || cli.contains("budget_exhausted"), "{cli}");
        assert!(cli.contains("validated") || cli.contains("Validated"), "{cli}");
    }
    for (file, ir, arg) in [(&source, MBA, "%a"), (&residual, optimized.as_deref().expect("residual"), "p0")] {
        for format in ["json", "text"] {
            let cli = cli_output(&["eval","--ir",path_text(file),"--arg",&format!("{arg}=245"),"--arg","p1=0x80","--abi","sysv",
                "--reg","rdi=0xbeef","--buf-hex","rsi=0501","--inspect-mem","rsi:2","--max-steps","1000","--format",format]);
            let tool = mcp.tool("eval_ir", json!({"ir":ir,"args":{(arg):245,"p1":"0x80"},"abi":"sysv","regs":{"rdi":"0xbeef"},
                "buffers":{"rsi":"0501"},"inspect_mem":["rsi:2"],"max_steps":1000,"format":format}), false);
            assert_tool_bytes(&tool, &cli);
            if format == "json" {
                let result: Value = serde_json::from_str(output(&tool)).expect("eval result");
                assert_eq!(result["return_values"], json!(["0x175"]));
                assert_eq!(result["inspected_memory"][0]["preview"]["hex"], "0501");
            }
        }
    }
    mcp.finish();
}

#[test]
fn scaffold_and_learn_tuple_and_mealy_outputs_match_the_cli() {
    let dir = TempDir::new();
    let (elf, index, file) = (dir.join("machine.elf"), dir.join("machine.index"), dir.join("machine.json"));
    let (elf, index, file) = (path_text(&elf), path_text(&index), path_text(&file));
    let mut image = eval_elf::image();
    // Read and update both fields, returning the input independently of state.
    let code = [0x8b,0x07,0x89,0x07,0x0f,0xb7,0x47,8,0x83,0xf0,1,0x66,0x89,0x47,8,0x89,0xf0,0xc3];
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(elf, image).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    let mut snapshot = Index::read(fs::read(index).expect("archive").as_slice()).expect("validated index");
    let pc = snapshot.functions.iter().find(|f| f.name == "opaque").expect("state handler").entry;
    let alias = "dispatch(int, int)";
    for name in [alias, "-h", "--named"] { snapshot.function_aliases.push((name.into(), pc)); }
    snapshot.function_aliases.sort_unstable();
    snapshot.write(File::create(index).expect("archive")).expect("write alias");
    let mut mcp = Client::start(&["--index",index]);
    let cli = cli_output(&["learn","--scaffold","--index",index,"--handler",alias,"--handler","input_dependent"]);
    assert_tool_bytes(&mcp.tool("scaffold_machine",json!({"handlers":[alias,"input_dependent"]}),false), &cli);
    assert_eq!(serde_json::from_str::<Value>(&cli).expect("starter")["handlers"], json!(["0x401150","0x401180"]));
    for (flag, name, args) in [
        ("--entry","-h",json!({"entry":"-h"})),
        ("--handler","--named",json!({"handlers":["--named"]})),
        ("--handlers","--named",json!({"handlers":["--named"]})),
    ] {
        let cli = cli_output(&["learn","--scaffold","--index",index,flag,name]);
        assert_tool_bytes(&mcp.tool("scaffold_machine",args,false), &cli);
    }
    for selector in ["x\nx", "  ", &"ü".repeat(513)] {
        let cli = binary().args(["learn","--scaffold","--index",index,"--handler",selector]).output().expect("run CLI");
        assert!(!cli.status.success());
        let reply = mcp.request("tools/call",json!({"name":"scaffold_machine","arguments":{"handlers":[selector]}}));
        assert_eq!(reply["error"]["code"], -32602);
        let reason = "printable nonempty selector up to 1024 bytes";
        assert!(String::from_utf8_lossy(&cli.stderr).contains(reason));
        assert!(reply["error"]["message"].as_str().expect("diagnostic").contains(reason));
    }
    for (flag, args) in [("--entry",json!({"entry":"opaque"})), ("--handlers",json!({"handlers":["opaque"]}))] {
        let cli = cli_output(&["learn","--scaffold","--index",index,flag,"opaque","--format","json"]);
        assert_tool_bytes(&mcp.tool("scaffold_machine",args,false), &cli);
        let starter: Value = serde_json::from_str(&cli).expect("starter");
        assert_eq!(starter["abi"], "sysv");
        assert_eq!(starter["states"][1]["offset"], 8, "{starter}");
        assert_eq!(starter["inputs"][0]["register"], "rsi");
    }
    mcp.finish();
    let mut mcp = Client::start(&["--elf",elf]);
    for domain in ["values","range"] {
        let contract = json!({"initial":[0,"0x0"],"states":[{"name":"mode","reg":"rdi","offset":0,"width":32},
            {"name":"bit","reg":"rdi","offset":8,"width":16}],"registers":{"rdi":"0x200000"},"handlers":["0x401150"],
            "observe":[{"name":"ret","register":"rax","width":32},{"name":"copy","address":"0x200008","width":16}],
            "inputs":[{"name":"input","register":"rsi","width":8,(domain):[0,1]}],"max_states":2});
        fs::write(file,contract.to_string()).expect("contract");
        let cli = cli_output(&["learn",file,"--elf",elf,"--format","json"]);
        assert_tool_bytes(&mcp.tool("learn_machine",json!({"contract":contract,"format":"json"}),false), &cli);
        let result: Value = serde_json::from_str(&cli).expect("result");
        assert_eq!(result["machine"]["states"], json!([[0,0],[0,1]]));
        let rows = result["machine"]["transitions"].as_array().expect("rows");
        for (src, dst) in [(0,1),(1,0)] {
            for input in 0..=1 {
                assert!(rows.iter().any(|r| r["state"] == json!([0,src]) && r["output"]["next"] == json!([0,dst])
                    && r["output"]["observed"] == json!([input,dst])), "{result}");
            }
        }
    }
    mcp.finish();
}

fn machine_contract() -> Value {
    json!({
        "entry":"0x401360", "initial":0, "state":{"reg":"rdi","offset":-8,"width":32},"registers":{"rdi":"0x500008"},
        "inputs":[{"name":"byte","register":"rsi","width":8,"domain":"full"}],
    })
}

#[test]
fn inline_machine_learning_matches_cli_symbolic_equivalence() {
    let dir = TempDir::new();
    let elf = dir.join("machine.elf");
    let file = dir.join("machine.json");
    let mut image = eval_elf::image();
    let code = [0x31, 0xc0, 0x40, 0x80, 0xfe, 0x7e, 0x0f, 0x94, 0xc0, 0x89, 0x47, 0xf8, 0xc3];
    image[0x1360..0x1360 + code.len()].copy_from_slice(&code); // state := sil == 0x7e
    fs::write(&elf, image).expect("ELF fixture");
    let elf = path_text(&elf);
    let contract = machine_contract();
    fs::write(&file, contract.to_string()).expect("CLI-only contract file");
    let mut mcp = Client::start(&["--elf",elf]);
    for format in ["json", "text"] {
        let cli = cli_output(&["learn",path_text(&file),"--elf",elf,"--assume-default-mxcsr","--include-initial-data","--format",format]);
        let tool = mcp.tool("learn_machine", json!({"contract":contract,"assume_default_mxcsr":true,
            "include_initial_data":true,"format":format}), false);
        assert_tool_bytes(&tool, &cli);
        if format == "json" {
            let result: Value = serde_json::from_str(output(&tool)).expect("learn result");
            assert_eq!(result["equivalence"], "unsat-lifted-ir");
            assert_eq!(result["machine"]["states"], json!([0,1]));
        }
    }
    mcp.finish();
}

#[test]
fn analysis_tools_reject_unsafe_request_shapes_and_unbound_images() {
    let mut mcp = Client::start(&[]);
    for (tool, arguments) in [
        ("slice_function", json!({"target":"masked_result","direction":"backward","seed":"return"})),
        ("specialize_function", json!({"target":"masked_result","regs":{"rdi":1}})),
        ("learn_machine", json!({"contract":machine_contract()})),
    ] {
        assert!(output(&mcp.tool(tool, arguments, true)).contains("no guest image was bound at MCP startup"));
    }
    let mut rejected = |tool: &str, arguments: Value| {
        let response = mcp.request("tools/call", json!({"name":tool,"arguments":arguments}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
        response["error"]["message"].as_str().expect("diagnostic").to_owned()
    };
    for tool in ["opt_ir", "eval_ir"] {
        for ir in ["".into(), "not IR".into(), "à".repeat(128 * 1024 + 1)] {
            rejected(tool, json!({"ir":ir}));
        }
        let wrong_type = "fn @invalid() -> bv8 { entry:\n ret 1:bv32\n}";
        rejected(tool, json!({"ir":wrong_type}));
        rejected(tool, json!({"ir":MBA,"path":"/dev/null"}));
    }
    for max_steps in [0, 1_000_001] { rejected("eval_ir", json!({"ir":MBA,"max_steps":max_steps})); }
    let regs: serde_json::Map<_, _> = (0..65).map(|id| (format!("r{id}"), json!(1))).collect();
    let buffers: serde_json::Map<_, _> = (0..9).map(|id| (format!("r{id}"), json!(4))).collect();
    rejected("eval_ir", json!({"ir":MBA,"regs":regs}));
    rejected("eval_ir", json!({"ir":MBA,"args":regs}));
    rejected("eval_ir", json!({"ir":MBA,"buffers":buffers}));
    rejected("eval_ir", json!({"ir":MBA,"inspect_mem":vec!["r0:1"; 9]}));
    rejected("specialize_function", json!({"target":"masked_result","regs":regs}));
    rejected("specialize_function", json!({"target":"masked_result","inline_leaves":true}));
    rejected("specialize_function", json!({"target":"masked_result","regs":{"rdi":1},"smt_prune":true,"format":"ir"}));
    rejected("eval_ir", json!({"ir":MBA,"entry":"masked_result"}));
    rejected("eval_ir", json!({"ir":MBA,"inputs":{"0":0}}));
    for seed in ["", "\u{0085}", &"a".repeat(1025)] {
        rejected("slice_function", json!({"target":"masked_result","direction":"forward","seed":seed}));
    }
    for field in ["target", "seed"] {
        let mut args = json!({"target":"masked_result","direction":"backward","seed":"return"});
        args[field] = json!("é".repeat(513));
        assert!(rejected("slice_function", args).contains("1024 bytes"));
    }
    for bodies in [Value::Null, json!({}), json!({"0x401360":"/dev/null"})] {
        let mut contract = machine_contract();
        contract["bodies"] = bodies;
        assert!(rejected("learn_machine", json!({"contract":contract})).contains("filesystem paths"));
    }
    let mut contract = machine_contract();
    contract["state"]["path"] = json!("/dev/null");
    rejected("learn_machine", json!({"contract":contract}));
    let mut contract = machine_contract();
    contract["inputs"] = Value::Array((0..9).map(|_| contract["inputs"][0].clone()).collect());
    assert!(rejected("learn_machine", json!({"contract":contract})).contains("at most 8 inputs"));
    mcp.finish();
}

#[test]
fn each_new_analysis_renderer_obeys_the_output_byte_cap() {
    let dir = TempDir::new();
    let elf = dir.join("bounded.elf");
    let mut image = eval_elf::image();
    image[0x1360] = 0xc3; // identity state machine
    fs::write(&elf, image).expect("ELF fixture");
    let mut mcp = Client::start(&["--elf",path_text(&elf),"--max-output-bytes","32"]);
    for (tool, arguments) in [
        ("slice_function", json!({"target":"masked_result","direction":"backward","seed":"return"})),
        ("specialize_function", json!({"target":"masked_result","regs":{"rdi":"0x42"}})),
        ("opt_ir", json!({"ir":MBA})),
        ("eval_ir", json!({"ir":MBA,"args":{"%a":2,"p1":4}})),
        ("learn_machine", json!({"contract":machine_contract()})),
    ] {
        let body = mcp.tool(tool, arguments, false);
        assert_eq!(body["truncated"], true, "{tool}: {body}");
        assert_eq!(output(&body).len(), 32, "{tool}: {body}");
        assert!(body["original_bytes"].as_u64().expect("reported size") > 32);
    }
    mcp.finish();
}

#[test]
fn startup_console_images_match_native_slice_and_specialize() {
    let dir = TempDir::new();
    let gba = dir.join("raw.gba");
    let n64 = dir.join("boot.z64");
    let mut arm = vec![0; 0x108];
    arm[0x100..0x104].copy_from_slice(&0xe280_0001u32.to_le_bytes()); // add r0, r0, #1
    arm[0x104..].copy_from_slice(&0xe12f_ff1eu32.to_le_bytes()); // bx lr
    fs::write(&gba, arm).expect("raw cartridge fixture");
    let mut mips = vec![0; 0x100c];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x2482_0001), (0x1004, 0x03e0_0008)] {
        mips[offset..offset+4].copy_from_slice(&word.to_be_bytes()); // addiu v0, a0, 1; jr ra; nop
    }
    fs::write(&n64, mips).expect("boot payload fixture");
    for (kind, path, entry, reg, cli) in [
        ("--real", path_text(&gba), "0x08000100", "r0", vec!["inspect","--rom",path_text(&gba),"--arm"]),
        ("--n64", path_text(&n64), "0x80004200", "$a0", vec!["n64","--n64",path_text(&n64)]),
    ] {
        let mut mcp = Client::start(&[kind, path]);
        let exported = cli_output(&[&cli[..], &["--entry",entry,"--root-only","--format","ir-json",
            "--mem2reg","--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("export_ir",json!({"target":entry,"mem2reg":true,"assume_aligned_loads":true}), false), &exported);
        let pseudo = cli_output(&[&cli[..], &["--entry",entry,"--root-only","--format","pseudo",
            "--mem2reg","--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":entry,"mem2reg":true,"assume_aligned_loads":true}), false), &pseudo);
        let seed = format!("reg:{reg}");
        let slice = cli_output(&[&cli[..], &["--entry",entry,"--slice-from",&seed,"--format","json","--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("slice_function", json!({"target":entry,"direction":"forward","seed":seed,
            "format":"json","assume_aligned_loads":true}), false), &slice);
        let binding = format!("{reg}=12");
        let spec = cli_output(&[&cli[..], &["--entry",entry,"--specialize",&binding,"--format","ir-json"]].concat());
        assert_tool_bytes(&mcp.tool("specialize_function", json!({"target":entry,"regs":{(reg):12},"format":"ir-json"}), false), &spec);
        let closed = cli_output(&[&cli[..], &["--entry",entry,"--specialize",&binding,"--closed-image","--format","ir"]].concat());
        assert_tool_bytes(&mcp.tool("specialize_function", json!({"target":entry,"regs":{(reg):12},
            "closed_image":true,"format":"ir"}), false), &closed);
        mcp.finish();
    }
}

#[test]
fn sandboxed_transforms_reject_replacement_index_paths() {
    let dir = TempDir::new();
    let elf = dir.join("guest.elf");
    let index = dir.join("startup.index");
    let unrelated = dir.join("replacement.index");
    let (elf, index) = (path_text(&elf), path_text(&index));
    fs::write(elf, eval_elf::image()).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    symbol_index(&unrelated, 'a', &["different_image"]);
    for (startup, flags) in [(true, vec!["--elf",elf,"--index",index]), (false, vec!["--elf",elf])] {
        let mut mcp = Client::start(&flags);
        let requests = [
            ("slice_function", json!({"target":"masked_result","direction":"backward","seed":"return"})),
            ("specialize_function", json!({"target":"masked_result","regs":{"rdi":1}})),
        ];
        let before = requests.iter().map(|(tool, args)| mcp.tool(tool, args.clone(), false)).collect::<Vec<_>>();
        let rejected = mcp.request("tools/call", json!({"name":"open_index","arguments":{"index_path":unrelated}}));
        assert_eq!(rejected["error"]["code"], -32602, "{rejected}");
        for ((tool, args), expected) in requests.into_iter().zip(before) {
            assert_eq!(mcp.tool(tool, args, false), expected);
            assert_eq!(expected["metadata"].is_object(), startup);
        }
        mcp.finish();
    }
}

#[test]
fn inline_eval_meters_lane_work_and_bounds_inline_width() {
    let dir = TempDir::new();
    let file = dir.join("lanes.ir");
    let ir = "fn @lanes() -> () { entry:\n jump again\n again:\n %v: bv128 = lane_map[bv1, xor] 1:bv128, 2:bv128\n jump again\n}";
    fs::write(&file, ir).expect("lane work fixture");
    let cli = cli_output(&["eval","--ir",path_text(&file),"--max-steps","140","--format","json"]);
    let mut mcp = Client::start(&[]);
    let tool = mcp.tool("eval_ir", json!({"ir":ir,"max_steps":140,"format":"json"}), false);
    assert_tool_bytes(&tool, &cli);
    let run: Value = serde_json::from_str(output(&tool)).expect("eval result");
    assert_eq!(run["verdict"]["kind"], "StepLimit");
    assert_eq!(run["steps"], 130); // entry and backedge plus one 128-lane map
    for (width, diagnostic) in [(65535, "bit width"), (512, "lane count")] {
        let large = ir.replace("128", &width.to_string());
        for tool in ["opt_ir", "eval_ir"] {
            let reply = mcp.request("tools/call", json!({"name":tool,"arguments":{"ir":large}}));
            assert_eq!(reply["error"]["code"], -32602, "{reply}");
            assert!(reply["error"]["message"].as_str().expect("diagnostic").contains(diagnostic), "{reply}");
        }
    }
    mcp.finish();
}

#[test]
fn inline_eval_rejects_amplified_return_signatures() {
    let mut mcp = Client::start(&[]);
    let returns = "bv1024,".repeat(19_999) + "bv1024";
    let values = "%v,".repeat(19_999) + "%v";
    let wide_return = format!("fn @amplified(%v: bv1024) -> ({returns}) {{ entry:\n ret {values}\n}}");
    assert!(wide_return.len() < 256 * 1024);
    let reply = mcp.request("tools/call", json!({"name":"eval_ir","arguments":{"ir":wide_return,"args":{"p0":"0xffff"}}}));
    assert_eq!(reply["error"]["code"], -32602, "{reply}");
    assert!(reply["error"]["message"].as_str().expect("diagnostic").contains("64 return values"), "{reply}");
    mcp.finish();
}

#[test]
fn invalid_inline_learning_contracts_fail_before_image_lifting() {
    let dir = TempDir::new();
    let elf_path = dir.join("validation.elf");
    fs::write(&elf_path, eval_elf::image()).expect("fixture");
    let mut mcp = Client::start(&["--elf",path_text(&elf_path)]);
    for (path, value, reason) in [
        ("/abi", Value::Null, "abi must not be null"),
        ("/assume_disjoint", json!(vec![16; 129]), "128 items"),
        ("/state/width", json!(0), "state: cell width"),
        ("/state/offset", json!("0xffffffffffffffff"), "overflows"),
        ("/inputs/0/width", json!(0), "input width"),
        ("/inputs/0/domain", json!("not_full"), "specify exactly one"),
        ("/inputs/0/domain", Value::Null, "domain must not be null"),
    ] {
        let mut contract = machine_contract();
        contract["entry"] = json!("missing_image_symbol");
        if let Some(slot) = contract.pointer_mut(path) { *slot = value; }
        else { contract[&path[1..]] = value; }
        let reply = mcp.request("tools/call", json!({"name":"learn_machine","arguments":{"contract":contract}}));
        assert_eq!(reply["error"]["code"], -32602, "{reply}");
        assert!(reply["error"]["message"].as_str().expect("diagnostic").contains(reason), "{reply}");
    }
    mcp.finish();
}

#[test]
fn learning_refuses_elf_relocations_before_and_after_decoding() {
    let dir = TempDir::new();
    let file = dir.join("relocated.elf");
    let contract_path = dir.join("contract.json");
    let contract = json!({"initial":0,"entry":"decrypt","state":{"register":"rax","width":1}});
    fs::write(&contract_path, contract.to_string()).expect("contract");
    for (offset, first) in [(0, 0x06), (2, 0x48)] {
        let mut bytes = eval_elf::relro_with_external_function();
        bytes[0x2300..0x2308].copy_from_slice(&(eval_elf::DECRYPT + 10 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // unresolved IRELATIVE
        bytes[0x10c0..0x10d5].copy_from_slice(&[
            0x85, 0xff, 0x75, 6, 0xb8, 1, 0, 0, 0, 0xc3, // test edi,edi; jne relocated; return 1
            first, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
        ]);
        fs::write(&file, bytes).expect("text relocation fixture");
        let file = path_text(&file);
        let cli = cli_output(&["learn",path_text(&contract_path),"--elf",file,"--base","0","--format","json"]);
        let mut mcp = Client::start(&["--elf",file,"--base","0"]);
        assert_tool_bytes(&mcp.tool("learn_machine", json!({"contract":contract,"format":"json"}), false), &cli);
        let learned: Value = serde_json::from_str(&cli).expect("learned state");
        assert_eq!(learned["machine"]["states"], json!([0,1]));
        let mut reachable = contract.clone();
        reachable["registers"] = json!({"rdi":1});
        let result = mcp.tool("learn_machine", json!({"contract":reachable}), true);
        assert!(output(&result).contains("Unimplemented"), "{result}");
        mcp.finish();
    }
}

fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}

#[test]
fn n64_decompile_limits_include_only_the_requested_discovery_scope() {
    let dir = TempDir::new();
    let rom = dir.join("callee.z64");
    // jal 0x80004210; nop; jr ra; nop; callee: jr ra; addiu v0,zero,7
    fs::write(&rom, boot_payload(&[0x0c00_1084, 0, 0x03e0_0008, 0, 0x03e0_0008, 0x2402_0007])).expect("ROM");
    let rom = path_text(&rom);
    let mut mcp = Client::start(&["--n64",rom]);
    let args = ["n64","--n64",rom,"--entry","0x80004200","--format","pseudo"];
    let default = cli_output(&args);
    let one = cli_output(&[&args[..], &["--max-functions","1"]].concat());
    assert!(default.matches("fn ").count() > one.matches("fn ").count(), "{default}\n{one}");
    assert_tool_bytes(&mcp.tool("decompile_pseudo",json!({"target":"0x80004200","root_only":false}),false), &default);
    assert_tool_bytes(&mcp.tool("decompile_pseudo",json!({"target":"0x80004200","root_only":false,"max_functions":1}),false), &one);
    mcp.finish();
}

#[test]
fn learning_rejects_resets_and_finite_or_symbolic_stores_into_cached_boot_code() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let file = dir.join("contract.json");
    // sw a1,0(a0); jr ra; nop. Write to a decoded delay-slot byte rather than the entry word.
    fs::write(&rom, boot_payload(&[0xac85_0000, 0x03e0_0008, 0])).expect("fixture");
    let rom = path_text(&rom);
    let mut mcp = Client::start(&["--n64",rom]);
    let contract = json!({"entry":"0x80004200","initial":0,"state":{"register":"v0","width":8},
        "registers":{"a0":"0xffffffff80004208"}});
    let mut reset = contract.clone();
    reset["memory"] = json!([{"address":"0x80004204","width":8,"value":0}]);
    let mut symbolic = contract.clone();
    symbolic["inputs"] = json!([{"name":"byte","register":"a1","width":8,"domain":"full"}]);
    for (contract, reason) in [(reset,"overlaps decoded boot code"), (contract,"write to decoded boot code"),
        (symbolic,"write to immutable bytes or decoded boot code")] {
        fs::write(&file, contract.to_string()).expect("contract");
        let cli = eval_elf::invoke(&["learn",path_text(&file),"--n64",rom]);
        assert!(!cli.status.success() && String::from_utf8_lossy(&cli.stderr).contains(reason), "{cli:?}");
        let result = mcp.tool("learn_machine", json!({"contract":contract}), true);
        assert!(output(&result).contains(reason), "{result}");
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
    cli_output(&["inspect","--elf",elf,"--assume-default-mxcsr","--index-all","--index-out",assumed_idx]);
    for (index, request_mxcsr) in [(elf_idx, true), (assumed_idx, false)] {
        let mut mcp = Client::start(&["--elf",elf,"--index",index]);
        for tool in ["decompile_pseudo", "export_ir"] {
            let body = mcp.tool(tool, json!({"target":"masked_result","assume_default_mxcsr":request_mxcsr}), true);
            assert!(output(&body).contains("another loader model, load base, or analysis contract"), "{body}");
        }
        mcp.finish();
    }
    let rom = dir.join("boot.z64");
    let index = dir.join("immutable.index");
    let (rom, index) = (path_text(&rom), path_text(&index));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0])).expect("N64 fixture");
    cli_output(&["n64","--n64",rom,"--immutable-boot-payload","--index-all","--index-out",index]);
    let mut mcp = Client::start(&["--n64",rom,"--index",index]);
    for (tool, args) in [
        ("decompile_pseudo", json!({"target":"0x80004200"})),
        ("export_ir", json!({"target":"0x80004200"})),
        ("slice_function", json!({"target":"0x80004200","direction":"backward","seed":"return"})),
    ] {
        let body = mcp.tool(tool, args, true);
        assert!(output(&body).contains("snapshot immutable boot payload contract differs from the live view"), "{body}");
    }
    mcp.finish();
}

#[test]
fn boot_rom_audit_uses_only_complete_admitted_words_and_discloses_the_premise() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let index = dir.join("boot.index");
    let (rom, index) = (path_text(&rom), path_text(&index));
    let words = [0x2c81_0002, 0x1020_0007, 0, 0x0004_5080, 0x3c01_8000, 0x002a_0821,
        0x8c2a_423c, 0x0140_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0,
        0x8000_422c, 0x8000_4234, 0x8000_5000];
    fs::write(rom, boot_payload(&words)).expect("write boot ROM");
    for (end, expected) in [("", 0), ("80004246", 0), ("80004248", 1), ("80004254", 0), ("80004258", 1)] {
        if end == "80004254" {
            let mut wide = words[..15].to_vec();
            wide[3] = 0x0004_50c0;
            wide[6] = 0xdc2a_4240;
            wide.extend([0, u32::MAX, 0x8000_422c, u32::MAX, 0x8000_4234, u32::MAX, 0x8000_5000]);
            fs::write(rom, boot_payload(&wide)).expect("write 64-bit pointer table");
        }
        let mut args = vec!["n64", "--n64", rom, "--index-all", "--index-out", index];
        let range = format!("8000423c..{end}");
        if !end.is_empty() { args.extend(["--immutable-boot-rodata", &range]); }
        cli_output(&args);
        let mut mcp = Client::start(&["--n64", rom, "--index", index]);
        let cli = cli_output(&["audit", index, "--rom-table-targets", "--n64", rom, "--format", "json"]);
        assert_tool_bytes(&mcp.tool("audit", json!({"mode":"rom_table_targets", "format":"json"}), false), &cli);
        let report: Value = serde_json::from_str(&cli).expect("ROM report");
        assert_eq!(report["ram_target_count"], expected, "{report}");
        assert_eq!(report["boot_rodata"].is_array(), !end.is_empty());
        if expected != 0 {
            assert_eq!(report["ram_targets"][0]["target"], "0xffffffff80005000");
            assert_eq!(report["ram_targets"][0]["guard"], "guarded_locally");
            assert_eq!(report["ram_targets"][0]["stride"], if end == "80004258" { 8 } else { 4 });
            let why = cli_output(&["why", "--indirect-site", "--index", index, "--site", "0xffffffff8000421c", "--format", "json"]);
            assert_tool_bytes(&mcp.tool("explain_why", json!({"kind":"indirect_site","site":"0xffffffff8000421c","format":"json"}), false), &why);
            let report: Value = serde_json::from_str(&why).expect("why");
            assert_eq!(report["entry"][1], "0xffffffff80004200");
            assert_eq!(report["observations"][0]["site"]["source"][1], "0xffffffff8000421c");
        }
        mcp.finish();
    }
}

#[test]
fn bound_n64_checks_preserve_unaligned_hex_project_names() {
    let dir = TempDir::new();
    let rom = dir.join("named.z64");
    let project = dir.join("project");
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007, 0x03e0_0008, 0x2402_0009]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("boot ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32"}).to_string()).expect("manifest");
    let entries = [("0x0001",0xffff_ffff_8000_4200u64,7), ("0x1",0xffff_ffff_8000_4208,9)];
    let facts = entries.map(|(name, pc, _)| json!({"address":[0,pc],"name":name}).to_string());
    fs::write(project.join("facts/entries.jsonl"), facts.join("\n")).expect("entries");
    let index = dir.join("boot.index");
    let idx = path_text(&index);
    cli_output(&["n64", "--n64", path_text(&rom), "--project", path_text(&project), "--index-all", "--index-out", idx]);
    let cli = cli_output(&["audit", idx, "--arithmetic-anomalies", "--n64", path_text(&rom), "--format", "json"]);
    let mut projected = Client::start(&["--n64", path_text(&rom), "--index", idx, "--project", path_text(&project)]);
    assert_tool_bytes(&projected.tool("audit", json!({"mode":"arithmetic_anomalies", "format":"json"}), false), &cli);
    projected.finish();
    let mut client = Client::start(&["--n64",path_text(&rom),"--project",path_text(&project)]);
    for (name, pc, value) in entries {
        let body = client.tool("check_assert", json!({
            "target": name, "query":format!("return:reg2=={value}"), "format":"json"
        }), false);
        let report: Value = serde_json::from_str(output(&body)).expect("check report");
        assert_eq!(report["subject"]["entry"], name, "{report}");
        assert_eq!(report["subject"]["entry_address"], json!([0,pc]), "{report}");
        assert_eq!(report["verdict"], "holds", "{report}");
    }
    for target in ["missing@0x80004200", "0x1@0x80004200"] {
        let reject = client.tool("check_assert", json!({"target":target,"query":"return:reg2==7"}), true);
        assert!(output(&reject).contains("no matching project entry"), "{reject}");
    }
    let qualified = client.tool("check_assert",
        json!({"target":"0x0001@0x80004200/ctx0","query":"return:reg2==7","format":"json"}), false);
    let qualified: Value = serde_json::from_str(output(&qualified)).expect("check report");
    assert_eq!(qualified["verdict"], "holds", "{qualified}");
    let invalid = client.request("tools/call",json!({"name":"check_reach","arguments":{"target":"0x0001","query":"bb0","emit_seed":true}}));
    assert_eq!(invalid["error"]["code"],-32602);
    let seed = dir.join("mips.seed");
    let (rom,seed) = (path_text(&rom),path_text(&seed));
    let failure = eval_elf::invoke(&["check","--n64",rom,"--entry","0x80004200","--project",path_text(&project),"--reach","bb0","--emit-seed",seed]);
    assert!(!failure.status.success() && !Path::new(seed).exists());
    cli_output(&["check","--n64",rom,"--entry","0x80004200","--reach","bb0","--emit-seed",seed]);
    for entry in ["0x80004200","0xffffffff80004200"] {
        let output = cli_output(&["eval","--n64",rom,"--entry",entry,"--seed",seed,"--format","json"]);
        assert_eq!(serde_json::from_str::<Value>(&output).expect("replayed")["verdict"],"reached");
    }
    assert!(!eval_elf::invoke(&["eval","--n64",rom,"--entry","0x80004208","--seed",seed]).status.success());
    client.finish();
}

#[test]
fn bound_object_queries_resolve_project_aliases_like_cli() {
    let dir = TempDir::new();
    let (rom, project, archive) = (dir.join("named.z64"), dir.join("project"), dir.join("named.index"));
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32"}).to_string()).expect("manifest");
    let entry = Pc(0, 0xffff_ffff_8000_4200);
    let project_only = Pc(0, entry.1 + 4);
    fs::write(project.join("facts/entries.jsonl"), format!("{}\n{}\n",
        json!({"address":entry,"name":"ProjectAlias"}), json!({"address":project_only,"name":"ProjectOnly"}))).expect("aliases");
    let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "mips", "o32", Default::default()),
        ..Default::default() }, functions: vec![FunctionSummary { entry, name: "original".into(), ..Default::default() }], ..Default::default() };
    index.write(File::create(&archive).expect("archive")).expect("index");
    let mut overlay = ir_index::overlay::Overlay::new(&sha).expect("overlay");
    overlay.functions.insert(ir_index::overlay::pc_key(entry).to_string(), ir_index::overlay::FunctionNote {
        name: Some("FromOverlay".into()), ..Default::default()
    });
    overlay.globals.insert(format!("{:#x}", project_only.1), ir_index::overlay::GlobalNote {
        name: Some("OtherGlobal".into()), ..Default::default()
    });
    for addr in ["0x1000", "0x1004"] {
        overlay.globals.insert(addr.into(), ir_index::overlay::GlobalNote {
            name: Some("ProjectOnly".into()), ..Default::default()
        });
    }
    overlay.write_atomic(&project.join("overlay.json")).expect("default overlay");
    let (path, project) = (path_text(&archive), path_text(&project));
    let mut client = Client::start(&["--index", path, "--n64", path_text(&rom), "--project", project]);
    for (flag, name, args) in [
        ("--layout", "query_layout", json!({"selector":"ProjectAlias"})),
        ("--field-accesses", "query_field_accesses", json!({"selector":"ProjectAlias"})),
        ("--touches", "query_touches", json!({"landmarks":["ProjectAlias"]})),
    ] {
        for format in ["text", "json"] {
            let mut args = args.clone();
            args["format"] = json!(format);
            let expected = cli_output(&["query", path, "--project", project, flag, "ProjectAlias", "--format", format]);
            assert_tool_bytes(&client.tool(name, args, false), &expected);
        }
    }
    client.finish();
    let mut client = Client::start(&["--index",path,"--project",project]);
    let seed = client.request("tools/call", json!({
        "name":"check_reach","arguments":{"target":"ProjectAlias","query":"bb0","emit_seed":true}
    }));
    assert_eq!(seed["error"]["code"], -32602, "{seed}");
    assert!(seed.to_string().contains("project or summary overrides"), "{seed}");
    let cli = cli_output(&["query",path,"--project",project,"--list-functions","--format","json"]);
    let address = format!("{:#x}", project_only.1);
    let missing = cli_output(&["query",path,"--project",project,"--address",&address]);
    assert!(missing.contains("ProjectOnly") && missing.contains("no indexed body"), "{missing}");
    assert_eq!(cli_output(&["query",path,"--project",project,"--address","ProjectOnly"]), missing);
    assert_tool_bytes(&client.tool("query_index", json!({"option":"--address","arg":"ProjectOnly"}), false), &missing);
    assert_tool_bytes(&client.tool("query_index", json!({"option":"--address","arg":address}), false), &missing);
    assert!(cli.contains("FromOverlay"),"{cli}");
    assert_tool_bytes(&client.tool("query_index",json!({"option":"--list-functions","format":"json"}),false), &cli);
    for (flag,tool,args) in [
        ("--function","query_function",json!({"selector":"ProjectAlias","format":"json"})),
        ("--call-sites","query_call_sites",json!({"target":"ProjectAlias"})),
        ("--refs-from","query_index",json!({"option":"--refs-from","arg":"ProjectAlias","format":"json"})),
        ("--touches","query_touches",json!({"landmarks":["ProjectAlias"],"format":"json"})),
    ] {
        let expected = cli_output(&["query",path,"--project",project,flag,"ProjectAlias","--format","json"]);
        assert_tool_bytes(&client.tool(tool,args,false),&expected);
    }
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

#[test]
fn n64_mcp_respects_the_cli_function_discovery_limit() {
    let dir = TempDir::new();
    let rom = dir.join("many_calls.z64");
    let mut words = vec![0; 0x240 / 4];
    words[0] = 0x03e0_802d; // daddu s0,ra,zero
    for i in 0..20 {
        let target = 0x8000_4400 + 8 * i as u32;
        // Keep the targets in the normalized boot payload, beyond this root.
        words[1 + 2 * i] = 0x0c00_0000 | ((target >> 2) & 0x03ff_ffff);
    }
    words[41..44].copy_from_slice(&[0x0200_f82d, 0x03e0_0008, 0]); // restore ra; return
    words.resize(0x200 / 4 + 40, 0);
    for i in 0..20 { words[0x200 / 4 + 2 * i] = 0x03e0_0008; }
    fs::write(&rom, boot_payload(&words)).expect("N64 call chain");
    let rom = path_text(&rom);
    let args = ["n64","--n64",rom,"--root-only","--format","pseudo","--verbose"];
    let cli = cli_output(&args);
    let wide = cli_output(&[&args[..], &["--max-functions","256"]].concat());
    assert_ne!(cli, wide, "fixture should expose the nominated discovery limit");
    let mut mcp = Client::start(&["--n64",rom]);
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":"0x80004200","verbose":true}), false), &cli);
    mcp.finish();
}

#[test]
fn inline_eval_charges_only_the_taken_branch_edge() {
    let bindings = (0..32).map(|i| format!("%v{i}: bv64")).collect::<Vec<_>>().join(", ");
    let values = ["0:bv64"; 32].join(", ");
    let ir = format!("fn @branch() -> () {{ entry:\n br_if 1:bv1, cheap, expensive({values})\n cheap:\n ret\n expensive({bindings}):\n ret\n}}");
    let mut mcp = Client::start(&[]);
    let result = mcp.tool("eval_ir", json!({"ir":ir,"max_steps":2,"format":"json"}), false);
    let run: Value = serde_json::from_str(output(&result)).expect("eval result");
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    assert_eq!(run["steps"], 2);
    mcp.finish();
}

#[test]
fn synthesis_steps_match_cli_and_only_cli_can_create_telemetry() {
    let ir = "fn @count(%n: bv8) -> bv8 {
        entry: jump header(0:bv8)
        header(%i: bv8):
            %more: bv1 = ult %i, %n
            br_if %more, body, done
        body:
            %next: bv8 = add %i, 1:bv8
            jump header(%next)
        done: ret %i
    }";
    let dir = TempDir::new();
    let source = dir.join("count.ir");
    fs::write(&source, ir).expect("inline subject");
    let mut mcp = Client::start(&[]);
    let mut traces = Vec::new();
    for (tool, flag, query) in [
        ("check_assert", "--assert", "done:%i == %n"),
        ("check_bounds", "--bounds", "done:%i"),
    ] {
        for format in ["text", "json"] {
            let file = dir.join(&format!("{tool}-{format}.jsonl"));
            let cli = cli_output(&["check", "--ir", path_text(&source), flag, query, "--synthesize",
                "--tactic-telemetry", path_text(&file), "--format", format]);
            let body = mcp.tool(tool, json!({"ir":ir,"query":query,"synthesize":true,"format":format}), false);
            assert_tool_bytes(&body, &cli);
            let trace = fs::read_to_string(file).expect("CLI telemetry");
            if format == "json" {
                let record: Value = serde_json::from_str(&cli).expect("check report");
                let steps: Vec<Value> = trace.lines().map(|line| serde_json::from_str(line).expect("step")).collect();
                assert_eq!(json!(steps), record["observations"][0]["tactics"]);
                assert!(steps.iter().any(|s| s["tactic"] == "goal_recurrence" && s["contributed"] == true), "{cli}");
                assert_eq!(traces.last(), Some(&trace));
            }
            traces.push(trace);
        }
    }
    let disallowed = dir.join("request-path");
    for key in ["tactic_telemetry", "index", "path"] {
        let args = json!({"ir":ir,"query":"done:%i","synthesize":true,(key):disallowed});
        let response = mcp.request("tools/call", json!({"name":"check_bounds","arguments":args}));
        assert_eq!(response["error"]["code"], -32602);
    }
    for synthesize in [false, true] {
        let args = json!({"ir":ir,"query":"done:%i:p0","synthesize":synthesize});
        let response = mcp.request("tools/call", json!({"name":"check_depends_on","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    assert!(!disallowed.exists());
    mcp.finish();

    let image = dir.join("loop.elf");
    fs::write(&image, eval_elf::image()).expect("ELF fixture");
    let mut mcp = Client::start(&["--elf", path_text(&image)]);
    for format in ["text", "json"] {
        let cli = cli_output(&["why", "--elf", path_text(&image), "--symbol", "decrypt", "--bounds", "return:rax",
            "--private-stack", "--synthesize", "--format", format]);
        let body = mcp.tool("explain_why", json!({"target":"decrypt","kind":"smt_proof","site":"return",
            "value":"rax","private_stack":true,"synthesize":true,"format":format}), false);
        assert_tool_bytes(&body, &cli);
        assert!(cli.contains("goal_recurrence"), "{cli}");
    }
    mcp.finish();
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
    let body = mcp.tool("check_bounds", json!({"ir":ir,"query":"dead:%i","synthesize":true,"format":"json"}), false);
    let report: Value = serde_json::from_str(output(&body)).expect("check report");
    let row = &report["observations"][0];
    assert_eq!(row["verdict"], "unreachable", "{report}");
    assert_eq!(row["evidence_kind"], "cutpoint_induction_unreachable");
    mcp.finish();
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
    for (tool, flag, query, expected) in [
        ("check_bounds", "--bounds", "bb0:rax", 2),
        ("check_assert", "--assert", "bb0:rax == 7", 2),
        ("check_assert", "--assert", "bb0:rax != 7", 1),
    ] {
        let cli = eval_elf::invoke(&["check", "--elf", elf, "--symbol", "opaque", flag, query, "--format", "json"]);
        let text = String::from_utf8(cli.stdout).expect("check report");
        assert_eq!(cli.status.code(), Some(expected), "{text}");
        let body = mcp.tool(tool, json!({"target":"opaque","query":query,"format":"json"}), false);
        assert_tool_bytes(&body, &text);
        let report: Value = serde_json::from_str(&text).expect("JSON");
        let row = &report["observations"][0];
        if expected == 2 {
            assert_eq!(row["verdict"], "unknown", "{report}");
            assert_eq!(row["evidence_kind"], "inconclusive_open_cfg");
            if flag == "--bounds" {
                assert!(row["outer"].is_null());
                assert_eq!(row["lifted_cfg_outer"]["unsigned"], json!([7, 7]));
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
    for (tool, flag, query, code) in [
        ("check_assert", "--assert", format!("bb{n}:%{v} == %{v}"), 2),
        ("check_bounds", "--bounds", format!("bb{n}:%{v}"), 2),
        ("check_assert", "--assert", format!("bb{n}:%{v} != %{v}"), 1),
        ("check_reach", "--reach", "0x401155".to_owned(), 0),
    ] {
        let cli = eval_elf::invoke(&[&base[..], &[flag, &query, "--require-reachable"]].concat());
        let text = String::from_utf8(cli.stdout).expect("CLI UTF-8");
        assert_eq!(cli.status.code(), Some(code), "{text} {}", String::from_utf8_lossy(&cli.stderr));
        let body = mcp.tool(tool, json!({"target":"opaque","query":query,"synthesize":true,"ram":true,
            "require_reachable":true,"format":"json"}), false);
        assert_tool_bytes(&body, &text);
        let report: Value = serde_json::from_str(&text).expect("check report");
        let row = &report["observations"][0];
        assert_eq!(row["site_reachability"], "witnessed", "{row} {listing}");
        let steps = row["tactics"].as_array().expect("tactics");
        if code == 2 {
            assert_eq!(row["verdict"], "unknown", "{row}");
            assert_eq!(row["proof_scope"], "lifted_cfg_only");
            assert!(row["reason"].as_str().expect("reason").contains("unresolved indirect jump"));
            assert!(steps.iter().any(|s| s["tactic"] != "entry_replay" && s["contributed"] == false), "{row}");
            if flag == "--bounds" {
                assert!(row["outer"].is_null() && row["lifted_cfg_outer"].is_object());
                assert_eq!(row["projection_exact"], false);
            }
        } else {
            assert_eq!(row["verdict"], if code == 1 { "refuted" } else { "reachable" });
            assert!(steps.iter().any(|s| s["tactic"] == "entry_replay" && s["contributed"] == true), "{row}");
        }
    }
    mcp.finish();
}

#[test]
fn replayed_reach_seeds_bind_the_image_and_recheck_the_concrete_prefix() {
    let dir = TempDir::new();
    let (elf, seed) = (dir.join("seed.elf"), dir.join("seed.json"));
    let (elf, seed) = (path_text(&elf), path_text(&seed));
    let mut bytes = eval_elf::image();
    // cmp byte ptr [rdi], 42; jne other; mov eax, 1; ret; other: ret
    bytes[0x10c0..0x10cc].copy_from_slice(&[0x80,0x3f,42,0x75,6,0xb8,1,0,0,0,0xc3,0xc3]);
    fs::write(elf, bytes).expect("seed image");
    let mut mcp = Client::start(&["--elf",elf]);
    let args = ["check","--elf",elf,"--entry","0x4010c0","--ram","--reach","0x4010ca","--emit-seed",seed,"--format","json"];
    let cli = cli_output(&args);
    let body = mcp.tool("check_reach",json!({"target":"0x4010c0","query":"0x4010ca","ram":true,"emit_seed":true}),false);
    assert_tool_bytes(&body, &cli);
    let report: Value = serde_json::from_str(&cli).expect("check");
    let bytes = fs::read(seed).expect("seed");
    let mut payload: Value = serde_json::from_slice(&bytes).expect("seed JSON");
    assert_eq!(report["seed"], payload);
    assert_eq!(payload["provenance"], "smt-replayed-witness");
    assert_eq!(payload["replayed"], true);
    let addr = u64::from_str_radix(payload["registers"]["rdi"].as_str().expect("rdi").trim_start_matches("0x"),16).expect("address");
    assert_eq!(payload["memory"][addr.to_string()], 42);
    let replay = ["eval","--elf",elf,"--seed",seed,"--format","json"];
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
        let cli = cli_output(&["check","--elf",elf,"--symbol","masked_result","--private-stack","--reach",query,"--emit-seed",seed,"--format","json"]);
        let body = mcp.tool("check_reach",json!({"target":"masked_result","query":query,"private_stack":true,"emit_seed":true}),false);
        assert_tool_bytes(&body, &cli);
        let result: Value = serde_json::from_str(&cli_output(&replay)).expect("replay");
        assert_eq!(result["witness"], serde_json::from_str::<Value>(&cli).expect("check")["observations"][0]["witness"]);
        fs::remove_file(seed).expect("delete seed");
    }
    for (function, query, cap) in [("opaque","bb2","8192"),("masked_result","0x401355","1")] {
        let cli = eval_elf::invoke(&["check","--elf",elf,"--symbol",function,"--private-stack","--reach",query,"--max-steps",cap,"--emit-seed",seed,"--format","json"]);
        assert!(!cli.status.success() && !Path::new(seed).exists(), "{cli:?}");
        let body = mcp.tool("check_reach",json!({"target":function,"query":query,"private_stack":true,"max_steps":cap.parse::<usize>().expect("cap"),"emit_seed":true}),false);
        assert_tool_bytes(&body, &String::from_utf8(cli.stdout).expect("json"));
        let report: Value = serde_json::from_str(output(&body)).expect("report");
        assert!(report.get("seed").is_none());
        assert_eq!(report["observations"][0]["verdict"], if cap == "1" { "unknown" } else { "unreachable" });
    }
    for (name, args) in [("check_reach",json!({"emit_seed":seed})), ("check_reach",json!({"emit_seed":null})),
        ("check_reach",json!({"emit_seed":true,"format":"text"})), ("check_bounds",json!({"emit_seed":false}))] {
        let mut args = args;
        args["target"] = json!("masked_result");
        args["query"] = json!("bb0");
        let r = mcp.request("tools/call",json!({"name":name,"arguments":args}));
        assert_eq!(r["error"]["code"],-32602);
    }
    mcp.finish();
}

#[test]
fn check_reachability_and_dependence_are_byte_identical() {
    let dir = TempDir::new();
    let path = dir.join("check.elf");
    let elf = path_text(&path);
    fs::write(&path, eval_elf::image()).expect("ELF fixture");
    let mut mcp = Client::start(&["--elf", elf]);
    for (tool, flag, function, query, dependence, code) in [
        ("check_assert", "--assert", "masked_result", "return:rax <= 31", None, 0),
        ("check_bounds", "--bounds", "masked_result", "return:rax", None, 0),
        ("check_depends_on", "--depends-on", "input_dependent", "return:rax:rdi", Some("value"), 1),
    ] {
        for format in ["text", "json"] {
            let args = ["check","--elf",elf,"--symbol",function,flag,query,"--private-stack","--require-reachable","--format",format];
            let cli = eval_elf::invoke(&args);
            assert_eq!(cli.status.code(), Some(code), "{args:?}: {cli:?}");
            let cli = String::from_utf8(cli.stdout).expect("CLI UTF-8");
            let body = mcp.tool(tool, json!({"target":function,"query":query,"private_stack":true,
                "require_reachable":true,"format":format}), false);
            assert_tool_bytes(&body, &cli);
            if format == "json" {
                let report: Value = serde_json::from_str(&cli).expect("check report");
                let row = &report["observations"][0];
                assert_eq!(row["site_reachability"], "witnessed", "{report}");
                assert_eq!(row["reachability_requirement"], "met", "{report}");
                if let Some(kind) = dependence { assert_eq!(row["dependence_kind"], kind, "{report}"); }
            }
        }
    }
    mcp.finish();

    // Machine exits remain indirect in guest IR. A standalone normal return on the
    // nonobserving arm provides the concrete second run for execution dependence.
    let ir = "fn @guarded(%p: bv1) -> bv1 { entry: br_if %p, observed, other
        observed: ret %p
        other: ret 0:bv1
    }";
    let source = dir.join("guarded.ir");
    fs::write(&source, ir).expect("standalone IR");
    let mut mcp = Client::start(&[]);
    let query = "observed:%p:%p";
    for format in ["text", "json"] {
        let cli = eval_elf::invoke(&["check","--ir",path_text(&source),"--depends-on",query,"--require-reachable","--format",format]);
        assert_eq!(cli.status.code(), Some(1), "{cli:?}");
        let cli = String::from_utf8(cli.stdout).expect("CLI UTF-8");
        let body = mcp.tool("check_depends_on", json!({"ir":ir,"query":query,"require_reachable":true,"format":format}), false);
        assert_tool_bytes(&body, &cli);
        if format == "json" {
            let report: Value = serde_json::from_str(&cli).expect("check report");
            let row = &report["observations"][0];
            assert_eq!(row["dependence_kind"], "execution", "{report}");
            assert_eq!(row["site_reachability"], "witnessed", "{report}");
            assert_eq!(row["reachability_requirement"], "met", "{report}");
        }
    }
    for args in [json!({"ir":ir,"query":query,"path":source}), json!({"ir":ir,"query":query,"target":"guarded"}),
        json!({"ir":"é".repeat(131_073),"query":query})] {
        let response = mcp.request("tools/call", json!({"name":"check_depends_on","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    mcp.finish();
}

#[test]
fn challenge_and_why_match_cli_and_reject_request_paths() {
    let dir = TempDir::new();
    let (path, trace_path, overlay_path, index_path) =
        (dir.join("guest.elf"), dir.join("trace.json"), dir.join("overlay.json"), dir.join("index.jsonl"));
    let (elf, trace, overlay, index) = (path_text(&path), path_text(&trace_path), path_text(&overlay_path), path_text(&index_path));
    let bytes = eval_elf::image();
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&path, bytes).expect("ELF fixture");
    fs::write(&trace_path, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"observation","entry_rva":"0x401350","site_rva":"0x401355","reg_ranges":{"rax":[0,31]},"non_null_regs":[]}
    ]}).to_string()).expect("trace");
    cli_output(&["overlay","init","--elf",elf,"--output",overlay]);
    cli_output(&["overlay","import-trace","--elf",elf,"--trace",trace,"--overlay",overlay]);
    eval_elf::build_index(elf, index);
    let mut mcp = Client::start(&["--elf",elf,"--trace",trace,"--overlay",overlay,"--index",index]);
    let inline = json!({"kind":"inline","pc":"0x401355","claim":"rax <= 31","observed_value":"7","source":"sample"});
    let challenge = json!({"target":"masked_result","observation":inline});
    let why = json!({"target":"opaque_call","kind":"smt_proof"});
    for (tool, base) in [("challenge_observation", &challenge), ("explain_why", &why)] {
        for key in ["path", "elf", "pe", "n64", "real", "trace", "overlay", "project", "index", "index_path"] {
            let mut args = base.clone();
            args[key] = json!("/dev/null");
            let rejected = mcp.request("tools/call", json!({"name":tool,"arguments":args}));
            assert_eq!(rejected["error"]["code"], -32602, "{tool}.{key}: {rejected}");
        }
    }
    for (field, value) in [("path", json!(trace)), ("source", json!("é".repeat(513)))] {
        let mut args = challenge.clone();
        args["observation"][field] = value;
        let rejected = mcp.request("tools/call", json!({"name":"challenge_observation","arguments":args}));
        assert_eq!(rejected["error"]["code"], -32602, "{rejected}");
    }

    for format in ["text", "json"] {
        for (observation, flags) in [
            (inline.clone(), vec!["--pc","0x401355","--claim","rax <= 31","--observed-value","7","--source","sample"]),
            (json!({"kind":"trace","pc":"0x401355"}), vec!["--trace",trace,"--pc","0x401355"]),
            (json!({"kind":"overlay","pc":"0x401355"}), vec!["--overlay",overlay,"--pc","0x401355"]),
        ] {
            let mut args = vec!["challenge","--elf",elf,"--symbol","masked_result","--require-reachable","--format",format];
            args.extend(flags);
            let cli = cli_output(&args);
            let body = mcp.tool("challenge_observation", json!({"target":"masked_result","observation":observation,
                "require_reachable":true,"format":format}), false);
            assert_tool_bytes(&body, &cli);
        }
        let args = ["challenge","--elf",elf,"--symbol","masked_result","--pc","0x401355","--claim","rax == 7",
            "--observed-value","7","--require-reachable","--format",format];
        let cli = eval_elf::invoke(&args);
        assert_eq!(cli.status.code(), Some(1), "{cli:?}");
        let body = mcp.tool("challenge_observation", json!({"target":"masked_result","observation":{
            "kind":"inline","pc":"0x401355","claim":"rax == 7","observed_value":"7"},"require_reachable":true,"format":format}), false);
        assert_tool_bytes(&body, &String::from_utf8(cli.stdout).expect("CLI UTF-8"));
        for (kind, function, explanation) in [
            ("guarded_return", "opaque_call", "guarded-return"),
            ("l3_projection", "opaque_call", "l3-projection"),
            ("smt_proof", "opaque_call", "smt-proof"),
        ] {
            let cli = cli_output(&["why","--elf",elf,"--index",index,"--symbol",function,"--kind",explanation,"--format",format]);
            let body = mcp.tool("explain_why", json!({"target":function,"kind":kind,"format":format}), false);
            assert_tool_bytes(&body, &cli);
        }
        let cli = cli_output(&["why","--elf",elf,"--index",index,"--symbol","masked_result","--bounds","return:rax","--private-stack","--format",format]);
        let body = mcp.tool("explain_why", json!({"target":"masked_result","kind":"smt_proof","site":"return","value":"rax",
            "private_stack":true,"format":format}), false);
        assert_tool_bytes(&body, &cli);
    }
    mcp.finish();
}

#[test]
fn invalid_queries_preserve_cli_output_and_are_marked_as_errors() {
    let dir = TempDir::new();
    let ir_path = dir.join("fn.ir");
    let elf_path = dir.join("guest.elf");
    let ir = "fn @id(%x: bv8) -> bv8 { entry: ret %x }";
    fs::write(&ir_path, ir).expect("IR fixture");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    let mut mcp = Client::start(&["--elf", elf]);
    for (args, expected) in [
        (json!({"target":"masked_result","query":"bb0","max_steps":0}), "max_steps"),
        (json!({"query":"bb0"}), "target or selector"),
        (json!({"ir":ir,"query":"bb0","assume_aligned_loads":true}), "requires an N64 image"),
    ] {
        let response = mcp.request("tools/call", json!({"name":"check_bounds","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
        assert!(response.to_string().contains(expected), "{response}");
    }
    let body = mcp.tool("check_reach", json!({"target":"masked_result","query":"bb0","assume_aligned_loads":true}), true);
    let report: Value = serde_json::from_str(output(&body)).expect("structured compatibility error");
    assert_eq!(report["verdict"], "error", "{report}");
    assert!(report["error"].as_str().is_some_and(|reason| reason.contains("requires an N64 image")), "{report}");

    for (flags, expected) in [
        (&["--project", "missing"][..], "--project cannot be combined with --ir"),
        (&["--max-calls", "0", "--max-calls", "1"][..], "--max-calls must be positive"),
    ] {
        let args = [&["--ir", path_text(&ir_path), "--reach", "bb0", "--format", "json"][..], flags].concat();
        let cli = eval_elf::invoke(&[&["check"][..], args.as_slice()].concat());
        assert_eq!(cli.status.code(), Some(2), "{cli:?}");
        let report: Value = serde_json::from_slice(&cli.stdout).expect("structured argument error");
        assert_eq!(report["arguments"], json!(args), "{report}");
        assert!(report["error"].as_str().is_some_and(|reason| reason.contains(expected)), "{report}");
    }
    let zero_depth = eval_elf::invoke(&["check","--ir",path_text(&ir_path),"--reach","bb0","--inline-depth","0"]);
    assert!(zero_depth.status.success(), "{zero_depth:?}");
    for format in ["text", "json"] {
        for (flag, tool, query, error) in [
            ("--assert", "check_assert", "bb31:%x == 0", "block 31 does not exist"),
            ("--assert", "check_assert", "bb0:%x ? 0", "expected an operator"),
            ("--bounds", "check_bounds", "bb0", "BLOCK"),
            ("--depends-on", "check_depends_on", "bb0:%x", "BLOCK"),
        ] {
            let cli = eval_elf::invoke(&["check", "--ir", path_text(&ir_path), flag, query, "--format", format]);
            assert_eq!(cli.status.code(), Some(2), "{cli:?}");
            let body = mcp.tool(tool, json!({"ir":ir,"query":query,"format":format}), true);
            assert_check_failure(&body, cli, format, error);
        }
        let cli = eval_elf::invoke(&["check","--elf",elf,"--symbol","missing_selector","--reach","bb0","--format",format]);
        let body = mcp.tool("check_reach", json!({"target":"missing_selector","query":"bb0","format":format}), true);
        assert_check_failure(&body, cli, format, "missing_selector");
    }
    for args in [
        json!({"target":"f","kind":"smt_proof","value":"rax"}),
        json!({"target":"f","kind":"guarded_return","site":"bb0","value":"rax"}),
        json!({"target":"f","kind":"l3_projection","site":"bb0","value":"rax"}),
    ] {
        let response = mcp.request("tools/call", json!({"name":"explain_why","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    mcp.finish();
}

fn assert_check_failure(body: &Value, cli: std::process::Output, format: &str, error: &str) {
    assert_eq!(cli.status.code(), Some(2), "{cli:?}");
    let mut bytes = cli.stdout;
    if format == "text" { bytes.extend(cli.stderr); }
    let rendered = String::from_utf8(bytes).expect("CLI UTF-8");
    assert_tool_bytes(body, &rendered);
    assert!(rendered.contains(error), "{rendered}");
    if format == "json" {
        let report: Value = serde_json::from_str(&rendered).expect("structured query error");
        assert_eq!(report["format"], "custom-ir-check-v3");
        assert_eq!(report["verdict"], "error");
        assert!(report["arguments"].is_null(), "{report}");
    }
}

#[test]
fn numeric_check_targets_and_bounded_challenges_match_cli() {
    let dir = TempDir::new();
    let elf_path = dir.join("guest.elf");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    let mut mcp = Client::start(&["--elf",elf]);
    let cli = cli_output(&["check","--elf",elf,"--entry","0x0000401350","--assert","return:rax <= 31",
        "--private-stack","--format","json"]);
    for target in ["0x401350", "0x0000401350", "0X0000401350"] {
        let body = mcp.tool("check_assert", json!({"target":target,"query":"return:rax <= 31",
            "private_stack":true,"format":"json"}), false);
        assert_tool_bytes(&body, &cli);
    }
    let report: Value = serde_json::from_str(&cli).expect("check report");
    assert_eq!(report["subject"]["entry"], "0x401350");

    for format in ["text", "json"] {
        let cli = eval_elf::invoke(&["challenge","--elf",elf,"--symbol","masked_result","--pc","0x401355","--claim","rax == 7",
            "--require-reachable","--format",format,"--max-blocks","1","--max-ops","1","--max-gates","1","--max-calls","1",
            "--max-ticks","1","--max-table-bytes","1"]);
        assert_eq!(cli.status.code(), Some(2), "{cli:?}");
        let rendered = String::from_utf8(cli.stdout).expect("challenge output");
        let body = mcp.tool("challenge_observation", json!({"target":"masked_result","observation":{
            "kind":"inline","pc":"0x401355","claim":"rax == 7"},"require_reachable":true,"format":format,
            "max_blocks":1,"max_ops":1,"max_gates":1,"max_calls":1,"max_ticks":1,"max_table_bytes":1}), false);
        assert_tool_bytes(&body, &rendered);
        if format == "json" {
            let report: Value = serde_json::from_str(&rendered).expect("challenge report");
            assert_eq!(report["verdict"], "unknown", "{report}");
            assert!(report["reason"].as_str().is_some_and(|s| s.contains("limit")), "{report}");
        }
    }
    for field in ["max_blocks", "max_ops", "max_gates", "max_calls", "max_ticks", "max_table_bytes"] {
        for value in [json!(0), json!(u64::MAX), Value::Null] {
            let mut args = json!({"target":"masked_result","observation":{"kind":"inline","pc":"0x401355","claim":"rax == 7"}});
            args[field] = value;
            let reply = mcp.request("tools/call", json!({"name":"challenge_observation","arguments":args}));
            assert_eq!(reply["error"]["code"], -32602, "{field}: {reply}");
        }
    }
    mcp.finish();
}

#[test]
fn field_layout_and_landmark_queries_share_archive_cache_trace_and_sandbox() {
    use ir_analysis::codeptr::flow::Stamp;
    use ir_index::{Access, CallArgValue, CallEdge, CallSiteArg, EdgeKind, FieldGuard, FieldType, ObjectName, ParamField};
    let dir = TempDir::new();
    let (source, cache, trace) = (dir.join("object.jsonl"), dir.join("object.qidx"), dir.join("trace.json"));
    let (path, qidx, capture) = (path_text(&source), path_text(&cache), path_text(&trace));
    let pc = |at| Pc(0, at);
    let edge = |source, target, args| CallEdge { source: pc(source), target: pc(target),
        kind: EdgeKind::Direct, location: None, reads: None, args };
    let stamp = |offset, table| Stamp { register: 0, offset, table, writer: pc(0x1000),
        store: pc(0x1000 + offset as u64), returned: false, stack_frame: false, open_call_preservation: false };
    let global = |base| Access { base, width: 16, address_bits: 32, ..Default::default() };
    let port = || ir_index::PortType { display: "ptr -> S0".into(), is_pointer: true,
        shape: Some(ir_index::ShapeRef(0)), plain_shape: true, ..Default::default() };
    let param = |write| ParamField { site: (1, u32::from(write)), register: 0, offset: 4, width: 32, write,
        arithmetic: Default::default(),
        source: Some(pc(if write { 0x2014 } else { 0x2010 })), type_hint: Some(FieldType::Ptr), guarded: false,
        guards: vec![FieldGuard { block: 0, register: 1, equal: true, width: 8, value: 7 }] };
    let digest = "a".repeat(40);
    let index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&digest, "gba", arch_gba::AAPCS.name,
            ir_index::ImagePlacement::Cartridge { load_base: 0 }), ..Default::default() },
        functions: vec![
            FunctionSummary { entry: pc(0x1000), name: "Construct".into(), blocks: 1, ops: 2, inputs: vec![0],
                input_types: [(0, port())].into(), shapes: vec!["S0 { +0 bv32 W:ptr; +8 bv32 W:ptr; }".into()],
                receiver_stamps: vec![stamp(0, 0x7000), stamp(8, 0x7200)], ..Default::default() },
            FunctionSummary { entry: pc(0x2000), name: "SetField".into(), blocks: 2, ops: 4, inputs: vec![0, 1],
                method_slots: vec![(0x7000, 1)], param_fields: vec![param(false), param(true)],
                field_deps: vec![ir_index::FieldDep { read:None, write:ir_index::FieldRef::Parameter(1),
                    effect:ir_index::Mutation::ConstWrite, amount:7 }],
                input_types: [(0, port())].into(), shapes: vec!["S0 { +4 bv32 R:ptr; +4 bv32 W:ptr; }".into()],
                ..Default::default() },
            FunctionSummary { entry: pc(0x3000), name: "Handler".into(), blocks: 2, ops: 2,
                direct_globals: ir_index::GlobalFootprint::unknown(), transitive_globals: ir_index::GlobalFootprint::unknown(),
                accesses: vec![global(0x9000)], calls: vec![
                    edge(0x3010, 0x2000, vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 0xa000 } },
                        CallSiteArg { register: 1, value: CallArgValue::Const { v: 0x107 } }]),
                    edge(0x3020, 0x4000, vec![])], ..Default::default() },
            FunctionSummary { entry: pc(0x4000), name: "Input".into(), blocks: 1, ops: 2,
                direct_globals: ir_index::GlobalFootprint::unknown(), transitive_globals: ir_index::GlobalFootprint::unknown(),
                accesses: vec![global(0x04000130), Access { cell: true, offset: 12, write: true, ..global(0x9200) }],
                ..Default::default() },
            FunctionSummary { entry: pc(0x5000), name: "Root".into(), blocks: 2, ops: 2,
                transitive_globals: ir_index::GlobalFootprint::unknown(),
                calls: vec![edge(0x5010, 0x3000, vec![]), edge(0x5020, 0x2000, vec![])], ..Default::default() },
            FunctionSummary { entry: pc(0x6000), name: "Array".into(), blocks: 1, ops: 4,
                direct_globals: ir_index::GlobalFootprint::unknown(), transitive_globals: ir_index::GlobalFootprint::unknown(),
                accesses: [(0, None), (40, None), (8, Some((1, 4))), (128, None)].into_iter().enumerate().map(|(i,(offset,bounds))|
                    Access { offset, stride: if i == 2 { 8 } else { 88 }, bounds, write: true, field_offset: (i == 3).then_some(40),
                        site: Some((0, i as u32)), ..global(0xb000) }).collect(),
                field_deps: (0..4).map(|i| ir_index::FieldDep { read: None, write: ir_index::FieldRef::Global(i),
                    effect: ir_index::Mutation::Zero, amount: 0 }).collect(), ..Default::default() },
        ],
        objects: vec![ObjectName { base: 0x9000, size: 2, name: "State".into(), ..Default::default() }],
        ..Default::default()
    };
    index.write(File::create(&source).expect("archive")).expect("write fixture");
    cli_output(&["query", path, "--write-query-cache", qidx]);
    fs::write(&trace, json!({"trace_version":2,"image_sha1":digest,"module_base":4096,
        "records":[{"kind":"call_sample","site_rva":"0x3008","callee_rva":"0x5000","callee_context":0,"regs":{"r0":1}},
            {"kind":"mem_range","pc_rva":"0x3008","min_addr":"0x3000","max_addr":"0x3004","write":false},
            {"kind":"vptr_sample","site_rva":"0x3010","receiver_addr":"0x3000","vptr_rva":"0x3000"},
            {"kind":"observation","entry_rva":"0x3000","site_rva":"0x3008","reg_ranges":{"r0":[0,1]},"non_null_regs":[]}]}).to_string()).expect("trace");
    let landmarks = ["0x04000131", "0x9000..=0x9001", "Input", "0x7000+0x4", "State"];
    let flags: Vec<_> = landmarks.iter().flat_map(|&s| ["--touches", s]).collect();
    let candidates = |opts: &[&str]| {
        let text = cli_output(&[&["query", path, "--format", "json"][..], &flags, opts].concat());
        serde_json::from_str::<Value>(&text).expect("landmarks")["candidates"].take()
    };
    let all = candidates(&[]);
    assert_eq!(all.as_array().expect("intersection").len(), 2);
    assert_eq!(all[0]["entry"], json!(pc(0x3000)));
    assert_eq!(all[0]["witnesses"][3]["evidence"], "via-dispatcher");
    assert_eq!(all[0]["witnesses"][3]["distance"], 1);
    assert_eq!(all[0]["witnesses"][3]["calls"], json!([pc(0x3010)]));
    assert_eq!(all[1]["witnesses"][3]["path"], json!([pc(0x5000), pc(0x3000), pc(0x2000)]));
    assert_eq!(all[1]["witnesses"][0]["path"], json!([pc(0x5000), pc(0x3000), pc(0x4000)]));
    assert_eq!(all[1]["witnesses"][0]["calls"], json!([pc(0x5010), pc(0x3020)]));
    assert_eq!(candidates(&["--hops", "0"]), json!([]));
    assert_eq!(candidates(&["--hops", "1"]), json!([all[0]]));
    assert_eq!(candidates(&["--trace", capture]), json!([all[1]]));
    assert_eq!(candidates(&["--touches", "0x9002..0x9003"]), json!([]));
    for cached in [false, true] {
        let mut args = vec!["--index", path, "--trace", capture];
        if cached { args.extend(["--cache", qidx]); }
        let mut client = Client::start(&args);
        client.raw(br#"{"jsonrpc":"2.0","id":77,"method":"tools/call","params":{"name":"query_touches","arguments":{"landmarks":["Input"],"hops":17,"h\u006fps":1}}}"#);
        let duplicate = client.receive();
        assert_eq!(duplicate["id"], 77);
        assert_eq!(duplicate["error"]["code"], -32602);
        for format in ["json", "text"] {
            let compare = |client: &mut Client, tool, mut request: Value, flags: &[&str]| {
                request["format"] = json!(format);
                let cli = cli_output(&[&["query", path, "--trace", capture, "--format", format][..], flags].concat());
                assert_tool_bytes(&client.tool(tool, request, false), &cli);
                if format == "json" { serde_json::from_str::<Value>(&cli).expect("query JSON") } else { Value::Null }
            };
            let limited = compare(&mut client, "query_index",
                json!({"option":"--xrefs","arg":"0xb000","witness_limit":0}),
                &["--xrefs", "0xb000", "--witness-limit", "0"]);
            let all = compare(&mut client, "query_index",
                json!({"option":"--xrefs","arg":"0xb000","all_witnesses":true}),
                &["--xrefs", "0xb000", "--all-witnesses"]);
            if format == "json" {
                assert!(limited["omitted_possible_strided"].as_u64().is_some_and(|n| n > 0), "{limited}");
                assert!(limited["references"].as_array().expect("references").iter().all(|r| r["possible_strided"] == false));
                assert!(all["references"].as_array().expect("references").iter().any(|r| r["possible_strided"] == true));
            }
            let deps = compare(&mut client,"query_field_deps",json!({"selector":"0x7000","offset":"+0x4","hops":2,
                "direction":"backward","effect":"any"}),&["--field-deps","0x7000","--offset","+0x4","--hops","2",
                    "--direction","backward","--effect","any"]);
            let bound = compare(&mut client,"query_field_deps",json!({"selector":"0xa000","offset":"+0x4"}),
                &["--field-deps","0xa000","--offset","+0x4"]);
            let array = compare(&mut client, "query_field_deps", json!({"selector":"0xb000","offset":"+0x28"}),
                &["--field-deps", "0xb000", "--offset", "+0x28"]);
            let zero = compare(&mut client, "query_field_deps", json!({"selector":"0xb000","offset":"+0x28","hops":0}),
                &["--field-deps", "0xb000", "--offset", "+0x28", "--hops", "0"]);
            if format == "json" {
                assert_eq!(zero["hops"], json!([]));
                assert_eq!(zero["possible_unbounded"], json!([]));
                assert_eq!(zero["depth_truncated"], true);
            }
            let accesses = compare(&mut client, "query_field_accesses",
                json!({"selector":"Construct","offset":"+0x4","writes_only":true}),
                &["--field-accesses","Construct","--offset","+0x4","--writes-only"]);
            compare(&mut client, "query_field_accesses", json!({"selector":"Construct","offset":"+0x4","writes_only":true}),
                &["--field-writers","Construct","--offset","+0x4"]);
            let layout = compare(&mut client, "query_layout", json!({"selector":"0x7000"}), &["--layout","0x7000"]);
            let cell = compare(&mut client, "query_layout", json!({"selector":"0x9200"}), &["--layout","0x9200"]);
            compare(&mut client, "query_touches", json!({"landmarks":landmarks,"hops":2}), &[&flags[..], &["--hops","2"]].concat());
            if format == "json" {
                assert_eq!(accesses["accesses"].as_array().expect("accesses").len(), 2);
                assert_eq!(accesses["accesses"][0]["provenance"], "direct");
                assert_eq!(deps["hops"][0]["effect"],"ConstWrite");
                assert_eq!(array["hops"][0]["match_kind"], "bounded_start");
                assert_eq!(array["hops"][1]["match_kind"], "structural");
                assert_eq!(array["hops"][2]["match_kind"], "structural");
                assert_eq!(array["hops"][2]["write"]["offset"], 128);
                assert_eq!(array["hops"].as_array().expect("starts").len(), 3);
                assert_eq!(array["possible_unbounded"][0]["match_kind"], "possible_unbounded");
                assert_eq!(array["possible_unbounded"][0]["write"]["offset"], 0);
                assert_eq!(bound["hops"][0]["provenance"],"via-dispatcher");
                assert_eq!(bound["hops"][0]["call"],json!([pc(0x3000),pc(0x3010)]));
                assert_eq!(accesses["accesses"][0]["effect"],"ConstWrite");
                assert_eq!(accesses["accesses"][1]["effect"],"ConstWrite");
                assert_eq!(accesses["accesses"][1]["provenance"], "via-dispatcher");
                assert_eq!(accesses["accesses"][1]["selector_constants"], json!([[1, 0x107]]));
                assert_eq!(layout["installations"][1]["stamp"]["offset"], 8);
                assert_eq!(layout["installations"][1]["stamp"]["table"], 0x7200);
                assert_eq!(layout["retypd"][0]["owner"], json!(pc(0x1000)));
                assert_eq!(layout["fields"][1]["readers"][0]["function"], json!(pc(0x2000)));
                assert_eq!(layout["fields"][1]["writers"][1]["function"], json!(pc(0x3000)));
                assert_eq!(layout["fields"][1]["type_hints"], json!(["ptr"]));
                assert_eq!(cell["fields"][0]["root"], "pointee");
                assert_eq!(cell["fields"][0]["offset"], 12);
            }
        }
        for (name, arguments) in [
            ("query_field_deps", json!({"selector":"Construct","hops":17})),
            ("query_field_deps", json!({"selector":"Construct","index":path})),
            ("query_field_deps", json!({"selector":"Construct","direction":"--project"})),
            ("query_field_accesses", json!({"selector":null})),
            ("query_field_accesses", json!({"selector":"x","offset":null})),
            ("query_field_accesses", json!({"selector":"x","writes_only":null})),
            ("query_field_accesses", json!({"selector":"x","offset":"4"})),
            ("query_field_accesses", json!({"selector":"x","writes_only":true,"reads_only":true})),
            ("query_layout", json!({"selector":"x","format":null})),
            ("query_layout", json!({"selector":"x","index":path})),
            ("query_touches", json!({"landmarks":["x"],"trace":capture})),
            ("query_touches", json!({"landmarks":["x"],"hops":null})),
            ("query_touches", json!({"landmarks":["x"],"hops":17})),
            ("query_touches", json!({"landmarks":[]})),
            ("query_touches", json!({"landmarks":[null]})),
            ("query_touches", json!({"landmarks":vec!["x";17]})),
        ] {
            let response = client.request("tools/call", json!({"name":name,"arguments":arguments}));
            assert_eq!(response["error"]["code"], -32602, "{response}");
        }
        client.finish();
    }
    {
        let mut client = Client::start(&["--index", path]);
        let list = client.request("tools/list", json!({}));
        let why = list["result"]["tools"].as_array().expect("tools").iter()
            .find(|t| t["name"] == "explain_why").expect("explain_why tool");
        let targetless = why["inputSchema"]["oneOf"].as_array().expect("oneOf").iter()
            .find(|alt| alt["properties"]["site"]["pattern"].is_string()).expect("targetless site pattern");
        assert_eq!(targetless["properties"]["site"]["pattern"], "^0[xX][0-9a-fA-F]+(?:/ctx[0-9]+)?$");
        client.finish();
    }
    let mut capped = Client::start(&["--index", path, "--max-output-bytes", "20"]);
    for (name, arguments) in [("query_layout", json!({"selector":"Construct"})),
        ("query_field_accesses", json!({"selector":"Construct"})), ("query_touches", json!({"landmarks":["Input"]}))] {
        let result = capped.tool(name, arguments, false);
        assert_eq!(output(&result).len(), 20);
        assert_eq!(result["truncated"], true);
    }
    capped.finish();
}
