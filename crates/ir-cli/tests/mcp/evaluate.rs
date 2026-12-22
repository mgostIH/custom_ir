use std::fs;

use serde_json::{Value, json};

use super::{eval_elf, pe_fixture};
use super::helpers::{Client, MBA, TempDir, assert_tool_bytes, binary, cli_output, output, path_text};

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
    let report = compare("0x401380", &["--canonical-inputs"]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    assert_eq!(report["contract"]["x86_domain"], "canonical_inputs");
    let report = compare("0x401380", &["--canonical-inputs","--left-table","402000:1"]);
    assert_eq!(report["verdict"], "Equivalent", "{report}");
    let report = compare("0x4013c0", &[]);
    assert_eq!(report["contract"]["x86_domain"], "exception_inclusive");
    assert_eq!(report["verdict"], "Divergent", "{report}");
    assert_eq!(report["left"]["exit"]["kind"], "trap");
    assert_eq!(report["left"]["exit"]["reason"], "Arch(2)");
    let report = compare("0x4013c0", &["--canonical-inputs"]);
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
