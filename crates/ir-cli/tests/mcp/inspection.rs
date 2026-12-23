use std::fs::{self, File};
use std::io::BufReader;

use ir_analysis::Pc;
use ir_index::Index;
use serde_json::{Value, json};

use super::{eval_elf, pe_fixture};
use super::helpers::{Client, TempDir, assert_tool_bytes, boot_payload, cli_output, output, path_text, symbol_index};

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
    function.edit_joined().indirect_sites = Some(vec![site, unmatched]);
    function.edit_joined().flow_losses.clear();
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
    assert!(limited.contains("function-limit site(s)") && limited.contains("--verbose"), "{limited}");
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":"first_caller","max_functions":1,"root_only":false}), false), &limited);
    let limited_root = cli_output(&["inspect", "--elf", elf, "--symbol", "first_caller", "--max-functions", "1", "--root-only", "--format", "pseudo"]);
    assert!(limited_root.contains("root-only;") && limited_root.contains("distinct external body(ies) not lifted"), "{limited_root}");
    assert_tool_bytes(&mcp.tool("decompile_pseudo", json!({"target":"first_caller","max_functions":1}), false), &limited_root);
    let limited_verbose = cli_output(&["inspect", "--elf", elf, "--symbol", "first_caller", "--max-functions", "1", "--verbose", "--format", "pseudo"]);
    assert!(limited_verbose.contains("FunctionLimit"), "{limited_verbose}");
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
        if row.name == "decrypt" { row.edit_identity().name = "decoded".into(); }
        if row.name == "read_frame" { row.edit_identity().name = "decrypt_worker".into(); }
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
    assert!(strict.contains("write_status[3]") && strict.contains("memory=PreciseFaults"), "{strict}");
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
