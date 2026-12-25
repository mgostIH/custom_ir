use std::fs::{self, File};
use std::io::BufReader;
use std::path::Path;

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Header, Index};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, boot_payload, cli_output, output, path_text};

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
    assert!(output(&missing).contains("--trace") && output(&missing).contains("guest image"), "{missing}");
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
        semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name,
            ir_index::ImagePlacement::Cartridge { load_base: 0x1000 }),
        ..Default::default()
    }, functions: ["arm_body", "thumb_body"].into_iter().enumerate().map(|(ctx, name)| {
        let entry = Pc(ctx as u32, 0x1000);
        let source = Some(Pc(entry.0, 0x1010));
        let kind = if ctx == 0 { SiteKind::IndirectJump } else { SiteKind::TrampolineCall };
        let coordinate = Some(0x30004a0);
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_identity().name = name.into();
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 2;
            if ctx == 0 {
                fixture.edit_local().return_encodings.push(ir_index::summary::ReturnSiteRecord {
                    pc: Pc(0, 0x1010),
                    link_bit: Some(true),
                    rejection: None,
                });
            }
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord { block: Some(0), source, kind, origin: SiteOrigin::Field,
                completeness: Completeness::Open, location: coordinate, reason: None, targets: vec![], evidence: Default::default() }]);
            fixture.edit_joined().flow_losses = vec![FlowLoss { source, block: Some(0), kind, owner: entry, at_block: Some(0), instruction: None,
                blocker: ir_analysis::codeptr::flow::Blocker::MutableRegistrationLookup, coordinate,
                receiver: None, field: None, publications: 0, callee: None, store: Some(Pc(entry.0, 0x1004)),
                stack_interval: Some((0, 4)), budget: None }];
            fixture
        }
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
            let function: PublishedSummary = serde_json::from_value(query["function"].take()).expect("structured query row");
            let loss = &why["observations"][0]["frontier"];
            assert_eq!(loss, &json!(function.joined().flow_losses[0]));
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
    }, functions: vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = entry;
        fixture.edit_identity().name = "returning".into();
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 2;
        fixture.edit_local().machine_returns = 1;
        fixture.edit_local().machine_return_sites = vec![pc];
        *fixture.edit_diagnostics() = vec![format!("return-site-encoding {pc} return-reject escaping_return_slot")];
        fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
        fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord { block: Some(0), source: Some(pc), kind, origin: SiteOrigin::Unclassified,
            completeness: Completeness::Open, location: None, reason: None, targets: vec![], evidence: Default::default() }]);
        fixture.edit_joined().flow_losses = vec![FlowLoss { source: Some(pc), block: Some(0), kind, owner: entry, at_block: Some(0), instruction: None,
            blocker: ir_analysis::codeptr::flow::Blocker::UnresolvedReceiver, coordinate: None,
            receiver: Some(receiver.parse().expect("valid receiver")), field: None, publications: 0, callee: None, store: None,
            stack_interval: None, budget: None }];
        fixture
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
    function.edit_joined().indirect_sites.as_mut().expect("sites")[0].block = None;
    function.edit_joined().flow_losses[0].block = None;
    archive.write(File::create(index).expect("index")).expect("write folded site");
    let folded = cli_output(&["why","--indirect-site","--index",index,"--site","0x401180","--format","text"]);
    assert!(folded.contains("folded @ 0x401180/ctx0:"));
    let mut client = Client::start(&["--index",index]);
    let args = json!({"kind":"indirect_site","site":"0x401180","format":"text"});
    assert_tool_bytes(&client.tool("explain_why", args, false), &folded);
    client.finish();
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
            let text = output(&body);
            assert!(text.contains("Index contract mismatch:") && text.contains("assume_default_mxcsr"), "{body}");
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
fn check_sink_parity_missing_query_and_typed_proof_compare_schema() {
    let dir = TempDir::new();
    let elf_path = dir.join("sink.elf");
    fs::write(&elf_path, eval_elf::image()).expect("ELF fixture");
    let elf = path_text(&elf_path);
    let mut mcp = Client::start(&["--elf", elf]);
    let listed = mcp.request("tools/list", json!({}));
    let tools = listed["result"]["tools"].as_array().expect("tools");
    assert!(tools.iter().any(|t| t["name"] == "check_sink"), "check_sink missing");
    assert!(!tools.iter().any(|t| t["name"] == "proof_frame"), "proof_frame must remain disabled until startup-bound receipt sessions exist");
    let frame_reply = mcp.request("tools/call", json!({"name": "proof_frame", "arguments": {"elf": elf, "receipts_dir": path_text(&dir.0), "entries": [0], "bounds": []}}));
    assert_eq!(frame_reply["error"]["code"], -32602, "{frame_reply}");
    assert_eq!(frame_reply["error"]["message"], "unknown tool", "{frame_reply}");
    let compare = tools.iter().find(|t| t["name"] == "proof_compare").expect("proof_compare");
    assert_eq!(compare["inputSchema"]["properties"]["left"]["additionalProperties"], false);
    assert_eq!(compare["inputSchema"]["properties"]["right"]["additionalProperties"], false);
    assert_eq!(compare["inputSchema"]["properties"]["options"]["additionalProperties"], false);
    for forbidden in ["ir", "elf", "pe", "base", "gba_elf", "gba_rom", "receipts"] {
        assert!(compare["inputSchema"]["properties"]["left"]["properties"].get(forbidden).is_none(), "{forbidden}");
        let bad = mcp.request("tools/call", json!({
            "name": "proof_compare",
            "arguments": {"left": {forbidden: elf, "symbol": "masked_result"}, "right": {"symbol": "masked_result"}}
        }));
        assert_eq!(bad["error"]["code"], -32602, "{forbidden}: {bad}");
    }
    for forbidden_opt in ["axioms", "left_axioms", "right_axioms"] {
        assert!(compare["inputSchema"]["properties"]["options"]["properties"].get(forbidden_opt).is_none(), "{forbidden_opt}");
        let bad = mcp.request("tools/call", json!({
            "name": "proof_compare",
            "arguments": {"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}, "options": {forbidden_opt: elf}}
        }));
        assert_eq!(bad["error"]["code"], -32602, "{forbidden_opt}: {bad}");
    }
    // Positive capability: compare two functions inside the startup-bound image with CLI == MCP JSON parity.
    let cli_cmp = cli_output(&["proof", "compare", "--left-elf", elf, "--left-symbol", "masked_result",
        "--right-elf", elf, "--right-symbol", "masked_result", "--format", "json"]);
    let mcp_cmp = mcp.tool("proof_compare", json!({"left": {"symbol": "masked_result"}, "right": {"symbol": "masked_result"}}), false);
    assert_tool_bytes(&mcp_cmp, &cli_cmp);

    // Omitting query reports a clear missing-field error instead of selector validation text.
    for tool in ["check_reach", "check_bounds", "check_assert", "check_depends_on", "check_sink"] {
        let reply = mcp.request("tools/call", json!({"name": tool, "arguments": {"target": "masked_result"}}));
        assert_eq!(reply["error"]["code"], -32602, "{tool}: {reply}");
        let msg = reply["error"]["message"].as_str().unwrap_or_default();
        assert!(msg.contains("missing required field 'query'"), "{tool}: {msg}");
    }

    // Exact CLI == MCP parity for check_sink.
    let cli = cli_output(&["check", "--elf", elf, "--symbol", "masked_result", "--sink", "indirect", "--private-stack", "--format", "json"]);
    let body = mcp.tool("check_sink", json!({"target": "masked_result", "query": "indirect", "private_stack": true, "format": "json"}), false);
    assert_tool_bytes(&body, &cli);
    mcp.finish();
}
