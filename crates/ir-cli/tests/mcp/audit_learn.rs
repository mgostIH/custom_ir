use std::fs::{self, File};

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Index};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, MBA, TempDir, assert_tool_bytes, binary, boot_payload, cli_output, output, path_text};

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
    index.functions = (0..12).map(|i| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0, 0x1000 + i);
        fixture.edit_identity().name = format!("candidate{i}");
        fixture.edit_identity().blocks = 1;
        fixture.edit_machine().local_unresolved = i < 2;
        fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
        fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
        fixture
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
    assert_eq!(direct.joined().entry_coverage,Some(ir_index::EntryCoverage::Internal),"{:?}",snapshot.functions);
    assert!(direct.joined().caller_ranges.as_ref().is_some_and(|r| r.callers_closed));
    assert_eq!(escaped.joined().entry_coverage,Some(ir_index::EntryCoverage::AddressTaken));
    assert!(escaped.joined().caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));

    // A second direct call lands just before the helper. Its local
    // fallthrough enters the helper with a different value in EDI.
    let mut overlap = image.clone();
    overlap[0x101e..0x1022].copy_from_slice(&0x19u32.to_le_bytes()); // call 0x40103b
    overlap[0x103b..0x1040].copy_from_slice(&[0xbf,11,0,0,0]);
    let overlapping = build(&overlap);
    let helper = overlapping.functions.iter().find(|f| f.entry.1 == 0x401040).expect("direct helper");
    assert_eq!(helper.joined().entry_coverage,Some(ir_index::EntryCoverage::AddressTaken));
    assert!(helper.joined().caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));
    assert!(helper.joined().unknown_callers);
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
        assert!(build(&bytes).functions.iter().all(|f| f.joined().entry_coverage.is_none()),"section {kind}");
    }
    image[40..48].fill(0);
    image[60..64].fill(0);
    assert!(build(&image).functions.iter().all(|f| f.joined().entry_coverage.is_none()));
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
        assert!(snapshot.functions.iter().any(|f| f.name == "decrypt" && f.joined().caller_ranges.is_some()));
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
