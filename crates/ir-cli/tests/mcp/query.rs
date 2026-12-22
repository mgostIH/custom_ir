use std::fs::{self, File};
use std::io::BufReader;

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Header, Index, IndirectReason};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, binary, boot_payload, cli_output, output, path_text, symbol_index};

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
        .into_iter().map(|(entry, name)| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_identity().name = name.into();
            fixture.edit_identity().blocks = 1;
            fixture
        }).collect(),
        ..Index::default()
    };
    index.write(File::create(&source).expect("fixture index")).expect("write index");
    ir_index::WorkspaceSession::write_query_cache(&source, &cache).expect("write cache");
    let mut overlay = ir_index::overlay::Overlay::new(&index.header.semantic_contract.sha1).expect("overlay");
    overlay.functions.insert("0x1000/ctx1".into(), ir_index::overlay::FunctionNote {
        name: Some(ir_index::overlay::Stamped::new("renamed".into(), ir_index::overlay::OverlayProvenance::Analyst)),
        ..Default::default()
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
fn invalid_query_filters_have_one_rpc_error_contract() {
    let dir = TempDir::new();
    let (index, cache) = (dir.join("queries.index"), dir.join("queries.qidx"));
    symbol_index(&index, 'a', &["callee"]);
    ir_index::WorkspaceSession::write_query_cache(&index, &cache).expect("cache");
    let (index, cache) = (path_text(&index), path_text(&cache));
    for args in [&["--index", index][..], &["--index", index, "--cache", cache]] {
        let mut client = Client::start(args);
        client.initialize("2024-11-05");
        let run = |client: &mut Client, arguments| client.request("tools/call", json!({"name":"query_index", "arguments":arguments}));
        let args = json!({"option":"--callees", "arg":"callee", "by_loss":true});
        let plain = run(&mut client, args.clone());
        let mut filtered = args;
        filtered["include_local"] = json!(true);
        let filtered = run(&mut client, filtered);
        assert_eq!(plain["error"]["code"], -32602, "{plain}");
        assert_eq!(plain["error"], filtered["error"]);
        assert!(plain["error"]["message"].as_str().expect("error message").contains("--by-loss requires --open-breakdown"));
        client.finish();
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
    }, functions: vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = entry;
        fixture.edit_identity().name = "dispatcher".into();
        fixture.edit_identity().blocks = 6;
        fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
        fixture.edit_joined().indirect_sites = Some((0..6).map(|block| IndirectRecord { block: Some(block),
            source: Some(Pc(0, entry.1 + 4 * u64::from(block))), kind: SiteKind::IndirectJump,
            origin: SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
            reason: Some(IndirectReason::ResidualIndirectJump), targets: Vec::new(), evidence: Default::default() }).collect());
        fixture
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
    let unsupported = mcp_archive.request("tools/call", json!({"name":"query_index",
        "arguments":{"option":"--list-functions","witness_limit":0}}));
    assert_eq!(unsupported["error"]["code"], -32602, "{unsupported}");
    assert!(unsupported["error"]["message"].as_str().expect("message").contains("requires a witness query"), "{unsupported}");
    mcp_archive.finish();
    mcp_cache.finish();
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
    let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "mips", "o32",
        ir_index::ImagePlacement::MappedBoot { entry: entry.1, memory: ir_index::BootMemory::Mutable }),
        ..Default::default() }, functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_identity().name = "original".into();
            fixture
        }], ..Default::default() };
    index.write(File::create(&archive).expect("archive")).expect("index");
    let mut overlay = ir_index::overlay::Overlay::new(&sha).expect("overlay");
    overlay.functions.insert(ir_index::overlay::pc_key(entry).to_string(), ir_index::overlay::FunctionNote {
        name: Some(ir_index::overlay::Stamped::new("FromOverlay".into(), ir_index::overlay::OverlayProvenance::Analyst)),
        ..Default::default()
    });
    overlay.globals.insert(format!("{:#x}", project_only.1), ir_index::overlay::GlobalNote {
        name: Some(ir_index::overlay::Stamped::new("OtherGlobal".into(), ir_index::overlay::OverlayProvenance::Analyst)),
        ..Default::default()
    });
    for addr in ["0x1000", "0x1004"] {
        overlay.globals.insert(addr.into(), ir_index::overlay::GlobalNote {
            name: Some(ir_index::overlay::Stamped::new("ProjectOnly".into(), ir_index::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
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
    let ptr_ty = || ir_index::PortType { scalar: ir_index::PortScalar::Pointer, ..Default::default() };
    let port = || ir_index::PortType { scalar: ir_index::PortScalar::Pointer,
        shape: Some(ir_index::ShapeRef(0)), ..Default::default() };
    let param = |write| ParamField { site: (1, u32::from(write)), register: 0, offset: 4, width: 32, write,
        arithmetic: Default::default(),
        source: Some(pc(if write { 0x2014 } else { 0x2010 })), type_hint: Some(FieldType::Ptr), guarded: false,
        guards: vec![FieldGuard { block: 0, register: 1, equal: true, width: 8, value: 7 }] };
    let digest = "a".repeat(40);
    let index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&digest, "gba", arch_common::abi::AAPCS.name,
            ir_index::ImagePlacement::Cartridge { load_base: 0 }), ..Default::default() },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x1000);
                fixture.edit_identity().name = "Construct".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_local().inputs = vec![0];
                fixture.edit_local().input_types = [(0, port())].into();
                fixture.edit_local().shapes = vec![ir_index::Shape {
                    fields: vec![
                        ir_index::ShapeFieldGroup::Field(ir_index::ShapeField {
                            offset: 0, width: 32, reads: vec![], writes: vec![ptr_ty()],
                        }),
                        ir_index::ShapeFieldGroup::Field(ir_index::ShapeField {
                            offset: 8, width: 32, reads: vec![], writes: vec![ptr_ty()],
                        }),
                    ],
                    ..Default::default()
                }];
                fixture.edit_joined().receiver_stamps = vec![stamp(0, 0x7000), stamp(8, 0x7200)];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x2000);
                fixture.edit_identity().name = "SetField".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 4;
                fixture.edit_local().inputs = vec![0, 1];
                fixture.edit_joined().method_slots = vec![(0x7000, 1)];
                fixture.edit_local().param_fields = vec![param(false), param(true)];
                fixture.edit_local().field_deps = vec![ir_index::FieldDep { read:None, write:ir_index::FieldRef::Parameter(1),
                    effect:ir_index::Mutation::ConstWrite, amount:7 }];
                fixture.edit_local().input_types = [(0, port())].into();
                fixture.edit_local().shapes = vec![ir_index::Shape {
                    fields: vec![
                        ir_index::ShapeFieldGroup::Field(ir_index::ShapeField {
                            offset: 4, width: 32, reads: vec![ptr_ty()], writes: vec![ptr_ty()],
                        }),
                    ],
                    ..Default::default()
                }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x3000);
                fixture.edit_identity().name = "Handler".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_local().accesses = vec![global(0x9000)];
                fixture.edit_joined().calls = vec![
                    edge(0x3010, 0x2000, vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 0xa000 } },
                        CallSiteArg { register: 1, value: CallArgValue::Const { v: 0x107 } }]),
                    edge(0x3020, 0x4000, vec![])];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x4000);
                fixture.edit_identity().name = "Input".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_local().accesses = vec![global(0x04000130), Access { cell: true, offset: 12, write: true, ..global(0x9200) }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x5000);
                fixture.edit_identity().name = "Root".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().calls = vec![edge(0x5010, 0x3000, vec![]), edge(0x5020, 0x2000, vec![])];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x6000);
                fixture.edit_identity().name = "Array".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 4;
                fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_local().accesses = [(0, None), (40, None), (8, Some((1, 4))), (128, None)].into_iter().enumerate().map(|(i,(offset,bounds))|
                    Access { offset, stride: if i == 2 { 8 } else { 88 }, bounds, write: true, field_offset: (i == 3).then_some(40),
                        site: Some((0, i as u32)), ..global(0xb000) }).collect();
                fixture.edit_local().field_deps = (0..4).map(|i| ir_index::FieldDep { read: None, write: ir_index::FieldRef::Global(i),
                    effect: ir_index::Mutation::Zero, amount: 0 }).collect();
                fixture
            },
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
