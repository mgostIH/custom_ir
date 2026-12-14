//! Build-time contracts are bound to their respective loaders. Caller ranges
//! are a query premise: toggling them must not change or re-key the archive.
use super::*;
use ir_index::WorkspaceSession;

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

struct Case {
    command: &'static str,
    loader: &'static str,
    opt_in: &'static [&'static str],
    selector: &'static str,
}

const ELF: Case = Case { command: "inspect", loader: "--elf", opt_in: &["--vptr-immutable-post-ctor"], selector: "decrypt" };
const BOOT: Case = Case { command: "n64", loader: "--n64", opt_in: &["--immutable-boot-rodata", "8000423c..80004244"],
    selector: "0xffffffff80004200" };

fn fixture(case: &Case) -> Vec<u8> {
    if case.loader == BOOT.loader {
        return boot_payload(&[0x2c81_0002, 0x1020_0007, 0, 0x0004_5080, 0x3c01_8000, 0x002a_0821,
            0x8c2a_423c, 0x0140_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0, 0x03e0_0008, 0,
            0x8000_422c, 0x8000_4234]);
    }
    let mut image = eval_elf::image();
    // Keep only the null symbol, three callers and their callee. Return RSI,
    // whose observed values 6 and 8 must not leak into an unconditional check.
    image[0x3520..0x3528].copy_from_slice(&(5u64 * 24).to_le_bytes());
    image[0x10c0..0x10c4].copy_from_slice(&[0x48, 0x89, 0xf0, 0xc3]);
    image
}

fn query_premises(client: &mut Client, elf: &str, index: &str, selector: &str) -> Result<()> {
    let tools = client.request("tools/list", json!({}));
    for tool in tools["result"]["tools"].as_array().expect("tool schema") {
        let properties = &tool["inputSchema"]["properties"];
        let supports = matches!(tool["name"].as_str(), Some("check_bounds" | "check_reach"));
        assert_eq!(properties["use_caller_ranges"]["type"] == "boolean", supports, "{}", tool["name"]);
        // Neither build switch may be introduced by an individual MCP request.
        assert!(properties.get("immutable_boot_rodata").is_none() && properties.get("vptr_immutable_post_ctor").is_none());
    }
    let mut baseline = None;
    for enabled in [false, true, true, false] {
        let mut args = vec!["check", "--elf", elf, "--symbol", selector, "--bounds", "return:rax", "--format", "json"];
        if enabled { args.extend(["--index", index, "--use-caller-ranges"]); }
        let cli = cli_output(&args);
        let tool = client.tool("check_bounds", json!({"target":selector,"query":"return:rax","format":"json",
            "use_caller_ranges":enabled}), false);
        assert_tool_bytes(&tool, &cli);
        let report: Value = serde_json::from_str(&cli)?;
        let premise = &report["contract"]["caller_ranges"];
        assert_eq!(report["observations"][0]["outer"]["unsigned"] == json!([6,8]), enabled, "{report}");
        if enabled {
            assert_eq!(premise["sites"], 3);
            assert_eq!(premise["scope"], "observed_callers_only");
            assert_eq!(premise["callers_closed"], false);
        } else {
            assert!(premise.is_null());
            if let Some(first) = &baseline { assert_eq!(first, &cli); }
            baseline = Some(cli);
        }
    }
    Ok(())
}

fn check_snapshot(case: &Case, image: &str, source: &str, other: &str, cache: &str, enabled: bool) -> Result<()> {
    let archive = fs::read(source)?;
    let index = Index::read(archive.as_slice())?;
    let contract = &index.header.semantic_contract;
    assert_eq!(index.version, 23);
    assert_eq!(contract.assumptions.vptr_immutable_post_ctor, enabled && case.loader == ELF.loader);
    assert_eq!(!contract.boot_rodata.is_empty(), enabled && case.loader == BOOT.loader);
    let row = index.functions.iter().find(|f| f.name == case.selector || format!("{:#x}",f.entry.1) == case.selector).expect("witness");
    if case.loader == BOOT.loader {
        let site = &row.indirect_sites.as_ref().expect("boot switch")[0];
        assert_eq!(site.evidence.boot_memory.is_some(), enabled);
        assert_eq!(site.targets.len(), if enabled { 2 } else { 0 });
    }
    WorkspaceSession::write_query_cache(source, cache)?;
    let mut qidx = fs::read(cache)?;
    assert_eq!(&qidx[..8], b"IRQIDX\x08\0");
    assert_eq!(u32::from_le_bytes(qidx[8..12].try_into()?), index.version);
    assert!(WorkspaceSession::open_with_cache(other, cache).is_err());
    let mut seekable = WorkspaceSession::open_with_cache(source, cache)?;
    assert_eq!(seekable.header(), &index.header);
    let mut targeted = Vec::new();
    seekable.query_json("--function", Some(case.selector), &mut targeted)?;
    let cli = cli_output(&["query",source,"--function",case.selector,"--format","json"]);
    assert_eq!(targeted, cli.as_bytes());
    let result: Value = serde_json::from_slice(&targeted)?;
    assert_eq!(result["function"], json!(row));
    let mut client = Client::start(&[case.loader, image, "--index", source, "--cache", cache]);
    let metadata = client.initialize("2025-11-25");
    assert_eq!(metadata["contracts"], json!(index.header.contracts));
    assert_eq!(metadata["contracts_sha256"], ir_index::display::contracts_sha256(&index.header)?);
    assert_tool_bytes(&client.tool("query_function", json!({"selector":case.selector,"format":"json"}), false), &cli);
    if !enabled && case.loader == ELF.loader { query_premises(&mut client, image, source, case.selector)?; }
    client.finish();
    assert_eq!(fs::read(source)?, archive);

    // Corrupt just the selected body. Opening still works, but no partial
    // result may be emitted from the targeted read on a new session.
    let encoded = serde_json::to_vec(row)?;
    let start = qidx.windows(encoded.len()).position(|s| s == encoded).expect("encoded QIDX row");
    // Keep the JSON valid; a changed entry PC must not be trusted.
    let entry = serde_json::to_vec(&row.entry)?;
    let pc_end = encoded.windows(entry.len()).position(|s| s == entry).expect("entry") + entry.len() - 2;
    qidx[start + pc_end] ^= 1;
    fs::write(cache, &qidx)?;
    let mut altered = WorkspaceSession::open_with_cache(source, cache)?;
    let mut out = Vec::new();
    assert!(altered.query_json("--function", Some(case.selector), &mut out).is_err());
    assert!(out.is_empty());

    // Syntactically valid but unbound premises in an otherwise valid archive.
    let (header, rest) = std::str::from_utf8(&archive)?.split_once('\n').expect("header");
    let mut header: Value = serde_json::from_str(header)?;
    let semantic = &mut header["header"]["semantic_contract"];
    if case.loader == ELF.loader { semantic["immutable_vtables"] = json!([0x402000]); }
    else { semantic["boot_rodata"] = json!([[0xffff_ffff_8000_423cu64, 0xffff_ffff_8000_4240u64]]); }
    let forged = format!("{header}\n{rest}");
    assert!(Index::read(forged.as_bytes()).is_err());

    let mut changed = row.clone();
    if case.loader == ELF.loader {
        changed.caller_ranges.as_mut().expect("observed callers").callers_closed = true;
    } else {
        changed.indirect_sites.as_mut().expect("boot switch")[0].evidence.boot_memory = Some(ir_index::BootMemory::Mutable);
    }
    let altered = std::str::from_utf8(&archive)?.replacen(std::str::from_utf8(&encoded)?, &serde_json::to_string(&changed)?, 1);
    assert!(Index::read(altered.as_bytes()).is_err());
    Ok(())
}

#[test]
fn contract_matrix() -> Result<()> {
    for case in [ELF, BOOT] {
        let dir = TempDir::new();
        let (image, profile, out) = (dir.join("image"), dir.join("profile"), dir.join("out.jsonl"));
        let (image, profile, out) = (path_text(&image), path_text(&profile), path_text(&out));
        fs::write(image, fixture(&case))?;
        let build = |enabled, jobs, destination, previous: Option<&str>| -> Result<Value> {
            let mut args = vec![case.command, case.loader, image, "--index-all", "--index-out", destination,
                "--profile-out", profile, "--jobs", jobs];
            if enabled { args.extend_from_slice(case.opt_in); }
            if let Some(path) = previous { args.extend(["--reuse-index", path]); } else { args.push("--index-reusable"); }
            cli_output(&args);
            let mut result: Value = serde_json::from_slice(&fs::read(profile)?)?;
            Ok(result["run"].take())
        };
        let (off, on) = (dir.join("off.jsonl"), dir.join("on.jsonl"));
        let (off, on) = (path_text(&off), path_text(&on));
        let states = [(false,off,on), (true,on,off)];
        for (enabled, source, _) in states { build(enabled, "1", source, None)?; }
        for (enabled, source, opposite) in states {
            let canonical = fs::read(source)?;
            for previous in [None, Some(opposite), Some(source)] {
                let run = build(enabled, "4", out, previous)?;
                assert!(canonical == fs::read(out)?, "{:?} {enabled} {previous:?}: archive changed", case.opt_in);
                if previous == Some(source) {
                    assert!(run["reused_sccs"].as_u64().is_some_and(|n| n > 0), "{run}");
                    assert_eq!(run["reanalyzed_sccs"], 0);
                    assert!(run["reuse_misses"].as_object().is_some_and(|m| !m.is_empty() && m.values().all(|n| n == 0)), "{run}");
                } else if previous.is_some() {
                    assert_eq!(run["reused_sccs"], 0, "{run}");
                    assert!(run["reuse_misses"]["contract_changed"].as_u64().is_some_and(|n| n > 0), "{run}");
                }
            }
            let cache = dir.join(if enabled { "on.qidx" } else { "off.qidx" });
            check_snapshot(&case, image, source, opposite, path_text(&cache), enabled)?;
        }
    }
    Ok(())
}
