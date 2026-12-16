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

const ELF: Case = Case { command: "inspect", loader: "--elf", opt_in: &["--assume-default-mxcsr"], selector: "decrypt" };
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
        // Boot ranges are an index-build premise, not a query switch.
        assert!(properties.get("immutable_boot_rodata").is_none());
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
    assert_eq!(index.version, 25);
    assert_eq!(contract.assumptions.assume_default_mxcsr == ir_index::MxcsrAssumption::DefaultControlsAtOpSites, enabled && case.loader == ELF.loader);
    assert_eq!(!contract.boot_rodata.is_empty(), enabled && case.loader == BOOT.loader);
    let row = index.functions.iter().find(|f| f.name == case.selector || format!("{:#x}",f.entry.1) == case.selector).expect("witness");
    if case.loader == BOOT.loader {
        let report: Value = serde_json::from_str(&cli_output(&["audit",source,"--arithmetic-anomalies",
            "--n64",image,"--format","json"]))?;
        assert_eq!(report["numeric_admitted"], enabled, "{report}");
        let site = &row.indirect_sites.as_ref().expect("boot switch")[0];
        assert_eq!(site.evidence.boot_memory.is_some(), enabled);
        assert_eq!(site.targets.len(), if enabled { 2 } else { 0 });
    }
    WorkspaceSession::write_query_cache(source, cache)?;
    let mut qidx = fs::read(cache)?;
    assert_eq!(&qidx[..8], b"IRQIDX\x0a\0");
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
    if case.loader == ELF.loader { semantic["boot_rodata"] = json!([[0x402000, 0x402004]]); }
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
fn boot_arithmetic_binds_the_actual_payload_and_immutable_slices() -> Result<()> {
    let dir = TempDir::new();
    let (rom, index) = (dir.join("boot.z64"), dir.join("boot.jsonl"));
    let (rom, index) = (path_text(&rom), path_text(&index));
    // lui at,0x8000; lw t0,0x4220(at); divu a0,t0; mflo v0; jr ra; nop.
    // The verified word at 0x80004220 supplies a concrete zero divisor.
    fs::write(rom, boot_payload(&[0x3c01_8000, 0x8c28_4220, 0x0088_001b, 0x0000_1012, 0x03e0_0008, 0, 0, 0, 0]))?;
    let audit = ["audit",index,"--n64",rom,"--arithmetic-anomalies","--format","json"];
    for flags in [&[][..], &["--immutable-boot-rodata","80004220..80004224"], &["--immutable-boot-payload"]] {
        let mut build = vec!["n64","--n64",rom,"--index-all","--index-out",index];
        build.extend_from_slice(flags);
        cli_output(&build);
        let report: Value = serde_json::from_str(&cli_output(&audit))?;
        assert_eq!(report["numeric_admitted"], !flags.is_empty(), "{report}");
        if flags.is_empty() {
            assert!(report.get("boot_rodata").is_none());
            continue;
        }
        let original = Index::read(fs::read(index)?.as_slice())?;
        assert!(report["boot_rodata"].as_array().is_some_and(|ranges| !ranges.is_empty()));
        assert_eq!(report["div_zero_count"], 1, "{report}");
        assert_eq!(report["div_zeros"][0]["replayed"], true, "{report}");
        for change_range in [false, true] {
            let mut altered = original.clone();
            let c = &mut altered.header.semantic_contract;
            if change_range {
                // Keep geometry and placement internally consistent. Only
                // the live boot payload can disprove the recorded digest.
                let start = c.memory_regions[0].start + 4;
                c.boot_rodata = vec![(start, start + 8)];
                let geometry = [start.to_le_bytes(), 8u64.to_le_bytes()].concat();
                c.placement = ir_index::ImagePlacement::MappedBoot {
                    entry: c.memory_regions[0].start,
                    memory: ir_index::BootMemory::ImmutableRanges { ranges_sha1: arch_common::image_sha1(&geometry) },
                };
            } else {
                c.admission.readonly_sha256 = Some([7;32]);
                c.admission.eval_readonly_sha256 = Some([7;32]);
            }
            altered.write(File::create(index)?)?;
            let result = eval_elf::invoke(&audit);
            assert!(!result.status.success() && String::from_utf8_lossy(&result.stderr).contains("boot contract bytes"), "{result:?}");
        }
    }
    Ok(())
}

#[test]
fn elf_process_entry_has_no_call_push_in_clean_view() -> Result<()> {
    let dir = TempDir::new();
    let path = dir.join("entry.elf");
    let mut image = eval_elf::image();
    // mov rax,rsp; and rax,8; ret. Only the second symbol is entered by CALL.
    let probe = [0x48, 0x89, 0xe0, 0x48, 0x83, 0xe0, 8, 0xc3];
    for start in [0x1000, 0x1040] { image[start..start + probe.len()].copy_from_slice(&probe); }
    fs::write(&path, image)?;
    for (symbol, entry) in [(None, true), (Some("first_caller"), true), (Some("second_caller"), false)] {
        let mut args = vec!["inspect", "--elf", path_text(&path), "--view", "clean", "--format", "pseudo"];
        if let Some(name) = symbol { args.extend(["--symbol", name]); }
        let text = cli_output(&args);
        assert_eq!(text.contains("return 0x8:bv64;"), !entry, "{text}");
        if entry { assert!(text.contains(" & 0x8:bv64"), "{text}"); }
    }
    Ok(())
}

#[test]
fn elf_pseudo_discloses_only_project_admitted_relro() -> Result<()> {
    let dir = TempDir::new();
    let (path, project, index) = (dir.join("eager.elf"), dir.join("project"), dir.join("eager.index"));
    let image = eval_elf::eager_relro(24, 0, false);
    let sha: String = arch_common::image_sha1(&image).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&path, image)?;
    fs::create_dir(&project)?;
    fs::write(project.join("manifest.json"), json!({
        "version":1,"isa":"x86","abi":"sysv","sha1":sha,"load_base":0,
        "memory":[{"kind":"mutable","start":eval_elf::RODATA,"end":eval_elf::RODATA+0x1000}]
    }).to_string())?;
    let (elf, project, index) = (path_text(&path), path_text(&project), path_text(&index));
    cli_output(&["inspect","--elf",elf,"--base","0","--index-all","--index-out",index]);
    for indexed in [false, true] {
        for filtered in [false, true] {
            let mut opts = vec!["--elf",elf,"--base","0"];
            if indexed { opts.extend(["--index",index]); }
            if filtered { opts.extend(["--project", project]); }
            let mut args = vec!["inspect"];
            args.extend_from_slice(&opts);
            args.extend(["--symbol","decrypt","--root-only","--format","pseudo"]);
            let text = cli_output(&args);
            assert_eq!(text.contains("includes verified RELRO bytes"), !filtered, "{text}");
            let mut client = Client::start(&opts);
            client.initialize("2025-11-25");
            assert_tool_bytes(&client.tool("decompile_pseudo", json!({"target":"decrypt"}), false), &text);
            client.finish();
        }
    }
    Ok(())
}

#[test]
fn split_elf_pseudo_requires_concrete_data_and_verified_code() -> Result<()> {
    let dir = TempDir::new();
    let (elf, index) = (dir.join("split.elf"), dir.join("split.jsonl"));
    let (elf, index) = (path_text(&elf), path_text(&index));
    let mut unverified_code = eval_elf::split_relro(true);
    // Keep an independent RELRO section, but move one binding into an
    // unused part of the executable mapping outside the selected caller.
    unverified_code[0x2300..0x2308].copy_from_slice(&0x4013e0u64.to_le_bytes());
    for (bytes, eligible) in [(eval_elf::split_relro(true), true), (eval_elf::split_relro(false), false),
        (eval_elf::relro_with_external_function(), false), (unverified_code, false)] {
        fs::write(elf, bytes)?;
        eval_elf::build_index(elf, index);
        let snapshot = Index::read(fs::read(index)?.as_slice())?;
        assert!(snapshot.functions.iter().any(|f| f.name == "decrypt" && f.caller_ranges.is_some()));
        let pseudo = cli_output(&["inspect","--elf",elf,"--index",index,"--symbol","first_caller","--root-only","--format","pseudo"]);
        // Only a matched canonical register contract enables indexed
        // preservation and overwrite proofs in compact pseudo output.
        assert_eq!(pseudo.contains("rest on the matched canonical snapshot"), eligible, "{pseudo}");
        let mut client = Client::start(&["--elf",elf,"--index",index]);
        client.initialize("2025-11-25");
        assert_tool_bytes(&client.tool("decompile_pseudo",json!({"target":"first_caller"}),false), &pseudo);
        client.finish();
    }
    Ok(())
}

#[test]
fn hoisted_strong_import_requires_the_static_elf_premise() -> Result<()> {
    use ir_index::Completeness;
    let dir = TempDir::new();
    let (elf, archive) = (dir.join("hoisted.elf"), dir.join("hoisted.jsonl"));
    for (binding,slot) in [(0x12,0x500u32),(0x22,0x500),(0x12,0x510),(0x12,0x70)] {
        let mut image = eval_elf::split_relro(true);
        image[0x241c] = binding;
        // mov rbx,[rip+slot]; call rbx; call rbx; ret. Only the second
        // call requires preservation across an unavailable body.
        image[0x1000..0x100c].copy_from_slice(&[0x48,0x8b,0x1d,0,0,0,0,0xff,0xd3,0xff,0xd3,0xc3]);
        image[0x1003..0x1007].copy_from_slice(&(0x1000+slot-7).to_le_bytes());
        fs::write(&elf,image)?;
        eval_elf::build_index(path_text(&elf),path_text(&archive));
        let index = Index::read(fs::read(&archive)?.as_slice())?;
        let row = index.functions.iter().find(|f| f.name == "first_caller").expect("caller");
        let site = row.indirect_sites.iter().flatten().find(|s| s.source == Some(Pc(0,0x401009))).expect("second call");
        if binding == 0x12 && slot == 0x500 {
            let import = index.objects.iter().find(|o| o.name == "f").expect("bound strong import");
            assert_eq!(site.targets,[Pc(0,import.base)]);
            assert_eq!(site.completeness,Completeness::Corroborated);
            assert_eq!(site.reason.as_deref(),Some("static_only_elf_reads"));
            assert!(site.evidence.conditions.open_call_preservation);
            assert!(row.indirect_sites.iter().flatten().all(|s| s.completeness != Completeness::Exhaustive));
            let pseudo = cli_output(&["inspect","--elf",path_text(&elf),"--index",path_text(&archive),
                "--symbol","first_caller","--root-only","--format","pseudo"]);
            assert!(pseudo.lines().any(|line| line.contains("corroborated ->") && line.contains("[preserve]")
                && line.contains("[static-elf]") && line.contains("@0x401009")), "{pseudo}");
        } else {
            assert_eq!(site.completeness,Completeness::Open,"binding={binding:#x} slot={slot:#x} {site:?}");
            assert!(site.targets.is_empty());
        }
    }
    Ok(())
}

#[test]
fn split_elf_numeric_contract() -> Result<()> {
    let dir = TempDir::new();
    let (elf, source, cache, out, profile) = (dir.join("elf"), dir.join("source.jsonl"), dir.join("qidx"),
        dir.join("out.jsonl"), dir.join("profile"));
    let (elf, source, cache, out, profile) = (path_text(&elf), path_text(&source), path_text(&cache), path_text(&out), path_text(&profile));
    fs::write(elf, eval_elf::split_relro(true))?;
    cli_output(&["inspect","--elf",elf,"--index-all","--jobs","1","--index-reusable","--index-out",source]);
    let reuse = ["inspect","--elf",elf,"--index-all","--jobs","4","--reuse-index",source,"--index-out",out,"--profile-out",profile];
    cli_output(&reuse);
    let archive = fs::read(source)?;
    assert!(archive == fs::read(out)?);
    let run: Value = serde_json::from_slice(&fs::read(profile)?)?;
    assert_eq!(run["run"]["reanalyzed_sccs"], 0, "{run}");
    let index = Index::read(archive.as_slice())?;
    let admission = index.header.semantic_contract.admission;
    assert!(admission.eval_readonly_sha256.is_some() && admission.readonly_sha256 != admission.eval_readonly_sha256);
    let row = |name| index.functions.iter().find(|f| f.name == name).expect("reader");
    assert_eq!(row("inline_decode").return_range.as_ref().expect("verified RELATIVE").registers[0].unsigned, (0x1234,0x1234));
    for name in ["opaque","mutate_initial","undefined_branch","backward_stop"] {
        let reader = row(name);
        assert!(reader.failure.is_none() && reader.return_range.is_none(), "{name}: {reader:?}");
    }
    WorkspaceSession::write_query_cache(source, cache)?;
    let mut mcp = Client::start(&["--index",source,"--cache",cache,"--elf",elf]);
    mcp.initialize("2025-11-25");
    let audit = ["audit",source,"--elf",elf,"--arithmetic-anomalies","--format","json"];
    let cli = cli_output(&audit);
    let report: Value = serde_json::from_str(&cli)?;
    assert_eq!(report["numeric_admitted"], true, "{report}");
    assert_tool_bytes(&mcp.tool("audit",json!({"mode":"arithmetic_anomalies","format":"json"}),false), &cli);
    assert_tool_bytes(&mcp.tool("query_function",json!({"selector":"inline_decode","format":"json"}),false),
        &cli_output(&["query",source,"--function","inline_decode","--format","json"]));
    assert_tool_bytes(&mcp.tool("index_stats", json!({}), false), &cli_output(&["query",source,"--stats"]));
    let pseudo = cli_output(&["inspect","--elf",elf,"--index",source,"--symbol","first_caller","--root-only",
        "--format","pseudo","--pseudo-strict"]);
    assert!(pseudo.contains("indexed callees"), "{pseudo}");
    query_premises(&mut mcp, elf, source, "decrypt")?;
    mcp.finish();
    let (header, rest) = std::str::from_utf8(&archive)?.split_once('\n').expect("header");
    let mut header: Value = serde_json::from_str(header)?;
    header["header"]["semantic_contract"]["admission"].as_object_mut().expect("admission").remove("eval_readonly_sha256");
    assert!(Index::read(format!("{header}\n{rest}").as_bytes()).is_err());
    header["header"]["semantic_contract"]["admission"]["eval_readonly_sha256"] = json!(vec![7;32]);
    fs::write(source, format!("{header}\n{rest}"))?;
    assert!(WorkspaceSession::open_with_cache(source, cache).is_err());
    for args in [&reuse[..], &audit, &["query",source,"--stats"],
        &["inspect","--elf",elf,"--index",source,"--symbol","decrypt","--format","pseudo"]] {
        assert!(!eval_elf::invoke(args).status.success(), "{args:?}");
    }

    // A caller that loads RSI from a synthetic GLOB_DAT joins as unknown.
    // It must neither inject the synthetic address nor leave only the two
    // known sites (which would incorrectly constrain the callee to [6,8]).
    fs::write(elf, eval_elf::split_callers())?;
    eval_elf::build_index(elf, source);
    let joined = Index::read(fs::read(source)?.as_slice())?;
    let decrypt = joined.functions.iter().find(|f| f.name == "decrypt").expect("callee");
    let rsi = decrypt.caller_arguments.iter().find(|a| a.register == 6).expect("observed RSI");
    assert_eq!(rsi.sites, 3);
    assert!(rsi.value.is_none(), "{rsi:?}");
    assert!(decrypt.caller_ranges.as_ref().is_none_or(|r| r.registers.iter().all(|f| f.register != 6)));
    let caller = joined.functions.iter().find(|f| f.name == "first_caller").expect("direct caller");
    assert!(caller.calls[0].args.is_empty());
    let mut client = Client::start(&["--elf",elf,"--index",source]);
    client.initialize("2025-11-25");
    for name in ["first_caller", "caller_unavailable"] {
        let listing = cli_output(&["inspect","--elf",elf,"--index",source,"--symbol",name,"--root-only","--format","pseudo"]);
        assert_tool_bytes(&client.tool("decompile_pseudo",json!({"target":name}),false), &listing);
        if name == "first_caller" {
            assert!(listing.contains("decrypt") && listing.contains("0x402500"), "{listing}");
            assert!(!listing.contains("0x50000"), "{listing}");
            let plain = cli_output(&["inspect","--elf",elf,"--symbol",name,"--root-only","--format","pseudo"]);
            assert!(plain.contains("0x402500") && !plain.contains("0x50000"), "{plain}");
            let strict = cli_output(&["inspect","--elf",elf,"--index",source,"--symbol",name,"--root-only","--format","pseudo","--pseudo-strict"]);
            // The image contract still names the synthetic namespace.
            // No instruction may use one of those addresses as its value.
            assert!(!strict.contains("500000:bv64"), "{strict}");
            assert!(strict.contains("write_reg[rsi, bv64] %"), "{strict}");
            assert_tool_bytes(&client.tool("decompile_pseudo",json!({"target":name,"strict":true}),false), &strict);
        } else {
            assert!(listing.contains("opaque") && listing.contains("arity unproved"), "{listing}");
            assert!(!listing.contains("snapshot arguments"), "{listing}");
        }
    }
    client.finish();

    fs::write(elf, eval_elf::split_relro(false))?;
    eval_elf::build_index(elf, source);
    let empty = Index::read(fs::read(source)?.as_slice())?;
    assert!(empty.header.semantic_contract.admission.eval_readonly_sha256.is_none());
    let report: Value = serde_json::from_str(&cli_output(&audit))?;
    assert_eq!(report["numeric_admitted"], false);
    assert_eq!(report["return_ranges"], json!([]));
    assert_eq!(report["range_inspections"], json!([]));
    Ok(())
}

#[test]
fn linked_elf_returns_do_not_freeze_synthetic_got_inequality() -> Result<()> {
    let dir = TempDir::new();
    let (elf, source, out, profile) = (dir.join("elf"), dir.join("source"), dir.join("out"), dir.join("profile"));
    let (elf, source, out, profile) = (path_text(&elf), path_text(&source), path_text(&out), path_text(&profile));
    fs::write(elf, eval_elf::split_exports())?;
    cli_output(&["inspect","--elf",elf,"--index-all","--index-exports","--index-reusable","--index-out",source]);
    cli_output(&["inspect","--elf",elf,"--index-all","--index-exports","--reuse-index",source,"--index-out",out,"--profile-out",profile]);
    let archive = fs::read(source)?;
    assert!(archive == fs::read(out)?);
    let run: Value = serde_json::from_slice(&fs::read(profile)?)?;
    assert_eq!(run["run"]["reanalyzed_sccs"], 0, "{run}");
    let index = Index::read(archive.as_slice())?;
    let exports = index.exports.as_ref().expect("library");
    let (start,end) = exports.image;
    let placement = ir_analysis::effects::Placement { start, end, window:0x800000 };
    for (name, verified) in [("opaque",false), ("inline_decode",true)] {
        let row = index.functions.iter().find(|f| f.name == name).expect("leaf");
        assert_eq!(row.return_range.is_some(), verified);
        let wire = exports.symbols.iter().find(|s| s.entry == Some(row.entry)).expect("export").summary.as_ref().expect("summary");
        let (effects, scheme) = wire.import_with_source(&[placement], Some(&index.header.semantic_contract.sha1))?;
        assert_eq!(effects.unknown_call, !verified);
        assert_eq!(scheme.return_values().get(ir_core::ast::RegId(0)).is_some(), verified);
    }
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
