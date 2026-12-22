//! Build-time contracts are bound to their respective loaders. Caller ranges
//! are a query premise: toggling them must not change or re-key the archive.
use ir_index::IndirectReason;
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
const PE: Case = Case { command: "inspect", loader: "--pe", opt_in: &["--assume-default-mxcsr"], selector: "scalar" };
const BOOT: Case = Case { command: "n64", loader: "--n64", opt_in: &["--immutable-boot-rodata", "8000423c..80004244"],
    selector: "0xffffffff80004200" };

fn split_pe() -> Vec<u8> {
    use pe_fixture::{CODE, ENTRY_RVA, Export, ExportTarget, ImportModule, ImportSymbol, PeBuilder};
    let mut image = PeBuilder::new(true);
    image.entry = ENTRY_RVA;
    image.imports = vec![ImportModule { name: "external.dll", symbols: &[ImportSymbol::Name("visit")] }];
    let mut code = vec![0xcc; 0x120];
    let mut function = |offset: usize, name, bytes: &[u8]| {
        code[offset..offset+bytes.len()].copy_from_slice(bytes);
        image.exports.push(Export { name: Some(name), ordinal: image.exports.len() as u32 + 1,
            target: ExportTarget::Code(ENTRY_RVA + offset as u32) });
    };
    // Same eager slot (RVA 0x2100), used as an argument, a call target,
    // a return value, a jump target, and a branch condition respectively.
    function(0, "data_call", &[0x48,0x83,0xec,0x28, 0x48,0x8b,0x0d,0xf5,0x10,0,0,
        0xe8,0x80,0,0,0, 0x48,0x83,0xc4,0x28,0xc3]);
    function(0x20, "open_call", &[0x48,0x83,0xec,0x28, 0xff,0x15,0xd6,0x10,0,0,
        0xb9,6,0,0,0, 0xe8,0x4c,0,0,0, 0x48,0x83,0xc4,0x28,0xc3]);
    function(0x40, "plain_call", &[0x48,0x83,0xec,0x28, 0xb9,8,0,0,0,
        0xe8,0x32,0,0,0, 0x48,0x83,0xc4,0x28,0xc3]);
    function(0x60, "stub_call", &[0x48,0x83,0xec,0x28, 0xe8,0x47,0,0,0,
        0xb9,7,0,0,0, 0xe8,0x0d,0,0,0, 0x48,0x83,0xc4,0x28,0xc3]);
    function(0x80, "scalar", &[0x48,0x89,0xc8,0xc3]);
    function(0x90, "receive", &[0x48,0x89,0xc8,0xc3]);
    function(0xa0, "read_slot", &[0x48,0x8b,0x05,0x59,0x10,0,0,0xc3]);
    function(0xb0, "jump_slot", &[0xff,0x25,0x4a,0x10,0,0]);
    function(0xc0, "test_slot", &[0x48,0x83,0x3d,0x38,0x10,0,0,0, 0x74,6,
        0xb8,1,0,0,0,0xc3, 0x31,0xc0,0xc3]);
    // A caller of a static-only body must see an opaque result, while
    // retaining an independent argument assigned after the call.
    function(0xe0, "opaque_call", &[0x48,0x83,0xec,0x28, 0xe8,0xb7,0xff,0xff,0xff,
        0x48,0x89,0xc1, 0xba,11,0,0,0, 0xe8,0x0a,0,0,0, 0x48,0x83,0xc4,0x28,0xc3]);
    function(0x100, "pair", &[0x48,0x8d,0x04,0x11,0xc3]);
    // mov rax,[rip+iat]; mov [rcx],rax; ret
    function(0x110, "store_slot", &[0x48,0x8b,0x05,0xe9,0x0f,0,0, 0x48,0x89,0x01,0xc3]);
    image.section(".text", ENTRY_RVA, 0x200, CODE, code);
    image.build()
}

fn fixture(case: &Case) -> Vec<u8> {
    if case.loader == PE.loader { return split_pe(); }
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

fn query_premises(client: &mut Client, case: &Case, image: &str, index: &str) -> Result<()> {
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
        let selector = case.selector;
        let mut args = vec!["check", case.loader, image, "--symbol", selector, "--bounds", "return:rax", "--format", "json"];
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
    assert_eq!(index.version, ir_index::CURRENT_SCHEMA_VERSION);
    assert_eq!(contract.assumptions.assume_default_mxcsr == ir_index::MxcsrAssumption::DefaultControlsAtOpSites, enabled && case.loader != BOOT.loader);
    assert_eq!(!contract.boot_rodata.is_empty(), enabled && case.loader == BOOT.loader);
    let row = index.functions.iter().find(|f| f.name == case.selector || format!("{:#x}",f.entry.1) == case.selector).expect("witness");
    if case.loader == BOOT.loader {
        let report: Value = serde_json::from_str(&cli_output(&["audit",source,"--arithmetic-anomalies",
            "--n64",image,"--format","json"]))?;
        assert_eq!(report["numeric_admitted"], true, "{report}");
        assert_eq!(report.get("numeric_rejection"), Some(&Value::Null));
        let site = &row.joined().indirect_sites.as_ref().expect("boot switch")[0];
        assert_eq!(site.evidence.boot_memory.is_some(), enabled);
        assert_eq!(site.targets.len(), if enabled { 2 } else { 0 });
    }
    WorkspaceSession::write_query_cache(source, cache)?;
    let mut qidx = fs::read(cache)?;
    assert_eq!(&qidx[..8], b"IRQIDX\x0f\0");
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
    if !enabled && case.loader != BOOT.loader { query_premises(&mut client, case, image, source)?; }
    for (flag, mode) in AUDITS {
        let cli = cli_output(&["audit",source,case.loader,image,flag,"--format","json"]);
        let report: Value = serde_json::from_str(&cli)?;
        let admitted = !enabled || case.loader == BOOT.loader;
        assert_eq!(report["numeric_admitted"], admitted, "{report}");
        let text = cli_output(&["audit",source,case.loader,image,flag]);
        if !admitted {
            let reason = "numeric contract mismatch: Mxcsr";
            assert_eq!(report["numeric_rejection"], reason);
            assert!(text.contains(reason), "{text}");
        } else { assert_eq!(report.get("numeric_rejection"), Some(&Value::Null)); }
        assert!(text.contains(&format!("numeric_admitted: {admitted}")), "{text}");
        assert_tool_bytes(&client.tool("audit",json!({"mode":mode,"format":"json"}),false), &cli);
    }
    if case.loader == PE.loader {
        assert!(contract.admission.split_views_sha256.is_some());
        if !enabled {
            for name in ["plain_call", "data_call"] {
                let listing = cli_output(&["inspect","--pe",image,"--index",source,"--symbol",name,"--root-only","--format","pseudo"]);
                assert!(listing.contains("eval immutable mappings only; no synthetic import bytes"), "{listing}");
                assert!(listing.contains("rest on the matched canonical snapshot"), "{listing}");
                if name == "data_call" { assert!(listing.contains("0x140002100"), "{listing}"); }
                assert_tool_bytes(&client.tool("decompile_pseudo",json!({"target":name}),false), &listing);
            }
            let mut changed = fs::read(image)?;
            changed[0x200] ^= 1;
            let altered = format!("{image}.altered");
            fs::write(&altered, changed)?;
            assert!(!eval_elf::invoke(&["check","--pe",&altered,"--symbol",case.selector,"--bounds","return:rax",
                "--index",source,"--use-caller-ranges"]).status.success());
        }
    }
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
    if case.loader != BOOT.loader { semantic["boot_rodata"] = json!([[0x402000, 0x402004]]); }
    else { semantic["boot_rodata"] = json!([[0xffff_ffff_8000_423cu64, 0xffff_ffff_8000_4240u64]]); }
    let forged = format!("{header}\n{rest}");
    assert!(Index::read(forged.as_bytes()).is_err());

    let mut changed = row.clone();
    if case.loader != BOOT.loader {
        changed.edit_joined().caller_ranges.as_mut().expect("observed callers").callers_closed = true;
    } else {
        changed.edit_joined().indirect_sites.as_mut().expect("boot switch")[0].evidence.boot_memory = Some(ir_index::BootMemory::Mutable);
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
        assert_eq!(report["numeric_admitted"], true, "{report}");
        assert_eq!(report.get("numeric_rejection"), Some(&Value::Null));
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
        assert!(snapshot.functions.iter().any(|f| f.name == "decrypt" && f.joined().caller_ranges.is_some()));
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
fn compact_elf_refuses_an_unverified_immediate() -> Result<()> {
    let dir = TempDir::new();
    let (elf, index) = (dir.join("relocated.elf"), dir.join("relocated.index"));
    let (elf, index) = (path_text(&elf), path_text(&index));
    let mut image = eval_elf::split_relro(true);
    image[0x2300..0x2308].copy_from_slice(&0x401001u64.to_le_bytes());
    image[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // R_X86_64_IRELATIVE
    fs::write(elf, image)?;
    eval_elf::build_index(elf, index);
    let listing = cli_output(&["inspect","--elf",elf,"--index",index,"--symbol","first_caller","--root-only","--format","pseudo"]);
    assert!(listing.contains("unverified loader bytes") && !listing.contains("call decrypt"), "{listing}");
    let mut client = Client::start(&["--elf",elf,"--index",index]);
    client.initialize("2025-11-25");
    assert_tool_bytes(&client.tool("decompile_pseudo",json!({"target":"first_caller"}),false), &listing);
    client.finish();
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
        let site = row.joined().indirect_sites.iter().flatten().find(|s| s.source == Some(Pc(0,0x401009))).expect("second call");
        if binding == 0x12 && slot == 0x500 {
            let import = index.objects.iter().find(|o| o.name == "f").expect("bound strong import");
            assert_eq!(site.targets,[Pc(0,import.base)]);
            assert_eq!(site.completeness,Completeness::Corroborated);
            assert_eq!(site.reason,Some(IndirectReason::StaticOnlyElfReads));
            assert!(site.evidence.conditions.open_call_preservation);
            assert!(row.joined().indirect_sites.iter().flatten().all(|s| s.completeness != Completeness::Exhaustive));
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
    assert_eq!(row("inline_decode").transfers().return_range.as_ref().expect("verified RELATIVE").registers[0].unsigned, (0x1234,0x1234));
    for name in ["opaque","mutate_initial","undefined_branch","backward_stop"] {
        let reader = row(name);
        assert!(reader.failure().is_none() && reader.transfers().return_range.is_none(), "{name}: {reader:?}");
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
    query_premises(&mut mcp, &ELF, elf, source)?;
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
    let rsi = decrypt.joined().caller_arguments.iter().find(|a| a.register == 6).expect("observed RSI");
    assert_eq!(rsi.sites, 3);
    assert!(rsi.value.is_none(), "{rsi:?}");
    assert!(decrypt.joined().caller_ranges.as_ref().is_none_or(|r| r.registers.iter().all(|f| f.register != 6)));
    let caller = joined.functions.iter().find(|f| f.name == "first_caller").expect("direct caller");
    assert!(caller.joined().calls[0].args.is_empty());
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
        assert_eq!(row.transfers().return_range.is_some(), verified);
        let wire = exports.symbols.iter().find(|s| s.entry == Some(row.entry)).expect("export").summary.as_ref().expect("summary");
        let (effects, scheme) = wire.import_with_source(&[placement], Some(&index.header.semantic_contract.sha1))?;
        assert_eq!(effects.unknown_call, !verified);
        assert_eq!(scheme.return_values().get(ir_core::ast::RegId(0)).is_some(), verified);
    }
    Ok(())
}

#[test]
fn pe_imports_are_only_open_call_targets_not_numeric_values() -> Result<()> {
    let dir = TempDir::new();
    let (image, source) = (dir.join("input"), dir.join("source"));
    let (image, source) = (path_text(&image), path_text(&source));
    fs::write(image, split_pe())?;
    cli_output(&["inspect","--pe",image,"--index-all","--index-exports","--index-out",source]);
    let pseudo = dir.join("pseudo");
    let mixed = eval_elf::invoke(&["inspect","--pe",image,"--index-all","--index-exports","--format","pseudo","--index-out",path_text(&pseudo)]);
    assert!(!mixed.status.success() && String::from_utf8_lossy(&mixed.stderr).contains("indexing uses canonical L1"));
    assert!(!pseudo.exists(), "a display decoder must not publish an index");
    let index = Index::read(fs::read(source)?.as_slice())?;
    let row = |name| index.functions.iter().find(|f| f.name == name).expect("export");
    for name in ["read_slot","data_call","jump_slot","test_slot","store_slot"] {
        let f = row(name);
        assert!(f.failure().is_none() && f.authority().is_restricted() && f.transfers().return_range.is_none(), "{name}: {f:?}");
        assert!(f.out_writes().is_empty() && f.joined().calls.iter().all(|edge| edge.args.is_empty()), "{name}: {f:?}");
        let symbol = index.exports.as_ref().expect("exports").symbols.iter()
            .find(|s| s.entry == Some(f.entry)).expect("exported function");
        assert!(symbol.summary.as_ref().expect("binding").is_dispatch_only(&arch_common::abi::WIN64));
    }
    assert!(row("receive").joined().caller_ranges.is_none());
    let caller = row("opaque_call");
    assert!(!caller.authority().is_restricted() && caller.machine().effects.unknown_call && caller.transfers().return_range.is_none());
    let pair = row("pair").joined().caller_ranges.as_ref().expect("independent assignment after opaque transfer");
    assert_eq!(pair.registers.iter().map(|r| (r.register, r.unsigned)).collect::<Vec<_>>(), [(2,(11,11))]);
    for name in ["open_call","plain_call","stub_call"] { assert!(!row(name).authority().is_restricted(), "{name}"); }
    let ranges = row("scalar").joined().caller_ranges.as_ref().expect("observed integers");
    assert_eq!(ranges.sites, 3);
    assert_eq!(ranges.registers.iter().find(|r| r.register == 1).expect("first argument").unsigned, (6,8));
    let binding = index.objects.iter().find(|o| o.provenance == Some(ir_index::ObjectProvenance::PeImport))
        .expect("eager import").base;
    for f in &index.functions {
        for fact in f.joined().caller_ranges.iter().flat_map(|r| &r.registers).chain(f.transfers().return_range.iter().flat_map(|r| &r.registers)) {
            assert!(![fact.unsigned.0, fact.unsigned.1].contains(&binding), "{}", f.name);
        }
    }
    Ok(())
}

const AUDITS: [(&str, &str); 2] = [("--arithmetic-anomalies", "arithmetic_anomalies"), ("--rom-table-targets", "rom_table_targets")];

#[derive(Clone, Copy, Debug)]
enum NumericCase { DefaultN64, ProjectN64, Elf, Pe }

#[test]
fn shared_numeric_admission_matrix() -> Result<()> {
    use NumericCase::*;
    for case in [DefaultN64, ProjectN64, Elf, Pe] {
        let dir = TempDir::new();
        let (image, source, project) = (dir.join("image"), dir.join("snapshot"), dir.join("project"));
        let (image, source) = (path_text(&image), path_text(&source));
        // A non-leaf saves/restores its link, calls with a0=7 in the delay slot,
        // then returns the callee's masked result. Both numeric consumers matter.
        let (model, mut bytes, target, arg, offset) = match case {
            DefaultN64 | ProjectN64 => (BOOT, boot_payload(&[0x27bd_ffe8, 0xafbf_0014, 0x0c00_108a, 0x2404_0007,
                0x8fbf_0014, 0, 0x03e0_0008, 0x27bd_0018, 0, 0, 0x03e0_0008, 0x3082_00ff, 0, 0]),
                "0x80004228", "return:$v0", 0x102f),
            Elf => (ELF, fixture(&ELF), ELF.selector, "return:rax", 0x10c2),
            Pe => (PE, fixture(&PE), PE.selector, "return:rax", 0x200),
        };
        fs::write(image, &bytes)?;
        let boot = matches!(case, DefaultN64 | ProjectN64);
        let mut build = vec![model.command, model.loader, image, "--index-all", "--index-out", source];
        let mut check = vec!["check", model.loader, image, if boot { "--entry" } else { "--symbol" }, target,
            "--bounds", arg, "--format", "json", "--index", source, "--use-caller-ranges"];
        if matches!(case, ProjectN64) {
            fs::create_dir(&project)?;
            let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
            fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32",
                "code":[{"context":0,"start":0xffff_ffff_8000_4200u64,"end":0xffff_ffff_8000_4230u64}]}).to_string())?;
            build.extend(["--project", path_text(&project)]);
            check.extend(["--project", path_text(&project)]);
        }
        cli_output(&build);
        let archive = fs::read(source)?;
        let snapshot = Index::read(archive.as_slice())?;
        assert!(snapshot.header.semantic_contract.boot_rodata.is_empty());
        let mut resources = vec![model.loader, image, "--index", source];
        if matches!(case, ProjectN64) { resources.extend(["--project", path_text(&project)]); }
        let mut client = Client::start(&resources);
        let proof = cli_output(&check);
        let report: Value = serde_json::from_str(&proof)?;
        assert!(report["contract"]["caller_ranges"]["sites"].as_u64().is_some_and(|n| n > 0));
        if boot {
            assert_eq!(report["observations"][0]["outer"]["unsigned"], json!([7,7]));
            let mut aligned = check.clone();
            aligned.push("--assume-aligned-loads");
            let rejected = eval_elf::invoke(&aligned);
            assert!(!rejected.status.success() && String::from_utf8_lossy(&rejected.stderr).contains("Alignment"), "{case:?}: {rejected:?}");
        }
        assert_tool_bytes(&client.tool("check_bounds", json!({"target":target,"query":arg,"format":"json","use_caller_ranges":true}),false), &proof);
        for (flag, mode) in AUDITS {
            let cli = cli_output(&["audit", source, model.loader, image, flag, "--format", "json"]);
            assert_tool_bytes(&client.tool("audit", json!({"mode":mode,"format":"json"}), false), &cli);
            let report: Value = serde_json::from_str(&cli)?;
            if matches!(case, ProjectN64) {
                // The matched project check above can use the clipped envelope;
                // bare-image audit must not treat the whole payload as that code.
                assert_eq!(report["numeric_admitted"], false, "{report}");
                assert_eq!(report["numeric_rejection"], "numeric contract mismatch: ImageAdmission");
                if flag == "--arithmetic-anomalies" {
                    assert_eq!(report["range_inspections"], json!([]));
                    assert_eq!(report["return_ranges"], json!([]));
                } else { assert_eq!(report["caller_bound_tables"], 0); }
                continue;
            }
            assert_eq!(report["numeric_admitted"], true, "{case:?}: {report}");
            assert_eq!(report.get("numeric_rejection"), Some(&Value::Null));
            if boot {
                assert!(report.get("boot_rodata").is_none());
                if flag == "--arithmetic-anomalies" {
                    assert_eq!(report["range_inspections"][0][0][1], "0xffffffff80004228");
                    assert_eq!(report["return_ranges"][0][2][1], "0xffffffff80004228");
                } else { assert_eq!(report["entries_checked"], 0); }
            }
        }
        client.finish();
        // Simulate an index producer with stronger assumptions or different
        // code bytes, without altering the identity the loader checks first.
        for alignment in [true, false] {
            let mut mismatched = Index::read(archive.as_slice())?;
            let contract = &mut mismatched.header.semantic_contract;
            if alignment { contract.assumptions.assume_aligned_loads = true; }
            else { contract.admission.code_sha256 = Some([7; 32]); }
            mismatched.write(File::create(source)?)?;
            let rejected = eval_elf::invoke(&check);
            assert!(!rejected.status.success(), "{case:?}: {rejected:?}");
            for (flag, _) in AUDITS {
                let cli = cli_output(&["audit", source, model.loader, image, flag, "--format", "json"]);
                let report: Value = serde_json::from_str(&cli)?;
                assert_eq!(report["numeric_admitted"], false, "{case:?}: {report}");
                let reason = report["numeric_rejection"].as_str().expect("withheld reason");
                assert!(String::from_utf8_lossy(&rejected.stderr).contains(reason), "{case:?} {reason}: {rejected:?}");
                assert!(cli_output(&["audit",source,model.loader,image,flag]).contains(reason));
                if alignment { assert!(reason.contains("Alignment"), "{reason}"); }
                if flag == "--arithmetic-anomalies" {
                    assert_eq!(report["range_inspections"], json!([]));
                    assert_eq!(report["return_ranges"], json!([]));
                } else { assert_eq!(report["caller_bound_tables"], 0); }
            }
        }
        fs::write(source, archive)?;
        bytes[offset] ^= 1;
        fs::write(image, bytes)?;
        assert!(!eval_elf::invoke(&check).status.success());
        for (flag, _) in AUDITS {
            assert!(!eval_elf::invoke(&["audit", source, model.loader, image, flag]).status.success());
        }
    }
    Ok(())
}
#[test]
fn contract_matrix() -> Result<()> {
    for case in [ELF, PE, BOOT] {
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
