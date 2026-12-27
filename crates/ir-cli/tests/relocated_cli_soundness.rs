//! Pure-CLI soundness tests relocated from retired MCP test modules so they
//! stay active without depending on removed MCP tool names.
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::Command,
};

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "relocated tests only use a subset of ELF fixture helpers")]
mod eval_elf;

#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "relocated tests only need the baked PE fixture and builder")]
mod pe_fixture;

fn binary() -> Command { Command::new(env!("CARGO_BIN_EXE_custom-ir")) }

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-relocated-{}-{n}", std::process::id()));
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

fn path_text(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

fn cli_output(args: &[&str]) -> String {
    let cli = eval_elf::invoke(args);
    assert!(cli.status.success(), "{args:?}: {}", String::from_utf8_lossy(&cli.stderr));
    String::from_utf8(cli.stdout).expect("CLI UTF-8")
}

#[test]
fn set_struct_validates_layout_before_journaling_and_respects_revision() {
    use ir_index::overlay::{Overlay, OverlayProvenance};
    let dir = TempDir::new();
    let elf = dir.join("layout.elf");
    let path = dir.join("overlay.json");
    let sidecar = path_text(&path);
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let help = cli_output(&["overlay", "set-struct", "--help"]);
    assert!(help.contains("--field OFFSET:WIDTH:NAME[:TYPE]"));
    cli_output(&["overlay", "init", "--elf", path_text(&elf), "--output", sidecar]);
    let read = || Overlay::read(&path).expect("canonical overlay");
    let rev = read().revision.to_string();
    let base = ["overlay", "set-struct", "--overlay", sidecar, "--name", "Packet"];
    let valid = ["--size", "0x10", "--field", "0x8:64:payload: net::Header* ", "--field", "0:32:kind"];
    let saved = fs::read(&path).expect("initial bytes");
    cli_output(&[&base[..], &valid, &["--dry-run", "--revision", &rev]].concat());
    assert_eq!(fs::read(&path).expect("unchanged"), saved);
    cli_output(&[&base[..], &valid, &["--revision", &rev]].concat());
    let committed = read();
    let def = &committed.structs["Packet"];
    let size = def.size.as_ref().expect("explicit size");
    assert_eq!((size.value, size.provenance), (16, OverlayProvenance::Analyst));
    assert_eq!(def.fields.len(), 2);
    assert_eq!((def.fields[0].name.as_str(), def.fields[0].width, def.fields[0].offset), ("kind", 32, 0));
    assert_eq!(def.fields[1].type_hint.as_deref(), Some("net::Header*"));
    assert_eq!(def.fields[1].offset, 8);
    assert_eq!(def.fields[1].provenance, OverlayProvenance::Analyst);
    let saved = fs::read(&path).expect("committed bytes");
    let unchanged = cli_output(&[&base[..], &["--size", "16", "--field", "0:32:kind", "--field", "8:64:payload:net::Header*"]].concat());
    assert!(unchanged.contains("unchanged"), "{unchanged}");
    for args in [
        &[][..], &["--field", "0:8"], &["--field", "-1:8:x"], &["--field", "0:0:x"], &["--field", "0:7:x"],
        &["--field", "0:65536:x"], &["--field", "9223372036854775807:8:x"], &["--field", "0:8:x:"],
        &["--field", "0:8: "], &["--field", "0:8:x:  "], &["--size", "0", "--field", "0:8:x"],
        &["--size", "4", "--field", "1:32:x"], &["--field", "8:16:b", "--field", "7:16:a"],
        &["--field", "0:8:x", "--field", "1:8:x"], &["--field", "0:8:x", "--field", "0:8:y"],
        &["--field", "1:8:x", "--revision", &rev], &["--conflict", "fail", "--field", "0:8:x"],
    ] {
        let result = eval_elf::invoke(&[&base[..], args].concat());
        assert!(!result.status.success(), "accepted invalid edit: {args:?}");
        assert_eq!(fs::read(&path).expect("atomic rejection"), saved, "{args:?}");
    }
    let next = committed.revision.to_string();
    cli_output(&[&base[..], &["--revision", &next, "--field", "0:8:a", "--field", "1:8:b"]].concat());
    assert!(read().structs["Packet"].size.is_none());
    cli_output(&["overlay", "undo", "--overlay", sidecar]);
    assert_eq!(&read().structs["Packet"], def);
}

#[test]
fn evaluated_annotations_round_trip_without_becoming_proof_premises() {
    use ir_index::overlay::{HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, Overlay, OverlayProvenance, stores};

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
    assert!(layout.contains("struct Face (16 bytes) [overlay:imported]") && layout.contains("bv96 bytes [overlay:imported]"), "{layout}");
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
    overlay.write_atomic(&hypotheses).expect("publish hypotheses overlay");
    let hyp_path = stores::hypotheses_path(&hypotheses);
    stores::write_hypotheses_atomic(&hyp_path, &[HypothesisRecord {
        format_version: HYPOTHESES_VERSION,
        id: "fake-effects".into(), entry: "0x401000".into(), kind: "effects".into(),
        entry_mode_unknown: false,
        claim: json!({"unknown_call":false,"must_return":true}),
        evidence_refs: Vec::new(),
        legacy_status: Some(HypothesisStatus::DeclaredContract),
        provenance: OverlayProvenance::Analyst, notes: None,
    }]).expect("publish hypotheses store");
    assert_eq!(plain, run(&["inspect", "--elf", elf, "--symbol", "first_caller", "--root-only", "--index", archive,
        "--format", "pseudo", "--pseudo-strict", "--overlay", path_text(&hypotheses)]));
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
    for initial in [false, true] {
        let mut flags = vec!["inspect","--pe",file,"--entry",&target,"--specialize","--closed-image","--format","ir"];
        if initial { flags.push("--include-initial-data"); }
        let ir = cli_output(&flags);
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
}
