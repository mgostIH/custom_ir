use std::fs;
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "only the executable fixture and its CLI runner are needed")]
mod fixture;

struct DivisionFixture(std::path::PathBuf);

impl DivisionFixture {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("custom-ir-audit-{name}-{}", std::process::id()));
        fs::create_dir(&path).expect("scratch directory");
        Self(path)
    }
}

fn audit_divisions(image_flag: &str, image: &str, index: &str, function: &str) -> Value {
    let result = fixture::invoke(&["audit", index, image_flag, image, "--function", function,
        "--arithmetic-anomalies", "--divisions-only", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    serde_json::from_slice(&result.stdout).expect("division report")
}

impl Drop for DivisionFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn division_after_resolved_indirect_jump_keeps_its_zero_obligation() {
    let dir = DivisionFixture::new("resolved-jump");
    let (elf, index) = (dir.0.join("jump.elf"), dir.0.join("jump.index"));
    let (elf, index) = (elf.to_str().expect("ELF path"), index.to_str().expect("index path"));
    let mut image = fixture::image();
    // lea rax,[rip+2]; jmp rax; xor edi,edi; div edi; ret
    let instructions = [0x48, 0x8d, 0x05, 0x02, 0, 0, 0, 0xff, 0xe0, 0x31, 0xff, 0xf7, 0xf7, 0xc3];
    image[0x1150..0x1150 + instructions.len()].copy_from_slice(&instructions);
    fs::write(elf, image).expect("ELF");
    fixture::build_index(elf, index);
    let report = audit_divisions("--elf", elf, index, "opaque");
    assert_eq!(report["checked_divisions"], 1, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    assert_eq!(report["div_zeros"][0]["pc"], json!([0, 0x40115b]));
    assert_eq!(report["div_zeros"][0]["op"], "udiv");
    assert_eq!(report["div_zeros"][0]["replayed"], true);
}

#[test]
fn overlapping_elf_functions_report_a_shared_division_only_once() {
    let dir = DivisionFixture::new("overlapping-div");
    let (elf, index) = (dir.0.join("overlap.elf"), dir.0.join("overlap.index"));
    let (elf, index) = (elf.to_str().expect("ELF path"), index.to_str().expect("index path"));
    let mut image = fixture::image();
    // `opaque` jumps over the entry of `input_dependent`; both reach the same div.
    image[0x1150..0x115a].copy_from_slice(&[0xeb, 3, 0x90, 0x66, 0x90, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
    for sym in image[0x3600..0x3900].as_chunks_mut::<24>().0 {
        match u64::from_le_bytes(sym[8..16].try_into().expect("st_value")) {
            0x401150 => sym[16..24].copy_from_slice(&10u64.to_le_bytes()),
            0x401180 => {
                sym[8..16].copy_from_slice(&0x401153u64.to_le_bytes());
                sym[16..24].copy_from_slice(&7u64.to_le_bytes());
            }
            _ => {}
        }
    }
    fs::write(elf, image).expect("ELF");
    fixture::build_index(elf, index);
    let result = fixture::invoke(&["audit", index, "--elf", elf, "--function", "opaque", "--function", "input_dependent",
        "--arithmetic-anomalies", "--divisions-only", "--max-results", "2", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: Value = serde_json::from_slice(&result.stdout).expect("division report");
    assert_eq!(report["checked_divisions"], 2, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    let witnesses = report["div_zeros"].as_array().expect("division witnesses");
    assert_eq!(witnesses.len(), 1, "{report}");
    assert_eq!(witnesses[0]["pc"], json!([0, 0x401157]));
}

#[test]
fn mips_division_with_two_occurrences_keeps_the_reachable_zero_arm() {
    let dir = DivisionFixture::new("delay-slot");
    let (rom, index) = (dir.0.join("delay.z64"), dir.0.join("delay.index"));
    let (rom, index) = (rom.to_str().expect("ROM path"), index.to_str().expect("index path"));
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_1000u32.to_be_bytes());
    // The divu is first a delay slot with $v0=1, then a direct target with $v0=0.
    let words = [0x2402_0001u32, 0x0800_0405, 0x0082_001b, 0x03e0_0008, 0, 0x0800_0402, 0x2402_0000];
    image.extend(words.into_iter().flat_map(u32::to_be_bytes));
    fs::write(rom, image).expect("N64 ROM");
    let result = fixture::invoke(&["n64", "--n64", rom, "--index-all", "--index-out", index]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report = audit_divisions("--n64", rom, index, "0xffffffff80001000");
    assert_eq!(report["checked_divisions"], 2, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    assert_eq!(report["div_zeros"][0]["pc"], json!([arch_common::registers::mips::MIPS.0, "0xffffffff80001008"]));
    assert_eq!(report["div_zeros"][0]["op"], "udiv");
    assert_eq!(report["div_zeros"][0]["replayed"], true);
}

#[test]
fn blast_sites_respect_context_and_distinguish_omitted_coverage() {
    let dir = std::env::temp_dir().join(format!("custom-ir-audit-{}", std::process::id()));
    fs::create_dir(&dir).expect("scratch directory");
    let elf = dir.join("mutation.elf");
    let index = dir.join("mutation.index");
    let index = index.to_str().expect("UTF-8 index path");
    fs::write(&elf, fixture::image()).expect("ELF");
    fixture::build_index(elf.to_str().expect("UTF-8 ELF path"), index);
    let run = |site| {
        let result = fixture::invoke(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", site, "--format", "json"]);
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        serde_json::from_slice::<Value>(&result.stdout).expect("blast report")
    };
    let report = run("0x401240/ctx0");
    assert_eq!(report, run("0:0x401240"));
    assert_eq!(report, run("0x401240"));
    assert_eq!(report["complete"], 1, "{report}");
    assert_eq!(report["overlaps"][0]["layout_kind"], "global");
    assert_eq!(report["overlaps"][0]["write_sites"], json!([[0, 0x401240]]));
    let bad = fixture::invoke(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", "0x401240/ctx1"]);
    assert!(!bad.status.success() && String::from_utf8_lossy(&bad.stderr).contains("invalid instruction context"), "{bad:?}");
    fs::remove_dir_all(dir).expect("remove workspace");
}

#[test]
fn caller_range_only_branch_cap_sets_conditional_truncated() {
    let dir = std::env::temp_dir().join(format!("custom-ir-audit-cap-{}", std::process::id()));
    fs::create_dir(&dir).expect("scratch directory");
    let elf = dir.join("cap.elf");
    let index = dir.join("cap.index");
    let (elf_str, index_str) = (elf.to_str().expect("UTF-8"), index.to_str().expect("UTF-8"));
    let mut image = fixture::image();
    // Retarget first_caller and second_caller (ESI in {6, 8}) to `masked_result`
    // (0x401350), which has 176 contiguous bytes to the end of `.text`, and
    // place 17 distinct call-free conditional branches there (> 16-site cap).
    for call_disp in [0x1018usize, 0x1058] {
        let old = i32::from_le_bytes(image[call_disp..call_disp + 4].try_into().expect("rel32"));
        image[call_disp..call_disp + 4].copy_from_slice(&(old + 0x290).to_le_bytes());
    }
    let mut code = Vec::new();
    for i in 0..18usize {
        let rel = ((18 - i - 1) * 5) as u8;
        code.extend_from_slice(&[0x83, 0xee, 0x01, 0x74, rel]); // sub esi, 1; jz done
    }
    code.push(0xc3);
    image[0x1350..0x1350 + code.len()].copy_from_slice(&code);
    for sym in image[0x3600..0x3900].as_chunks_mut::<24>().0 {
        if u64::from_le_bytes(sym[8..16].try_into().expect("st_value")) == 0x401350 {
            sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        }
    }
    fs::write(&elf, image).expect("ELF");
    fixture::build_index(elf_str, index_str);
    let result = fixture::invoke(&["audit", index_str, "--elf", elf_str, "--arithmetic-anomalies", "--function", "masked_result", "--format", "json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: Value = serde_json::from_slice(&result.stdout).expect("report");
    assert_eq!(report["omitted_branches"], 1, "{report}");
    assert_eq!(report["conditional_truncated"], true, "{report}");
    fs::remove_dir_all(dir).expect("remove workspace");
}

// --- Relocated unique non-MCP CLI/core assertions from retired tests/mcp/audit_learn.rs ---

use std::fs::File;
use ir_analysis::Pc;
use ir_index::{Index, PublishedSummary};

fn cli_out(args: &[&str]) -> String {
    let out = fixture::invoke(args);
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("CLI UTF-8")
}

fn pstr(p: &std::path::Path) -> &str { p.to_str().expect("UTF-8 path") }

fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}

#[test]
fn audit_cli_budgets_outliers_and_dead_edges() {
    let dir = DivisionFixture::new("cli-budgets");
    let elf_path = dir.0.join("synthetic.elf");
    let index_path = dir.0.join("synthetic.index");
    let cache_path = dir.0.join("synthetic.qidx");
    let (elf, index, cache) = (pstr(&elf_path), pstr(&index_path), pstr(&cache_path));
    let mut image = fixture::image();
    image[0x1370..0x1377].copy_from_slice(&[0x85, 0xff, 0x74, 2, 0x31, 0xc0, 0xc3]);
    fs::write(elf, image).expect("write fixture");
    fixture::build_index(elf, index);
    cli_out(&["query", index, "--write-query-cache", cache]);
    let cases: [&[&str]; 4] = [
        &["--outlier-callers", "--min-majority", "0.66", "--min-callers", "3"],
        &["--arithmetic-anomalies", "--elf", elf, "--function", "opaque"],
        &["--arithmetic-anomalies", "--elf", elf, "--function", "opaque", "--max-ticks", "1"],
        &["--arithmetic-anomalies", "--elf", elf, "--function", "input_dependent"],
    ];
    let mut reports = Vec::new();
    for flags in cases {
        let cli = cli_out(&[&["audit", index, "--format", "json"][..], flags].concat());
        reports.push(serde_json::from_str::<Value>(&cli).expect("audit report"));
    }
    let outliers = reports[0]["outliers"].as_array().expect("outlier rows");
    let text = cli_out(&["audit", index, "--outlier-callers", "--min-callers", "3", "--min-majority", "0.66", "--exclude-pointers"]);
    assert!(text.contains("0x31") && text.contains("scalar"), "{text}");
    assert!(outliers.iter().all(|r| r["register_name"].is_string() && r["argument_group"] == "scalar"));
    assert_eq!(outliers.len(), 2, "{outliers:?}");
    for r in outliers {
        assert_eq!(r["caller"][1], 0x401040);
        assert_eq!(r["call_pc"][1], 0x401057);
        assert_eq!(r["callee"][1], fixture::DECRYPT);
        assert_eq!((r["supporting_callers"].as_u64(), r["callers"].as_u64()), (Some(2), Some(3)));
    }
    assert!(outliers.iter().any(|r| r["majority_interval"] == json!([6, 6]) && r["site_interval"] == json!([8, 8])));
    assert!(outliers.iter().any(|r| r["majority_interval"] == json!([90, 90]) && r["site_interval"] == json!([49, 49])));
    assert_eq!(reports[1]["dead_edge_count"], 1, "{}", reports[1]);
    assert_eq!(reports[1]["dead_edges"][0]["pc"][1], 0x401158);
    assert_eq!(reports[2]["budget_exhausted"], true);
    assert_eq!(reports[2]["sat_calls"], 0);
    for report in &reports[2..] { assert_eq!(report["dead_edges"], json!([])); }
    assert_eq!(reports[3]["skipped"], json!([]));
    assert_eq!(reports[1]["per_function_ticks"], reports[1]["max_ticks"]);
    for (flags, div_only) in [
        (&["--per-function-ticks", "1", "--include-trap-guards"][..], false),
        (&["--divisions-only", "--per-function-ticks", "1"][..], true),
    ] {
        let cli = cli_out(&[&["audit", index, "--elf", elf, "--arithmetic-anomalies", "--function", "opaque",
            "--function", "alias_frame", "--format", "json"][..], flags].concat());
        let report: Value = serde_json::from_str(&cli).expect("audit");
        assert_eq!(report["sat_calls"], 0, "{report}");
        assert_eq!(report["dead_edges"], json!([]));
        assert_eq!(report["budget_exhausted"], false);
        if div_only {
            assert_eq!(report["visited"], 0);
            assert_eq!(report["per_function_budget_hits"], 0);
            assert_eq!(report["checked_branches"], 0);
        } else {
            assert_eq!(report["visited"], 2);
            assert_eq!(report["per_function_budget_hits"], 2);
            assert!(report["omitted_branches"].as_u64().expect("omitted") >= 2);
        }
    }
    let bounded: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--max-functions", "1", "--format", "json"])).expect("bounded");
    assert_eq!(bounded["visited"], 1, "{bounded}");
    assert_eq!(bounded["max_lift_attempts"], 4);
    assert!(matches!(bounded["lift_attempts"].as_u64(), Some(1..=4)));
    assert!(bounded["inspected"][0][1].as_u64().expect("inspected body") >= fixture::DECRYPT);
    let clean: Value = serde_json::from_str(&cli_out(&["audit", index, "--outlier-callers", "--format", "json"])).expect("clean");
    assert_eq!(clean["outliers"], json!([]));
}

#[test]
fn arithmetic_prefilter_and_failed_lifts_are_independently_bounded() {
    let dir = DivisionFixture::new("prefilter");
    let (binary, archive) = (dir.0.join("audit.elf"), dir.0.join("audit.index"));
    let (elf, file) = (pstr(&binary), pstr(&archive));
    fs::write(elf, fixture::image()).expect("image");
    fixture::build_index(elf, file);
    let mut index = Index::read(fs::read(file).expect("index").as_slice()).expect("header");
    index.functions = (0..12).map(|i| {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, 0x1000 + i);
        f.edit_identity().name = format!("candidate{i}");
        f.edit_identity().blocks = 1;
        f.edit_machine().local_unresolved = i < 2;
        f.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
        f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
        f
    }).collect();
    index.write(File::create(file).expect("file")).expect("rows");
    let args = ["audit", file, "--elf", elf, "--arithmetic-anomalies", "--format", "json", "--max-results", "1"];
    for (flags, n) in [
        (&["--max-functions", "1"][..], 4),
        (&["--function", "candidate0", "--function", "candidate1"][..], 0),
    ] {
        let r: Value = serde_json::from_str(&cli_out(&[args.as_slice(), flags].concat())).expect("audit");
        assert_eq!(r["prefiltered"], 2, "{r}");
        assert_eq!(r["visited"], 0);
        assert_eq!(r["lift_attempts"], n);
        assert_eq!(r["lift_limit_reached"], n == 4);
        assert_eq!(r["skipped"].as_array().expect("skips").len(), 1);
    }
}

#[test]
fn static_x86_coverage_distinguishes_control_flushes_data_escapes_and_loader_gaps() {
    let dir = DivisionFixture::new("static-cov");
    let (path, archive) = (dir.0.join("static.elf"), dir.0.join("static.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    let mut image = fixture::image();
    image[0x3510 + 16..0x3510 + 24].copy_from_slice(&24u64.to_le_bytes());
    image[0x1000..0x1400].fill(0);
    let code = [
        0x48, 0x83, 0xec, 8,
        0xbf, 7, 0, 0, 0, 0xe8, 0x32, 0, 0, 0,
        0xc7, 5, 0xe8, 0x1f, 0, 0, 0x80, 0x10, 0x40, 0,
        0xbf, 9, 0, 0, 0, 0xe8, 0x5e, 0, 0, 0,
        0x48, 0x83, 0xc4, 8, 0xc3,
    ];
    image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    for at in [0x1040, 0x1080] { image[at..at + 3].copy_from_slice(&[0x89, 0xf8, 0xc3]); }
    let build = |bytes: &[u8]| {
        fs::write(elf, bytes).expect("image");
        fixture::build_index(elf, index);
        Index::read(fs::read(index).expect("index").as_slice()).expect("validated static index")
    };
    let snapshot = build(&image);
    let helper = |pc| snapshot.functions.iter().find(|f| f.entry.1 == pc).expect("discovered helper");
    let direct = helper(0x401040);
    let escaped = helper(0x401080);
    assert_eq!(direct.joined().entry_coverage, Some(ir_index::EntryCoverage::Internal), "{:?}", snapshot.functions);
    assert!(direct.joined().caller_ranges.as_ref().is_some_and(|r| r.callers_closed));
    assert_eq!(escaped.joined().entry_coverage, Some(ir_index::EntryCoverage::AddressTaken));
    assert!(escaped.joined().caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));

    let mut overlap = image.clone();
    overlap[0x101e..0x1022].copy_from_slice(&0x19u32.to_le_bytes());
    overlap[0x103b..0x1040].copy_from_slice(&[0xbf, 11, 0, 0, 0]);
    let overlapping = build(&overlap);
    let helper = overlapping.functions.iter().find(|f| f.entry.1 == 0x401040).expect("direct helper");
    assert_eq!(helper.joined().entry_coverage, Some(ir_index::EntryCoverage::AddressTaken));
    assert!(helper.joined().caller_ranges.as_ref().is_some_and(|r| !r.callers_closed));
    assert!(helper.joined().unknown_callers);
    for kind in [4u32, 9, 14, 15, 16] {
        let mut bytes = image.clone();
        bytes[60] = 8;
        let section = 0x3400 + 7 * 64;
        bytes[section + 4..section + 8].copy_from_slice(&kind.to_le_bytes());
        bytes[section + 16..section + 24].copy_from_slice(&0x402000u64.to_le_bytes());
        bytes[section + 24..section + 32].copy_from_slice(&0x2000u64.to_le_bytes());
        bytes[section + 32..section + 40].copy_from_slice(&8u64.to_le_bytes());
        assert!(build(&bytes).functions.iter().all(|f| f.joined().entry_coverage.is_none()), "section {kind}");
    }
    image[40..48].fill(0);
    image[60..64].fill(0);
    assert!(build(&image).functions.iter().all(|f| f.joined().entry_coverage.is_none()));
}

#[test]
fn numeric_consumers_withhold_static_only_import_bytes_and_mismatched_code_scopes() {
    let dir = DivisionFixture::new("numeric-admission");
    let (path, archive) = (dir.0.join("admission.elf"), dir.0.join("admission.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    for synthetic in [true, false] {
        let image = if synthetic { fixture::relro_with_external_function() } else { fixture::image() };
        fs::write(elf, image).expect("image");
        fixture::build_index(elf, index);
        let mut snapshot = Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        assert!(snapshot.functions.iter().any(|f| f.name == "decrypt" && f.joined().caller_ranges.is_some()));
        if !synthetic {
            snapshot.header.semantic_contract.admission.code_sha256 = Some([7; 32]);
            snapshot.write(File::create(index).expect("rewrite")).expect("altered code admission");
        }
        let check = fixture::invoke(&["check", "--elf", elf, "--symbol", "decrypt", "--bounds", "return:rax",
            "--index", index, "--use-caller-ranges"]);
        assert!(!check.status.success() && String::from_utf8_lossy(&check.stderr).contains("assumptions"), "{check:?}");
        let report: Value = serde_json::from_str(&cli_out(&["audit", index, "--elf", elf, "--arithmetic-anomalies",
            "--function", "decrypt", "--format", "json"])).expect("audit");
        assert_eq!(report["numeric_admitted"], false, "{report}");
        assert_eq!(report["range_inspections"], json!([]));
        assert_eq!(report["return_ranges"], json!([]));
    }
}

#[test]
fn conditional_entry_premises_and_audit_witnesses_cli() {
    let dir = DivisionFixture::new("cond-premises");
    let (path, archive) = (dir.0.join("ranges.elf"), dir.0.join("ranges.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    let mut image = fixture::image();
    image[0x10c0..0x10cd].copy_from_slice(&[0x85, 0xf6, 0x74, 4, 0x48, 0x89, 0xf0, 0xc3, 0x31, 0xd2, 0xf7, 0xf6, 0xc3]);
    fs::write(elf, image).expect("image");
    fixture::build_index(elf, index);
    for (flag, query) in [("--reach", "0x4010c8"), ("--bounds", "return:rax")] {
        for conditional in [false, true] {
            let mut args = vec!["check", "--elf", elf, "--symbol", "decrypt", flag, query, "--format", "json"];
            if conditional { args.extend(["--index", index, "--use-caller-ranges"]); }
            let run = fixture::invoke(&args);
            let result: Value = serde_json::from_slice(&run.stdout).expect("receipt");
            let premise = &result["contract"]["caller_ranges"];
            if conditional {
                assert_eq!(premise["scope"], "observed_callers_only", "{result}");
                assert_eq!(premise["callers_closed"], false);
                assert_eq!(premise["sites"], 3);
                assert_eq!(premise["image_sha1"], result["subject"]["source"]["sha1"]);
            } else { assert!(premise.is_null()); }
            if flag == "--reach" {
                assert_eq!(result["verdict"], if conditional { "refuted" } else { "holds" }, "{result}");
            } else {
                assert_eq!(result["observations"][0]["outer"]["unsigned"] == json!([6, 8]), conditional, "{result}");
            }
        }
    }
    let report: Value = serde_json::from_str(&cli_out(&["audit", index, "--elf", elf, "--arithmetic-anomalies",
        "--function", "decrypt", "--format", "json"])).expect("report");
    assert_eq!(report["div_zeros"][0]["matches_caller_ranges"], false, "{report}");
    assert_eq!(report["div_zeros"][0]["callers_closed"], false);
    assert_eq!(report["conditional_edges"][0]["callers_closed"], false);
    assert_eq!(report["conditional_edge_count"], 1);
    assert_eq!(report["conditional_omitted"], 0);
    assert_eq!(report["conditional_truncated"], false);
    let mismatched = fixture::invoke(&["check", "--elf", elf, "--symbol", "decrypt", "--reach", "return", "--index", index,
        "--use-caller-ranges", "--assume-default-mxcsr"]);
    assert!(!mismatched.status.success() && String::from_utf8_lossy(&mismatched.stderr).contains("assumptions"));

    let mut bytes = fs::read(elf).expect("image");
    bytes[0x100a..0x100e].copy_from_slice(&0u32.to_le_bytes());
    bytes[0x1150..0x1155].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    fs::write(elf, bytes).expect("image");
    fixture::build_index(elf, index);
    let report: Value = serde_json::from_str(&cli_out(&["audit", index, "--elf", elf, "--arithmetic-anomalies",
        "--function", "opaque", "--function", "decrypt", "--max-results", "1", "--format", "json"])).expect("report");
    assert_eq!(report["div_zero_count"], 2, "{report}");
    assert_eq!(report["div_zeros"][0]["matches_caller_ranges"], true, "{report}");
}

#[test]
fn audit_separates_conditional_cap_and_matched_normal_returns() {
    let dir = DivisionFixture::new("cond-cap");
    let (path, archive) = (dir.0.join("audit.elf"), dir.0.join("audit.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    let mut image = fixture::image();
    image[0x10c0..0x10cc].copy_from_slice(&[0x85, 0xf6, 0x74, 6, 0x83, 0xfe, 9, 0x73, 2, 0xc3, 0xc3, 0xc3]);
    image[0x1000..0x1014].copy_from_slice(&[0x48, 0x83, 0xec, 8, 0xe8, 0x47, 3, 0, 0, 0x48, 0x83, 0xc4, 8, 0x83, 0xf8, 32, 0x73, 1, 0xc3, 0xc3]);
    fs::write(elf, image).expect("image");
    fixture::build_index(elf, index);
    let run = |function| -> Value {
        serde_json::from_str(&cli_out(&["audit", index, "--elf", elf, "--arithmetic-anomalies",
            "--function", function, "--max-results", "1", "--format", "json"])).expect("audit")
    };
    let report = run("decrypt");
    assert_eq!(report["conditional_edge_count"], 2, "{report}");
    assert_eq!(report["conditional_omitted"], 1);
    assert_eq!(report["conditional_truncated"], true);
    let report = run("first_caller");
    assert_eq!(report["dead_edge_count"], 0, "{report}");
    assert_eq!(report["conditional_edge_count"], 1, "{report}");
    let edge = &report["conditional_edges"][0];
    assert_eq!(edge["private_stack"], true);
    assert_eq!(edge["return_ranges"], true);
    assert_eq!(edge["normal_continuation_no_reentry"], true);
    assert_eq!(edge["caller_ranges"], false);
    assert_eq!(report["return_ranges"][0][2], json!([0, 0x401350]));

    let mut image = fs::read(elf).expect("image");
    let callee = [0x48, 0x83, 0xec, 8, 0xb8, 32, 0, 0, 0, 0xe8, 0xaf, 0xfc, 0xff, 0xff,
        0x48, 0x83, 0xc4, 8, 0x83, 0xe0, 31, 0xc3];
    image[0x1350..0x1350 + callee.len()].copy_from_slice(&callee);
    let symbol = image[0x3600..0x3900].as_chunks_mut::<24>().0.iter_mut()
        .find(|s| s[8..16] == 0x401350u64.to_le_bytes()).expect("callee symbol");
    symbol[16..24].copy_from_slice(&(callee.len() as u64).to_le_bytes());
    fs::write(elf, image).expect("reentrant image");
    fixture::build_index(elf, index);
    let report = run("first_caller");
    assert_eq!(report["dead_edge_count"], 0, "{report}");
    assert_eq!(report["conditional_edges"][0]["normal_continuation_no_reentry"], true, "{report}");
}

#[test]
fn audit_interrupted_divisor_queries_are_omitted() {
    let dir = DivisionFixture::new("interrupted-div");
    let (binary, archive) = (dir.0.join("division.elf"), dir.0.join("division.index"));
    let (elf, index) = (pstr(&binary), pstr(&archive));
    let mut bytes = fixture::image();
    let code = [0x0f, 0xaf, 0xff, 0x81, 0xf7, 0x6d, 0x24, 0x57, 0x13, 0x31, 0xd2, 0xf7, 0xf7, 0xc3];
    bytes[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(elf, bytes).expect("division fixture");
    fixture::build_index(elf, index);
    let partial: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque", "--divisions-only", "--per-function-ticks", "4", "--format", "json"])).expect("partial");
    assert_eq!(partial["sat_calls"], 1, "{partial}");
    assert_eq!(partial["checked_divisions"], 0, "{partial}");
    assert!(partial["omitted_divisions"].as_u64().expect("omitted divisions") > 0, "{partial}");
    assert_eq!(partial["div_zero_count"], 0);
}

#[test]
fn audit_div0_rom_tables_and_blast_radius_cli() {
    let dir = DivisionFixture::new("div0-rom-blast");
    let elf_path = dir.0.join("planted.elf");
    let index_path = dir.0.join("planted.index");
    let (elf, index) = (pstr(&elf_path), pstr(&index_path));
    let mut bytes = fixture::image();
    bytes[0x1150..0x1155].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    bytes[0x1370..0x1379].copy_from_slice(&[0x85, 0xff, 0x74, 0x04, 0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    bytes[0x1320..0x132f].copy_from_slice(&[0xba, 1, 0, 0, 0, 0x31, 0xc0, 0xb9, 1, 0, 0, 0, 0xf7, 0xf1, 0xc3]);
    bytes[0x12e0..0x12e7].copy_from_slice(&[0x31, 0xd2, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
    bytes[0x2040..0x2048].copy_from_slice(&0x401140u64.to_le_bytes());
    bytes[0x2048..0x2050].copy_from_slice(&0x401180u64.to_le_bytes());
    bytes[0x2050..0x2058].copy_from_slice(&0x403000u64.to_le_bytes());
    bytes[0x10c0..0x10d2].copy_from_slice(&[
        0x83, 0xff, 0x02, 0x73, 0x0c, 0x89, 0xff,
        0x48, 0x8b, 0x04, 0xfd, 0x40, 0x20, 0x40, 0x00, 0xff, 0xd0, 0xc3,
    ]);
    bytes[0x1000..0x100e].copy_from_slice(&[0x83, 0xe7, 1, 0x48, 0x8b, 0x04, 0xfd,
        0x40, 0x20, 0x40, 0, 0xff, 0xd0, 0xc3]);
    bytes[0x1080..0x108b].copy_from_slice(&[0xbf, 1, 0, 0, 0, 0xe8, 0x76, 0xff, 0xff, 0xff, 0xc3]);
    fs::write(elf, bytes).expect("write planted ELF");
    fixture::build_index(elf, index);

    let div0: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque", "--format", "json"])).expect("div0 json");
    assert_eq!(div0["div_zero_count"], 1, "{div0}");
    assert_eq!(div0["div_zeros"][0]["op"], "udiv");
    assert_eq!(div0["div_zeros"][0]["replayed"], true);
    assert_eq!(div0["div_zeros"][0]["entry_registers"]["reg7"], "0x0");
    let divisions: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque", "--divisions-only", "--max-functions", "128", "--format", "json"])).expect("divisions");
    assert_eq!(divisions["div_zeros"], div0["div_zeros"]);
    assert_eq!(divisions["checked_branches"], 0);
    assert_eq!(divisions["max_lift_attempts"], 2048);
    assert_eq!(divisions["max_calls"], 2048);

    let safe: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "alias_frame", "--format", "json"])).expect("safe div json");
    assert_eq!(safe["checked_divisions"], 1, "{safe}");
    assert_eq!(safe["div_zero_count"], 0, "{safe}");
    let ovf: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque_call", "--format", "json"])).expect("ovf json");
    assert_eq!(ovf["div_zero_count"], 0, "{ovf}");
    let cz: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "caller_read_frame", "--format", "json"])).expect("const-zero json");
    assert_eq!(cz["div_zero_count"], 1, "{cz}");
    assert_eq!(cz["div_zeros"][0]["op"], "udiv");
    assert_eq!(cz["div_zeros"][0]["replayed"], true);

    let rom: Value = serde_json::from_str(&cli_out(&["audit", index, "--rom-table-targets", "--elf", elf,
        "--function", "decrypt", "--max-oob-indices", "4", "--format", "json"])).expect("rom table json");
    assert_eq!(rom["tables_checked"], 1, "{rom}");
    assert_eq!(rom["ram_target_count"], 1, "{rom}");
    assert_eq!(rom["ram_targets"][0]["table_base"], 0x402040);
    assert_eq!(rom["ram_targets"][0]["in_bounds_range"], json!([0, 1]));
    assert_eq!(rom["ram_targets"][0]["index"], 2);
    assert_eq!(rom["ram_targets"][0]["target_context"], 0);
    assert_eq!(rom["ram_targets"][0]["target"], 0x403000);
    assert_eq!(rom["ram_targets"][0]["region"], "writable_section");
    assert_eq!(rom["ram_targets"][0]["guard"], "guarded_locally");
    let masked = cli_out(&["audit", index, "--rom-table-targets", "--elf", elf, "--function", "first_caller"]);
    assert!(masked.contains("observed_callers_only"), "{masked}");

    for scope in [true, false] {
        let mut mismatched = Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        let contract = &mut mismatched.header.semantic_contract;
        if scope { contract.admission.code_sha256 = Some([7; 32]); }
        else { contract.assumptions.assume_aligned_loads = true; }
        let path = dir.0.join("mismatch.index");
        mismatched.write(File::create(&path).expect("file")).expect("incompatible admission");
        let report: Value = serde_json::from_str(&cli_out(&["audit", pstr(&path), "--rom-table-targets",
            "--elf", elf, "--function", "first_caller", "--format", "json"])).expect("raw table");
        assert_eq!(report["caller_bound_tables"], 0, "{report}");
        assert_eq!(report["caller_bounds"], json!([]));
        assert_eq!(report["ram_targets"][0]["target"], 0x403000, "{report}");
        assert_eq!(report["ram_targets"][0]["guard"], "unguarded_or_caller_bound");
        assert!(report["ram_targets"][0]["caller_bound"].is_null());
    }

    let mut unbounded = fs::read(elf).expect("image");
    unbounded[0x1000..0x1003].fill(0x90);
    let unbounded_path = dir.0.join("unbounded.elf");
    let unbounded_index = dir.0.join("unbounded.index");
    fs::write(&unbounded_path, unbounded).expect("unbounded dispatcher");
    fixture::build_index(pstr(&unbounded_path), pstr(&unbounded_index));
    let raw: Value = serde_json::from_str(&cli_out(&["audit", pstr(&unbounded_index), "--rom-table-targets", "--elf",
        pstr(&unbounded_path), "--function", "first_caller", "--format", "json"])).expect("unbounded report");
    assert_eq!(raw["caller_bound_tables"], 1, "{raw}");
    assert_eq!(raw["unknown_bound_tables"], 1);
    assert_eq!(raw["tables_checked"], 0);
    assert_eq!(raw["ram_target_count"], 0);

    let blast: Value = serde_json::from_str(&cli_out(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--format", "json"])).expect("blast json");
    assert_eq!(blast["overlap_count"], 1, "{blast}");
    assert_eq!(blast["overlaps"][0]["global_base"], 0x403000);
    assert_eq!(blast["complete"], blast["writes_considered"]);
    assert_eq!(blast["overlaps"][0]["layout_kind"], "global");
    let site_blast = cli_out(&["audit", index, "--blast-radius", "--function", "mutate_initial", "--site", "0x401240/ctx0"]);
    assert!(site_blast.contains("0x403000"), "{site_blast}");
    assert_eq!(blast["overlaps"][0]["overlap_inclusive"], json!([0x403000, 0x403000]));
    assert!(blast["overlaps"][0]["downstream_readers"].as_array().expect("readers")
        .iter().any(|r| r["name"] == "mutate_initial"), "{blast}");

    let mut image = fixture::image();
    image[0x1370..0x1375].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    fs::write(elf, image).expect("mixed obligations");
    fixture::build_index(elf, index);
    let report: Value = serde_json::from_str(&cli_out(&["audit", index, "--arithmetic-anomalies", "--elf", elf,
        "--function", "opaque", "--function", "alias_frame", "--max-results", "1", "--format", "json"])).expect("audit");
    assert_eq!(report["visited"], 2, "{report}");
    assert_eq!(report["inspected"].as_array().expect("inspected").len(), 1);
    assert!(report["div_zero_count"].as_u64().is_some_and(|count| count > 0));
    assert!(report["dead_edge_count"].as_u64().is_some_and(|count| count > 0));
    assert_eq!(report["dead_edges"].as_array().expect("edges").len() + report["div_zeros"].as_array().expect("div0").len(), 1);
}

#[test]
fn scaffold_and_learn_tuple_and_mealy_outputs_cli() {
    let dir = DivisionFixture::new("learn-cli");
    let (elf, index, file) = (dir.0.join("machine.elf"), dir.0.join("machine.index"), dir.0.join("machine.json"));
    let (elf, index, file) = (pstr(&elf), pstr(&index), pstr(&file));
    let mut image = fixture::image();
    let code = [0x8b, 0x07, 0x89, 0x07, 0x0f, 0xb7, 0x47, 8, 0x83, 0xf0, 1, 0x66, 0x89, 0x47, 8, 0x89, 0xf0, 0xc3];
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(elf, image).expect("ELF fixture");
    fixture::build_index(elf, index);
    let mut snapshot = Index::read(fs::read(index).expect("archive").as_slice()).expect("validated index");
    let pc = snapshot.functions.iter().find(|f| f.name == "opaque").expect("state handler").entry;
    let alias = "dispatch(int, int)";
    for name in [alias, "-h", "--named"] { snapshot.function_aliases.push((name.into(), pc)); }
    snapshot.function_aliases.sort_unstable();
    snapshot.write(File::create(index).expect("archive")).expect("write alias");
    let cli = cli_out(&["learn", "--scaffold", "--index", index, "--handler", alias, "--handler", "input_dependent"]);
    assert_eq!(serde_json::from_str::<Value>(&cli).expect("starter")["handlers"], json!(["0x401150", "0x401180"]));
    for (flag, name) in [("--entry", "-h"), ("--handler", "--named"), ("--handlers", "--named")] {
        let out = cli_out(&["learn", "--scaffold", "--index", index, flag, name]);
        assert!(out.contains("0x401150"), "{out}");
    }
    for selector in ["x\nx", "  ", &"ü".repeat(513)] {
        let cli = fixture::invoke(&["learn", "--scaffold", "--index", index, "--handler", selector]);
        assert!(!cli.status.success());
        assert!(String::from_utf8_lossy(&cli.stderr).contains("printable nonempty selector up to 1024 bytes"));
    }
    for flag in ["--entry", "--handlers"] {
        let starter: Value = serde_json::from_str(&cli_out(&["learn", "--scaffold", "--index", index, flag, "opaque", "--format", "json"])).expect("starter");
        assert_eq!(starter["abi"], "sysv");
        assert_eq!(starter["states"][1]["offset"], 8, "{starter}");
        assert_eq!(starter["inputs"][0]["register"], "rsi");
    }
    for domain in ["values", "range"] {
        let contract = json!({"initial":[0,"0x0"],"states":[{"name":"mode","reg":"rdi","offset":0,"width":32},
            {"name":"bit","reg":"rdi","offset":8,"width":16}],"registers":{"rdi":"0x200000"},"handlers":["0x401150"],
            "observe":[{"name":"ret","register":"rax","width":32},{"name":"copy","address":"0x200008","width":16}],
            "inputs":[{"name":"input","register":"rsi","width":8,(domain):[0,1]}],"max_states":2});
        fs::write(file, contract.to_string()).expect("contract");
        let result: Value = serde_json::from_str(&cli_out(&["learn", file, "--elf", elf, "--format", "json"])).expect("result");
        assert_eq!(result["machine"]["states"], json!([[0, 0], [0, 1]]));
        let rows = result["machine"]["transitions"].as_array().expect("rows");
        for (src, dst) in [(0, 1), (1, 0)] {
            for input in 0..=1 {
                assert!(rows.iter().any(|r| r["state"] == json!([0, src]) && r["output"]["next"] == json!([0, dst])
                    && r["output"]["observed"] == json!([input, dst])), "{result}");
            }
        }
    }
}

#[test]
fn inline_machine_learning_symbolic_equivalence_cli() {
    let dir = DivisionFixture::new("learn-sym");
    let elf = dir.0.join("machine.elf");
    let file = dir.0.join("machine.json");
    let mut image = fixture::image();
    let code = [0x31, 0xc0, 0x40, 0x80, 0xfe, 0x7e, 0x0f, 0x94, 0xc0, 0x89, 0x47, 0xf8, 0xc3];
    image[0x1360..0x1360 + code.len()].copy_from_slice(&code);
    fs::write(&elf, image).expect("ELF fixture");
    let contract = json!({
        "entry":"0x401360", "initial":0, "state":{"reg":"rdi","offset":-8,"width":32},"registers":{"rdi":"0x500008"},
        "inputs":[{"name":"byte","register":"rsi","width":8,"domain":"full"}],
    });
    fs::write(&file, contract.to_string()).expect("contract file");
    let out = cli_out(&["learn", pstr(&file), "--elf", pstr(&elf), "--assume-default-mxcsr", "--include-initial-data", "--format", "json"]);
    let result: Value = serde_json::from_str(&out).expect("learn result");
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    assert_eq!(result["machine"]["states"], json!([0, 1]));
    let text = cli_out(&["learn", pstr(&file), "--elf", pstr(&elf), "--assume-default-mxcsr", "--include-initial-data", "--format", "text"]);
    assert!(text.contains("PROVED for lifted handler IR") && text.contains("byte == 126"), "{text}");
}

#[test]
fn learning_refuses_elf_relocations_before_and_after_decoding() {
    let dir = DivisionFixture::new("learn-reloc");
    let file = dir.0.join("relocated.elf");
    let contract_path = dir.0.join("contract.json");
    let contract = json!({"initial":0,"entry":"decrypt","state":{"register":"rax","width":1}});
    for (offset, first) in [(0, 0x06), (2, 0x48)] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + 10 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes());
        bytes[0x10c0..0x10d5].copy_from_slice(&[
            0x85, 0xff, 0x75, 6, 0xb8, 1, 0, 0, 0, 0xc3,
            first, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
        ]);
        fs::write(&file, bytes).expect("text relocation fixture");
        fs::write(&contract_path, contract.to_string()).expect("contract");
        let learned: Value = serde_json::from_str(&cli_out(&["learn", pstr(&contract_path), "--elf", pstr(&file), "--base", "0", "--format", "json"])).expect("learned state");
        assert_eq!(learned["machine"]["states"], json!([0, 1]));
        let mut reachable = contract.clone();
        reachable["registers"] = json!({"rdi": 1});
        fs::write(&contract_path, reachable.to_string()).expect("reachable contract");
        let res = fixture::invoke(&["learn", pstr(&contract_path), "--elf", pstr(&file), "--base", "0", "--format", "json"]);
        assert!(!res.status.success() && String::from_utf8_lossy(&res.stderr).contains("Unimplemented"), "{res:?}");
    }
}

#[test]
fn learning_rejects_resets_and_finite_or_symbolic_stores_into_cached_boot_code() {
    let dir = DivisionFixture::new("learn-boot");
    let rom = dir.0.join("boot.z64");
    let file = dir.0.join("contract.json");
    fs::write(&rom, boot_payload(&[0xac85_0000, 0x03e0_0008, 0])).expect("fixture");
    let rom = pstr(&rom);
    let contract = json!({"entry":"0x80004200","initial":0,"state":{"register":"v0","width":8},
        "registers":{"a0":"0xffffffff80004208"}});
    let mut reset = contract.clone();
    reset["memory"] = json!([{"address":"0x80004204","width":8,"value":0}]);
    let mut symbolic = contract.clone();
    symbolic["inputs"] = json!([{"name":"byte","register":"a1","width":8,"domain":"full"}]);
    for (contract, reason) in [(reset, "overlaps decoded boot code"), (contract, "write to decoded boot code"),
        (symbolic, "write to immutable bytes or decoded boot code")] {
        fs::write(&file, contract.to_string()).expect("contract");
        let cli = fixture::invoke(&["learn", pstr(&file), "--n64", rom]);
        assert!(!cli.status.success() && String::from_utf8_lossy(&cli.stderr).contains(reason), "{cli:?}");
    }
}

#[test]
fn boot_rom_audit_uses_only_complete_admitted_words_and_discloses_the_premise() {
    let dir = DivisionFixture::new("boot-rom-audit");
    let rom = dir.0.join("boot.z64");
    let index = dir.0.join("boot.index");
    let (rom, index) = (pstr(&rom), pstr(&index));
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
        cli_out(&args);
        let report: Value = serde_json::from_str(&cli_out(&["audit", index, "--rom-table-targets", "--n64", rom, "--format", "json"])).expect("ROM report");
        assert_eq!(report["ram_target_count"], expected, "{report}");
        assert_eq!(report["boot_rodata"].is_array(), !end.is_empty());
        if expected != 0 {
            assert_eq!(report["ram_targets"][0]["target"], "0xffffffff80005000");
            assert_eq!(report["ram_targets"][0]["guard"], "guarded_locally");
            assert_eq!(report["ram_targets"][0]["stride"], if end == "80004258" { 8 } else { 4 });
            let why: Value = serde_json::from_str(&cli_out(&["why", "--indirect-site", "--index", index,
                "--site", "0xffffffff8000421c", "--format", "json"])).expect("why");
            assert_eq!(why["entry"][1], "0xffffffff80004200");
            assert_eq!(why["observations"][0]["site"]["source"][1], "0xffffffff8000421c");
        }
    }
}
