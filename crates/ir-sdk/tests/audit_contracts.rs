use serde_json::{Value, json};
use std::fs;

#[path = "index_support/mod.rs"]
mod support;
use support::Build;

use ir_sdk::{
    Elf64, N64, Program,
    index::{
        audit::{self, ArithmeticRequest, Audit},
        open_index,
    },
};
use support::eval_elf as fixture;

fn report(index: &str, request: Audit<'_>, limit: usize) -> Value {
    let mut session = open_index(index).expect("index");
    let report = audit::audit(&mut session, request, limit).expect("audit");
    let mut output = Vec::new();
    ir_index::display::write_address_json(&mut output, &report).expect("address JSON");
    serde_json::from_slice(&output).expect("report")
}
fn build_index(image: &str, index: &str) {
    Build::elf(image, index).run();
}
fn arith(
    elf: &str,
    index: &str,
    functions: &[&str],
    limit: usize,
    edit: impl FnOnce(&mut ArithmeticRequest<'_>),
) -> Value {
    let p = Program::<Elf64>::open_elf(elf).expect("elf");
    let functions = functions
        .iter()
        .copied()
        .map(String::from)
        .collect::<Vec<_>>();
    let mut request = ArithmeticRequest {
        functions: &functions,
        max_functions: None,
        max_ticks: None,
        per_function_ticks: None,
        divisions_only: false,
        include_trap_guards: false,
    };
    edit(&mut request);
    report(
        index,
        Audit::Arithmetic {
            image: p.image(),
            request,
        },
        limit,
    )
}
fn tables(elf: &str, index: &str, function: &str, max_oob_indices: usize) -> Value {
    let p = Program::<Elf64>::open_elf(elf).expect("elf");
    report(
        index,
        Audit::RomTables {
            image: p.image(),
            functions: &[function.into()],
            max_oob_indices,
        },
        100,
    )
}
fn blast(site: Option<&str>) -> Audit<'static> {
    Audit::BlastRadius {
        function: "mutate_initial",
        site: site.map(|s| audit::parse_site_pc(s).expect("site")),
        index_range: None,
    }
}

struct DivisionFixture(std::path::PathBuf);

impl DivisionFixture {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("custom-ir-audit-{name}-{}", std::process::id()));
        fs::create_dir(&path).expect("scratch directory");
        Self(path)
    }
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
    let (elf, index) = (
        elf.to_str().expect("ELF path"),
        index.to_str().expect("index path"),
    );
    let mut image = fixture::image();
    // lea rax,[rip+2]; jmp rax; xor edi,edi; div edi; ret
    let instructions = [
        0x48, 0x8d, 0x05, 0x02, 0, 0, 0, 0xff, 0xe0, 0x31, 0xff, 0xf7, 0xf7, 0xc3,
    ];
    image[0x1150..0x1150 + instructions.len()].copy_from_slice(&instructions);
    fs::write(elf, image).expect("ELF");
    build_index(elf, index);
    let report = arith(elf, index, &["opaque"], 100, |r| r.divisions_only = true);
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
    let (elf, index) = (
        elf.to_str().expect("ELF path"),
        index.to_str().expect("index path"),
    );
    let mut image = fixture::image();
    // `opaque` jumps over the entry of `input_dependent`; both reach the same div.
    image[0x1150..0x115a]
        .copy_from_slice(&[0xeb, 3, 0x90, 0x66, 0x90, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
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
    build_index(elf, index);
    let report = arith(elf, index, &["opaque", "input_dependent"], 2, |r| {
        r.divisions_only = true
    });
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
    let (rom, index) = (
        rom.to_str().expect("ROM path"),
        index.to_str().expect("index path"),
    );
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_1000u32.to_be_bytes());
    // The divu is first a delay slot with $v0=1, then a direct target with $v0=0.
    let words = [
        0x2402_0001u32,
        0x0800_0405,
        0x0082_001b,
        0x03e0_0008,
        0,
        0x0800_0402,
        0x2402_0000,
    ];
    image.extend(words.into_iter().flat_map(u32::to_be_bytes));
    fs::write(rom, image).expect("N64 ROM");
    Build::n64(rom, index).run();
    let p = Program::<N64>::open_n64(rom).expect("rom");
    let request = ArithmeticRequest {
        functions: &["0xffffffff80001000".into()],
        max_ticks: None,
        max_functions: None,
        per_function_ticks: None,
        divisions_only: true,
        include_trap_guards: false,
    };
    let report = report(
        index,
        Audit::Arithmetic {
            image: p.image(),
            request,
        },
        100,
    );
    assert_eq!(report["checked_divisions"], 2, "{report}");
    assert_eq!(report["div_zero_count"], 1, "{report}");
    assert_eq!(
        report["div_zeros"][0]["pc"],
        json!([arch_common::registers::mips::MIPS.0, "0xffffffff80001008"])
    );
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
    build_index(elf.to_str().expect("UTF-8 ELF path"), index);
    let run = |site| report(index, blast(Some(site)), 100);
    let report = run("0x401240/ctx0");
    assert_eq!(report, run("0:0x401240"));
    assert_eq!(report, run("0x401240"));
    assert_eq!(report["complete"], 1, "{report}");
    assert_eq!(report["overlaps"][0]["layout_kind"], "global");
    assert_eq!(report["overlaps"][0]["write_sites"], json!([[0, 0x401240]]));
    assert!(
        matches!(audit::audit(&mut open_index(index).expect("index"),blast(Some("0x401240/ctx1")),100),Err(e) if e.to_string().contains("invalid instruction context"))
    );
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
    build_index(elf_str, index_str);
    let report = arith(elf_str, index_str, &["masked_result"], 100, |_| {});
    assert_eq!(report["omitted_branches"], 1, "{report}");
    assert_eq!(report["conditional_truncated"], true, "{report}");
    fs::remove_dir_all(dir).expect("remove workspace");
}

use ir_analysis::Pc;
use ir_index::{Index, PublishedSummary};
use std::fs::File;

fn pstr(p: &std::path::Path) -> &str {
    p.to_str().expect("UTF-8 path")
}

fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}

#[test]
fn audit_sdk_budgets_outliers_and_dead_edges() {
    let dir = DivisionFixture::new("sdk-budgets");
    let elf_path = dir.0.join("synthetic.elf");
    let index_path = dir.0.join("synthetic.index");
    let cache_path = dir.0.join("synthetic.qidx");
    let (elf, index, cache) = (pstr(&elf_path), pstr(&index_path), pstr(&cache_path));
    let mut image = fixture::image();
    image[0x1370..0x1377].copy_from_slice(&[0x85, 0xff, 0x74, 2, 0x31, 0xc0, 0xc3]);
    fs::write(elf, image).expect("write fixture");
    build_index(elf, index);
    ir_index::WorkspaceSession::write_query_cache(index, cache).expect("cache");
    let cases = |exclude_pointers| Audit::OutlierCallers {
        min_callers: 3,
        min_majority: 0.66,
        exclude_pointers,
    };
    let reports = [
        report(index, cases(false), 100),
        arith(elf, index, &["opaque"], 100, |_| {}),
        arith(elf, index, &["opaque"], 100, |r| r.max_ticks = Some(1)),
        arith(elf, index, &["input_dependent"], 100, |_| {}),
    ];
    let outliers = reports[0]["outliers"].as_array().expect("outliers");
    assert_eq!(
        report(index, cases(true), 100)["outliers"],
        reports[0]["outliers"]
    );
    assert!(
        outliers
            .iter()
            .all(|r| r["register_name"].is_string() && r["argument_group"] == "scalar")
    );
    assert_eq!(outliers.len(), 2, "{outliers:?}");
    for r in outliers {
        assert_eq!(r["caller"][1], 0x401040);
        assert_eq!(r["call_pc"][1], 0x401057);
        assert_eq!(r["callee"][1], fixture::DECRYPT);
        assert_eq!(
            (r["supporting_callers"].as_u64(), r["callers"].as_u64()),
            (Some(2), Some(3))
        );
    }
    assert!(outliers.iter().any(|r| r["majority_interval"] == json!([6, 6]) && r["site_interval"] == json!([8, 8])));
    assert!(outliers.iter().any(
        |r| r["majority_interval"] == json!([90, 90]) && r["site_interval"] == json!([49, 49])
    ));
    assert_eq!(reports[1]["dead_edge_count"], 1, "{}", reports[1]);
    assert_eq!(reports[1]["dead_edges"][0]["pc"][1], 0x401158);
    assert_eq!(reports[2]["budget_exhausted"], true);
    assert_eq!(reports[2]["sat_calls"], 0);
    for report in &reports[2..] {
        assert_eq!(report["dead_edges"], json!([]));
    }
    assert_eq!(reports[3]["skipped"], json!([]));
    assert_eq!(reports[1]["per_function_ticks"], reports[1]["max_ticks"]);
    for div_only in [false, true] {
        let report = arith(elf, index, &["opaque", "alias_frame"], 100, |r| {
            r.divisions_only = div_only;
            r.per_function_ticks = Some(1);
            r.include_trap_guards = !div_only;
        });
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
    let bounded = report(
        index,
        Audit::Arithmetic {
            image: Program::<Elf64>::open_elf(elf).expect("elf").image(),
            request: ArithmeticRequest {
                functions: &[],
                max_ticks: None,
                max_functions: Some(1),
                divisions_only: false,
                include_trap_guards: false,
                per_function_ticks: None,
            },
        },
        100,
    );
    assert_eq!(bounded["visited"], 1, "{bounded}");
    assert_eq!(bounded["max_lift_attempts"], 4);
    assert!(matches!(bounded["lift_attempts"].as_u64(), Some(1..=4)));
    assert!(bounded["inspected"][0][1].as_u64().expect("inspected body") >= fixture::DECRYPT);
    let clean = report(
        index,
        Audit::OutlierCallers {
            min_callers: 4,
            min_majority: 0.85,
            exclude_pointers: false,
        },
        100,
    );
    assert_eq!(clean["outliers"], json!([]));
}

#[test]
fn arithmetic_prefilter_and_failed_lifts_are_independently_bounded() {
    let dir = DivisionFixture::new("prefilter");
    let (binary, archive) = (dir.0.join("audit.elf"), dir.0.join("audit.index"));
    let (elf, file) = (pstr(&binary), pstr(&archive));
    fs::write(elf, fixture::image()).expect("image");
    build_index(elf, file);
    let mut index = Index::read(fs::read(file).expect("index").as_slice()).expect("header");
    index.functions = (0..12)
        .map(|i| {
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = Pc(0, 0x1000 + i);
            f.edit_identity().name = format!("candidate{i}");
            f.edit_identity().blocks = 1;
            f.edit_machine().local_unresolved = i < 2;
            f.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
            f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            f
        })
        .collect();
    index
        .write(File::create(file).expect("file"))
        .expect("rows");
    for (functions, n) in [(&[][..], 4), (&["candidate0", "candidate1"][..], 0)] {
        let r = arith(elf, file, functions, 1, |r| {
            r.max_functions = (n == 4).then_some(1)
        });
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
        0x48, 0x83, 0xec, 8, 0xbf, 7, 0, 0, 0, 0xe8, 0x32, 0, 0, 0, 0xc7, 5, 0xe8, 0x1f, 0, 0,
        0x80, 0x10, 0x40, 0, 0xbf, 9, 0, 0, 0, 0xe8, 0x5e, 0, 0, 0, 0x48, 0x83, 0xc4, 8, 0xc3,
    ];
    image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    for at in [0x1040, 0x1080] {
        image[at..at + 3].copy_from_slice(&[0x89, 0xf8, 0xc3]);
    }
    let build = |bytes: &[u8]| {
        fs::write(elf, bytes).expect("image");
        build_index(elf, index);
        Index::read(fs::read(index).expect("index").as_slice()).expect("validated static index")
    };
    let snapshot = build(&image);
    let helper = |pc| {
        snapshot
            .functions
            .iter()
            .find(|f| f.entry.1 == pc)
            .expect("discovered helper")
    };
    let direct = helper(0x401040);
    let escaped = helper(0x401080);
    assert_eq!(
        direct.joined().entry_coverage,
        Some(ir_index::EntryCoverage::Internal),
        "{:?}",
        snapshot.functions
    );
    assert!(
        direct
            .joined()
            .caller_ranges
            .as_ref()
            .is_some_and(|r| r.callers_closed)
    );
    assert_eq!(
        escaped.joined().entry_coverage,
        Some(ir_index::EntryCoverage::AddressTaken)
    );
    assert!(
        escaped
            .joined()
            .caller_ranges
            .as_ref()
            .is_some_and(|r| !r.callers_closed)
    );

    let mut overlap = image.clone();
    overlap[0x101e..0x1022].copy_from_slice(&0x19u32.to_le_bytes());
    overlap[0x103b..0x1040].copy_from_slice(&[0xbf, 11, 0, 0, 0]);
    let overlapping = build(&overlap);
    let helper = overlapping
        .functions
        .iter()
        .find(|f| f.entry.1 == 0x401040)
        .expect("direct helper");
    assert_eq!(
        helper.joined().entry_coverage,
        Some(ir_index::EntryCoverage::AddressTaken)
    );
    assert!(
        helper
            .joined()
            .caller_ranges
            .as_ref()
            .is_some_and(|r| !r.callers_closed)
    );
    assert!(helper.joined().unknown_callers);
    for kind in [4u32, 9, 14, 15, 16] {
        let mut bytes = image.clone();
        bytes[60] = 8;
        let section = 0x3400 + 7 * 64;
        bytes[section + 4..section + 8].copy_from_slice(&kind.to_le_bytes());
        bytes[section + 16..section + 24].copy_from_slice(&0x402000u64.to_le_bytes());
        bytes[section + 24..section + 32].copy_from_slice(&0x2000u64.to_le_bytes());
        bytes[section + 32..section + 40].copy_from_slice(&8u64.to_le_bytes());
        assert!(
            build(&bytes)
                .functions
                .iter()
                .all(|f| f.joined().entry_coverage.is_none()),
            "section {kind}"
        );
    }
    image[40..48].fill(0);
    image[60..64].fill(0);
    assert!(
        build(&image)
            .functions
            .iter()
            .all(|f| f.joined().entry_coverage.is_none())
    );
}

#[test]
fn numeric_consumers_withhold_static_only_import_bytes_and_mismatched_code_scopes() {
    let dir = DivisionFixture::new("numeric-admission");
    let (path, archive) = (dir.0.join("admission.elf"), dir.0.join("admission.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    for synthetic in [true, false] {
        let image = if synthetic {
            fixture::relro_with_external_function()
        } else {
            fixture::image()
        };
        fs::write(elf, image).expect("image");
        build_index(elf, index);
        let mut snapshot =
            Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        assert!(
            snapshot
                .functions
                .iter()
                .any(|f| f.name == "decrypt" && f.joined().caller_ranges.is_some())
        );
        if !synthetic {
            snapshot.header.semantic_contract.admission.code_sha256 = Some([7; 32]);
            snapshot
                .write(File::create(index).expect("rewrite"))
                .expect("altered code admission");
        }
        let p = Program::<Elf64>::open_elf(elf).expect("elf");
        let mem =
            ir_workbench::claim::MachineMemory::for_audit(p.image(), &snapshot).expect("memory");
        assert!(mem.audit_admission(&snapshot).token().is_none());
        let report: Value = arith(elf, index, &["decrypt"], 100, |_| {});
        assert_eq!(report["numeric_admitted"], false, "{report}");
        assert_eq!(report["range_inspections"], json!([]));
        assert_eq!(report["return_ranges"], json!([]));
    }
}

#[test]
fn conditional_entry_premises_and_audit_witnesses_sdk() {
    let dir = DivisionFixture::new("cond-premises");
    let (path, archive) = (dir.0.join("ranges.elf"), dir.0.join("ranges.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    let mut image = fixture::image();
    image[0x10c0..0x10cd].copy_from_slice(&[
        0x85, 0xf6, 0x74, 4, 0x48, 0x89, 0xf0, 0xc3, 0x31, 0xd2, 0xf7, 0xf6, 0xc3,
    ]);
    fs::write(elf, image).expect("image");
    build_index(elf, index);
    let snapshot = Index::read(fs::read(index).expect("read").as_slice()).expect("index");
    let p = Program::<Elf64>::open_elf(elf).expect("elf");
    let memory =
        ir_workbench::claim::MachineMemory::for_audit(p.image(), &snapshot).expect("memory");
    assert!(memory.audit_admission(&snapshot).token().is_some());
    let caller = snapshot
        .functions
        .iter()
        .find(|f| f.name == "decrypt")
        .expect("decrypt");
    assert!(caller.joined().caller_ranges.is_some());
    let report: Value = arith(elf, index, &["decrypt"], 100, |_| {});
    assert_eq!(
        report["div_zeros"][0]["matches_caller_ranges"], false,
        "{report}"
    );
    assert_eq!(report["div_zeros"][0]["callers_closed"], false);
    assert_eq!(report["conditional_edges"][0]["callers_closed"], false);
    assert_eq!(report["conditional_edge_count"], 1);
    assert_eq!(report["conditional_omitted"], 0);
    assert_eq!(report["conditional_truncated"], false);
    assert!(
        ir_index::AdmissionCapabilities::numeric(
            &snapshot,
            snapshot.header.semantic_contract.placement,
            false,
            ir_index::MxcsrAssumption::DefaultControlsAtOpSites,
            || Ok(snapshot.header.semantic_contract.admission)
        )
        .token()
        .is_none()
    );

    let mut bytes = fs::read(elf).expect("image");
    bytes[0x100a..0x100e].copy_from_slice(&0u32.to_le_bytes());
    bytes[0x1150..0x1155].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    fs::write(elf, bytes).expect("image");
    build_index(elf, index);
    let report: Value = arith(elf, index, &["opaque", "decrypt"], 1, |_| {});
    assert_eq!(report["div_zero_count"], 2, "{report}");
    assert_eq!(
        report["div_zeros"][0]["matches_caller_ranges"], true,
        "{report}"
    );
}

#[test]
fn audit_separates_conditional_cap_and_matched_normal_returns() {
    let dir = DivisionFixture::new("cond-cap");
    let (path, archive) = (dir.0.join("audit.elf"), dir.0.join("audit.index"));
    let (elf, index) = (pstr(&path), pstr(&archive));
    let mut image = fixture::image();
    image[0x10c0..0x10cc].copy_from_slice(&[
        0x85, 0xf6, 0x74, 6, 0x83, 0xfe, 9, 0x73, 2, 0xc3, 0xc3, 0xc3,
    ]);
    image[0x1000..0x1014].copy_from_slice(&[
        0x48, 0x83, 0xec, 8, 0xe8, 0x47, 3, 0, 0, 0x48, 0x83, 0xc4, 8, 0x83, 0xf8, 32, 0x73, 1,
        0xc3, 0xc3,
    ]);
    fs::write(elf, image).expect("image");
    build_index(elf, index);
    let run = |function| -> Value { arith(elf, index, &[function], 1, |_| {}) };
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
    let callee = [
        0x48, 0x83, 0xec, 8, 0xb8, 32, 0, 0, 0, 0xe8, 0xaf, 0xfc, 0xff, 0xff, 0x48, 0x83, 0xc4, 8,
        0x83, 0xe0, 31, 0xc3,
    ];
    image[0x1350..0x1350 + callee.len()].copy_from_slice(&callee);
    let symbol = image[0x3600..0x3900]
        .as_chunks_mut::<24>()
        .0
        .iter_mut()
        .find(|s| s[8..16] == 0x401350u64.to_le_bytes())
        .expect("callee symbol");
    symbol[16..24].copy_from_slice(&(callee.len() as u64).to_le_bytes());
    fs::write(elf, image).expect("reentrant image");
    build_index(elf, index);
    let report = run("first_caller");
    assert_eq!(report["dead_edge_count"], 0, "{report}");
    assert_eq!(
        report["conditional_edges"][0]["normal_continuation_no_reentry"], true,
        "{report}"
    );
}

#[test]
fn audit_interrupted_divisor_queries_are_omitted() {
    let dir = DivisionFixture::new("interrupted-div");
    let (binary, archive) = (dir.0.join("division.elf"), dir.0.join("division.index"));
    let (elf, index) = (pstr(&binary), pstr(&archive));
    let mut bytes = fixture::image();
    let code = [
        0x0f, 0xaf, 0xff, 0x81, 0xf7, 0x6d, 0x24, 0x57, 0x13, 0x31, 0xd2, 0xf7, 0xf7, 0xc3,
    ];
    bytes[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    fs::write(elf, bytes).expect("division fixture");
    build_index(elf, index);
    let partial: Value = arith(elf, index, &["opaque"], 100, |r| {
        r.divisions_only = true;
        r.per_function_ticks = Some(4);
    });
    assert_eq!(partial["sat_calls"], 1, "{partial}");
    assert_eq!(partial["checked_divisions"], 0, "{partial}");
    assert!(
        partial["omitted_divisions"]
            .as_u64()
            .expect("omitted divisions")
            > 0,
        "{partial}"
    );
    assert_eq!(partial["div_zero_count"], 0);
}

#[test]
fn audit_div0_rom_tables_and_blast_radius_sdk() {
    let dir = DivisionFixture::new("div0-rom-blast");
    let elf_path = dir.0.join("planted.elf");
    let index_path = dir.0.join("planted.index");
    let (elf, index) = (pstr(&elf_path), pstr(&index_path));
    let mut bytes = fixture::image();
    bytes[0x1150..0x1155].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    bytes[0x1370..0x1379].copy_from_slice(&[0x85, 0xff, 0x74, 0x04, 0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    bytes[0x1320..0x132f].copy_from_slice(&[
        0xba, 1, 0, 0, 0, 0x31, 0xc0, 0xb9, 1, 0, 0, 0, 0xf7, 0xf1, 0xc3,
    ]);
    bytes[0x12e0..0x12e7].copy_from_slice(&[0x31, 0xd2, 0x31, 0xff, 0xf7, 0xf7, 0xc3]);
    bytes[0x2040..0x2048].copy_from_slice(&0x401140u64.to_le_bytes());
    bytes[0x2048..0x2050].copy_from_slice(&0x401180u64.to_le_bytes());
    bytes[0x2050..0x2058].copy_from_slice(&0x403000u64.to_le_bytes());
    bytes[0x10c0..0x10d2].copy_from_slice(&[
        0x83, 0xff, 0x02, 0x73, 0x0c, 0x89, 0xff, 0x48, 0x8b, 0x04, 0xfd, 0x40, 0x20, 0x40, 0x00,
        0xff, 0xd0, 0xc3,
    ]);
    bytes[0x1000..0x100e].copy_from_slice(&[
        0x83, 0xe7, 1, 0x48, 0x8b, 0x04, 0xfd, 0x40, 0x20, 0x40, 0, 0xff, 0xd0, 0xc3,
    ]);
    bytes[0x1080..0x108b].copy_from_slice(&[0xbf, 1, 0, 0, 0, 0xe8, 0x76, 0xff, 0xff, 0xff, 0xc3]);
    fs::write(elf, bytes).expect("write planted ELF");
    build_index(elf, index);

    let div0: Value = arith(elf, index, &["opaque"], 100, |_| {});
    assert_eq!(div0["div_zero_count"], 1, "{div0}");
    assert_eq!(div0["div_zeros"][0]["op"], "udiv");
    assert_eq!(div0["div_zeros"][0]["replayed"], true);
    assert_eq!(div0["div_zeros"][0]["entry_registers"]["reg7"], "0x0");
    let divisions: Value = arith(elf, index, &["opaque"], 100, |r| {
        r.divisions_only = true;
        r.max_functions = Some(128);
    });
    assert_eq!(divisions["div_zeros"], div0["div_zeros"]);
    assert_eq!(divisions["checked_branches"], 0);
    assert_eq!(divisions["max_lift_attempts"], 2048);
    assert_eq!(divisions["max_calls"], 2048);

    let safe: Value = arith(elf, index, &["alias_frame"], 100, |_| {});
    assert_eq!(safe["checked_divisions"], 1, "{safe}");
    assert_eq!(safe["div_zero_count"], 0, "{safe}");
    let ovf: Value = arith(elf, index, &["opaque_call"], 100, |_| {});
    assert_eq!(ovf["div_zero_count"], 0, "{ovf}");
    let cz: Value = arith(elf, index, &["caller_read_frame"], 100, |_| {});
    assert_eq!(cz["div_zero_count"], 1, "{cz}");
    assert_eq!(cz["div_zeros"][0]["op"], "udiv");
    assert_eq!(cz["div_zeros"][0]["replayed"], true);

    let rom: Value = tables(elf, index, "decrypt", 4);
    assert_eq!(rom["tables_checked"], 1, "{rom}");
    assert_eq!(rom["ram_target_count"], 1, "{rom}");
    assert_eq!(rom["ram_targets"][0]["table_base"], 0x402040);
    assert_eq!(rom["ram_targets"][0]["in_bounds_range"], json!([0, 1]));
    assert_eq!(rom["ram_targets"][0]["index"], 2);
    assert_eq!(rom["ram_targets"][0]["target_context"], 0);
    assert_eq!(rom["ram_targets"][0]["target"], 0x403000);
    assert_eq!(rom["ram_targets"][0]["region"], "writable_section");
    assert_eq!(rom["ram_targets"][0]["guard"], "guarded_locally");
    let masked = tables(elf, index, "first_caller", 64);
    assert!(
        masked.to_string().contains("observed_callers_only"),
        "{masked}"
    );

    for scope in [true, false] {
        let mut mismatched =
            Index::read(fs::read(index).expect("archive").as_slice()).expect("index");
        let contract = &mut mismatched.header.semantic_contract;
        if scope {
            contract.admission.code_sha256 = Some([7; 32]);
        } else {
            contract.assumptions.assume_aligned_loads = true;
        }
        let path = dir.0.join("mismatch.index");
        mismatched
            .write(File::create(&path).expect("file"))
            .expect("incompatible admission");
        let report: Value = tables(elf, pstr(&path), "first_caller", 64);
        assert_eq!(report["caller_bound_tables"], 0, "{report}");
        assert_eq!(report["caller_bounds"], json!([]));
        assert_eq!(report["ram_targets"][0]["target"], 0x403000, "{report}");
        assert_eq!(
            report["ram_targets"][0]["guard"],
            "unguarded_or_caller_bound"
        );
        assert!(report["ram_targets"][0]["caller_bound"].is_null());
    }

    let mut unbounded = fs::read(elf).expect("image");
    unbounded[0x1000..0x1003].fill(0x90);
    let unbounded_path = dir.0.join("unbounded.elf");
    let unbounded_index = dir.0.join("unbounded.index");
    fs::write(&unbounded_path, unbounded).expect("unbounded dispatcher");
    build_index(pstr(&unbounded_path), pstr(&unbounded_index));
    let raw: Value = tables(
        pstr(&unbounded_path),
        pstr(&unbounded_index),
        "first_caller",
        64,
    );
    assert_eq!(raw["caller_bound_tables"], 1, "{raw}");
    assert_eq!(raw["unknown_bound_tables"], 1);
    assert_eq!(raw["tables_checked"], 0);
    assert_eq!(raw["ram_target_count"], 0);

    let blast_report = report(index, blast(None), 100);
    let blast = &blast_report;
    assert_eq!(blast["overlap_count"], 1, "{blast}");
    assert_eq!(blast["overlaps"][0]["global_base"], 0x403000);
    assert_eq!(blast["complete"], blast["writes_considered"]);
    assert_eq!(blast["overlaps"][0]["layout_kind"], "global");
    let site_blast = report(
        index,
        Audit::BlastRadius {
            function: "mutate_initial",
            site: ir_index::overlay::PcSelector::parse("0x401240/ctx0"),
            index_range: None,
        },
        100,
    );
    assert_eq!(site_blast["overlaps"][0]["global_base"], 0x403000);
    assert_eq!(
        blast["overlaps"][0]["overlap_inclusive"],
        json!([0x403000, 0x403000])
    );
    assert!(
        blast["overlaps"][0]["downstream_readers"]
            .as_array()
            .expect("readers")
            .iter()
            .any(|r| r["name"] == "mutate_initial"),
        "{blast}"
    );

    let mut image = fixture::image();
    image[0x1370..0x1375].copy_from_slice(&[0x31, 0xd2, 0xf7, 0xf7, 0xc3]);
    fs::write(elf, image).expect("mixed obligations");
    build_index(elf, index);
    let report: Value = arith(elf, index, &["opaque", "alias_frame"], 1, |_| {});
    assert_eq!(report["visited"], 2, "{report}");
    assert_eq!(report["inspected"].as_array().expect("inspected").len(), 1);
    assert!(
        report["div_zero_count"]
            .as_u64()
            .is_some_and(|count| count > 0)
    );
    assert!(
        report["dead_edge_count"]
            .as_u64()
            .is_some_and(|count| count > 0)
    );
    assert_eq!(
        report["dead_edges"].as_array().expect("edges").len()
            + report["div_zeros"].as_array().expect("div0").len(),
        1
    );
}

#[test]
fn boot_rom_audit_uses_only_complete_admitted_words_and_discloses_the_premise() {
    let dir = DivisionFixture::new("boot-rom-audit");
    let rom = dir.0.join("boot.z64");
    let index = dir.0.join("boot.index");
    let (rom, index) = (pstr(&rom), pstr(&index));
    let words = [
        0x2c81_0002,
        0x1020_0007,
        0,
        0x0004_5080,
        0x3c01_8000,
        0x002a_0821,
        0x8c2a_423c,
        0x0140_0008,
        0,
        0x03e0_0008,
        0,
        0x03e0_0008,
        0,
        0x03e0_0008,
        0,
        0x8000_422c,
        0x8000_4234,
        0x8000_5000,
    ];
    fs::write(rom, boot_payload(&words)).expect("write boot ROM");
    for (end, expected) in [
        ("", 0),
        ("80004246", 0),
        ("80004248", 1),
        ("80004254", 0),
        ("80004258", 1),
    ] {
        if end == "80004254" {
            let mut wide = words[..15].to_vec();
            wide[3] = 0x0004_50c0;
            wide[6] = 0xdc2a_4240;
            wide.extend([
                0,
                u32::MAX,
                0x8000_422c,
                u32::MAX,
                0x8000_4234,
                u32::MAX,
                0x8000_5000,
            ]);
            fs::write(rom, boot_payload(&wide)).expect("write 64-bit pointer table");
        }
        let build = Build::n64(rom, index);
        if end.is_empty() {
            build.run();
        } else {
            build
                .immutable(0xffff_ffff_8000_423c..(0xffff_ffff_0000_0000 | support::num(end)))
                .run();
        }
        let p = Program::<N64>::open_n64(rom).expect("rom");
        let report = report(
            index,
            Audit::RomTables {
                image: p.image(),
                functions: &[],
                max_oob_indices: 64,
            },
            100,
        );
        assert_eq!(report["ram_target_count"], expected, "{report}");
        assert_eq!(report["boot_rodata"].is_array(), !end.is_empty());
        if expected != 0 {
            assert_eq!(report["ram_targets"][0]["target"], "0xffffffff80005000");
            assert_eq!(report["ram_targets"][0]["guard"], "guarded_locally");
            assert_eq!(
                report["ram_targets"][0]["stride"],
                if end == "80004258" { 8 } else { 4 }
            );
            let why: Value = serde_json::from_str(&support::why(
                index,
                "0xffffffff8000421c",
                ir_sdk::ReportFormat::Json,
            ))
            .expect("why");
            assert_eq!(why["entry"][1], "0xffffffff80004200");
            assert_eq!(
                why["observations"][0]["site"]["source"][1],
                "0xffffffff8000421c"
            );
        }
    }
}
