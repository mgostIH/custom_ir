//! Automated integration tests exercising Wave 1A `ir-sdk` APIs, soundness
//! regressions, and all three runnable example scenarios without duplicating
//! scenario logic.

#![forbid(unsafe_code)]

use std::path::PathBuf;

use ir_image::{AdmissionPolicy, PatchEdit, PatchSet, n64::ByteOrder};
use ir_sdk::{
    ByteLen, CaseSensitivity, PseudoStyle, ReportFormat,
    index::{IndexBuildOptions, build_index},
    patch::{analyze_patch_impact, analyze_patch_impact_images},
    prelude::*,
    workspace::{ConflictPolicy, EditOp, OverlayProvenance},
};

const HOST_ELF: &[u8] = include_bytes!("../../ir-cli/tests/fixtures/link/host.elf");

#[allow(dead_code)]
#[path = "../examples/01_inspect_and_annotate/main.rs"]
mod ex01;

#[allow(dead_code)]
#[path = "../examples/02_gd_noclip_and_patch_impact/main.rs"]
mod ex02;

#[allow(dead_code)]
#[path = "../examples/07_n64_boot_ranges/main.rs"]
mod ex07;

fn temp_dir(label: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("ir-sdk-test-{label}-{}-{}", std::process::id(), nanos));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn example_01_inspect_index_and_annotate() {
    let dir = temp_dir("ex01");
    let summary = ex01::run_scenario(&dir).expect("example 01 scenario");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(summary.bytes_len, 16);
    assert!(summary.text_hits >= 1, "expected libfill.so hit");
    assert!(summary.disasm_insts >= 1);
    assert!(summary.ir_blocks >= 1);
    assert!(summary.pseudo_nonempty);
    assert!(summary.index_functions >= 1);
    assert!(summary.host_fill_callees >= 1);
    assert_eq!(summary.overlay_revision, 1);
    assert!(summary.stale_rejected, "stale overlay revision must be rejected");
}

#[test]
fn example_02_pe_noclip_patch_impact_honesty() {
    let summary = ex02::run_synthetic_scenario().expect("example 02 scenario");
    assert!(summary.empty_rejected, "empty patch set must be rejected");
    assert_eq!(
        summary.ret_patch_widened_reason, "unknown_read",
        "ret-bearing noclip patch must widen honestly via unknown_read"
    );
    assert!(
        summary.tail_jump_added_calls >= 1,
        "tail-jump to sibling_helper must record added call"
    );
    assert_eq!(summary.root_cross_widened_reason, "locally_admitted_root");
    assert_eq!(summary.linked_export_name, "fixture.dll");
    assert!(
        summary.linked_export_sha1_matches_dll,
        "linked library SHA-1 must match real fixture.dll digest"
    );
    assert_eq!(
        summary.linked_export_bound_imports, 1,
        "host.exe must bind its imported noclip_check symbol"
    );
    assert_eq!(summary.linked_export_widened_reason, "unbounded_discovery_projection");
}

#[test]
fn example_07_n64_normalization_and_boot_ranges() {
    let summary = ex07::run_scenario().expect("example 07 scenario");
    assert_eq!(summary.z64_order, ByteOrder::Z64);
    assert_eq!(summary.v64_order, ByteOrder::V64);
    assert!(summary.normalized_sha1_match);
    assert_eq!(summary.fr0_context, 0);
    assert_eq!(summary.fr1_context, 1);
    assert!(summary.delay_slot_marked);
    assert_eq!(summary.verified_spans, 1);
    assert!(summary.workspace_digest_match);
    assert!(summary.unmapped_range_rejected);
    assert!(summary.tampered_digest_rejected);
    assert!(summary.different_rom_rejected);
    assert!(summary.mismatched_ranges_sha1_rejected);
    assert!(summary.mutable_with_rodata_rejected);
}

#[test]
fn proof_lossless_retains_canonicality_guards_dropped_by_numeric() {
    let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let func = program.function_by_name("host_peek").expect("host_peek");
    let numeric = func.lift(LiftDiscipline::Numeric).expect("numeric");
    let lossless = func.lift(LiftDiscipline::ProofLossless).expect("lossless");
    let count_traps = |lifted: &LiftedFunction| {
        lifted
            .function()
            .expect("body")
            .blocks
            .iter()
            .filter(|b| matches!(b.term, ir_core::ast::Term::TrapExit(_)))
            .count()
            + lifted
                .function()
                .expect("body")
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i.op, ir_core::ast::Op::Trap(_)))
                .count()
    };
    assert!(
        count_traps(&lossless) > count_traps(&numeric),
        "ProofLossless must retain canonicality trap guards dropped by Numeric (lossless={}, numeric={})",
        count_traps(&lossless),
        count_traps(&numeric)
    );
}

#[test]
fn specialize_rejects_static_dispatch_discipline() {
    let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let func = program.function_by_name("host_fill").expect("host_fill");
    let lifted = func.lift(LiftDiscipline::StaticDispatch).expect("static lift");
    let err = lifted
        .specialize(&[])
        .expect_err("StaticDispatch bytes must never be fed into specialize");
    assert!(err.to_string().contains("StaticDispatch"), "{err}");
}

#[test]
fn patch_impact_rejects_mismatched_effective_image_and_foreign_index() {
    let pe_bytes = ex02::build_synthetic_pe_dll();
    let program = Program::<Pe64>::from_pe_bytes(pe_bytes).expect("admit pe");
    let index = build_index(&program, &IndexBuildOptions::default()).expect("pe index");
    let addr = 0x1_8000_1000_u64;
    let edit = PatchEdit::new(
        addr,
        ex02::NOCLIP_ORIG.to_vec(),
        ex02::NOCLIP_PATCH_RET0.to_vec(),
        Some("noclip".to_owned()),
    )
    .expect("edit");
    let patches = PatchSet::from_edits(vec![edit]).expect("patch set");

    // Passing unpatched base as effective alongside non-empty PatchSet must fail.
    let err = analyze_patch_impact_images(program.image(), program.image(), &patches, &index)
        .err()
        .expect("base passed as effective for non-empty patch");
    assert!(err.to_string().contains("do not match base + PatchSet"), "{err}");

    // Passing an unrelated image as effective must fail.
    let unrelated = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("unrelated elf");
    let err = analyze_patch_impact_images(program.image(), unrelated.image(), &patches, &index)
        .err()
        .expect("unrelated effective image");
    assert!(err.to_string().contains("target, placement, matched-symbol"), "{err}");

    // Passing a foreign index (ELF index with PE Revision) must fail.
    let elf_index = build_index(&unrelated, &IndexBuildOptions::default()).expect("elf index");
    let rev = program.apply_patch(patches).expect("pe revision");
    let err = analyze_patch_impact(&elf_index, &rev)
        .err()
        .expect("foreign index");
    assert!(err.to_string().contains("Index identity mismatch"), "{err}");
}

#[test]
fn gba_build_index_rejects_unimplemented_aligned_loads_flag() {
    let rom = vec![0_u8; 260];
    let gba = Program::<Gba>::from_gba_bytes(rom, None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit raw gba");
    let opts = IndexBuildOptions {
        assume_aligned_loads: true,
        roots: vec![ir_core::provenance::Address {
            context: arch_common::registers::gba::THUMB,
            pc: 0x0800_00c0,
        }],
        ..IndexBuildOptions::default()
    };
    let err = build_index(&gba, &opts).expect_err("GBA assume_aligned_loads must be rejected");
    assert!(err.to_string().contains("assume_aligned_loads"), "{err}");
}

#[test]
fn n64_fr1_is_explicitly_rejected_in_lift_and_index() {
    let n64 = Program::<N64>::from_n64_bytes(ex07::synthesize_z64()).expect("admit n64");
    let fr1 = n64.fr1_function(0xffff_ffff_8000_1000).expect("fr1 func handle");
    let lift_err = fr1
        .lift(LiftDiscipline::Numeric)
        .err()
        .expect("FR1 lift must be rejected explicitly");
    assert!(lift_err.to_string().contains("FR1"), "{lift_err}");

    let idx_err = build_index(
        &n64,
        &IndexBuildOptions {
            roots: vec![fr1.address()],
            ..IndexBuildOptions::default()
        },
    )
    .expect_err("FR1 index must be rejected explicitly");
    assert!(idx_err.to_string().contains("FR1"), "{idx_err}");
}

#[test]
fn build_index_includes_elf_entry_and_leaves_n64_code_ranges_empty() {
    let elf = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let elf_index = build_index(&elf, &IndexBuildOptions::default()).expect("elf index");
    let elf_entry = match elf.image().bytes() {
        ir_image::ImageBytes::Elf(e) => ir_analysis::Pc::from(e.entry),
        ir_image::ImageBytes::Pe(_)
        | ir_image::ImageBytes::N64(_)
        | ir_image::ImageBytes::Gba { .. } => panic!("expected elf"),
    };
    assert!(
        elf_index.functions.iter().any(|r| r.entry == elf_entry),
        "default ELF roots must include e_entry even when function symbols exist"
    );

    let n64 = Program::<N64>::from_n64_bytes(ex07::synthesize_z64()).expect("admit n64");
    let n64_index = build_index(&n64, &IndexBuildOptions::default()).expect("n64 index");
    assert!(
        n64_index.header.semantic_contract.code_ranges.is_empty(),
        "N64 build_index must not mark the whole boot payload as code_ranges"
    );
}

#[test]
fn verify_boot_ranges_enforces_full_boot_memory_policy() {
    let n64 = Program::<N64>::from_n64_bytes(ex07::synthesize_z64()).expect("admit n64");
    let info = ir_sdk::index::n64_boot_info(&n64);
    let ro_start = info.kernel_start + 16;
    let ro_end = ro_start + 4;
    let index = build_index(
        &n64,
        &IndexBuildOptions {
            n64_immutable_rodata: vec![std::ops::Range { start: ro_start, end: ro_end }],
            ..IndexBuildOptions::default()
        },
    )
    .expect("n64 rodata index");

    // Partial boot_rodata cannot satisfy ImmutablePayload.
    let mut partial_payload = index.header.clone();
    partial_payload.semantic_contract.placement = ir_index::ImagePlacement::MappedBoot {
        entry: info.effective_entry.pc,
        memory: ir_index::BootMemory::ImmutablePayload,
    };
    assert!(ir_sdk::index::verify_boot_ranges(&n64, &partial_payload).is_err());

    // Unsorted / overlapping boot_rodata is rejected.
    let mut unsorted = index.header.clone();
    unsorted.semantic_contract.boot_rodata = vec![(ro_start + 2, ro_end + 2), (ro_start, ro_end)];
    assert!(ir_sdk::index::verify_boot_ranges(&n64, &unsorted).is_err());

    // Empty boot_rodata cannot satisfy ImmutableRanges.
    let mut empty_ranges = index.header.clone();
    empty_ranges.semantic_contract.boot_rodata.clear();
    assert!(ir_sdk::index::verify_boot_ranges(&n64, &empty_ranges).is_err());
}

#[test]
fn search_image_report_rejects_mismatched_workspace_session() {
    let dir = temp_dir("search-mismatch");
    let idx_path = dir.join("host.index");
    let elf = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let elf_index = build_index(&elf, &IndexBuildOptions::default()).expect("elf index");
    let mut bytes = Vec::new();
    elf_index.write(&mut bytes).expect("serialize elf index");
    std::fs::write(&idx_path, bytes).expect("write index");

    let pe = Program::<Pe64>::from_pe_bytes(ex02::build_synthetic_pe_dll()).expect("admit pe");
    let mut session = ir_sdk::index::open_index(&idx_path).expect("open elf index");
    let err = ir_sdk::inspect::search_image_report(
        pe.image(),
        Some(&mut session),
        SearchRequest {
            mode: SearchMode::Bytes {
                hex: "b801".to_owned(),
            },
            scope: ScopeChoice::Readonly,
            referenced_only: false,
            limit: None,
            result_offset: 0,
        },
        ReportFormat::Text,
    )
    .expect_err("mismatched WorkspaceSession must be rejected");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(err.to_string().contains("Index identity mismatch"), "{err}");
}

#[test]
fn lifted_function_exposes_readonly_getters() {
    let elf = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let func = elf.function_by_name("host_fill").expect("host_fill");
    let lifted = func.lift(LiftDiscipline::Numeric).expect("lift");
    assert_eq!(lifted.discipline(), LiftDiscipline::Numeric);
    assert_eq!(lifted.name(), "host_fill");
    assert_eq!(lifted.entry(), func.address());
    assert_eq!(lifted.digest(), elf.digest());
}

#[test]
fn fluent_inspect_builders_preserve_units_and_thumb_context() {
    let elf = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let func = elf.function_by_name("host_fill").expect("host_fill");
    let slice = elf.read_bytes_at(func.pc(), ByteLen::new(8)).expect("read 8 bytes");
    assert_eq!(slice.length, 8);
    let words = elf
        .read_words_at(func.pc(), ByteLen::new(8), WordFormat::U32)
        .expect("read u32 words");
    assert_eq!(words.words.len(), 2);
    assert!(
        elf.read_bytes_at(func.pc(), ByteLen::new(4096)).is_err(),
        "section-crossing read must fail"
    );

    let sensitive = elf
        .search_text("LIBFILL.SO")
        .encoding(EncodingChoice::Utf8)
        .case(CaseSensitivity::Sensitive)
        .scope(ScopeChoice::Readonly)
        .run()
        .expect("sensitive search");
    assert_eq!(sensitive.total_matches, 0);
    let insensitive = elf
        .search_text("LIBFILL.SO")
        .encoding(EncodingChoice::Utf8)
        .case(CaseSensitivity::AsciiInsensitive)
        .scope(ScopeChoice::Readonly)
        .limit(1)
        .run()
        .expect("insensitive search");
    assert_eq!(insensitive.literals.len(), 1);
    assert!(insensitive.total_matches >= 1);

    let lifted = func.lift(LiftDiscipline::Numeric).expect("lift");
    let best_effort = lifted
        .pseudo_listing(PseudoStyle::BestEffort)
        .expect("best effort pseudo");
    let strict = lifted
        .pseudo_listing(PseudoStyle::Strict)
        .expect("strict pseudo");
    assert!(!best_effort.strict);
    assert!(strict.strict);

    // Thumb context preservation on disasm() and workspace function_annotation().
    let mut rom = vec![0_u8; 0x120];
    rom[0x100..0x104].copy_from_slice(&[0x01, 0x30, 0x70, 0x47]); // adds r0, #1; bx lr
    let gba = Program::<Gba>::from_gba_bytes(rom, None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit gba");
    let other_gba = Program::<Gba>::from_gba_bytes(vec![0_u8; 0x120], None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit other gba");
    let thumb = gba.thumb_function(0x0800_0100).expect("thumb func");
    let other_thumb = other_gba.thumb_function(0x0800_0100).expect("other thumb func");
    let dis = thumb.disasm().before(0).after(1).max_bytes(16).run().expect("thumb disasm");
    assert_eq!(dis.context, 1);
    assert!(!dis.instructions.is_empty());

    let dir = temp_dir("ws-thumb-ann");
    let ov_path = dir.join("overlay.json");
    let opts = WorkspaceOptions::writable_overlay(&ov_path);
    gba.with_workspace(opts, |ws| {
        let rev0 = ws.annotation_revision()?;
        assert_eq!(rev0.get(), 0);
        // Wrong program instance rejected.
        let wrong = ws.function_annotation(other_thumb, "wrong", None, OverlayProvenance::Analyst);
        assert!(wrong.is_err(), "foreign Program handle must be rejected");
        let op = ws.function_annotation(
            thumb,
            "thumb_inc",
            Some("adds 1".to_owned()),
            OverlayProvenance::Analyst,
        )?;
        let EditOp::SetFunction { key, .. } = &op else {
            panic!("expected SetFunction, got {op:?}");
        };
        assert_eq!(key, "0x8000100/ctx1");
        let ops = [op];
        let preview = ws.preview_annotations(Some(rev0), ConflictPolicy::Fail, &ops)?;
        assert!(preview.any_change());
        let committed = ws.annotate(Some(rev0), ConflictPolicy::Fail, &ops)?;
        assert_eq!(committed.revision.get(), 1);
        assert_eq!(ws.annotation_revision()?.get(), 1);
        // Stale preview & commit both rejected.
        assert!(ws.preview_annotations(Some(rev0), ConflictPolicy::Fail, &ops).is_err());
        assert!(ws.annotate(Some(rev0), ConflictPolicy::Fail, &ops).is_err());
        // No-op commit leaves revision unchanged.
        let noop = ws.annotate(Some(committed.revision), ConflictPolicy::Replace, &ops)?;
        assert!(!noop.changed);
        assert_eq!(noop.revision, committed.revision);
        // Pending commit marker refuses annotation_revision() rather than returning a torn state.
        let commit_marker = dir.join(".presentation.commit.json");
        std::fs::write(&commit_marker, "{}").expect("write pending commit marker");
        let pending_err = ws
            .annotation_revision()
            .expect_err("pending commit marker must refuse annotation_revision()");
        assert!(
            pending_err.to_string().contains("incomplete presentation transaction"),
            "{pending_err}"
        );
        std::fs::remove_file(&commit_marker).expect("remove pending commit marker");
        assert_eq!(ws.annotation_revision()?.get(), 1);
        Ok(())
    })
    .expect("thumb workspace annotation");
    let _ = std::fs::remove_dir_all(&dir);
}

#[cfg(feature = "lean")]
#[test]
fn lean_assemble_module_uses_typed_format_and_origin() {
    use ir_sdk::options::{LeanModuleFormat, LeanModuleOrigin, MxcsrPolicy};

    let opts = LeanExportOptions {
        view: LeanView::Clean,
        mem2reg: true,
        mxcsr: MxcsrPolicy::DefaultControlsAtOpSites,
        format: LeanModuleFormat::DefinitionsOnly,
        ..LeanExportOptions::default()
    };
    let (defs_only, premises) = ir_sdk::lean::assemble_module(
        "def demoFn : Function := {}",
        None,
        &opts,
        LeanModuleOrigin::Patched,
    );
    assert!(defs_only.contains("patched=true"));
    assert!(defs_only.contains("assume_default_mxcsr=true"));
    assert!(!defs_only.contains("def runFunction"));
    assert!(premises.iter().any(|p| p == "patched=true"));

    let with_sem = LeanExportOptions {
        format: LeanModuleFormat::WithSemantics,
        ..opts
    };
    let (full, _) = ir_sdk::lean::assemble_module(
        "def demoFn : Function := {}",
        None,
        &with_sem,
        LeanModuleOrigin::Base,
    );
    assert!(!full.contains("patched=true"));
    assert!(full.contains("def runFunction"));

    // LeanView::Canonical + mem2reg: true still emits clean + AbiPrivateLocals + mxcsr premises.
    let canonical_mem2reg = LeanExportOptions {
        view: LeanView::Canonical,
        mem2reg: true,
        mxcsr: MxcsrPolicy::DefaultControlsAtOpSites,
        format: LeanModuleFormat::DefinitionsOnly,
        ..LeanExportOptions::default()
    };
    let (promoted, promoted_premises) = ir_sdk::lean::assemble_module(
        "def demoFn : Function := {}",
        None,
        &canonical_mem2reg,
        LeanModuleOrigin::Base,
    );
    assert!(promoted.contains("view=clean"), "{promoted}");
    assert!(promoted.contains("mem2reg=true (AbiPrivateLocals)"), "{promoted}");
    assert!(promoted.contains("assume_default_mxcsr=true"), "{promoted}");
    assert!(promoted_premises.iter().any(|p| p == "view=clean"), "{promoted_premises:?}");
    assert!(
        promoted_premises.iter().any(|p| p == "mem2reg=true (AbiPrivateLocals)"),
        "{promoted_premises:?}"
    );
    assert!(
        promoted_premises.iter().any(|p| p == "assume_default_mxcsr=true"),
        "{promoted_premises:?}"
    );
}

#[test]
fn query_xrefs_returns_typed_rows_and_max_functions_caps_index() {
    let dir = temp_dir("xref-and-cap");
    let idx_path = dir.join("host.index");
    let elf = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec()).expect("admit host.elf");
    let capped = build_index(
        &elf,
        &IndexBuildOptions {
            max_functions: Some(1),
            ..IndexBuildOptions::default()
        },
    )
    .expect("capped index");
    let admitted_ok = capped.functions.iter().filter(|r| r.failure().is_none()).count();
    let limit_failed = capped
        .functions
        .iter()
        .filter(|r| r.failure() == Some("whole-image function limit"))
        .count();
    assert_eq!(admitted_ok, 1, "max_functions=1 must admit exactly 1 function");
    assert_eq!(
        limit_failed,
        capped.functions.len() - 1,
        "remaining entries must record whole-image function limit failure"
    );

    let full = build_index(&elf, &IndexBuildOptions::default()).expect("full index");
    assert!(full.functions.len() >= 2, "expected multiple functions in host.elf");
    let mut bytes = Vec::new();
    full.write(&mut bytes).expect("serialize full index");
    std::fs::write(&idx_path, bytes).expect("write index");

    let mut session = ir_sdk::index::open_index(&idx_path).expect("open index");
    let report = ir_sdk::index::query_xrefs(&mut session, "host_fill", None).expect("typed xrefs");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(report.omitted_possible_strided, 0);
    assert_eq!(report.omitted_non_exact, 0);
    assert_eq!(report.truncated_functions, 0);
    assert!(
        report.rows.iter().any(|r| r.exact && r.display_line().contains(&r.function_name)),
        "expected typed exact xref row with display_line() for host_fill, got {report:?}"
    );
}
