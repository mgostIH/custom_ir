#![forbid(unsafe_code)]
//! Regression tests for the Round 90 blind Astra High final audit findings.

use ir_index::overlay::Overlay;
use ir_sdk::{
    Elf64, Program,
    index::IndexBuildRequest,
    inspect::{
        BlockId, EmbeddedFixture, InspectionFormat, InspectionOptions, InspectionResources,
        decompile_image, inspect_fixture, inspect_image,
    },
};
use std::path::PathBuf;

type Test = Result<(), Box<dyn std::error::Error>>;

fn host_elf() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/link/host.elf")
}

#[test]
fn blind_audit_indexed_ir_json_and_window_validation() -> Test {
    let program = Program::<Elf64>::open_elf(host_elf())?;
    let entry = program.function_by_name("host_fill")?.address();
    let idx_path = std::env::temp_dir().join(format!(
        "custom_ir_blind_audit_{}.index.gz",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&idx_path);
    let mut req = IndexBuildRequest::new(&program);
    req.output = Some(ir_sdk::index::IndexOutput::new(&idx_path));
    req.build()?;
    let callee_index = ir_sdk::inspect::read_index(
        program.image(),
        &idx_path,
        &InspectionOptions::default(),
    )?;
    let _ = std::fs::remove_file(&idx_path);
    let ir_json = inspect_image(
        program.image(),
        entry,
        &InspectionOptions {
            format: InspectionFormat::IrJson,
            resources: InspectionResources {
                index: Some(&callee_index),
                ..Default::default()
            },
            ..Default::default()
        },
    )?;
    let parsed: serde_json::Value = serde_json::from_str(&ir_json)?;
    assert!(parsed.is_object(), "expected valid ir-json object");

    let err = inspect_image(
        program.image(),
        entry,
        &InspectionOptions {
            format: InspectionFormat::PseudoJson,
            window_limit: Some(4),
            ..Default::default()
        },
    )
    .expect_err("PseudoJson must reject unsupported window options");
    assert!(err.contains("require --format pseudo"), "{err}");

    let err = inspect_image(
        program.image(),
        entry,
        &InspectionOptions {
            format: InspectionFormat::Pseudo,
            window_radius: Some(1),
            ..Default::default()
        },
    )
    .expect_err("window_radius without around_pc or slicing must be rejected");
    assert!(err.contains("--radius-blocks"), "{err}");
    Ok(())
}

#[test]
fn blind_audit_overlay_and_n64_fixture_and_zoom_disclosures() -> Test {
    let program = Program::<Elf64>::open_elf(host_elf())?;
    let entry = program.function_by_name("host_fill")?.address();
    let bad_overlay = Overlay::new("0000000000000000000000000000000000000000")?;
    let err = inspect_image(
        program.image(),
        entry,
        &InspectionOptions {
            format: InspectionFormat::Pseudo,
            resources: InspectionResources {
                overlay: Some(&bad_overlay),
                ..Default::default()
            },
            ..Default::default()
        },
    )
    .expect_err("mismatched overlay must be rejected during inspection");
    assert!(!err.is_empty());

    for format in [
        InspectionFormat::Pseudo,
        InspectionFormat::Brief,
        InspectionFormat::IrJson,
    ] {
        let out = inspect_fixture(
            EmbeddedFixture::N64,
            None,
            &InspectionOptions {
                format,
                ..Default::default()
            },
        )?;
        assert!(!out.trim().is_empty(), "empty N64 fixture output for {format:?}");
    }

    let ast = decompile_image(
        program.image(),
        entry,
        &InspectionOptions {
            format: InspectionFormat::Pseudo,
            smt_prune: true,
            ..Default::default()
        },
    )?;
    let zoomed = ast.zoom([BlockId(0)])?.render();
    assert!(
        zoomed.lines().any(|line| {
            line.contains("// SMT: run ")
                && line.contains("; coverage partial")
                && line.contains("assume-canonical-memory-and-control-targets")
        }),
        "zoomed text must retain the SMT run, partial coverage and canonical premise:\n{zoomed}"
    );
    Ok(())
}
