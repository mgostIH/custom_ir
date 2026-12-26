//! Automated integration tests exercising Wave 1A `ir-sdk` APIs and all three
//! runnable example scenarios without duplicating scenario logic.

#![forbid(unsafe_code)]

use std::path::PathBuf;

use ir_image::n64::ByteOrder;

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
    assert!(summary.exact_is_exact, "isolated edit should be ExactUnderIndex");
    assert_eq!(summary.root_cross_widened_reason, "locally_admitted_root");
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
}
