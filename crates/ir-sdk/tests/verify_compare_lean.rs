//! End-to-end integration tests reusing the Wave 1B example scenarios directly
//! via `#[path = ...]` (no duplicated logic).

#[allow(dead_code)]
#[path = "../examples/03_checks_and_isa_safety/main.rs"]
mod ex03;

#[allow(dead_code)]
#[path = "../examples/04_simd_and_crc32c_equivalence/main.rs"]
mod ex04;

#[cfg(feature = "lean")]
#[allow(dead_code)]
#[path = "../examples/06_lean_export/main.rs"]
mod ex06;

#[test]
fn checks_and_isa_safety_example_scenario() {
    let s = ex03::run_scenario().expect("example 03 scenario");
    assert!(s.assert_proved_on_machine, "assert should prove on machine: {s:?}");
    assert!(s.bounds_proved_on_machine, "bounds should prove on machine: {s:?}");
    assert!(s.reach_witnessed, "reach should produce witness: {s:?}");
    assert!(s.trap_sink_witnessed, "ud2 sink should be witnessed: {s:?}");
    assert!(s.default_mxcsr_conditional, "default_mxcsr should be Conditional: {s:?}");
    assert!(s.avx2_guarded_sites >= 1, "guarded AVX2 must report >= 1 guarded site: {s:?}");
    assert!(
        s.avx2_reachable_guarded_sites >= 1,
        "guarded AVX2 must prove >= 1 reachable guarded site: {s:?}"
    );
    assert!(
        s.baseline_no_guarded_sites,
        "baseline function must be NoGuardedSites, never NonVacuousDispatch: {s:?}"
    );
    assert!(s.unguarded_violation_count >= 1, "unguarded AVX2 must produce violations: {s:?}");
}

#[test]
fn simd_and_crc32c_equivalence_example_scenario() {
    let s = ex04::run_scenario().expect("example 04 scenario");
    assert!(
        s.simd_conditional_contract_matched,
        "SIMD pinned-RAM should be Conditional and satisfy require_under: {s:?}"
    );
    assert!(
        s.simd_require_closed_rejected,
        "SIMD pinned-RAM must reject require_closed: {s:?}"
    );
    assert_eq!(s.mutation_exit_code, 1, "1-byte mutation must diverge (exit 1): {s:?}");
    assert_eq!(s.overlap_exit_code, 1, "overlapping copy must diverge (exit 1): {s:?}");
    assert_eq!(s.snan_left_rax, 0x7fc0_0001, "first sNaN payload should propagate: {s:?}");
    assert_eq!(s.snan_right_rax, 0x7fc0_0003, "swapped sNaN payload should propagate: {s:?}");
    assert_eq!(s.crc32c_gates, 0, "CRC32C table check must use 0 SAT gates: {s:?}");
    assert_eq!(s.crc32c_affine_reads, 1, "CRC32C table check must use affine read: {s:?}");
    assert!(s.crc32c_bad_diverged, "mutated CRC32C table must diverge: {s:?}");
    assert!(
        s.pclmul_both_orders_zero_gate,
        "PCLMULQDQ must prove zero-gate equivalence in both operand orders: {s:?}"
    );
    assert_eq!(
        s.phased_strides, [2, 1],
        "sum_bytes 1x vs 2x should prove phased lockstep [2, 1] (2 iterations of 1x per 1 of 2x): {s:?}"
    );
    assert_eq!(
        s.phased_strides_rev, [1, 2],
        "sum_bytes 2x vs 1x should prove phased lockstep [1, 2] (1 iteration of 2x per 2 of 1x): {s:?}"
    );
    assert!(s.leaf_attempted >= 1, "SysV leaf projection must attempt projection: {s:?}");
    assert!(
        s.leaf_projected_activations >= 1,
        "SysV leaf projection must activate projection: {s:?}"
    );
    assert!(
        s.leaf_force_original_activations >= 1,
        "force_original must execute original leaf body: {s:?}"
    );
    assert!(
        s.callee_saved_without_flag_equiv,
        "without observe_callee_saved_gprs rbx clobber is unobserved: {s:?}"
    );
    assert!(
        s.callee_saved_with_flag_divergent,
        "observe_callee_saved_gprs must catch patched rbx clobber: {s:?}"
    );
}

#[test]
fn receipt_mxcsr_policy_mismatch_is_rejected() {
    ex04::check_receipt_mxcsr_mismatch().expect("mismatched receipt MXCSR policies must be rejected");
}

#[test]
fn workspace_receipts_flow_directly_into_check_and_compare() {
    ex04::check_workspace_receipts_flow()
        .expect("project-backed ws.receipts() must flow directly into check and compare");
}

#[cfg(feature = "lean")]
#[test]
fn lean_export_example_scenario() {
    use ir_sdk::lean::LeanKernelStatus;

    let s = ex06::run_scenario().expect("example 06 scenario");
    assert!(s.with_semantics);
    assert!(s.exported_bytes > 1000);
    match &s.kernel_status {
        LeanKernelStatus::SkippedMissingLean => {
            eprintln!("SKIPPED live Lean 4 kernel check (lean not found on PATH)");
        }
        LeanKernelStatus::Checked => {
            assert_eq!(
                s.concrete_some_status,
                LeanKernelStatus::Checked,
                "concrete `runRax = some 0x0d` must type-check under Lean 4"
            );
            assert!(
                matches!(s.negative_control_status, LeanKernelStatus::Failed(_)),
                "wrong expected `runRax = some 0x0e` must fail Lean 4 type-checking, got {:?}",
                s.negative_control_status
            );
        }
        LeanKernelStatus::Failed(err) => {
            panic!("Lean 4 kernel rejected exported module: {err}");
        }
    }
}
