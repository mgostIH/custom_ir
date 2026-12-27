//! End-to-end integration tests for `ir_sdk::eval` and `ir_sdk::concolic`,
//! reusing example `05_concolic_trap_and_patch` directly via `#[path = ...]`.

#[allow(dead_code)]
#[path = "../examples/05_concolic_trap_and_patch/main.rs"]
mod ex05;

use ir_core::ast::{Bits, BlockId, Width};
use ir_sat::concolic::{Coverage, Exploration, SolverStats};
use ir_sdk::{
    concolic::{
        ConcolicLimits, ConcolicOutcome, ConcolicTarget, SearchLimitation, StandaloneConcolicSpec,
        collect_limitations_with_failure_count, execute_concolic_ir,
    },
    eval::{EvalStop, eval_ir},
};

#[test]
fn concolic_trap_and_patch_example_scenario() {
    let s = ex05::run_scenario().expect("example 05 scenario");
    assert_eq!(s.fma_rax, 0x4160_0000, "vfmadd231ps 3*4+2 must equal 14.0f32: {s:?}");
    assert!(s.fma_ymm0h_zeroed, "vzeroupper must clear ymm0h: {s:?}");
    assert!(s.fma_returned_with_mxcsr, "fma_lane0 must return under default MXCSR: {s:?}");
    assert_eq!(s.discovered_rdi, 0x1337, "concolic must find magic input 0x1337: {s:?}");
    assert_eq!(s.discovered_trap_pc, Some(0x401028), "trap must map back to ud2 PC: {s:?}");
    assert!(s.winner_replay_verified, "winning case must pass independent replay: {s:?}");
    assert!(s.base_seed_binding_checked, "base seed must reject patched revision: {s:?}");
    assert!(s.revision_seed_binding_checked, "revision seed must reject base program: {s:?}");
    assert!(
        s.reached_with_concretization,
        "concolic must preserve AddressOrPayloadConcretized even on Reached: {s:?}"
    );
    assert!(s.base_replay_trapped, "concrete replay on base must trap at ud2: {s:?}");
    assert!(s.patched_replay_clean, "concrete replay on patched revision must return 0: {s:?}");
    assert!(
        s.patched_concolic_no_trap_found,
        "concolic re-check on patched revision must find zero traps (only CoveragePruned allowed if Unknown): {s:?}"
    );
    assert!(s.patched_concolic_branches.0 >= 2);
    #[cfg(feature = "cranelift")]
    assert_eq!(
        s.cranelift_parity_matched,
        Some(true),
        "Cranelift JIT parity must match interpreter on fma_lane0: {s:?}"
    );
    #[cfg(not(feature = "cranelift"))]
    assert_eq!(s.cranelift_parity_matched, None);
}

#[test]
fn standalone_eval_and_concolic_ir_work_without_cli() {
    let f = ir_core::text::parse(
        "fn @branch(%x: bv32) -> bv32 {
           entry:
             %c: bv1 = eq %x, 42:bv32
             br_if %c, hit, miss
           hit:
             trap[7]
             trap_exit[7]
           miss:
             ret 0:bv32
         }",
    )
    .expect("parse IR");

    let miss_res = eval_ir(&f, vec![Bits::from_u64(Width::B32, 0)]).expect("eval miss");
    assert_eq!(miss_res.stop, EvalStop::Returned);
    assert_eq!(miss_res.return_values, vec![Bits::from_u64(Width::B32, 0)]);

    let hit_res = eval_ir(&f, vec![Bits::from_u64(Width::B32, 42)]).expect("eval hit");
    assert!(hit_res.stop.is_trap(), "expected trap on x=42, got {:?}", hit_res.stop);

    #[cfg(feature = "cranelift")]
    {
        let parity = ir_sdk::eval::eval_ir_with_cranelift_parity(
            &f,
            ir_sdk::eval::StandaloneIrEvalRequest {
                arguments: vec![Bits::from_u64(Width::B32, 0)],
                ..Default::default()
            },
        )
        .expect("standalone cranelift parity");
        assert!(parity.matched(), "expected standalone parity match: {:?}", parity.status);
    }

    let report = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            target: Some(ConcolicTarget::Block(BlockId(1))),
            limits: ConcolicLimits::default(),
            verify_winner: true,
            ..Default::default()
        },
    )
    .expect("concolic IR");
    assert_eq!(report.outcome, ConcolicOutcome::Reached);
    let winner = report.winner().expect("winner");
    assert!(winner.replay_verified);
    assert_eq!(winner.inputs.params[0].low_u64(), 42);
}

#[test]
fn collect_limitations_preserves_every_variant_even_when_target_reached() {
    let empty = Exploration {
        coverage: Coverage::default(),
        runs: Vec::new(),
        failures: Vec::new(),
        run_limit_reached: true,
        indirect_complete: false,
        target_reached: true,
        winning_run: None,
        concretizations: 1,
        fp_non_trapping_pins: 1,
        fp_trap_exit_pruned: 1,
        coverage_pruned: 1,
        rom_table_restricted: 1,
        rom_address_class_restricted: 1,
        unimplemented_traps: 1,
        consistency_unevaluated: 1,
        solver_stats: SolverStats {
            clipped_queries: 1,
            ..SolverStats::default()
        },
    };
    let got = collect_limitations_with_failure_count(&empty, 1, 1);
    assert_eq!(got.len(), SearchLimitation::ALL.len());
    for expected in SearchLimitation::ALL {
        assert!(
            got.contains(&expected),
            "missing limitation variant {expected:?} ({})",
            expected.as_str()
        );
    }
}
