//! Public SDK concolic witnesses must survive independent concrete target replay.
#[path = "../../ir-sat/tests/support/concolic_linear.rs"]
mod fixture;

use ir_core::ast::Function;
use ir_sdk::{
    ReplayStatus,
    concolic::{
        ConcolicLimits, ConcolicLinearFallback, ConcolicOutcome, ConcolicReport, ConcolicTarget,
        SearchLimitation, StandaloneConcolicSpec, execute_concolic_ir,
    },
};

fn solve(function: &Function, max_ticks: u64) -> ir_sdk::Result<ConcolicReport> {
    execute_concolic_ir(
        function,
        StandaloneConcolicSpec {
            target: Some(ConcolicTarget::Trap),
            verify_winner: true,
            limits: ConcolicLimits {
                max_runs: 2,
                max_gates: 1,
                max_ticks,
                ..ConcolicLimits::default()
            },
            ..StandaloneConcolicSpec::default()
        },
    )
}

fn verify_preimage(f: &Function, expected: u32) -> Result<(), Box<dyn std::error::Error>> {
    let report = solve(f, 1_000_000)?;
    assert_eq!(report.outcome, ConcolicOutcome::Reached, "{report:?}");
    assert_eq!((report.runs, report.failures_count), (2, 0));
    let winner = report.winner().ok_or("missing concolic witness")?;
    assert_eq!(winner.replay_status, ReplayStatus::TargetVerified);
    assert_eq!(winner.inputs.params[0].low_u64(), u64::from(expected));
    let stats = report.solver;
    assert_eq!((stats.sat, stats.linear_sat, stats.clipped_queries), (1, 1, 0));
    assert!(stats.linear_work > 0);
    assert_eq!((stats.cdcl_ticks, stats.gates), (0, 0));
    assert_eq!(stats.ticks, stats.linear_work);
    Ok(())
}

#[test]
fn crc32_replay_verified_preimage() -> Result<(), Box<dyn std::error::Error>> {
    verify_preimage(&fixture::crc32()?, fixture::CRC_INPUT)
}

#[test]
fn linear_mba_replay_verified_preimage() -> Result<(), Box<dyn std::error::Error>> {
    verify_preimage(&fixture::linear_mba()?, fixture::MBA_INPUT)
}

#[test]
fn clipped_crc32_reports_work_not_a_witness() -> Result<(), Box<dyn std::error::Error>> {
    let report = solve(&fixture::crc32()?, 64)?;
    assert_eq!(report.outcome, ConcolicOutcome::Unknown);
    assert!(report.winner().is_none());
    assert!(report.has_limitation(SearchLimitation::SolverBudgetClipped));
    let stats = report.solver;
    assert_eq!((stats.clipped_queries, stats.linear_sat), (1, 0));
    assert!(stats.linear_work > 0 && stats.linear_work <= 64, "{stats:?}");
    assert_eq!(stats.ticks, stats.linear_work);
    assert_eq!(stats.linear_last_fallback, Some(ConcolicLinearFallback::TickLimit));
    Ok(())
}
