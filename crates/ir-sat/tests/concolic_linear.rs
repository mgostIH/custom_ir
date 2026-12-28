//! End-to-end algebraic branch flips, replay, and deterministic family accounting.
#[path = "support/concolic_linear.rs"]
mod fixture;

use ir_core::{
    ast::{Bits, Function, Width},
    text::parse,
};
use ir_eval::memory::Ram;
use ir_sat::concolic::{Concolic, Config, Coverage, DEFAULT_MAX_GATES, Inputs, Run, SolverStats};

fn engine(f: &Function, ticks: u64) -> Result<Concolic<'_>, String> {
    let config = Config {
        parameters: [0].into(),
        record_traps: true,
        ..Config::default()
    };
    Ok(Concolic::new(f, config)?.with_solver_limits(ticks, DEFAULT_MAX_GATES))
}

fn seed(engine: &Concolic<'_>) -> Result<Run, String> {
    let inputs = Inputs {
        params: vec![Bits::from_u64(Width::B32, 0)],
        ..Inputs::default()
    };
    engine.run(&inputs, &mut Ram::default(), 512)
}

fn check_preimage(f: &Function, expected: u32) -> Result<(), String> {
    let engine = engine(f, 1_000_000)?;
    let run = seed(&engine)?;
    assert!(run.execution().trap.is_none());
    let alts = run.alternatives(&Coverage::default(), 0)?;
    let stats = alts.solver_stats;
    eprintln!("preimage {expected:#010x}: {stats:?}");
    assert_eq!((stats.queries, stats.sat, stats.linear_sat), (1, 1, 1));
    assert!(stats.linear_work > 0);
    assert_eq!((stats.cdcl_ticks, stats.gates, stats.clipped_queries), (0, 0, 0));
    assert_eq!(stats.ticks, stats.linear_work);

    let [candidate] = alts.branches.as_slice() else {
        return Err("expected one preimage".into());
    };
    assert_eq!(candidate.inputs.params[0].low_u64(), u64::from(expected));
    let replay = engine.run(&candidate.inputs, &mut Ram::default(), 512)?;
    assert!(candidate.reaches(replay.execution()));
    assert!(replay.execution().trap.is_some());

    let mut covered = Coverage::default();
    covered.record(replay.execution());
    let pruned = run.alternatives(&covered, 0)?;
    assert_eq!(pruned.solver_stats, SolverStats::default());
    Ok(())
}

#[test]
fn crc32_preimage() -> Result<(), String> {
    check_preimage(&fixture::crc32()?, fixture::CRC_INPUT)
}

#[test]
fn linear_mba_preimage() -> Result<(), String> {
    check_preimage(&fixture::linear_mba()?, fixture::MBA_INPUT)
}

#[test]
fn linear_work_consumes_the_shared_flip_budget_once() -> Result<(), String> {
    let f = parse(
        "fn @two_flips(%x: bv32) -> bv32 {
        entry:
            %p: bv32 = mul %x, 13:bv32
            %a: bv1 = eq %p, 0xabcdef01:bv32
            br_if %a, hit, again
        again:
            %b: bv1 = eq %p, 0x12345678:bv32
            br_if %b, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
        }",
    )?;
    let run = seed(&engine(&f, 1_000_000)?)?;
    let mut second = run.execution().branches()[1];
    second.taken = true;
    let mut covered = Coverage::default();
    covered.branches.insert(second);
    let first = run.alternatives(&covered, 0)?.solver_stats;
    assert!(first.linear_work > 0);
    assert_eq!(first.ticks, first.linear_work);

    // With less than one gate's worth left the second check must not start.
    let tight = seed(&engine(&f, first.linear_work + 3)?)?;
    let alts = tight.alternatives(&Coverage::default(), 0)?;
    let stats = alts.solver_stats;
    assert_eq!((stats.queries, stats.linear_sat, stats.clipped_queries), (1, 1, 1));
    assert_eq!(stats.ticks, first.linear_work);
    assert_eq!(alts.branches.len(), 1);
    assert!(!alts.indirect_complete);
    Ok(())
}

#[test]
fn algebraic_fallback_preserves_cdcl_and_gate_charges() -> Result<(), String> {
    let f = parse(
        "fn @nonlinear(%x: bv32) -> bv32 {
        entry:
            %square: bv32 = mul %x, %x
            %ok: bv1 = eq %square, 0x12345673:bv32
            br_if %ok, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
        }",
    )?;
    let run = seed(&engine(&f, 1_000_000)?)?;
    let alts = run.alternatives(&Coverage::default(), 0)?;
    let stats = alts.solver_stats;
    // Squares are never 3 mod 4; the 32-bit domain also excludes exhaustive search.
    assert_eq!(stats.unsat, 1, "{stats:?}");
    assert!(stats.linear_work > 0 && stats.cdcl_ticks > 0 && stats.gates > 0, "{stats:?}");
    assert_eq!(stats.ticks, stats.linear_work + stats.cdcl_ticks + 4 * stats.gates);
    assert!(stats.linear_last_fallback.is_some());
    let mut covered = Coverage::default();
    let mut opposite = run.execution().branches()[0];
    opposite.taken = true;
    covered.branches.insert(opposite);
    assert_eq!(run.alternatives(&covered, 0)?.solver_stats, SolverStats::default());
    Ok(())
}
