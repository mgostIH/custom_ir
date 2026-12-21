//! Nonsemantic elimination telemetry and `force_original` baseline tests (Phase 56.1).
use ir_core::{
    ast::{Bits, RegId, Width},
    text::parse,
};
use ir_sat::spec::{
    Byte, Contract, EliminationTelemetry, ExactLimits, Output, Region, RegionKind, Source, Verdict,
    WordInit, exact_with_telemetry,
};

#[test]
fn telemetry_records_stores_terms_and_counterexample_or_abort() -> Result<(), String> {
    let bin = parse(
        "fn @b() -> () {
            entry:
                %0: bv32 = read_reg[0, bv32]
                write_mem[bv32, le, align=4] 0x2000:bv64, %0
                write_reg[0, bv32] %0
                ret
        }",
    )?;
    let spec = parse(
        "fn @s(%x: bv32) -> bv32 {
            entry:
                write_mem[bv32, le, align=4] 0x2000:bv64, %x
                ret %x
        }",
    )?;
    let contract = Contract {
        registers: [(RegId(0), WordInit::range(Bits::from_u64(Width::B32, 0), Bits::from_u64(Width::B32, 0xff))?)]
            .into_iter()
            .collect(),
        regions: vec![Region {
            base: 0x2000,
            bytes: vec![Byte::ANY; 4],
            kind: RegionKind::Ram,
        }],
        spec_args: vec![Source::Register(RegId(0))],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Contract::default()
    };

    let mut telemetry = EliminationTelemetry::default();
    let verdict = exact_with_telemetry(
        &bin,
        &spec,
        &contract,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut telemetry),
    )?;
    assert!(matches!(verdict, Verdict::ProvedEquivalent { .. }));
    assert!(telemetry.terms_created > 0);
    assert_eq!(telemetry.array_stores, 8);
    assert_eq!(telemetry.physical_store_bytes, 8);
    assert_eq!(telemetry.eliminated_callee_activations, 0);

    // DRAT mode captures CNF clauses & ticks from the fresh proof solver.
    let mut drat_t = EliminationTelemetry::default();
    let drat_v = exact_with_telemetry(
        &bin,
        &spec,
        &contract,
        ExactLimits { drat: true, ..ExactLimits::default() },
        &mut Vec::new(),
        Some(&mut drat_t),
    )?;
    assert!(matches!(drat_v, Verdict::ProvedEquivalent { .. }));
    assert!(drat_t.clauses > 0, "expected DRAT clause count");

    // Wrong spec still populates telemetry.
    let bad_spec = parse("fn @bad(%x: bv32) -> bv32 { entry: %y: bv32 = add %x, 1:bv32\n ret %y }")?;
    let mut bad_t = EliminationTelemetry::default();
    let bad_v = exact_with_telemetry(
        &bin,
        &bad_spec,
        &contract,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut bad_t),
    )?;
    assert!(matches!(bad_v, Verdict::Counterexample(_)));
    assert!(bad_t.terms_created > 0);

    // Force-original yields identical verdict and 0 eliminated activations.
    let mut forced_t = EliminationTelemetry::default();
    let forced_v = exact_with_telemetry(
        &bin,
        &spec,
        &contract,
        ExactLimits {
            force_original: true,
            ..ExactLimits::default()
        },
        &mut Vec::new(),
        Some(&mut forced_t),
    )?;
    assert!(matches!(forced_v, Verdict::ProvedEquivalent { .. }));
    assert_eq!(forced_t.eliminated_callee_activations, 0);
    assert_eq!(forced_t.projected_callee_activations, 0);
    Ok(())
}

#[test]
fn telemetry_records_force_original_refusal_on_direct_call_without_plan() -> Result<(), String> {
    let bin = parse(
        "fn @caller() -> () {
            entry:
                %0: bv32 = read_reg[0, bv32]
                call 0:bv32, 0x1000:bv64, done
            done:
                write_reg[0, bv32] %0
                ret
        }",
    )?;
    let spec = parse("fn @s(%x: bv32) -> bv32 { entry: ret %x }")?;
    let contract = Contract {
        registers: [(RegId(0), WordInit::Fixed(Bits::from_u64(Width::B32, 7)))]
            .into_iter()
            .collect(),
        spec_args: vec![Source::Register(RegId(0))],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Contract::default()
    };
    let mut telemetry = EliminationTelemetry::default();
    let result = exact_with_telemetry(
        &bin,
        &spec,
        &contract,
        ExactLimits {
            force_original: true,
            ..ExactLimits::default()
        },
        &mut Vec::new(),
        Some(&mut telemetry),
    );
    assert!(result.is_err(), "unbound direct call should fail");
    assert_eq!(telemetry.eliminated_callee_activations, 0);
    assert_eq!(telemetry.original_callee_activations, 0);
    assert_eq!(telemetry.elimination_refusals.get("no_plan").copied(), Some(1));
    assert!(telemetry.terms_created > 0);
    Ok(())
}
