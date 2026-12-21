//! Houdini synthesis: invariants found without a hand-written clause prove an
//! accumulator loop (with a synthesized measure) and a loop that saves and restores
//! registers around a counter; a wrong user clause stays the verdict.
use ir_core::{
    ast::{Bits, RegId, Width},
    text::parse,
};
use ir_sat::spec::{
    Certificate, Contract, CutValue, ExactLimits, HoudiniOptions, LoopAnnotation, Measure, Obligation, Output, Predicate,
    Source, Verdict, WordInit, synthesize,
};

/// `2 * n` by `n` additions of 2: the loop at bb1 carries the count and the sum.
const DOUBLE: &str = "fn @double(%n: bv32) -> bv32 {
  entry:
    jump loop(0:bv32, 0:bv32)
  loop(%i: bv32, %acc: bv32):
    %done: bv1 = eq %i, %n
    br_if %done, exit, body
  body:
    %next_acc: bv32 = add %acc, 2:bv32
    %next_i: bv32 = add %i, 1:bv32
    jump loop(%next_i, %next_acc)
  exit:
    ret %acc
}";

const TWICE: &str = "fn @twice(%n: bv32) -> bv32 {
  entry:
    %d: bv32 = add %n, %n
    ret %d
}";

fn range(hi: u64) -> WordInit {
    WordInit::range(Bits::from_u64(Width::B32, 0), Bits::from_u64(Width::B32, hi)).expect("valid range")
}

fn proof(verdict: &Verdict) -> (bool, usize) {
    match verdict {
        Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } => (true, proof.queries.len()),
        Verdict::ProvedPartial { certificate: Certificate::Inductive(proof) } => (false, proof.queries.len()),
        other @ (Verdict::ProvedEquivalent { .. }
        | Verdict::ProvedPartial { .. }
        | Verdict::InvariantFailed(_)
        | Verdict::Counterexample(_)
        | Verdict::DifferentialPassed { .. }) => panic!("expected an inductive proof, got {other:?}"),
    }
}

#[test]
fn an_accumulator_loop_proves_with_no_hand_written_invariant() -> Result<(), String> {
    let (binary, spec) = (parse(DOUBLE)?, parse(TWICE)?);
    let args = vec![Source::Register(RegId(0))];
    let contract = Contract {
        registers: [(RegId(0), range(1000))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    let found = synthesize(&binary, &spec, &contract, ExactLimits::default(), HoudiniOptions::default())?;
    let (terminates, _) = proof(&found.verdict);
    assert!(terminates, "a synthesized measure proves termination: {:?}", found.stats);
    let clauses = &found.clauses[&1];
    // The loop's relation: the sum is the count added to itself.
    assert!(clauses.iter().any(|c| c == "p1 == p0 + p0"), "{clauses:?}");
    assert!(clauses.iter().any(|c| c == "p0 <=u r0@entry"), "{clauses:?}");
    assert!(found.stats.after_runs < found.stats.generated, "{:?}", found.stats);
    assert!(found.stats.visit_limited_runs > 0, "the upper endpoint exceeds max_visits");
    assert_eq!(found.stats.block_limited_runs, 0);
    assert_eq!(found.loops[0].header, 1);
    assert!(found.loops[0].variant.is_some());
    Ok(())
}

#[test]
fn sampling_skips_underflow_and_conjoins_relative_alias_masks() -> Result<(), String> {
    use ir_sat::spec::{Base, Byte, ByteSpan, Region, RegionKind};
    let span = ByteSpan { base: Base::EntryReg(RegId(1)), displacement: -1, len: std::num::NonZeroU64::MIN };
    let alias = |value, free| Region { span, bytes: vec![Byte { value, free }], kind: RegionKind::Ram };
    let c = Contract {
        registers: [(RegId(0), range(8)), (RegId(1), WordInit::Full(Width::B32))].into(),
        regions: vec![alias(0xa0, 0x0f), alias(5, 0xf0)],
        binary_args: vec![Source::Register(RegId(0))], spec_args: vec![Source::Register(RegId(0))],
        outputs: vec![(Output::Return(0), Output::Return(0))], ..Default::default()
    };
    let found = synthesize(&parse(DOUBLE)?, &parse(TWICE)?, &c, Default::default(), Default::default())?;
    assert!(found.stats.cut_states > 0);
    assert!(proof(&found.verdict).0);
    Ok(())
}

#[test]
fn failed_exit_recovers_a_modular_slope_from_consecutive_visits() -> Result<(), String> {
    let binary = parse(&DOUBLE.replace("2:bv32", "5:bv32").replace("bv32", "bv8"))?;
    let spec = parse("fn @scale(%n: bv8) -> bv8 {
      entry:
        %d: bv8 = mul %n, 5:bv8
        ret %d
    }")?;
    let args = vec![Source::Register(RegId(0))];
    let contract = Contract {
        registers: [(RegId(0), WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B8, 60))?)].into(),
        binary_args: args.clone(), spec_args: args, outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    let result = synthesize(&binary, &spec, &contract, ExactLimits::default(), HoudiniOptions::default())?;
    assert!(proof(&result.verdict).0);
    assert!(result.clauses[&1].iter().any(|c| c.contains("5 * p0")), "{:?}", result.clauses);
    Ok(())
}

#[test]
fn exit_refinement_pairs_header_visits_across_a_second_cut() -> Result<(), String> {
    check_interleaved(false)
}

#[test]
fn exit_refinement_proves_mutually_dependent_header_and_body_slopes() -> Result<(), String> {
    check_interleaved(true)
}

fn check_interleaved(carry: bool) -> Result<(), String> {
    let source = "fn @scale(%n: bv8) -> bv8 {
        entry: jump header(0:bv8, 0:bv8)
        header(%i: bv8, %acc: bv8):
          %done: bv1 = eq %i, %n
          br_if %done, exit, body(%i)
        body(%j: bv8):
          %next: bv8 = add %j, 1:bv8
          %sum: bv8 = mul %next, 5:bv8
          jump header(%next, %sum)
        exit: ret %acc
    }";
    let binary = if carry {
        parse(&source.replace("body(%i)", "body(%i, %acc)")
            .replace("body(%j: bv8)", "body(%j: bv8, %prior: bv8)")
            .replace("mul %next, 5:bv8", "add %prior, 5:bv8"))?
    } else { parse(source)? };
    let spec = parse("fn @scale(%n: bv8) -> bv8 {
        entry:
          %d: bv8 = mul %n, 5:bv8
          ret %d
    }")?;
    let truth = parse("fn @true() -> bv1 { entry: ret 1:bv1\n}")?;
    // Both cuts see the same counter. Distinguish the two phases for the
    // strict termination obligation, leaving their invariants unconstrained.
    let rank = |base| parse(&format!("fn @rank(%i: bv8) -> bv16 {{
        entry:
          %x: bv16 = zext[bv16] %i
          %twice: bv16 = add %x, %x
          %m: bv16 = sub {base}:bv16, %twice
          ret %m
    }}"));
    let args = vec![Source::Register(RegId(0))];
    let contract = Contract {
        registers: [(RegId(0), WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B8, 60))?)].into(),
        binary_args: args.clone(), spec_args: args, outputs: vec![(Output::Return(0), Output::Return(0))],
        loops: [(1, rank(512)?), (2, rank(511)?)].map(|(header, function)| LoopAnnotation {
            header, invariant: Predicate { function: truth.clone(), args: vec![] },
            extra: vec![], variant: Some(Measure { function, args: vec![CutValue::Param(0)], signed: false }), split: None,
        }).into(),
        ..Contract::default()
    };
    let result = synthesize(&binary, &spec, &contract, ExactLimits::default(), HoudiniOptions::default())?;
    assert!(proof(&result.verdict).0);
    assert!(result.clauses[&1].iter().any(|c| c.contains("5 * p0")), "{:?}", result.clauses);
    if carry {
        assert!(result.clauses[&2].iter().any(|c| c.contains("5 * p0")), "{:?}", result.clauses);
    }
    Ok(())
}

/// Saves r4 in r12 and the frame below sp before a loop that clobbers and restores
/// r4 each iteration, then pops the frame: only the preserved registers are observed.
const FRAME: &str = "fn @frame() -> () {
  entry:
    %sp: bv32 = read_reg[13, bv32]
    %low: bv32 = sub %sp, 8:bv32
    write_reg[13, bv32] %low
    %saved: bv32 = read_reg[4, bv32]
    write_reg[12, bv32] %saved
    jump loop
  loop:
    %count: bv32 = read_reg[0, bv32]
    %zero: bv1 = eq %count, 0:bv32
    br_if %zero, exit, body
  body:
    %old: bv32 = read_reg[4, bv32]
    %scratch: bv32 = add %old, 3:bv32
    write_reg[4, bv32] %scratch
    %acc: bv32 = read_reg[1, bv32]
    %sum: bv32 = add %acc, %scratch
    write_reg[1, bv32] %sum
    %back: bv32 = read_reg[12, bv32]
    write_reg[4, bv32] %back
    %less: bv32 = sub %count, 1:bv32
    write_reg[0, bv32] %less
    jump loop
  exit:
    %top: bv32 = read_reg[13, bv32]
    %high: bv32 = add %top, 8:bv32
    write_reg[13, bv32] %high
    ret
}";

const NOTHING: &str = "fn @nothing() -> () {\n  entry:\n    ret\n}";

fn frame_contract() -> Contract {
    Contract {
        registers: [
            (RegId(0), range(6)), (RegId(1), range(u64::from(u32::MAX))), (RegId(4), range(u64::from(u32::MAX))),
            (RegId(12), range(u64::from(u32::MAX))), (RegId(13), range(0x0300_7fff)),
        ].into(),
        preserved: vec![RegId(4), RegId(13)],
        ..Contract::default()
    }
}

#[test]
fn a_framing_loop_proves_with_no_hand_written_invariant() -> Result<(), String> {
    let (binary, spec) = (parse(FRAME)?, parse(NOTHING)?);
    let found = synthesize(&binary, &spec, &frame_contract(), ExactLimits::default(), HoudiniOptions::default())?;
    let (terminates, _) = proof(&found.verdict);
    assert!(terminates, "{:?}", found.stats);
    // r4 and sp are fresh at the cut point; their framing is synthesized.
    let header = found.loops[0].header;
    let clauses = &found.clauses[&header];
    for framing in ["r4 == r4@entry", "r13 == r13@entry - 0x8", "r12 == r4@entry"] {
        assert!(clauses.iter().any(|c| c == framing), "missing {framing}: {clauses:?}");
    }
    Ok(())
}

#[test]
fn a_wrong_user_clause_is_never_dropped() -> Result<(), String> {
    let (binary, spec) = (parse(FRAME)?, parse(NOTHING)?);
    let mut contract = frame_contract();
    // r0 never falls below its entry value: false after the first iteration.
    let wrong = "fn @wrong(%count: bv32, %entry: bv32) -> bv1 {\n  entry:\n    %ok: bv1 = ule %entry, %count\n    ret %ok\n}";
    contract.loops.push(LoopAnnotation {
        header: 1,
        invariant: Predicate { function: parse(wrong)?, args: vec![CutValue::Register(RegId(0)), CutValue::Entry(RegId(0))] },
        extra: Vec::new(),
        variant: None,
        split: None,
    });
    let found = synthesize(&binary, &spec, &contract, ExactLimits::default(), HoudiniOptions::default())?;
    assert!(matches!(found.verdict, Verdict::InvariantFailed(_)), "{:?}", found.verdict);
    Ok(())
}

/// Counts `n` down to zero, then counts up to `n` while copying the count.
const TWO_LOOPS: &str = "fn @two(%n: bv32) -> bv32 {
  entry:
    jump first(%n)
  first(%i: bv32):
    %done: bv1 = eq %i, 0:bv32
    br_if %done, middle, down
  down:
    %less: bv32 = sub %i, 1:bv32
    jump first(%less)
  middle:
    jump second(0:bv32, 0:bv32)
  second(%j: bv32, %acc: bv32):
    %end: bv1 = eq %j, %n
    br_if %end, exit, step
  step:
    %next: bv32 = add %j, 1:bv32
    %sum: bv32 = add %acc, 1:bv32
    jump second(%next, %sum)
  exit:
    ret %acc
}";

const SAME: &str = "fn @same(%n: bv32) -> bv32 {\n  entry:\n    ret %n\n}";

/// Review regression: a user measure that does not decrease stays the verdict even
/// when another cut point gets a synthesized measure (the user's was replaced); and a
/// zero round budget never runs a check.
#[test]
fn a_user_measure_is_never_replaced_and_zero_rounds_check_nothing() -> Result<(), String> {
    let (binary, spec) = (parse(TWO_LOOPS)?, parse(SAME)?);
    let args = vec![Source::Register(RegId(0))];
    let truth = || parse("fn @true() -> bv1 {\n  entry:\n    ret 1:bv1\n}");
    let mut contract = Contract {
        registers: [(RegId(0), range(100))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    let constant = parse("fn @still() -> bv32 {\n  entry:\n    ret 0:bv32\n}")?;
    contract.loops = vec![
        LoopAnnotation {
            header: 1,
            invariant: Predicate { function: truth()?, args: Vec::new() },
            extra: Vec::new(),
            variant: Some(Measure { function: constant.clone(), args: Vec::new(), signed: false }),
            split: None,
        },
        LoopAnnotation { header: 4, invariant: Predicate { function: truth()?, args: Vec::new() }, extra: Vec::new(), variant: None, split: None },
    ];
    let found = synthesize(&binary, &spec, &contract, ExactLimits::default(), HoudiniOptions::default())?;
    let Verdict::InvariantFailed(failure) = &found.verdict else { panic!("expected the user measure to fail: {:?}", found.verdict) };
    assert_eq!(failure.obligation, Obligation::Termination);
    assert_eq!(found.loops[0].variant.as_ref().map(|m| &m.function), Some(&constant));
    assert!(found.loops[1].variant.is_some(), "the open cut point gets a synthesized measure");
    let zero = HoudiniOptions { max_rounds: 0, ..HoudiniOptions::default() };
    assert!(synthesize(&binary, &spec, &contract, ExactLimits::default(), zero).is_err());
    Ok(())
}

