//! Inductive verification at loop cut points: valid invariants prove (with and without a
//! termination measure), weak or wrong ones fail with the obligation and a replayed
//! one-step witness, and annotations that leave a cycle uncut are rejected.
use ir_core::{
    ast::{Bits, Function, RegId, Width},
    text::parse,
};
use ir_sat::spec::{
    Certificate, Contract, CutValue, ExactLimits, InvariantFailure, LoopAnnotation, Measure, Obligation, Output,
    Predicate, Source, Split, StepReplay, Verdict, WordInit, exact, replay,
};

/// `a * b` by `b` additions of `a`: the loop at bb1 carries the count and the sum.
const MULTIPLY: &str = "fn @multiply(%a: bv32, %b: bv32) -> bv32 {
  entry:
    jump loop(%b, 0:bv32)
  loop(%n: bv32, %acc: bv32):
    %done: bv1 = eq %n, 0:bv32
    br_if %done, exit, body
  body:
    %next_acc: bv32 = add %acc, %a
    %next_n: bv32 = sub %n, 1:bv32
    jump loop(%next_n, %next_acc)
  exit:
    ret %acc
}";

const PRODUCT: &str = "fn @product(%a: bv32, %b: bv32) -> bv32 {
  entry:
    %p: bv32 = mul %a, %b
    ret %p
}";

/// acc = a * (b - n).
const INVARIANT: &str = "fn @inv(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 {
  entry:
    %done: bv32 = sub %b, %n
    %want: bv32 = mul %a, %done
    %ok: bv1 = eq %acc, %want
    ret %ok
}";

const COUNT: &str = "fn @count(%n: bv32) -> bv32 { entry: ret %n }";

fn contract(invariant: &str, variant: Option<&str>) -> Result<Contract, String> {
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    let full = WordInit::Full(Width::B32);
    Ok(Contract {
        registers: [(RegId(0), full.clone()), (RegId(1), full)].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        loops: vec![LoopAnnotation {
            header: 1,
            invariant: Predicate {
                function: parse(invariant)?,
                args: vec![CutValue::Entry(RegId(0)), CutValue::Entry(RegId(1)), CutValue::Param(0), CutValue::Param(1)],
            },
            extra: Vec::new(),
            variant: variant
                .map(|text| Ok::<_, String>(Measure { function: parse(text)?, args: vec![CutValue::Param(0)], signed: false }))
                .transpose()?,
            split: None,
        }],
        ..Contract::default()
    })
}

fn failure(verdict: Verdict) -> Box<InvariantFailure> {
    match verdict {
        Verdict::InvariantFailed(failure) => failure,
        other @ (Verdict::ProvedEquivalent { .. } | Verdict::ProvedPartial { .. } | Verdict::Counterexample(_) | Verdict::DifferentialPassed { .. }) => {
            panic!("expected an invariant failure, got {other:?}")
        }
    }
}

fn binary_and_spec() -> Result<(Function, Function), String> {
    Ok((parse(MULTIPLY)?, parse(PRODUCT)?))
}

#[test]
fn accumulator_loop_proves_with_a_measure_and_partially_without() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    let total = exact(&binary, &spec, &contract(INVARIANT, Some(COUNT))?, ExactLimits::default())?;
    let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = total else {
        panic!("expected an inductive proof, got {total:?}");
    };
    assert_eq!(proof.cuts, [1]);
    assert!(proof.termination);
    // Obligations that rewriting already refutes need no query; the cut point's do.
    assert!(proof.queries.iter().filter(|q| q.from == Some(1)).count() >= 2, "{proof:?}");
    let partial = exact(&binary, &spec, &contract(INVARIANT, None)?, ExactLimits::default())?;
    let Verdict::ProvedPartial { certificate: Certificate::Inductive(proof) } = partial else {
        panic!("expected a partial inductive proof, got {partial:?}");
    };
    assert!(!proof.termination);
    // A constant step (no symbolic products) proves with DRAT certificates for every
    // obligation query: the eager encoding has no lazy refinement to lean on.
    let binary = parse(&MULTIPLY.replace("add %acc, %a", "add %acc, 3:bv32"))?;
    let spec = parse(&PRODUCT.replace("mul %a, %b", "mul %b, 3:bv32"))?;
    let invariant = INVARIANT.replace("mul %a, %done", "mul %done, 3:bv32");
    let limits = ExactLimits { drat: true, ..ExactLimits::default() };
    let drat = exact(&binary, &spec, &contract(&invariant, Some(COUNT))?, limits)?;
    let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = drat else {
        panic!("expected a DRAT inductive proof, got {drat:?}");
    };
    assert!(!proof.queries.is_empty());
    assert!(proof.queries.iter().all(|q| matches!(q.certificate, Certificate::Drat(_))));
    Ok(())
}

/// A countdown returning zero, against a spec returning zero, under the invariant
/// `true`: rewriting folds every obligation, so the proof needs no query. Past the term
/// limit even that is no proof.
#[test]
fn folded_obligations_do_not_stand_past_the_term_limit() -> Result<(), String> {
    let binary = parse(&MULTIPLY.replace("ret %acc", "ret 0:bv32"))?;
    let spec = parse("fn @zero(%a: bv32, %b: bv32) -> bv32 { entry: ret 0:bv32 }")?;
    let always = "fn @always(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 { entry: ret 1:bv1 }";
    let contract = contract(always, None)?;
    let proved = exact(&binary, &spec, &contract, ExactLimits::default())?;
    let Verdict::ProvedPartial { certificate: Certificate::Inductive(proof) } = proved else {
        panic!("expected a partial inductive proof, got {proved:?}");
    };
    assert!(proof.queries.is_empty(), "{proof:?}");
    let error = exact(&binary, &spec, &contract, ExactLimits { max_terms: 1, ..ExactLimits::default() })
        .expect_err("no proof past the term limit");
    assert!(error.contains("term limit"), "{error}");
    Ok(())
}

#[test]
fn a_weak_invariant_fails_consecution_with_a_replayed_step() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    // True at the first two arrivals (acc = 0, acc = a) but not preserved.
    let weak = "fn @weak(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 {
      entry:
        %ok: bv1 = ule %acc, %a
        ret %ok
    }";
    let witness = failure(exact(&binary, &spec, &contract(weak, Some(COUNT))?, ExactLimits::default())?);
    assert!(matches!(witness.obligation, Obligation::Consecution | Obligation::Postcondition), "{witness:?}");
    let from = witness.from.as_ref().expect("a cut point start");
    assert_eq!(from.header, 1);
    match &witness.replay {
        StepReplay::Arrived { header: 1, invariant: false, .. } => assert_eq!(witness.obligation, Obligation::Consecution),
        StepReplay::Exited { binary, spec } => {
            assert_eq!(witness.obligation, Obligation::Postcondition);
            assert_ne!(binary, spec);
        }
        other @ (StepReplay::Arrived { .. }
        | StepReplay::Failed(_)
        | StepReplay::SpecFailed { .. }
        | StepReplay::UncutCycle { .. }
        | StepReplay::Start { .. }) => {
            panic!("unexpected replay {other:?}")
        }
    }
    Ok(())
}

#[test]
fn a_wrong_invariant_fails_initiation_from_a_real_input() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    // acc = a * (b - n) + 1 is false at the first arrival (acc = 0).
    let wrong = INVARIANT.replace("%ok: bv1 = eq %acc, %want", "%plus: bv32 = add %want, 1:bv32\n    %ok: bv1 = eq %acc, %plus");
    let witness = failure(exact(&binary, &spec, &contract(&wrong, Some(COUNT))?, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::Initiation);
    assert!(witness.from.is_none());
    assert!(matches!(witness.replay, StepReplay::Arrived { header: 1, invariant: false, .. }), "{witness:?}");
    Ok(())
}

#[test]
fn a_measure_that_does_not_decrease_fails_termination() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    // acc does not decrease along the loop.
    let wrong_measure = "fn @acc(%n: bv32) -> bv32 { entry: %m: bv32 = not %n\n ret %m }";
    let witness = failure(exact(&binary, &spec, &contract(INVARIANT, Some(wrong_measure))?, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::Termination);
    let StepReplay::Arrived { measure_before: Some(before), measure_after: Some(after), .. } = &witness.replay else {
        panic!("expected a replayed arrival with measures, got {:?}", witness.replay);
    };
    assert!(after.low_u64() >= before.low_u64(), "{before:?} -> {after:?}");
    Ok(())
}

/// A wrong binary fails consecution of the correct loop's invariant; that witness's
/// entry inputs mismatch from the entry, so the verdict is a real counterexample.
#[test]
fn a_wrong_binary_is_refuted_by_a_replayed_counterexample() -> Result<(), String> {
    let spec = parse(PRODUCT)?;
    // Adds a + 1 per step: the invariant of the correct loop is not preserved.
    let mutant = parse(&MULTIPLY.replace("%next_acc: bv32 = add %acc, %a", "%a1: bv32 = add %a, 1:bv32\n    %next_acc: bv32 = add %acc, %a1"))?;
    let contract = contract(INVARIANT, Some(COUNT))?;
    let Verdict::Counterexample(item) = exact(&mutant, &spec, &contract, ExactLimits::default())? else {
        return Err("the wrong binary is not refuted by a counterexample".into());
    };
    let (binary, spec_outputs) = replay(&mutant, &spec, &contract, &item.inputs, 4096)?;
    assert_ne!(binary, spec_outputs);
    assert_eq!((item.binary_outputs, item.spec_outputs), (binary, spec_outputs));
    Ok(())
}

#[test]
fn an_uncut_reachable_cycle_fails_with_its_edge() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    // Annotating only the exit block leaves the loop uncut: its back edge is reachable.
    let mut uncut = contract(INVARIANT, None)?;
    uncut.loops[0].header = 3;
    uncut.loops[0].invariant = Predicate { function: parse("fn @t() -> bv1 { entry: ret 1:bv1 }")?, args: Vec::new() };
    let witness = failure(exact(&binary, &spec, &uncut, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::UncutCycle);
    assert!(witness.from.is_none());
    assert!(matches!(witness.replay, StepReplay::UncutCycle { from: 2, to: 1 }), "{witness:?}");
    Ok(())
}

#[test]
fn split_cases_and_their_range_are_checked() -> Result<(), String> {
    let (binary, spec) = binary_and_spec()?;
    // n is unbounded here, so a split over 0..=3 must fail its range obligation.
    let mut split = contract(INVARIANT, Some(COUNT))?;
    split.loops[0].split = Some(Split::range(CutValue::Param(0), 0, 3)?);
    let witness = failure(exact(&binary, &spec, &split, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::SplitRange);
    assert!(matches!(witness.replay, StepReplay::Start { invariant: true }));
    // With b bounded by the contract, n stays in 0..=3 and every case proves.
    let mut bounded = split.clone();
    bounded.registers.insert(RegId(1), WordInit::range(Bits::from_u64(Width::B32, 0), Bits::from_u64(Width::B32, 3))?);
    let n_bounded = "fn @inv(%a: bv32, %b: bv32, %n: bv32, %acc: bv32) -> bv1 {
      entry:
        %done: bv32 = sub %b, %n
        %want: bv32 = mul %a, %done
        %ok: bv1 = eq %acc, %want
        %small: bv1 = ule %n, %b
        %both: bv1 = and %ok, %small
        ret %both
    }";
    bounded.loops[0].invariant.function = parse(n_bounded)?;
    let verdict = exact(&binary, &spec, &bounded, ExactLimits::default())?;
    let Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } = verdict else {
        panic!("expected an inductive proof, got {verdict:?}");
    };
    assert!(proof.queries.iter().any(|q| q.case == Some(3)), "{proof:?}");
    Ok(())
}

/// A contract over registers only (`registers`, no parameters), returning the guest's
/// and the spec's first results, with one annotation per `(header, invariant, args,
/// measure)`.
fn register_contract(
    registers: &[(u16, WordInit)],
    loops: &[(usize, &str, Vec<CutValue>, Option<&str>)],
) -> Result<Contract, String> {
    let loops = loops
        .iter()
        .map(|(header, invariant, args, measure)| {
            Ok::<_, String>(LoopAnnotation {
                header: *header,
                invariant: Predicate { function: parse(invariant)?, args: args.clone() },
                extra: Vec::new(),
                variant: measure
                    .map(|text| Ok::<_, String>(Measure { function: parse(text)?, args: Vec::new(), signed: false }))
                    .transpose()?,
                split: None,
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(Contract {
        registers: registers.iter().map(|(r, init)| (RegId(*r), init.clone())).collect(),
        outputs: vec![(Output::Return(0), Output::Return(0))],
        loops,
        ..Contract::default()
    })
}

const TRUE: &str = "fn @t() -> bv1 { entry: ret 1:bv1 }";
const ZERO: &str = "fn @z() -> bv8 { entry: ret 0:bv8 }";

/// Review regression: the state at a cut point merged the entry paths of every cut
/// point, dropping a value computed only on the way to this one (`%saved`, used after
/// the loop) when another cut point is reached without it.
#[test]
fn each_cut_point_keeps_the_values_of_its_own_entry_paths() -> Result<(), String> {
    let binary = parse(
        "fn @g(%c: bv8) -> bv8 {
          entry:
            %z: bv1 = eq %c, 0:bv8
            br_if %z, pre, other
          pre:
            %saved: bv8 = add %c, 5:bv8
            jump loop(3:bv8)
          loop(%n: bv8):
            %done: bv1 = eq %n, 0:bv8
            br_if %done, exit, body
          body:
            %m: bv8 = sub %n, 1:bv8
            jump loop(%m)
          exit:
            ret %saved
          other:
            ret 5:bv8
        }",
    )?;
    let spec = parse("fn @five(%c: bv8) -> bv8 { entry: ret 5:bv8 }")?;
    let count = "fn @count(%n: bv8) -> bv8 { entry: ret %n }";
    let zero_input = "fn @z(%c: bv8) -> bv1 { entry: %ok: bv1 = eq %c, 0:bv8\n ret %ok }";
    let mut contract = register_contract(
        &[],
        &[(2, zero_input, vec![CutValue::Entry(RegId(0))], None), (5, TRUE, Vec::new(), Some(ZERO))],
    )?;
    contract.registers.insert(RegId(0), WordInit::Full(Width::B8));
    contract.binary_args = vec![Source::Register(RegId(0))];
    contract.spec_args = vec![Source::Register(RegId(0))];
    contract.loops[0].variant = Some(Measure { function: parse(count)?, args: vec![CutValue::Param(0)], signed: false });
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(matches!(verdict, Verdict::ProvedEquivalent { .. }), "{verdict:?}");
    Ok(())
}

/// Review regression: an annotated entry block ran its body before any arrival was
/// recorded, so its invariant was never checked on the first visit.
#[test]
fn an_annotated_entry_block_checks_initiation() -> Result<(), String> {
    let binary = parse(
        "fn @g() -> bv8 {
          entry:
            %r: bv8 = read_reg[0, bv8]
            %one: bv1 = eq %r, 1:bv8
            br_if %one, done, set
          set:
            write_reg[0, bv8] 1:bv8
            jump entry
          done:
            ret 1:bv8
        }",
    )?;
    let spec = parse("fn @one() -> bv8 { entry: ret 1:bv8 }")?;
    let is_one = "fn @one(%r: bv8) -> bv1 { entry: %ok: bv1 = eq %r, 1:bv8\n ret %ok }";
    let contract = register_contract(
        &[(0, WordInit::Fixed(ir_core::ast::Bits::from_u64(Width::B8, 0)))],
        &[(0, is_one, vec![CutValue::Register(RegId(0))], None)],
    )?;
    let witness = failure(exact(&binary, &spec, &contract, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::Initiation);
    assert!(witness.from.is_none());
    Ok(())
}

/// Review regression: a cut point's fresh state held only the registers defined where
/// the entry reached the first cut point, so a register a cut point writes on the way
/// to the next one was undefined there.
#[test]
fn registers_written_between_cut_points_are_defined_at_the_next() -> Result<(), String> {
    let binary = parse(
        "fn @g() -> bv8 {
          entry:
            jump first
          first:
            write_reg[7, bv8] 7:bv8
            jump second
          second:
            %v: bv8 = read_reg[7, bv8]
            ret %v
        }",
    )?;
    let spec = parse("fn @seven() -> bv8 { entry: ret 7:bv8 }")?;
    let is_seven = "fn @seven(%r: bv8) -> bv1 { entry: %ok: bv1 = eq %r, 7:bv8\n ret %ok }";
    let contract =
        register_contract(&[], &[(1, TRUE, Vec::new(), None), (2, is_seven, vec![CutValue::Register(RegId(7))], None)])?;
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(matches!(verdict, Verdict::ProvedPartial { .. }), "{verdict:?}");
    Ok(())
}

/// Review regression: a split case wider than its value (a register the contract does
/// not declare) was truncated, so `[2]` on a one-bit value covered `0`.
#[test]
fn split_cases_wider_than_their_value_are_rejected() -> Result<(), String> {
    let binary = parse(
        "fn @g() -> bv8 {
          entry:
            write_reg[5, bv1] 0:bv1
            jump cut
          cut:
            ret 3:bv8
        }",
    )?;
    let spec = parse("fn @three() -> bv8 { entry: ret 3:bv8 }")?;
    let mut contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    contract.loops[0].split = Some(Split { value: CutValue::Register(RegId(5)), cases: vec![2] });
    let result = exact(&binary, &spec, &contract, ExactLimits::default());
    assert!(result.as_ref().is_err_and(|e| e.contains("split case")), "{result:?}");
    Ok(())
}

#[test]
fn unsupported_gba_encoding_is_not_a_reproduced_fault() -> Result<(), String> {
    let mut contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    contract.binary_bus = ir_sat::spec::Bus::Gba;
    let binary = |endian| parse(&format!("fn @g() -> bv8 {{
        entry: jump cut
        cut:
            write_mem[bv32, {endian}, align=4] 0x02000001:bv32, 0:bv32
            ret 0:bv8
    }}"));
    let spec = parse(ZERO)?;
    let error = exact(&binary("be")?, &spec, &contract, ExactLimits::default())
        .expect_err("unsupported bus encoding must not reproduce a witness");
    assert!(error.contains("unexpected replay error") && error.contains("unsupported GBA bus access"), "{error}");
    let witness = failure(exact(&binary("le")?, &spec, &contract, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::Fault);
    assert!(matches!(&witness.replay, StepReplay::Failed(why) if why.contains("alignment precondition")));
    Ok(())
}

#[test]
fn unconfigured_input_is_not_a_reproduced_fault() -> Result<(), String> {
    let binary = parse("fn @g() -> bv8 { entry: jump cut\n cut: %v:bv8 = read_input[1,bv8]\n ret %v }")?;
    let contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    let error = exact(&binary, &parse(ZERO)?, &contract, ExactLimits::default())
        .expect_err("unconfigured replay input must be inconclusive");
    assert!(error.contains("unexpected replay error") && error.contains("unconfigured input 1"), "{error}");
    Ok(())
}

/// Review regression: a witness whose spec faults in replay (a trap) was an error
/// instead of a postcondition failure.
#[test]
fn a_faulting_spec_fails_the_postcondition_with_its_replay() -> Result<(), String> {
    let binary = parse("fn @g() -> bv8 { entry:\n jump cut\n cut:\n ret 0:bv8 }")?;
    let spec = parse("fn @trap() -> bv8 { entry:\n trap_exit[7]\n }")?;
    let contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    let witness = failure(exact(&binary, &spec, &contract, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::Postcondition);
    assert!(matches!(&witness.replay, StepReplay::SpecFailed { .. }), "{witness:?}");
    Ok(())
}

#[test]
fn cut_keeps_the_entry_byte_outside_the_committed_write() -> Result<(), String> {
    use ir_sat::spec::{Byte, Region, RegionKind, MemoryWord};
    let mut c = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    c.regions.push(Region::absolute(0x1000, vec![Byte::ANY; 2], RegionKind::Ram)?);
    let unchanged = MemoryWord::absolute(0x1001, Width::B8, ir_core::ast::Endian::Little)?;
    c.spec_args.push(Source::Memory(unchanged));
    let spec = parse("fn @id(%v:bv8) -> bv8 { entry: ret %v }")?;
    let body = "fn @touch() -> bv8 { entry:
 jump cut
 cut:
 write_mem[bv8, le, align=1] 0x1000:bv64, 7:bv8
 %v:bv8 = read_mem[bv8, le, align=1] 0x1001:bv64
 ret %v }";
    assert!(matches!(exact(&parse(body)?, &spec, &c, ExactLimits::default())?, Verdict::ProvedPartial { .. }));
    let outside = parse(&body.replace("0x1000", "0x0fff"))?;
    assert!(matches!(exact(&outside, &spec, &c, ExactLimits::default())?, Verdict::InvariantFailed(_)));
    Ok(())
}

#[test]
fn cut_witness_replays_the_last_addressable_byte() -> Result<(), String> {
    use ir_sat::spec::{Byte, Region, RegionKind};
    let binary = parse("fn @last() -> bv8 { entry:\n jump cut\n cut:\n %x: bv8 = read_mem[bv8, le, align=1] 0xffffffffffffffff:bv64\n ret %x }")?;
    let spec = parse("fn @zero() -> bv8 { entry: ret 0:bv8 }")?;
    let mut contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    contract.regions.push(Region::absolute(u64::MAX, vec![Byte { value: 42, free: 0 }], RegionKind::ReadOnly).expect("valid region"));
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    let Verdict::Counterexample(witness) = verdict else { return Err(format!("expected refutation: {verdict:?}")); };
    assert_eq!(witness.binary_outputs.outputs[0].low_u64(), 42);
    Ok(())
}

/// Review regression: a register written on every feasible entry path (the other arm is
/// dead) but not on every syntactic one was dropped from the cut point's state.
#[test]
fn registers_defined_on_every_entry_arrival_stay_defined() -> Result<(), String> {
    let binary = parse(
        "fn @g() -> bv8 {
          entry:
            br_if 1:bv1, write, skip
          write:
            write_reg[7, bv8] 7:bv8
            jump cut
          skip:
            jump cut
          cut:
            %v: bv8 = read_reg[7, bv8]
            ret %v
        }",
    )?;
    let spec = parse("fn @seven() -> bv8 { entry: ret 7:bv8 }")?;
    let contract = register_contract(&[], &[(3, TRUE, Vec::new(), None)])?;
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(matches!(verdict, Verdict::ProvedPartial { .. }), "{verdict:?}");
    Ok(())
}

/// Review regression: a spec replay that ran out of blocks was taken for a spec fault
/// (a postcondition failure) instead of leaving the check inconclusive.
#[test]
fn a_spec_replay_out_of_blocks_is_inconclusive() -> Result<(), String> {
    let binary = parse("fn @g() -> bv8 { entry:\n jump cut\n cut:\n ret 0:bv8 }")?;
    let spec = parse("fn @s() -> bv8 { entry:\n jump a\n a:\n jump b\n b:\n ret 0:bv8 }")?;
    let contract = register_contract(&[], &[(1, TRUE, Vec::new(), None)])?;
    let result = exact(&binary, &spec, &contract, ExactLimits { max_blocks: 2, ..ExactLimits::default() });
    assert!(!matches!(result, Ok(Verdict::InvariantFailed(_))), "{result:?}");
    let proved = exact(&binary, &spec, &contract, ExactLimits { max_blocks: 3, ..ExactLimits::default() })?;
    assert!(matches!(proved, Verdict::ProvedPartial { .. }), "{proved:?}");
    Ok(())
}
