//! Inductive verification at loop cut points: valid invariants prove (with and without a
//! termination measure), weak or wrong ones fail with the obligation and a replayed
//! one-step witness, and annotations that leave a cycle uncut are rejected.
use ir_core::{
    ast::{Function, RegId, Width},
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
    let full = WordInit::Range { width: Width::B32, lo: 0, hi: u64::from(u32::MAX) };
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
        other @ (StepReplay::Arrived { .. } | StepReplay::Failed(_) | StepReplay::UncutCycle { .. } | StepReplay::Start { .. }) => {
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
    split.loops[0].split = Some(Split::range(CutValue::Param(0), 0, 3));
    let witness = failure(exact(&binary, &spec, &split, ExactLimits::default())?);
    assert_eq!(witness.obligation, Obligation::SplitRange);
    assert!(matches!(witness.replay, StepReplay::Start { invariant: true }));
    // With b bounded by the contract, n stays in 0..=3 and every case proves.
    let mut bounded = split.clone();
    bounded.registers.insert(RegId(1), WordInit::Range { width: Width::B32, lo: 0, hi: 3 });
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
