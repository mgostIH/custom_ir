//! Consumer-side refinement and transitivity, without a kernel or solver import.
use ir_sdk::verify::script::*;
use std::num::NonZeroU16;

#[test]
fn checked_lemma_and_stream_composition_on_independent_bodies()
-> Result<(), Box<dyn std::error::Error>> {
    let body = |pc, expr: &str| {
        Body::parse(
            MachineKind::X86SysVElf64,
            Address {
                context: ContextId(0),
                pc,
            },
            &format!(
                "fn @add(%0:bv8) -> bv8 {{
            entry:
             %1:bv8 = read_mem[bv8, le, align=1] 4096:bv64
             %2:bv8 = add {expr}
             ret %2
        }}"
            ),
        )
    };
    let a = body(16, "%0, %1")?;
    let b = body(32, "%1, %0")?;
    let mut raw = RawExprArena::new();
    let mut s = Solver::new();
    let sort = RawSort::bv(8)?;
    let state = raw.declare("state", sort);
    let byte = raw.declare("byte", sort);
    let step = raw.apply(RawOp::Add, &[state.expr(), byte.expr()])?;
    let swapped = raw.apply(RawOp::Add, &[byte.expr(), state.expr()])?;
    let lemma = s.prove_lemma(
        &raw,
        LemmaStatement {
            parameters: Box::new([
                TypedParameter {
                    declaration: state,
                    sort,
                },
                TypedParameter {
                    declaration: byte,
                    sort,
                },
            ]),
            premises: Box::default(),
            lhs: step,
            rhs: swapped,
        },
        &[],
    )?;
    let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
    let snapshot = raw.declare(
        "original",
        RawSort::Array {
            index: width(64)?.try_into()?,
            value: width(8)?,
        },
    );
    let base = raw.bv(BvVal::from_u64(4096, 64));
    let length = raw.bv(BvVal::from_u64(1, 64));
    let seed = raw.declare("seed", sort);
    let input = StreamInput {
        snapshot,
        base,
        length,
        element_width: 8,
    };
    let read = raw.apply(RawOp::Select, &[snapshot.expr(), base])?;
    let application = s.instantiate_lemma(
        &mut raw,
        &lemma,
        &[(state, seed.expr()), (byte, read)],
        &[],
        Direction::Forward,
    )?;
    let reference = StreamSpec::new(&raw, input, seed.expr(), state, byte, step, state.expr())?;
    let domain = StreamDomain {
        bindings: MachineBindings::from([
            (MachineSlot::Ram, snapshot),
            (MachineSlot::Value(ValueId(0)), seed),
        ]),
        requested: raw.boolean(true),
    };
    let monitor = StreamMonitor {
        reference: reference.clone(),
        domain: domain.clone(),
        observation: ObservationPolicy::Return,
        points: vec![StreamPoint {
            block: BlockId(0),
            bindings: MachineBindings::new(),
            cursor: raw.bv(BvVal::zero(64)),
            state: seed.expr(),
            consume: Some(Consume::new([read])?),
        }],
    };
    let mut prove = |body: &Body| -> Result<CheckedRefinement, Box<dyn std::error::Error>> {
        let mut plan = ProofPlan::new(&mut s, body)?;
        let at = s.bv_u64(4096, 64);
        let n = s.bv_u64(1, 64);
        let span = plan.slice(&mut s, at, n)?;
        plan.reads(span).use_lemma(
            &mut s,
            &raw,
            BlockId(0),
            "commute",
            &application,
            &domain.bindings,
        )?;
        Ok(plan.check_refinement(&mut s, &raw, monitor.clone(), 1)?)
    };
    let left = prove(&a)?;
    let right = prove(&b)?;
    let request = EquivalenceProblem {
        left: a.subject_key(),
        right: b.subject_key(),
        reference,
        domain,
        observation: ObservationPolicy::Return,
        assumptions: left.summary().assumptions().clone(),
        termination: TerminationRequirement::Total,
    };
    let proof = compose_refinements(&left, &right, &request)?;
    assert_eq!(proof.request().right.entry().pc, 32);
    let different = EquivalenceProblem {
        right: a.subject_key(),
        ..request
    };
    assert_eq!(
        compose_refinements(&left, &right, &different).expect_err("wrong right body"),
        CompositionError::Subject
    );
    Ok(())
}
