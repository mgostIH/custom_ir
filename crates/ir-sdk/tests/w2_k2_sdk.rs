//! Consumer-side refinement and transitivity, without a kernel or solver import.
use ir_sdk::verify::script::*;
use std::num::NonZeroU16;

#[test]
fn lifted_near_return_requires_the_original_token_and_exact_stack_pop()
-> Result<(), Box<dyn std::error::Error>> {
    let mut raw = RawExprArena::new();
    let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
    let snapshot = raw.declare(
        "stack",
        RawSort::Array {
            index: width(64)?.try_into()?,
            value: width(8)?,
        },
    );
    let sp = raw.declare("entry RSP", RawSort::bv(64)?);
    let stack = raw.bv(BvVal::from_u64(0x3008, 64));
    let mut requested = raw.apply(RawOp::Eq, &[sp.expr(), stack])?;
    // The same canonical continuation occupies both stack slots, so a
    // one-slot skip is distinguishable by SP even with the correct target.
    for i in 0..16 {
        let address = raw.bv(BvVal::from_u64(0x3008 + i, 64));
        let byte = raw.apply(RawOp::Select, &[snapshot.expr(), address])?;
        let token = raw.bv(BvVal::from_u64(if i % 8 == 0 { 7 } else { 0 }, 8));
        let same = raw.apply(RawOp::Eq, &[byte, token])?;
        requested = raw.apply(RawOp::And, &[requested, same])?;
    }
    let zero = raw.bv(BvVal::zero(64));
    let input = StreamInput {
        snapshot,
        base: zero,
        length: zero,
        element_width: 8,
    };
    let result = raw.bv(BvVal::from_u64(7, 64));
    let state = raw.declare("state", RawSort::bv(64)?);
    let byte = raw.declare("byte", RawSort::bv(8)?);
    let monitor = StreamMonitor {
        reference: StreamSpec::new(&raw, input, result, state, byte, state.expr(), state.expr())?,
        domain: StreamDomain {
            bindings: MachineBindings::from([
                (MachineSlot::Ram, snapshot),
                (MachineSlot::Register(X86Reg::RSP.id()), sp),
            ]),
            requested,
        },
        observation: ObservationPolicy::Register(X86Reg::RAX.id()),
        points: Vec::new(),
    };
    let prove = |tail: &[u8]| -> Result<_, Box<dyn std::error::Error>> {
        let mut bytes = vec![0xb8, 7, 0, 0, 0]; // mov eax, 7
        bytes.extend_from_slice(tail);
        let body = Body::x86_bytes(MachineKind::X86SysVElf64, 0x1000, &bytes, 0x1000, 8)?;
        let mut s = Solver::new();
        let mut plan = ProofPlan::new(&mut s, &body)?;
        plan.sysv_layout(&mut s, 0, &[])?;
        let sp = plan.entry().reg(X86Reg::RSP.id())?;
        let len = s.bv_u64(16, 64);
        let slots = plan.slice(&mut s, sp, len)?;
        plan.reads(slots);
        let mut attempt = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
        Ok(plan.check_refinement_with_budget(&mut s, &raw, monitor.clone(), 32, &mut attempt))
    };
    let returned = prove(&[0xc3])??;
    assert!(returned.summary().exit().transfer().is_some());
    // jmp rax reaches the exact same numeric token but is not a return.
    assert!(matches!(
        prove(&[0xff, 0xe0])?,
        Err(CheckError::Kernel(Error::AbiMismatch))
    ));
    // lea rsp,[rsp+8]; ret skips one slot before the ordinary near RET.
    assert!(matches!(
        prove(&[0x48, 0x8d, 0x64, 0x24, 8, 0xc3])?,
        Err(CheckError::Kernel(Error::Diagnostic(d))) if d.clause == "stream stack return"
    ));
    Ok(())
}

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
        callees: Default::default(),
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
