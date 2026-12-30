//! Conformance fixtures for the pre-rewrite statement, scope and replay boundaries.
use arch_common::{Lifter, MachineTarget};
use ir_core::{
    ast::{Bits, BlockId, ContextId as Mode, RegId, ValueId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_sat::{
    proof::*,
    receipt::{self as r, wire},
    spec,
};
use std::{num::NonZeroU16, sync::atomic::Ordering};

type Test = Result<(), Box<dyn std::error::Error>>;

fn at(pc: u64) -> Address {
    Address {
        context: Mode(0),
        pc,
    }
}
fn ir(pc: u64, source: &str) -> Result<r::Program, String> {
    r::Program::supplied(
        at(pc),
        r::MachineKind::X86SysVElf64,
        MachineTarget::X86_SYSV.abi(),
        parse(source)?,
    )
}
fn domain() -> wire::Domain {
    wire::Domain {
        registers: vec![wire::RegisterDomain {
            reg: RegId(0),
            width: Width::B8,
            init: wire::RegisterInit::Full,
        }],
        regions: vec![],
        gba: false,
        target: None,
        requires: None,
    }
}
fn observation(d: &wire::Domain) -> r::Observation {
    r::Observation {
        registers: Box::new([RegId(0)]),
        returned: Box::new([Width::B8]),
        words: Box::default(),
        exits: r::ExitObservation::AllFinite,
        host: r::HostContract {
            address: r::AddressRule::Flat64,
            immutable_write: r::ImmutableWrite::FaultWholeAccess,
            fault: r::FaultPolicy::ObservableFirstAccess,
            stack: r::StackPolicy::Flat,
            events: r::EventPolicy::OrderedHost,
            memory: r::MemoryObservation::PublicAtEventsAndFinal,
            mapping: d.key(),
            policy_version: r::VERSION.memory,
        },
    }
}
fn budget() -> AttemptBudget {
    AttemptBudget::new(Work::UNLIMITED, u64::MAX)
}

const ID: &str = "fn @id(%x:bv8) -> bv8 { entry: ret %x }";

#[test]
fn problem_identity_binds_every_requested_dimension() -> Test {
    let mut d = domain();
    d.regions.push(wire::Region {
        span: r::ByteSpan::absolute(10, 1)?,
        kind: wire::RegionKind::ReadOnly,
        bytes: vec![(3, 0)],
    });
    let mut o = observation(&d);
    let key = ProblemKey {
        subjects: Box::new([SubjectKey::new(&ir(4, ID)?)]),
        input_relation: ContractKey::new(&d, Box::default()),
        environment: EnvironmentKey {
            host: o.host.id(),
            premises: Default::default(),
        },
        observation: ObservationKey {
            projection: o.id(),
            predicate: Box::default(),
        },
        termination: TerminationRequirement::Total,
        semantics: SemanticsProfile {
            versions: r::VERSION,
            choices: UndefinedChoices::Reject,
        },
    };
    assert_eq!(
        ScopedEvidence::Candidate(&key).grade(),
        EvidenceGrade::Candidate
    );
    let bytes = key.canonical_bytes();
    let changed = |k: ProblemKey| {
        assert_ne!(k, key);
        assert_ne!(k.canonical_bytes(), bytes);
    };
    for body in [
        ir(4, "fn @id(%x:bv8) -> bv8 { entry: ret 1:bv8 }")?,
        ir(8, ID)?,
    ] {
        changed(ProblemKey {
            subjects: Box::new([SubjectKey::new(&body)]),
            ..key.clone()
        });
    }
    let mut same = key.clone();
    same.subjects[0] = SubjectKey::new(&ir(4, ID)?);
    assert_eq!(same.canonical_bytes(), bytes);

    struct Redirected;
    impl Lifter for Redirected {
        fn register(&self, id: RegId) -> Option<arch_common::RegDesc> {
            arch_gba::Gba.register(id)
        }
        fn lift(&self, w: arch_common::Window<'_>) -> Result<arch_common::Lifted, String> {
            let mut lifted = arch_gba::Gba.lift(w)?;
            let arch_common::Transfer::DirectCall(call) = &mut lifted.exits.transfer else {
                return Err("expected ARM BL".into());
            };
            call.original_target = Some(at(0x0800_1000));
            Ok(lifted)
        }
    }
    let entry = at(0x0800_0000);
    let bl = 0xeb00_0000_u32.to_le_bytes();
    let direct = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        entry.pc,
        &bl,
        entry,
    )?;
    let redirected = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &Redirected,
        entry.pc,
        &bl,
        entry,
    )?;
    assert_eq!(direct.origin(), redirected.origin());
    assert_eq!(
        direct.original().function(),
        redirected.original().function()
    );
    let mut lifted = key.clone();
    lifted.subjects[0] = SubjectKey::new(&direct);
    let mut thunk = lifted.clone();
    thunk.subjects[0] = SubjectKey::new(&redirected);
    assert_ne!(lifted.subjects[0], thunk.subjects[0]);
    assert_ne!(lifted.canonical_bytes(), thunk.canonical_bytes());

    let narrow = direct.clone().restrict_code([(entry, entry.pc + 4)])?;
    let broad = [(entry, entry.pc + 8)];
    let once = direct.clone().restrict_code(broad)?;
    let twice = narrow.clone().restrict_code(broad)?;
    for (original, alien) in [(&direct, &redirected), (&direct, &narrow), (&once, &twice)] {
        let source = SourceId::new(original, 1);
        let other = SourceId::new(alien, 1);
        assert_eq!(source.original, other.original);
        assert_eq!(source.image, other.image);
        assert_ne!(source, other);
        let mut arena = RawArena::new(&[None])?;
        let yes = arena.boolean(true);
        let plan = RawProcedurePlan::new(
            RawObligationPlan::new(source, arena),
            Box::default(),
            yes,
            yes,
            Box::default(),
        )?;
        let mut solver = Solver::new();
        let same = Procedure::new(&mut solver, original)?;
        let different = Procedure::new(&mut solver, alien)?;
        plan.lower(&mut solver, &same)?;
        assert!(matches!(
            plan.lower(&mut solver, &different),
            Err(Error::InvalidTransition)
        ));
    }
    for mut altered in [d.clone(), d.clone(), d.clone()].into_iter().enumerate() {
        match altered.0 {
            0 => altered.1.registers[0].width = Width::B16,
            1 => altered.1.regions[0].span = r::ByteSpan::absolute(11, 1)?,
            _ => altered.1.regions[0].bytes[0].0 = 5,
        }
        changed(ProblemKey {
            input_relation: ContractKey::new(&altered.1, Box::default()),
            ..key.clone()
        });
    }
    o.registers = Box::default();
    changed(ProblemKey {
        observation: ObservationKey {
            projection: o.id(),
            predicate: Box::default(),
        },
        ..key.clone()
    });
    changed(ProblemKey {
        termination: TerminationRequirement::Partial,
        ..key.clone()
    });
    changed(ProblemKey {
        semantics: SemanticsProfile {
            choices: UndefinedChoices::Independent,
            ..key.semantics
        },
        ..key.clone()
    });
    let mut env = key.environment.clone();
    env.premises.insert(r::default_mxcsr_key());
    changed(ProblemKey {
        environment: env,
        ..key.clone()
    });
    Ok(())
}

struct Specialized;
impl Lifter for Specialized {
    fn specialized(&self) -> bool {
        true
    }
    fn register(&self, id: RegId) -> Option<arch_common::RegDesc> {
        arch_gba::Gba.register(id)
    }
    fn lift(&self, w: arch_common::Window<'_>) -> Result<arch_common::Lifted, String> {
        arch_gba::Gba.lift(w)
    }
}

#[test]
fn same_decode_different_mapping_or_effective_premise_is_not_the_same_original() -> Test {
    let entry = Address {
        context: arch_common::registers::gba::THUMB,
        pc: 0x0800_0000,
    };
    let code = 0x4770_u16.to_le_bytes();
    let a = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        entry.pc,
        &code,
        entry,
    )?;
    let b = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &Specialized,
        entry.pc,
        &code,
        entry,
    )?;
    assert_eq!(a.original().function(), b.original().function());
    let subject = SubjectKey::new(&a);
    assert_ne!(subject, SubjectKey::new(&b));
    let case = spec::Case {
        registers: Default::default(),
        memory: vec![],
    };
    for (machine, reason) in [
        (None, "missing original machine binding"),
        (Some(b), "original machine binding mismatch"),
    ] {
        let contract = spec::Contract {
            machine,
            ..Default::default()
        };
        assert_eq!(
            ReplayService::compare(&a, a.original().function(), &contract, &case, &[], 1)
                .expect_err("unbound original"),
            reason
        );
        assert_eq!(
            ReplayService::cuts(&a, &contract, &case, &[], &[], 0, 1)
                .expect_err("unbound original"),
            reason
        );
    }
    assert_ne!(
        subject,
        SubjectKey::new(&a.restrict_code([(entry, entry.pc + 2)])?)
    );
    Ok(())
}

#[test]
fn raw_formula_survives_solver_simplification_and_multiple_invocations() -> Test {
    let mut raw = RawExprArena::new();
    let byte = RawSort::bv(8)?;
    let x = raw.declare("x", byte);
    let y = raw.declare("x", byte);
    let zero = raw.bv(BvVal::from_u128(0, 8));
    let sum = raw.apply(RawOp::Add, &[x.expr(), zero])?;
    assert_eq!(sum, raw.apply(RawOp::Add, &[x.expr(), zero])?);
    let eq = raw.apply(RawOp::Eq, &[sum, x.expr()])?;
    let other = raw.apply(RawOp::Eq, &[x.expr(), y.expr()])?;
    let mut s = Solver::new();
    let map = raw.lower(&mut s, &[eq, other])?;
    assert_eq!(s.bool_value(map.term(&s, eq)?), Some(true));
    assert_eq!(s.bool_value(map.term(&s, other)?), None);
    assert_eq!(raw.node(eq)?.args(), [sum, x.expr()]);
    assert_eq!(raw.node(sum)?.kind, RawKind::Apply(RawOp::Add));
    assert_ne!(map.term(&s, x.expr())?, map.term(&s, y.expr())?);
    let again = raw.lower(&mut s, &[eq])?;
    assert_ne!(map.term(&s, x.expr())?, again.term(&s, x.expr())?);
    assert_eq!(map.term(&Terms::new(), eq), Err(Error::InvalidTerm));
    let alien = RawExprArena::new().declare("x", byte);
    assert_eq!(
        raw.apply(RawOp::Eq, &[x.expr(), alien.expr()]),
        Err(Error::InvalidTerm)
    );
    let bit = raw.declare("p", RawSort::bv(1)?);
    assert_eq!(
        raw.apply(RawOp::Not, &[bit.expr()]),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.apply(RawOp::Ite, &[bit.expr(), sum, zero]),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.apply(RawOp::Extract { hi: 8, lo: 0 }, &[sum]),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.apply(RawOp::Zext(u16::MAX), &[sum]),
        Err(Error::InvalidTerm)
    );
    assert_eq!(RawSort::bv(0), Err(Error::InvalidTerm));
    Ok(())
}

#[test]
fn live_array_indices_are_checked_before_raw_construction() -> Test {
    for width in [65, u16::MAX] {
        assert!(matches!(
            ArrayIndexWidth::try_from(NonZeroU16::new(width).expect("width")),
            Err(Error::Unsupported(_))
        ));
    }
    let mut raw = RawExprArena::new();
    let zero = raw.bv(BvVal::from_u128(0, 8));
    let mut s = Terms::new();
    for width in [1, 64] {
        let index = ArrayIndexWidth::try_from(NonZeroU16::new(width).expect("width"))?;
        let sort = RawSort::Array {
            index,
            value: NonZeroU16::new(8).expect("byte"),
        };
        let roots = [
            raw.declare("a", sort).expr(),
            raw.binder("b", sort).expr(),
            raw.apply(RawOp::ConstArray(index), &[zero])?,
        ];
        let lowered = raw.lower(&mut s, &roots)?;
        for root in roots {
            assert_eq!(raw.sort(root)?, sort);
            assert_eq!(
                s.sort(lowered.term(&s, root)?),
                Sort::Array {
                    index: width.into(),
                    value: 8
                }
            );
        }
    }
    Ok(())
}

#[test]
fn array_sorts_and_shared_deep_dag_are_checked_iteratively() -> Test {
    let mut raw = RawExprArena::new();
    let zero = raw.bv(BvVal::from_u128(0, 8));
    let one = raw.bv(BvVal::from_u128(1, 8));
    let index = raw.bv(BvVal::from_u128(17, 64));
    let array = raw.apply(
        RawOp::ConstArray(NonZeroU16::new(64).expect("width").try_into()?),
        &[zero],
    )?;
    assert_eq!(
        raw.apply(RawOp::Store, &[array, one, one]),
        Err(Error::InvalidTerm)
    );
    let stored = raw.apply(RawOp::Store, &[array, index, one])?;
    let read = raw.apply(RawOp::Select, &[stored, index])?;
    let equal = raw.apply(RawOp::Eq, &[read, one])?;
    let input = raw.declare("p", RawSort::Bool);
    let mut root = input.expr();
    for _ in 0..50_000 {
        root = raw.apply(RawOp::And, &[root, root])?;
    }
    let substitution = CheckedSubstitution::new(&raw, &[(input, equal)])?;
    let output = substitution.apply(&mut raw, &[root])?[0];
    let mut s = Terms::new();
    let lower = raw.lower(&mut s, &[output])?;
    assert_eq!(s.bool_value(lower.term(&s, output)?), Some(true));
    assert_eq!(raw.topological(&[root])?.len(), 50_001);
    Ok(())
}

#[test]
fn substitutions_are_simultaneous_and_rename_before_inserting_a_free_index() -> Test {
    let mut a = RawExprArena::new();
    let w = RawSort::bv(8)?;
    let x = a.declare("j", w);
    let y = a.declare("j", w);
    let j = a.binder("j", w);
    let diff = a.apply(RawOp::Sub, &[x.expr(), y.expr()])?;
    let swap = CheckedSubstitution::new(&a, &[(x, y.expr()), (y, x.expr())])?;
    let result = swap.apply(&mut a, &[diff])?[0];
    assert_eq!(a.node(result)?.args(), [y.expr(), x.expr()]);
    assert!(CheckedSubstitution::new(&a, &[(x, y.expr()), (x, x.expr())]).is_err());
    let predicate = a.apply(RawOp::Eq, &[x.expr(), j.expr()])?;
    let replace = CheckedSubstitution::new(&a, &[(x, j.expr())])?;
    let (fresh, body) = replace.apply_under(&mut a, j, predicate)?;
    assert_ne!(fresh, j);
    assert_eq!(a.node(body)?.args(), [j.expr(), fresh.expr()]);
    assert!(matches!(
        QueryPlan::capture(&a, &[body], &[]),
        Err(Error::IndexCapture)
    ));
    assert_eq!(
        CheckedSubstitution::instantiate(&mut a, fresh, body, fresh.expr()),
        Err(Error::IndexCapture)
    );
    Ok(())
}

#[test]
fn context_rules_reject_cycles_siblings_capture_and_direction_errors() -> Test {
    for parents in [
        vec![None, Some(2), Some(1)],
        vec![None, Some(1)],
        vec![None, Some(2)],
        vec![None, None],
    ] {
        assert!(matches!(
            ContextArena::new(&parents),
            Err(Error::InvalidContext)
        ));
    }
    let tree = ContextArena::new(&[None, Some(0), Some(0), Some(1)])?;
    let (root, left, right, child) = (tree.id(0)?, tree.id(1)?, tree.id(2)?, tree.id(3)?);
    assert!(!tree.contains(root, ContextArena::new(&[None])?.id(0)?));
    let mut a = RawExprArena::new();
    let x = a.declare("x", RawSort::Bool).expr();
    let y = a.declare("y", RawSort::Bool).expr();
    let g = a.declare("g", RawSort::Bool).expr();
    let yes = a.boolean(true);
    let witness = a.binder("w", RawSort::Bool);
    let j = a.binder("j", RawSort::Bool);
    let k = a.binder("root", RawSort::Bool);
    let mut facts = ScopedFacts::new(&tree, &mut a);
    facts.introduce(root, k)?;
    let reflexive = facts.reflexive(root, k.expr())?;
    let instance = facts.instantiate(root, reflexive, k, x)?;
    assert_eq!(facts.judgment(root, instance)?, Judgment::TermEq(x, x));
    let hypothesis = facts.assume(root, Judgment::TermEq(k.expr(), x))?;
    assert_eq!(
        facts.instantiate(child, hypothesis, k, y),
        Err(Error::InvalidContext)
    );
    let conditional = facts.assume(
        root,
        Judgment::CondEq {
            guard: g,
            left: x,
            right: y,
        },
    )?;
    assert_eq!(
        facts.derive(left, conditional, Use::Forward, None),
        Err(Error::InvalidContext)
    );
    let guard = facts.assume(left, Judgment::TermEq(g, yes))?;
    let eq = facts.derive(left, conditional, Use::Forward, Some(guard))?;
    assert_eq!(facts.judgment(child, eq)?, Judgment::TermEq(x, y));
    assert_eq!(facts.weaken(right, eq), Err(Error::InvalidContext));
    assert_eq!(
        facts.derive(right, conditional, Use::Forward, Some(guard)),
        Err(Error::InvalidContext)
    );
    let projection = facts.assume(root, Judgment::ProjExt(x, y))?;
    let reduction = facts.assume(root, Judgment::SatPreserving(x, y))?;
    assert_eq!(
        facts.derive(root, projection, Use::Reverse, None),
        Err(Error::InvalidContext)
    );
    assert_eq!(
        facts.derive(root, reduction, Use::UnderNegation, None),
        Err(Error::InvalidContext)
    );
    assert_eq!(
        facts.derive(root, facts.next_id(), Use::Forward, None),
        Err(Error::InvalidContext)
    );
    facts.open_witness(child, witness)?;
    let local = facts.reflexive(child, witness.expr())?;
    assert_eq!(
        facts.close_witness(witness, local),
        Err(Error::IndexCapture)
    );
    let premise_free = facts.reflexive(child, x)?;
    let closed = facts.close_witness(witness, premise_free)?;
    assert_eq!(facts.judgment(left, closed)?, Judgment::TermEq(x, x));
    let local_assumption = facts.assume(child, Judgment::TermEq(x, yes))?;
    assert_eq!(
        facts.close_witness(witness, local_assumption),
        Err(Error::InvalidContext)
    );
    let independent = facts.weaken(child, eq)?;
    assert_eq!(
        facts
            .close_witness(witness, independent)
            .and_then(|id| facts.judgment(left, id))?,
        Judgment::TermEq(x, y)
    );
    facts.introduce(right, j)?;
    let arbitrary = facts.reflexive(right, j.expr())?;
    let instance = facts.instantiate(right, arbitrary, j, x)?;
    assert_eq!(facts.judgment(right, instance)?, Judgment::TermEq(x, x));
    assert_eq!(facts.introduce(left, j), Err(Error::IndexCapture));
    Ok(())
}

#[test]
fn original_transition_inventory_cannot_be_edited_by_a_proposal() -> Test {
    let program = ir(
        0,
        "fn @branch(%b:bv1) -> () { entry: br_if %b, bad, ok\nbad: trap_exit[9]\nok: ret }",
    )?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &program)?;
    let zero = s.bv_zero(1);
    p.requested = s.eq(p.entry().value(ValueId(0))?, zero);
    p.ghost(&mut s, "logical", zero)?;
    let summary = p.check(&mut s, 4)?;
    let mut proposal = TransitionDescription::original(&program);
    let evidence = TransitionEvidence::check(&summary, &proposal)?;
    assert_eq!(evidence.derivation().address(), at(0));
    let omitted = proposal.edges.remove(1);
    assert!(matches!(
        TransitionEvidence::check(&summary, &proposal),
        Err(Error::InvalidTransition)
    ));
    proposal.edges.insert(1, omitted);
    let guard = proposal.edges[1].guard;
    proposal.edges[1].guard = proposal.edges[0].guard;
    assert!(matches!(
        TransitionEvidence::check(&summary, &proposal),
        Err(Error::InvalidTransition)
    ));
    proposal.edges[1].guard = guard;
    let transformed = ir(
        0,
        "fn @branch(%b:bv1) -> () { entry: write_reg[0,bv64] 0:bv64\n ret }",
    )?;
    let changed = TransitionDescription::original(&transformed);
    assert!(matches!(
        TransitionEvidence::check(&summary, &changed),
        Err(Error::InvalidTransition)
    ));
    for source in [BlockId(1), BlockId(2)] {
        let mut edited = TransitionDescription::original(&program);
        edited
            .edges
            .iter_mut()
            .find(|e| e.source == source)
            .expect("reachable")
            .block = changed.edges[0].block;
        assert!(matches!(
            TransitionEvidence::check(&summary, &edited),
            Err(Error::InvalidTransition)
        ));
    }
    Ok(())
}

#[test]
fn raw_procedure_keeps_scopes_occurrences_and_the_temporary_boundary() -> Test {
    let program = ir(0x20000000, ID)?;
    let source = SourceId::new(&program, 7);
    let mut arena = RawArena::new(&[None, Some(0), Some(0)])?;
    let root = arena.contexts().id(0)?;
    let left = arena.contexts().id(1)?;
    let right = arena.contexts().id(2)?;
    let input = arena.declare(root, RawOwner::Boundary, "arg", RawSort::bv(8)?)?;
    let output = arena.declare(root, RawOwner::Boundary, "arg", RawSort::bv(8)?)?;
    let hidden = arena.declare(left, RawOwner::Local, "local", RawSort::Bool)?;
    let yes = arena.boolean(true);
    let no = arena.boolean(false);
    let erased = arena.apply(RawOp::Eq, &[input.expr(), input.expr()])?;
    let result = arena.apply(RawOp::Eq, &[input.expr(), output.expr()])?;
    let binder = arena.binder("i", RawSort::bv(8)?);
    let body = arena.apply(RawOp::Eq, &[binder.expr(), input.expr()])?;
    let mut raw = RawObligationPlan::new(source, arena);
    assert_eq!(
        raw.premise(right, hidden.expr()),
        Err(Error::InvalidContext)
    );
    assert_eq!(raw.premise(root, body), Err(Error::IndexCapture));
    let p0 = raw.premise(root, erased)?;
    let p1 = raw.premise(root, erased)?;
    let p2 = raw.premise(root, yes)?;
    let p3 = raw.instance(
        root,
        RawInstance {
            binder,
            body,
            value: input.expr(),
        },
    )?;
    assert_eq!(raw.premises()[p3.index()].expression, erased);
    assert_eq!(
        raw.premises()[p3.index()]
            .instance
            .expect("instance")
            .binder,
        binder
    );
    let goal = || RawGoal {
        from: Origin::Entry,
        to: 0,
        goal: Goal::Assertion,
        label: "constant bad".into(),
        assertion: no,
        role: RawRole::Violation,
        dependencies: Box::default(),
    };
    let a = raw.obligation(root, goal())?;
    let b = raw.obligation(
        root,
        RawGoal {
            dependencies: Box::new([a]),
            ..goal()
        },
    )?;
    assert_ne!(a, b);
    assert_eq!(
        raw.query(root, &[], &[p0, p0], QueryPurpose::Conjunction),
        Err(Error::InvalidContext)
    );
    let query = raw.query(
        root,
        &[yes, yes],
        &[p0, p1, p2, p3],
        QueryPurpose::RejectAny(Box::new([a, b])),
    )?;
    let mut plan = RawProcedurePlan::new(
        raw,
        Box::new([
            (input, BoundarySlot::Parameter(ValueId(0))),
            (output, BoundarySlot::Return(0)),
        ]),
        yes,
        erased,
        Box::new([("output", result)]),
    )?;
    plan.annotate(
        root,
        RawAnnotation::Cut {
            block: BlockId(0),
            invariant: erased,
            rank: Box::new([input.expr()]),
        },
    )?;
    let raw = plan.obligations();
    let q = &raw.queries()[query.index()];
    assert_eq!(q.premises.as_ref(), &[p0, p1, p2, p3]);
    assert_eq!(q.plan.obligations(), &[a, b]);
    assert_eq!(q.plan.roots()[..2], [yes, yes]);
    assert_eq!(q.plan.assumptions()[..4], [erased, erased, yes, erased]);
    let disjunction = q.plan.assumptions()[4];
    assert_eq!(
        raw.arena().expressions().node(disjunction)?.args(),
        &[no, no]
    );
    let mut s = Solver::new();
    let live = Procedure::new(&mut s, &program)?;
    let lowered = plan.lower(&mut s, &live)?;
    assert_eq!(lowered.term(&s, erased)?, lowered.term(&s, yes)?);
    assert_eq!(lowered.term(&s, disjunction)?, s.ff());
    assert_eq!(
        lowered.term(&Solver::new(), erased),
        Err(Error::InvalidTerm)
    );
    let mut attempt = budget();
    let res = with_query_telemetry(
        QueryRun::Proof,
        move |event| {
            assert_eq!(event.site.raw_query, Some(query));
            assert_eq!(event.site.premises.as_ref(), &[p0, p1, p2, p3]);
            assert_eq!(event.site.fixed_roots, 2);
            assert_eq!(event.site.obligations.as_ref(), &[a, b]);
            assert_eq!(event.source, Some(source));
        },
        || raw.solve(query, &lowered, &mut s, &mut attempt),
    )?;
    assert!(matches!(res, sat_smt::SolveResult::Unsat(_)));
    let different = ir(0x20000000, "fn @id(%x:bv8) -> bv8 { entry: ret 1:bv8 }")?;
    let other = Procedure::new(&mut s, &different)?;
    assert!(matches!(
        plan.lower(&mut s, &other),
        Err(Error::InvalidTransition)
    ));
    Ok(())
}

fn algebraic_rows(padded: bool, bit: u16) -> Result<export_v2::symbolic::Packet, Error> {
    use export_v2::symbolic::{LratProfile, equation};
    use ir_cert_check::{
        ExprId as Id,
        exchange::{Algebraic, Contradiction, RowOrigin},
        gf2::{Bit, Gf2Row, Gf2Rule, Gf2System},
    };
    let mut raw = RawExprArena::new();
    if padded {
        let unused = raw.declare("unused", RawSort::Bool).expr();
        raw.apply(RawOp::Not, &[unused])?;
    }
    let x = raw.declare("x", RawSort::bv(8)?).expr();
    let zero = raw.bv(BvVal::from_u64(0, 8));
    let one = raw.bv(BvVal::from_u64(1, 8));
    let a = raw.apply(RawOp::Eq, &[x, zero])?;
    let b = raw.apply(RawOp::Eq, &[x, one])?;
    let formula = raw.apply(RawOp::And, &[a, b])?;
    let no = raw.boolean(false);
    let row = |id: ExprId, rhs| Gf2Row {
        origin: RowOrigin::Input {
            expr: Id(id.index()),
            bit: 0,
        },
        rule: Gf2Rule::PositiveWordEquality,
        coefficients: vec![1],
        rhs,
    };
    equation(
        &raw,
        formula,
        no,
        LratProfile::RupOnly,
        Some(Algebraic {
            exchanges: vec![],
            contradiction: Contradiction::Gf2 {
                system: Gf2System {
                    round: 1,
                    columns: vec![Bit {
                        expr: Id(x.index()),
                        bit,
                    }],
                    rows: vec![row(a, false), row(b, true)],
                },
                lambda: vec![3],
            },
        }),
    )
}

#[test]
fn symbolic_algebraic_rows_bind_exact_input_bits() -> Test {
    let checker = export_v2::symbolic::Standalone::build()?;
    checker.mathematical(&algebraic_rows(false, 0)?)?;
    assert!(checker.mathematical(&algebraic_rows(false, 1)?).is_err());
    Ok(())
}

#[test]
fn symbolic_algebraic_rows_skip_unused_raw_prefix() -> Test {
    let padded = algebraic_rows(true, 0)?;
    let compact = algebraic_rows(false, 0)?;
    assert_eq!(padded.expected, compact.expected);
    assert_eq!(padded.certificate, compact.certificate);
    export_v2::symbolic::Standalone::build()?.mathematical(&padded)?;
    Ok(())
}

#[test]
fn raw_cover_is_a_bijection_and_weak_sat_requires_the_original_query() -> Test {
    let source = SourceId::new(&ir(0, ID)?, 0);
    let mut arena = RawArena::new(&[None])?;
    let ctx = arena.contexts().id(0)?;
    let x = arena
        .declare(ctx, RawOwner::Boundary, "p", RawSort::Bool)?
        .expr();
    let no = arena.boolean(false);
    let yes = arena.boolean(true);
    let not = arena.apply(RawOp::Not, &[x])?;
    let mut plan = RawObligationPlan::new(source, arena);
    let p0 = plan.premise(ctx, x)?;
    let p1 = plan.premise(ctx, x)?;
    let alien = plan.premise(ctx, no)?;
    let goal = |assertion, role, dependencies| RawGoal {
        from: Origin::Entry,
        to: 0,
        goal: Goal::Assertion,
        label: "cover".into(),
        assertion,
        role,
        dependencies,
    };
    let w = plan.obligation(
        ctx,
        goal(x, RawRole::Witness(WitnessKind::Entry), Box::default()),
    )?;
    let a = plan.obligation(ctx, goal(no, RawRole::Violation, Box::new([w])))?;
    let b = plan.obligation(ctx, goal(not, RawRole::Violation, Box::new([w])))?;
    let c = plan.obligation(ctx, goal(not, RawRole::Violation, Box::new([w])))?;
    let witness = plan.query(
        ctx,
        &[],
        &[],
        QueryPurpose::Witness {
            kind: WitnessKind::Entry,
            obligation: w,
        },
    )?;
    let root = plan.query(
        ctx,
        &[yes],
        &[p0, p1],
        QueryPurpose::RejectAny(Box::new([a, b, c])),
    )?;
    let prefix = plan.query(ctx, &[yes], &[], QueryPurpose::RejectAny(Box::new([a])))?;
    let weak = plan.query(ctx, &[yes], &[], QueryPurpose::RejectAny(Box::new([b, c])))?;
    let full = plan.query(
        ctx,
        &[yes],
        &[p1],
        QueryPurpose::RejectAny(Box::new([b, c])),
    )?;
    let forged = plan.query(
        ctx,
        &[yes],
        &[alien],
        QueryPurpose::RejectAny(Box::new([b, c])),
    )?;
    let fixed = plan.query(ctx, &[no], &[p0], QueryPurpose::RejectAny(Box::new([b, c])))?;
    let changed = plan.query(
        ctx,
        &[yes],
        &[p0],
        QueryPurpose::RejectAny(Box::new([a, b, c])),
    )?;
    let cover = |ids: &[QueryId]| {
        [
            RawCover::whole(witness),
            RawCover {
                root,
                partitions: ids.into(),
            },
        ]
    };
    for parts in [
        &[][..],
        &[prefix],
        &[prefix, prefix, full],
        &[prefix, forged],
        &[prefix, fixed],
        &[witness],
    ] {
        assert_eq!(
            plan.complete_cover(&cover(parts)),
            Err(Error::InvalidContext)
        );
    }
    assert!(plan.complete_cover(&[RawCover::whole(root)]).is_err());
    assert!(
        plan.complete_cover(&[RawCover::whole(root), RawCover::whole(witness)])
            .is_err()
    );
    assert!(
        plan.complete_cover(&[RawCover::whole(witness), RawCover::whole(changed)])
            .is_err()
    );
    let mut s = Solver::new();
    let evidence = plan.discharge(&cover(&[prefix, full]), &mut s, &mut budget())?;
    assert!(
        matches!(evidence.evidence(), [RawEvidence::Witness(_,WitnessKind::Entry),RawEvidence::Refutation(q,_),RawEvidence::Refutation(r,_)] if *q==prefix && *r==full)
    );
    // Repeated `x` occurrences must keep their separate positions. A
    // witness proves a closed instantiation, not the quantified root.
    {
        use export_v2::symbolic::{self, RawPacket};
        let mut packets = symbolic::obligations(
            &plan,
            &cover(&[prefix, full]),
            &evidence,
            symbolic::LratProfile::RupRat,
        )?;
        let [
            RawPacket::Witness {
                query: q,
                kind: WitnessKind::Entry,
                assignment,
                packet: entry,
            },
            RawPacket::Refutation(r, main),
        ] = packets.as_slice()
        else {
            panic!("missing independent cover")
        };
        assert_eq!((*q, *r), (witness, root));
        assert!(
            matches!(assignment.as_slice(),[(d,symbolic::WitnessValue::Bool(true))] if d.expr()==x)
        );
        packets[0].check_instance(&plan, symbolic::LratProfile::RupRat)?;
        let checker = symbolic::Standalone::build()?;
        checker.mathematical(entry)?;
        checker.mathematical(main)?;
        assert!(checker.lifted(main).is_err());
        let RawPacket::Witness { assignment, .. } = &mut packets[0] else {
            unreachable!()
        };
        assignment[0].1 = symbolic::WitnessValue::Bool(false);
        assert!(
            packets[0]
                .check_instance(&plan, symbolic::LratProfile::RupRat)
                .is_err()
        );
    }
    let events = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let record = events.clone();
    let fallback = with_query_telemetry(
        QueryRun::Proof,
        move |e| {
            record
                .borrow_mut()
                .push((e.site.raw_query, e.outcome.clone()))
        },
        || plan.discharge(&cover(&[prefix, weak]), &mut s, &mut budget()),
    )?;
    assert!(
        matches!(events.borrow().as_slice(), [(_,QueryOutcome::Sat),(_,QueryOutcome::Unsat(_)),(Some(q),QueryOutcome::Sat),(Some(r),QueryOutcome::Unsat(_))] if *q==weak && *r==root)
    );
    assert!(
        matches!(fallback.evidence(), [RawEvidence::Witness(_,WitnessKind::Entry),RawEvidence::Refutation(q,_)] if *q==root)
    );
    assert_eq!(
        plan.queries()[root.index()].plan.occurrences(),
        &[(p0, x), (p1, x)]
    );
    assert_eq!(
        plan.obligations()[b.index()].goal.assertion,
        plan.obligations()[c.index()].goal.assertion
    );
    let fail = plan.obligation(ctx, goal(yes, RawRole::Violation, Box::new([a])))?;
    let failed = plan.query(ctx, &[], &[], QueryPurpose::RejectAny(Box::new([fail])))?;
    let mut all = cover(&[prefix, full]).to_vec();
    all.push(RawCover::whole(failed));
    assert!(matches!(
        plan.discharge(&all, &mut s, &mut budget()),
        Err(Error::Refuted { .. })
    ));
    Ok(())
}

#[test]
fn sampled_cut_is_diagnostic_and_positive_queries_are_mandatory() -> Test {
    let mut arena = RawArena::new(&[None])?;
    let ctx = arena.contexts().id(0)?;
    let yes = arena.boolean(true);
    let no = arena.boolean(false);
    let mut plan = RawObligationPlan::new(SourceId::new(&ir(0, ID)?, 0), arena);
    let goal = |assertion, role, dependencies| RawGoal {
        from: Origin::Cut(1),
        to: 1,
        goal: Goal::Invariant(1),
        label: "cut".into(),
        assertion,
        role,
        dependencies,
    };
    let sample = plan.obligation(
        ctx,
        goal(
            yes,
            RawRole::Witness(WitnessKind::SampledCut),
            Box::default(),
        ),
    )?;
    assert!(
        plan.obligation(ctx, goal(no, RawRole::Violation, Box::new([sample])))
            .is_err()
    );
    assert!(
        plan.obligation(
            ctx,
            goal(yes, RawRole::Witness(WitnessKind::Entry), Box::default())
        )
        .is_err()
    );
    let query = plan.query(
        ctx,
        &[],
        &[],
        QueryPurpose::Witness {
            kind: WitnessKind::SampledCut,
            obligation: sample,
        },
    )?;
    let mut s = Solver::new();
    let result = plan.discharge(&[RawCover::whole(query)], &mut s, &mut budget())?;
    assert_eq!(result.binding_scope(), RawBindingScope::Independent);
    assert!(matches!(
        result.evidence(),
        [RawEvidence::Witness(_, WitnessKind::SampledCut)]
    ));
    let w = plan.obligation(
        ctx,
        goal(no, RawRole::Witness(WitnessKind::GroundCut), Box::default()),
    )?;
    let q = plan.query(
        ctx,
        &[],
        &[],
        QueryPurpose::Witness {
            kind: WitnessKind::GroundCut,
            obligation: w,
        },
    )?;
    assert!(matches!(
        plan.discharge(
            &[RawCover::whole(query), RawCover::whole(q)],
            &mut s,
            &mut budget()
        ),
        Err(Error::EmptyDomain(Origin::Cut(1)))
    ));
    Ok(())
}

fn split_slots(
    _: &Terms,
    _: ContextId,
    _: Term,
    _: &[(PremiseOccurrenceId, Term)],
    bad: &[LiveViolation<'_>],
) -> Result<Vec<Partition>, Error> {
    Ok(bad
        .iter()
        .map(|x| Partition {
            premises: Box::default(),
            obligations: Box::new([x.id]),
        })
        .collect())
}

#[test]
fn raw_discharge_is_bound_to_the_actual_original_and_not_a_machine_proof() -> Test {
    for (body, valid) in [
        (ID, true),
        ("fn @id(%x:bv8) -> bv8 { entry: ret 1:bv8 }", false),
    ] {
        let program = ir(0, body)?;
        let mut arena = RawArena::new(&[None])?;
        let root = arena.contexts().id(0)?;
        let x = arena.declare(root, RawOwner::Boundary, "x", RawSort::bv(8)?)?;
        let y = arena.declare(root, RawOwner::Boundary, "ret", RawSort::bv(8)?)?;
        let yes = arena.boolean(true);
        let eq = arena.apply(RawOp::Eq, &[x.expr(), y.expr()])?;
        let source = SourceId::new(&program, 7);
        let plan = RawProcedurePlan::new(
            RawObligationPlan::new(source, arena),
            Box::new([
                (x, BoundarySlot::Parameter(ValueId(0))),
                (y, BoundarySlot::Return(0)),
            ]),
            yes,
            yes,
            Box::new([("result", eq)]),
        )?;
        let covers = plan.domain_queries().map(RawCover::whole);
        let mut s = Solver::new();
        let mut transition = TransitionDescription::original(&program);
        let edge = transition.edges.pop().expect("original");
        let p = Procedure::new(&mut s, &program)?;
        assert!(matches!(
            plan.check(&mut s, p, &transition, &covers, 1, &mut budget()),
            Err(Error::InvalidTransition)
        ));
        transition.edges.push(edge);
        let p = Procedure::new(&mut s, &program)?;
        assert!(matches!(
            plan.check(&mut s, p, &transition, &covers[1..], 1, &mut budget()),
            Err(Error::InvalidContext)
        ));
        let mut p = Procedure::new(&mut s, &program)?;
        p.partitioner = Some(split_slots);
        let checked = plan.check(&mut s, p, &transition, &covers, 1, &mut budget());
        if valid {
            let checked = checked?;
            assert_eq!(checked.raw().source(), source);
            assert_eq!(checked.raw().binding_scope(), RawBindingScope::MachineBound);
            assert_eq!(checked.transition().edges, transition.edges);
            assert_eq!(
                checked.checked().summary().termination(),
                TerminationStatus::Total
            );
            assert!(
                checked
                    .checked()
                    .summary()
                    .proof()
                    .plan()
                    .queries()
                    .iter()
                    .all(|q| q.obligations().len() == 1)
            );
        } else {
            assert!(matches!(checked, Err(Error::Diagnostic(_))));
        }
    }
    Ok(())
}

#[test]
fn raw_lowering_charges_excess_bvule_expansion_and_partition_validates_witness() -> Test {
    let program = ir(0, ID)?;
    let mut arena = RawArena::new(&[None])?;
    let ctx = arena.contexts().id(0)?;
    let x = arena.declare(ctx, RawOwner::Boundary, "x", RawSort::bv(8)?)?;
    let y = arena.declare(ctx, RawOwner::Boundary, "y", RawSort::bv(8)?)?;
    let le = arena.apply(RawOp::Ule, &[x.expr(), y.expr()])?;
    let mut plan = RawObligationPlan::new(SourceId::new(&program, 1), arena);
    let witness = plan.obligation(
        ctx,
        RawGoal {
            role: RawRole::Witness(WitnessKind::Entry),
            from: Origin::Entry,
            to: 0,
            goal: Goal::Coverage(0),
            label: "le".into(),
            assertion: le,
            dependencies: Box::default(),
        },
    )?;
    let q = plan.query(
        ctx,
        &[],
        &[],
        QueryPurpose::Witness {
            kind: WitnessKind::Entry,
            obligation: witness,
        },
    )?;
    let mut s = Solver::new();
    let mut tight = AttemptBudget::new(
        Work {
            expression_nodes: 3,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        plan.discharge(&[RawCover::whole(q)], &mut s, &mut tight),
        Err(Error::Resource(_))
    ));
    let mut s2 = Solver::new();
    let mut enough = AttemptBudget::new(
        Work {
            expression_nodes: 4,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    let ok = plan.discharge(&[RawCover::whole(q)], &mut s2, &mut enough)?;
    assert_eq!(ok.binding_scope(), RawBindingScope::Independent);

    // Witness terms are validated even when partitioning succeeds.
    struct BadWitness;
    impl Execution<1> for BadWitness {
        type Live = Term;
        fn partitioner(&self) -> Option<Partitioner> {
            Some(split_slots)
        }
        fn start(&self, s: &mut Terms, _: Origin, _: [usize; 1]) -> Result<Term, Error> {
            Ok(s.tt())
        }
        fn witness(&self, s: &mut Terms, _: Origin, _: &Term) -> Result<Term, Error> {
            let f = s.declare_fun("uf", &[sat_smt::Sort::Bool], sat_smt::Sort::Bool);
            let tt = s.tt();
            Ok(s.apply(f, &[tt]))
        }
        fn execute(
            &self,
            s: &mut Terms,
            at: Cut<&Term, 1>,
            _: Term,
        ) -> Result<Vec<Arm<Term, 1>>, Error> {
            Ok(vec![Arm::new(
                0,
                Edge {
                    target: 1,
                    steps: [1],
                },
                s.tt(),
                *at.live,
            )])
        }
        fn annotation(&self, _: &mut Terms, at: Cut<&Term, 1>) -> Result<Annotation, Error> {
            Ok(Annotation::assertion(*at.live))
        }
        fn clauses(&self, _: &mut Terms, at: Cut<&Term, 1>) -> Result<Clauses, Error> {
            let mut c = Clauses::default();
            if at.phase == 0 {
                c.assert("a", *at.live);
                c.assert("b", *at.live);
            }
            Ok(c)
        }
    }
    let graph = PhaseGraph::new(
        vec![
            Phase {
                locations: [0],
                boundary: Boundary::Cut,
                edges: vec![Edge {
                    target: 1,
                    steps: [1],
                }],
            },
            Phase {
                locations: [1],
                boundary: Boundary::Exit,
                edges: vec![],
            },
        ],
        Progress::Ranked,
    )?;
    let mut s3 = Solver::new();
    let all = s3.tt();
    assert!(matches!(
        graph.check_exact(&mut s3, all, all, &BadWitness, 2),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn live_partition_preserves_occurrences_and_refines_before_diagnosis() -> Test {
    struct Cuts(Option<Partitioner>);
    impl Execution<1> for Cuts {
        type Live = Term;
        fn partitioner(&self) -> Option<Partitioner> {
            self.0
        }
        fn start(&self, s: &mut Terms, from: Origin, _: [usize; 1]) -> Result<Term, Error> {
            Ok(if from == Origin::Entry {
                s.tt()
            } else {
                s.declare("p", Sort::Bool)
            })
        }
        fn execute(
            &self,
            s: &mut Terms,
            at: Cut<&Term, 1>,
            _: Term,
        ) -> Result<Vec<Arm<Term, 1>>, Error> {
            Ok(vec![Arm::new(
                0,
                Edge {
                    target: 1,
                    steps: [1],
                },
                s.tt(),
                *at.live,
            )])
        }
        fn annotation(&self, _: &mut Terms, at: Cut<&Term, 1>) -> Result<Annotation, Error> {
            Ok(Annotation::assertion(*at.live))
        }
        fn clauses(&self, _: &mut Terms, at: Cut<&Term, 1>) -> Result<Clauses, Error> {
            let mut c = Clauses::default();
            if at.phase == 0 {
                c.assert("a", *at.live);
                c.assert("b", *at.live);
            }
            Ok(c)
        }
    }
    let graph = PhaseGraph::new(
        vec![
            Phase {
                locations: [0],
                boundary: Boundary::Cut,
                edges: vec![Edge {
                    target: 1,
                    steps: [1],
                }],
            },
            Phase {
                locations: [1],
                boundary: Boundary::Exit,
                edges: vec![],
            },
        ],
        Progress::Ranked,
    )?;
    let run = |partitioner| {
        let mut s = Solver::new();
        let all = s.tt();
        graph.check_exact(&mut s, all, all, &Cuts(partitioner), 2)
    };
    let original = run(None)?;
    let split = run(Some(split_slots))?;
    let signature = |c: &Checked| {
        c.obligations()
            .iter()
            .map(|o| {
                (
                    o.id.index(),
                    o.from,
                    o.to,
                    o.goal,
                    o.evidence,
                    o.label.clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(signature(&original), signature(&split));
    let qs = split.plan().queries();
    let q = qs
        .iter()
        .find(|q| matches!(q.purpose(), QueryPurpose::RejectAny(_)) && q.occurrences().len() == 3)
        .expect("unsliced cut retry");
    assert!(
        q.occurrences()
            .windows(2)
            .all(|p| p[0].0 != p[1].0 && p[0].1 == p[1].1)
    );
    assert!(qs.iter().any(|q| matches!(
        q.purpose(),
        QueryPurpose::Witness {
            kind: WitnessKind::GroundCut,
            ..
        }
    ) && q.occurrences() == qs.last().expect("cut").occurrences()));
    assert!(matches!(
        run(Some(|_, _, _, _, _| Ok(vec![]))),
        Err(Error::InvalidContext)
    ));
    Ok(())
}

#[test]
fn rejected_raw_inputs_do_not_consume_expression_or_occurrence_ids() -> Test {
    let source = SourceId::new(&ir(0, ID)?, 0);
    let mut arena = RawArena::new(&[None, Some(0)])?;
    let root = arena.contexts().id(0)?;
    let child = arena.contexts().id(1)?;
    let input = arena
        .declare(root, RawOwner::Boundary, "arg", RawSort::bv(8)?)?
        .expr();
    let binder = arena.binder("i", RawSort::bv(8)?);
    let sum = arena.apply(RawOp::Add, &[binder.expr(), input])?;
    let condition = arena.apply(RawOp::Eq, &[sum, input])?;
    let yes = arena.boolean(true);
    let mut raw = RawObligationPlan::new(source, arena);
    let goal = |role| RawGoal {
        from: Origin::Entry,
        to: 0,
        goal: Goal::Assertion,
        label: "goal".into(),
        assertion: yes,
        role,
        dependencies: Box::default(),
    };
    let a = raw.obligation(root, goal(RawRole::Violation))?;
    let b = raw.obligation(root, goal(RawRole::Violation))?;
    let witness = raw.obligation(root, goal(RawRole::Witness(WitnessKind::Entry)))?;
    let hidden = raw.obligation(child, goal(RawRole::Violation))?;
    let n = raw.arena().expressions().nodes().len();
    for (last, reason) in [
        (witness, Error::InvalidTerm),
        (hidden, Error::InvalidContext),
    ] {
        let bad = QueryPurpose::RejectAny(Box::new([a, b, last]));
        assert_eq!(raw.query(root, &[], &[], bad), Err(reason));
    }
    for obligation in [a, witness] {
        let wrong = QueryPurpose::Witness {
            kind: WitnessKind::GroundCut,
            obligation,
        };
        assert_eq!(raw.query(root, &[], &[], wrong), Err(Error::InvalidTerm));
    }
    let reject = || QueryPurpose::RejectAny(Box::new([a, b]));
    assert_eq!(
        raw.query(root, &[input], &[], reject()),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.query(root, &[input], &[], QueryPurpose::RejectAny(Box::default())),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.instance(
            root,
            RawInstance {
                binder,
                body: sum,
                value: input
            }
        ),
        Err(Error::InvalidTerm)
    );
    assert_eq!(
        raw.instance(
            root,
            RawInstance {
                binder,
                body: condition,
                value: yes
            }
        ),
        Err(Error::IndexCapture)
    );
    assert_eq!(raw.arena().expressions().nodes().len(), n);
    let query = raw.query(root, &[], &[], reject())?;
    assert_eq!(query.index(), 0);
    assert_eq!(raw.queries()[0].plan.roots()[0].index() as usize, n);
    let premise = raw.instance(
        root,
        RawInstance {
            binder,
            body: condition,
            value: input,
        },
    )?;
    assert_eq!(premise.index(), 0);
    assert_eq!(raw.premises()[0].expression.index() as usize, n + 2);
    Ok(())
}

#[test]
fn panicking_sink_cannot_skip_phase_or_contract_node_charges() -> Test {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let program = ir(0, ID)?;
    for structured in [false, true] {
        let mut s = Solver::new();
        let mut procedure = Procedure::new(&mut s, &program)?;
        let zero = s.bv_zero(8);
        procedure.requires = s.eq(procedure.entry().value(ValueId(0))?, zero);
        let yes = LiveExpr::boolean(&mut s, true);
        let all = EntryContract::new(&s, yes)?;
        let contract = ContractPlan::new(all.clone(), all, InhabitationSeed::new(&s, yes)?);
        let start = s.len();
        let mut b = budget();
        let panic = catch_unwind(AssertUnwindSafe(|| {
            with_query_telemetry(
                QueryRun::Proof,
                |q| {
                    if q.site.kind == QueryKind::Coverage {
                        panic!("coverage sink");
                    }
                },
                || {
                    if structured {
                        procedure.check_contract_with_budget(&mut s, &contract, 1, None, &mut b)
                    } else {
                        procedure.check_with_budget(&mut s, 1, &mut b)
                    }
                },
            )
        }))
        .expect_err("coverage must reach the sink");
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"coverage sink"));
        assert!(s.len() > start);
        assert_eq!(b.spent().expression_nodes, (s.len() - start) as u64);
    }
    Ok(())
}

#[test]
fn observing_live_rechecks_changes_neither_storage_nor_attempt_charges() -> Test {
    use std::{cell::RefCell, rc::Rc};
    let program = ir(0, ID)?;
    let run = || -> Result<_, Error> {
        let mut s = Solver::new();
        let p = Procedure::new(&mut s, &program)?;
        let mut b = budget();
        let summary = p.check_with_budget(&mut s, 1, &mut b)?;
        let plan = summary.proof().plan();
        Ok((
            plan.storage_bytes(),
            b.spent(),
            b.peaks(),
            s.stats().checks,
            s.last_check_telemetry().clone(),
        ))
    };
    let baseline = run()?;
    let events = Rc::new(RefCell::new(Vec::new()));
    let output = events.clone();
    let observed = with_query_telemetry(
        QueryRun::Recheck,
        move |e| output.borrow_mut().push(e.clone()),
        run,
    )?;
    assert_eq!(baseline, observed);
    let events = events.borrow();
    assert_eq!(events.len() as u64, observed.3);
    assert_eq!(
        events.last().expect("query").solver.as_ref(),
        Some(&observed.4)
    );
    assert!(events.iter().any(|e| e.site.kind == QueryKind::Witness));
    assert!(
        events
            .iter()
            .any(|e| e.site.kind == QueryKind::RejectAny && !e.site.obligations.is_empty())
    );
    for (i, event) in events.iter().enumerate() {
        assert_eq!(event.id.index(), i);
        assert_eq!(event.run, QueryRun::Recheck);
        assert_eq!(event.source, Some(SourceId::new(&program, 0)));
    }
    Ok(())
}

#[test]
fn telemetry_keeps_mutant_and_cancelled_queries_without_stale_solver_fields() -> Test {
    use std::{cell::RefCell, rc::Rc};
    let events = Rc::new(RefCell::new(Vec::new()));
    let output = events.clone();
    let mut s = Solver::new();
    let mut b = budget();
    let no = s.ff();
    let mut raw = RawExprArena::new();
    let truth = raw.boolean(true);
    let q = QueryPlan::capture(&raw, &[], &[truth])?;
    with_query_telemetry(
        QueryRun::Mutant,
        move |e| output.borrow_mut().push(e.clone()),
        || -> Test {
            assert!(w6_structure::counterexample(&mut s, &mut b, no)?.is_some());
            // A pre-solver query refusal must not copy the SAT query's gauges.
            let mut exhausted = AttemptBudget::new(
                Work {
                    checker_work: 0,
                    ..Work::UNLIMITED
                },
                u64::MAX,
            );
            assert!(matches!(
                q.solve(&raw, &mut s, &mut exhausted),
                Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
            ));
            b.cancellation().store(true, Ordering::Relaxed);
            assert!(matches!(
                q.solve(&raw, &mut s, &mut b),
                Err(Error::Resource(Exhaustion::Cancelled))
            ));
            assert!(matches!(
                w6_structure::counterexample(&mut s, &mut b, no),
                Err(Error::Resource(Exhaustion::Cancelled))
            ));
            let mut no_nodes = AttemptBudget::new(
                Work {
                    expression_nodes: 0,
                    ..Work::UNLIMITED
                },
                u64::MAX,
            );
            let condition = s.declare_bool("fresh");
            assert!(matches!(
                w6_structure::counterexample(&mut s, &mut no_nodes, condition),
                Err(Error::Resource(Exhaustion::BudgetExceeded(
                    "expression_nodes"
                )))
            ));
            Ok(())
        },
    )?;
    let events = events.borrow();
    assert_eq!(events.len(), 5);
    assert_eq!(events[0].run, QueryRun::Mutant);
    assert_eq!(events[0].site.kind, QueryKind::W6Structure);
    assert_eq!(events[0].outcome, QueryOutcome::Sat);
    assert_eq!(events[0].solver.as_ref(), Some(s.last_check_telemetry()));
    assert_eq!(
        events[1].outcome,
        QueryOutcome::Exhausted(Exhaustion::BudgetExceeded("checker_work"))
    );
    assert_eq!(events[1].solver, None);
    assert_eq!(events[1].work, Work::default());
    assert_eq!(
        events[2].outcome,
        QueryOutcome::Exhausted(Exhaustion::Cancelled)
    );
    assert_eq!(events[2].solver, None);
    assert_eq!(
        events[3].outcome,
        QueryOutcome::Exhausted(Exhaustion::Cancelled)
    );
    assert_eq!(
        events[4].outcome,
        QueryOutcome::Exhausted(Exhaustion::BudgetExceeded("expression_nodes"))
    );
    for event in &events[3..] {
        assert_eq!(event.site.kind, QueryKind::W6Structure);
        assert_eq!(event.original_roots, 1);
        assert_eq!(event.solver, None);
        assert_eq!(event.work, Work::default());
    }
    Ok(())
}

#[test]
fn checked_raw_statement_keeps_origin_and_validates_even_erased_variables() -> Test {
    let program = ir(0, ID)?;
    let mut s = Solver::new();
    let mut a = RawExprArena::new();
    let input = a.declare("x", RawSort::bv(8)?);
    let output = a.declare("x", RawSort::bv(8)?);
    let tautology = a.apply(RawOp::Eq, &[input.expr(), input.expr()])?;
    let result = a.apply(RawOp::Eq, &[input.expr(), output.expr()])?;
    let escaped = a.apply(RawOp::Eq, &[output.expr(), output.expr()])?;
    let bindings = [
        (input, BoundarySlot::Parameter(ValueId(0))),
        (output, BoundarySlot::Return(0)),
    ];
    let ensures = [("returned input", result)];
    let statement = |requested| RawStatement {
        expressions: &a,
        bindings: &bindings,
        requested,
        requires: tautology,
        ensures: &ensures,
    };
    let p = Procedure::new(&mut s, &program)?;
    let before = s.len();
    let mut short = AttemptBudget::new(
        Work {
            expression_nodes: 3,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        statement(tautology).check(&mut s, p, 1, &mut short),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "expression_nodes"
        )))
    ));
    assert_eq!(s.len(), before);
    assert_eq!(s.stats().checks, 0);
    let p = Procedure::new(&mut s, &program)?;
    let checked = statement(tautology).check(&mut s, p, 1, &mut budget())?;
    let root = checked.statement().requested;
    assert_eq!(a.node(root)?.kind, RawKind::Apply(RawOp::Eq));
    assert_eq!(s.bool_value(checked.lowering().term(&s, root)?), Some(true));
    assert_eq!(
        ScopedEvidence::LiveChecked(checked.summary()).grade(),
        EvidenceGrade::LiveChecked
    );
    let p = Procedure::new(&mut s, &program)?;
    assert!(matches!(
        statement(escaped).check(&mut s, p, 1, &mut budget()),
        Err(Error::UnboundVariable(_))
    ));
    Ok(())
}

#[test]
fn over_limit_queries_and_statements_do_not_lower_terms() -> Test {
    let program = ir(0, ID)?;
    let mut raw = RawExprArena::new();
    let flag = raw.declare("flag", RawSort::Bool).expr();
    let query = QueryPlan::capture(&raw, &[flag], &[])?;
    let x = raw.declare("x", RawSort::bv(8)?);
    let byte = raw.bv(BvVal::from_u128(173, 8));
    let guard = raw.apply(RawOp::Eq, &[x.expr(), byte])?;
    for limit in [
        |s: &mut Solver| s.set_limit(Some(0)),
        |s: &mut Solver| s.set_term_limit(Some(0)),
    ] {
        let mut s = Solver::new();
        let p = Procedure::new(&mut s, &program)?;
        let statement = RawStatement {
            expressions: &raw,
            bindings: &[(x, BoundarySlot::Parameter(ValueId(0)))],
            requested: guard,
            requires: guard,
            ensures: &[],
        };
        limit(&mut s);
        let before = s.len();
        assert!(matches!(
            query.solve(&raw, &mut s, &mut budget())?,
            sat_smt::SolveResult::Unknown(sat_smt::Reason::TermLimit)
        ));
        assert_eq!(s.len(), before);
        assert!(matches!(
            statement.check(&mut s, p, 1, &mut budget()),
            Err(Error::Solver(sat_smt::Reason::TermLimit))
        ));
        assert_eq!(s.len(), before);
        assert_eq!(s.stats().checks, 0);
    }
    Ok(())
}

#[test]
fn temporary_query_roots_are_not_lost_or_left_on_the_assertion_stack() -> Test {
    let mut raw = RawExprArena::new();
    let p = raw.declare("p", RawSort::Bool).expr();
    let neg = raw.apply(RawOp::Not, &[p])?;
    let query = QueryPlan::capture(&raw, &[p], &[neg])?;
    assert_eq!(query.purpose(), &QueryPurpose::Conjunction);
    assert!(query.obligations().is_empty());
    assert_eq!(query.roots(), [p, neg]);
    assert_eq!(query.assumptions(), [neg]);
    let mut s = Solver::new();
    let before = s.len();
    let mut short = AttemptBudget::new(
        Work {
            expression_nodes: 1,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        query.solve(&raw, &mut s, &mut short),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "expression_nodes"
        )))
    ));
    assert_eq!(s.len(), before);
    assert_eq!(s.stats().checks, 0);
    let mut enough = AttemptBudget::new(
        Work {
            expression_nodes: 2,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        query.solve(&raw, &mut s, &mut enough)?,
        sat_smt::SolveResult::Unsat(_)
    ));
    assert_eq!(enough.spent().expression_nodes, 2);
    assert!(matches!(
        QueryPlan::capture(&raw, &[p], &[])?.solve(&raw, &mut s, &mut budget())?,
        sat_smt::SolveResult::Sat(_)
    ));
    let no = s.ff();
    s.assert(no);
    assert!(matches!(
        query.solve(&raw, &mut s, &mut budget()),
        Err(Error::AmbientAssertions)
    ));
    Ok(())
}

#[test]
fn solver_dimensions_are_cumulative_even_without_a_score_cap() -> Test {
    let mut raw = RawExprArena::new();
    let a = raw.declare("a", RawSort::Bool).expr();
    let b = raw.declare("b", RawSort::Bool).expr();
    let root = raw.apply(RawOp::Or, &[a, b])?;
    let query = QueryPlan::capture(&raw, &[root], &[])?;
    let mut s = Solver::new();
    s.update_config(|cfg| {
        cfg.prop_steps = 0;
        cfg.linear = None;
    });
    s.set_tick_limit(Some(1000));
    s.set_exhaustive_limit(100);
    // Three remaining points cannot cover the four Boolean assignments.
    // The fallback incurs actual CDCL work beyond the one remaining tick.
    let mut ticks = AttemptBudget::new(
        Work {
            cdcl_ticks: 2,
            exhaustive_points: 4,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert_eq!(
        ticks.charge_batch(Work {
            cdcl_ticks: 1,
            exhaustive_points: 1,
            ..Work::default()
        }),
        Ok(())
    );
    assert!(matches!(
        query.solve(&raw, &mut s, &mut ticks),
        Err(Error::Resource(Exhaustion::BudgetExceeded("cdcl_ticks")))
    ));
    assert_eq!(s.config().tick_limit, Some(1000));
    assert_eq!(s.config().exhaustive_limit, 100);
    assert_eq!(s.stats().exhaustive_points, 0);
    assert!(ticks.spent().cdcl_ticks > 2);

    let no = raw.boolean(false);
    let mut zero = AttemptBudget::new(
        Work {
            cdcl_ticks: 0,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        QueryPlan::capture(&raw, &[no], &[])?.solve(&raw, &mut s, &mut zero)?,
        sat_smt::SolveResult::Unsat(_)
    ));
    assert_eq!(zero.spent().cdcl_ticks, 0);

    let mut s = Solver::new();
    s.set_exhaustive_limit(100);
    let mut points = AttemptBudget::new(
        Work {
            exhaustive_points: 4,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        query.solve(&raw, &mut s, &mut points)?,
        sat_smt::SolveResult::Sat(_)
    ));
    assert_eq!(points.spent().exhaustive_points, 4);
    let checks = s.stats().checks;
    assert!(matches!(
        query.solve(&raw, &mut s, &mut points),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "exhaustive_points"
        )))
    ));
    assert_eq!(s.stats().checks, checks);
    assert_eq!(s.config().exhaustive_limit, 100);
    Ok(())
}

#[test]
fn independently_requested_domain_and_diagnostic_replay_share_attempt_accounting() -> Test {
    let program = ir(0, ID)?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &program)?;
    let all = s.tt();
    let one = s.bv_u64(1, 8);
    let only_one = s.eq(p.entry().value(ValueId(0))?, one);
    p.requested = only_one;
    let mut attempt = budget();
    assert!(matches!(
        p.check_requested_with_budget(&mut s, all, 1, &mut attempt),
        Err(Error::NarrowedDomain)
    ));
    assert_eq!(attempt.spent().checker_work, 2);

    p.requested = all;
    p.ensures.assert("never", s.ff());
    let mut short = AttemptBudget::new(
        Work {
            checker_work: 1,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        p.check_requested_with_replay_and_budget(&mut s, only_one, 1, 1, &mut short),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    assert_eq!(short.spent().checker_work, 1);
    let mut enough = budget();
    let failure = p.check_requested_with_replay_and_budget(&mut s, only_one, 1, 1, &mut enough);
    assert!(matches!(failure, Err(Error::Diagnostic(d))
        if d.classification == Classification::EntryReplayedCounterexample));
    assert!(enough.spent().checker_work >= 3);
    Ok(())
}

#[test]
fn procedure_charges_the_proposal_only_after_requested_inhabitation() -> Test {
    let program = ir(0, "fn @id(%x:bv64) -> bv64 { entry: ret %x }")?;
    let setup = |term_limit| -> Result<_, Error> {
        let mut s = Solver::with_config(sat_smt::Config {
            term_limit,
            ..Default::default()
        });
        let mut p = Procedure::new(&mut s, &program)?;
        let x = p.entry().value(ValueId(0))?;
        let one = s.bv_u64(1, 64);
        let eight = s.bv_u64(8, 64);
        p.requested = s.bvuge(x, one);
        p.requires = s.bvule(x, eight);
        let span = Slice::new(&mut s, p.target(), p.entry().ram(), x, one)?;
        p.layout.reads.push(span);
        let requested = s.eq(x, one);
        let empty = s.ff();
        Ok((s, p, requested, empty))
    };

    let (mut s, p, requested, _) = setup(u64::MAX)?;
    let start = s.len() as u64;
    let mut ample = budget();
    let summary = p.check_requested_with_budget(&mut s, requested, 1, &mut ample)?;
    let nodes = s.len() as u64 - start;
    assert_eq!(ample.spent().expression_nodes, nodes);
    let conditions = s.and2(p.requires, p.layout.reads[0].valid());
    assert_eq!(summary.proposed(), s.and2(p.requested, conditions));

    for (dimension, limits, score) in [
        (
            "expression_nodes",
            Work {
                expression_nodes: nodes - 1,
                ..Work::UNLIMITED
            },
            u64::MAX,
        ),
        ("score", Work::UNLIMITED, ample.spent().score() - 1),
    ] {
        let (mut s, p, requested, _) = setup(u64::MAX)?;
        let mut short = AttemptBudget::new(limits, score);
        assert!(matches!(
            p.check_requested_with_budget(&mut s, requested, 1, &mut short),
            Err(Error::Resource(Exhaustion::BudgetExceeded(field))) if field == dimension
        ));
    }

    let (mut s, p, _, empty) = setup(start)?;
    assert_eq!(s.len() as u64, s.config().term_limit);
    let mut tight = budget();
    assert!(matches!(
        p.check_requested_with_budget(&mut s, empty, 1, &mut tight),
        Err(Error::EmptyDomain(Origin::Entry))
    ));
    assert_eq!(tight.spent().expression_nodes, 0);
    Ok(())
}

#[test]
fn diagnostic_replay_counts_concrete_returns_against_the_live_node_cap() -> Test {
    let program = ir(
        0,
        "fn @toggle(%x:bv8) -> bv8 { entry: %y:bv8 = xor %x, 85:bv8\n ret %y }",
    )?;
    let run = |live_nodes, steps| -> Result<_, Error> {
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &program)?;
        let input = s.bv_u64(0xb1, 8);
        p.requested = s.eq(p.entry().value(ValueId(0))?, input);
        p.ensures.assert("never", s.ff());
        let mut attempt = budget().with_peaks(Peaks {
            live_nodes,
            retained_bytes: u64::MAX,
        });
        let result =
            p.check_requested_with_replay_and_budget(&mut s, p.requested, 1, steps, &mut attempt);
        Ok((result, attempt.peaks().live_nodes, s.len() as u64))
    };

    // The symbolic queries fit exactly; only replay interns 0xb1 ^ 0x55.
    let (short, _, query_peak) = run(u64::MAX, 0)?;
    assert!(matches!(short, Err(Error::Diagnostic(d))
        if d.classification == Classification::InconclusiveReplay));
    let (capped, capped_peak, capped_nodes) = run(query_peak, 2)?;
    assert!(matches!(capped, Err(Error::Diagnostic(d))
        if d.classification == Classification::InconclusiveReplay));
    assert!(capped_peak <= query_peak && capped_nodes <= query_peak);
    let (replayed, peak, nodes) = run(u64::MAX, 2)?;
    assert!(matches!(replayed, Err(Error::Diagnostic(d))
        if d.classification == Classification::EntryReplayedCounterexample));
    assert_eq!(peak, nodes);
    Ok(())
}

#[test]
fn ir_steps_gate_domain_queries_and_count_each_join_visit() -> Test {
    let program = ir(
        0,
        "fn @branch(%b:bv1) -> bv8 { entry: br_if %b, left, right
         left: jump join
         right: jump join
         join: %v:bv8 = add 1:bv8, 2:bv8
         ret %v }",
    )?;
    let mut s = Solver::new();
    let p = Procedure::new(&mut s, &program)?;
    for ir_steps in 0..=2 {
        let mut attempt = AttemptBudget::new(
            Work {
                ir_steps,
                ..Work::UNLIMITED
            },
            u64::MAX,
        );
        let result = p.check_with_budget(&mut s, 6, &mut attempt);
        if ir_steps == 2 {
            result?;
        } else {
            assert!(matches!(
                result,
                Err(Error::Resource(Exhaustion::BudgetExceeded("ir_steps")))
            ));
        }
        assert_eq!(attempt.spent().ir_steps, ir_steps);
        if ir_steps == 0 {
            assert_eq!(s.stats().checks, 0);
        }
    }
    Ok(())
}

#[test]
fn retained_budget_counts_the_summary_and_only_reachable_lowering_entries() -> Test {
    let program = ir(0, ID)?;
    let mut s = Solver::new();
    let mut summary_budget = budget();
    Procedure::new(&mut s, &program)?.check_with_budget(&mut s, 1, &mut summary_budget)?;
    let summary_bytes = summary_budget.peaks().retained_bytes;
    let limit = |retained_bytes| {
        budget().with_peaks(Peaks {
            live_nodes: u64::MAX,
            retained_bytes,
        })
    };
    let mut large = Procedure::new(&mut s, &program)?;
    large.assume_environment("x".repeat(8192));
    assert!(matches!(
        large.check_with_budget(&mut s, 1, &mut limit(summary_bytes)),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "retained_bytes"
        )))
    ));

    let mut raw = RawExprArena::new();
    let unused = raw.declare("unused", RawSort::bv(8)?);
    for _ in 0..10_000 {
        raw.declare("dead", RawSort::Bool);
    }
    let yes = raw.boolean(true);
    let bindings = [(unused, BoundarySlot::Parameter(ValueId(0)))];
    let statement = || RawStatement {
        expressions: &raw,
        bindings: &bindings,
        requested: yes,
        requires: yes,
        ensures: &[],
    };
    let p = Procedure::new(&mut s, &program)?;
    assert!(matches!(
        statement().check(&mut s, p, 1, &mut limit(summary_bytes)),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "retained_bytes"
        )))
    ));
    let mut tight = limit(summary_bytes + 512);
    let p = Procedure::new(&mut s, &program)?;
    let checked = statement().check(&mut s, p, 1, &mut tight)?;
    assert_eq!(
        checked.lowering().term(&s, unused.expr()),
        Err(Error::InvalidTerm)
    );
    assert_eq!(checked.lowering().term(&s, yes)?, s.tt());
    assert_eq!(tight.spent().expression_nodes, 1);
    Ok(())
}

#[test]
fn exhaustion_is_not_a_counterexample_and_packed_work_is_not_charged_twice() -> Test {
    let program = ir(0, ID)?;
    let mut s = Solver::new();
    let p = Procedure::new(&mut s, &program)?;
    let mut ample = budget();
    let summary = p.check_with_budget(&mut s, 1, &mut ample)?;
    assert_eq!(summary.termination(), TerminationStatus::Total);
    assert!(ample.peaks().retained_bytes > 0);
    let mut no_plan = budget().with_peaks(Peaks {
        live_nodes: u64::MAX,
        retained_bytes: 0,
    });
    assert!(matches!(
        p.check_with_budget(&mut s, 1, &mut no_plan),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "retained_bytes"
        )))
    ));
    let mut limited = AttemptBudget::new(
        Work {
            checker_work: 1,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        p.check_with_budget(&mut s, 1, &mut limited),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    assert_eq!(limited.spent().checker_work, 1);
    let mut score = AttemptBudget::new(Work::UNLIMITED, 11);
    assert_eq!(
        score.charge_batch(Work {
            linear_work: 7,
            gf2_packed_work: 6,
            sat_gates: 1,
            ..Work::default()
        }),
        Ok(())
    );
    assert_eq!(score.spent().score(), 11);
    assert_eq!(
        score.charge_batch(Work {
            cdcl_ticks: 2,
            ..Work::default()
        }),
        Err(Exhaustion::BudgetExceeded("score"))
    );
    assert_eq!(score.spent().score(), 13);
    let mut peak = budget().with_peaks(Peaks {
        live_nodes: 10,
        retained_bytes: 20,
    });
    assert_eq!(
        peak.reserve(
            Work::default(),
            Peaks {
                live_nodes: 9,
                retained_bytes: 21
            }
        ),
        Err(Exhaustion::BudgetExceeded("retained_bytes"))
    );
    peak.cancellation().store(true, Ordering::Relaxed);
    assert!(matches!(
        p.check_with_budget(&mut s, 1, &mut peak),
        Err(Error::Resource(Exhaustion::Cancelled))
    ));
    Ok(())
}

#[test]
fn replay_requires_the_original_call_root_and_a_single_bounded_dispatch_path() -> Test {
    let root = ir(
        0,
        "fn @root() -> () { entry: call 0:bv32, 4:bv64, next\n next: ret }",
    )?;
    let child = ir(
        4,
        "fn @child() -> () { entry: write_reg[0,bv8] 1:bv8\n ret }",
    )?;
    let reference = parse("fn @one() -> bv8 { entry: ret 1:bv8 }")?;
    let mut contract = spec::Contract {
        registers: [(RegId(0), spec::WordInit::Full(Width::B8))].into(),
        symbolic_undefined_flags: true,
        outputs: vec![(spec::Output::Register(RegId(0)), spec::Output::Return(0))],
        ..Default::default()
    };
    let requests = [r::Request::verification(
        child.clone(),
        reference.clone(),
        contract.clone(),
        r::ExactMethod::ExactSmtUnsat,
    )?];
    let dir = std::env::temp_dir().join(format!("ir-sat-spine-calls-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let admitted = r::publish(&dir, &requests).and_then(|_| r::admit(&dir, &requests));
    std::fs::remove_dir_all(&dir)?;
    contract.calls = Some(admitted?.calls(&root, &contract)?.into());
    let case = spec::Case {
        registers: [(RegId(0), Bits::from_u64(Width::B8, 0))].into(),
        memory: vec![],
    };
    let compare = |p: &r::Program, c: &spec::Contract, blocks| {
        ReplayService::compare(p, &reference, c, &case, &[], blocks)
    };
    assert!(!compare(&root, &contract, 3)?.differs());
    assert!(
        compare(&root, &contract, 2)
            .expect_err("call and continuation")
            .contains("block budget")
    );
    assert_eq!(
        ReplayService::cuts(&root, &contract, &case, &[], &[BlockId(1)], 1, 3)?.len(),
        1
    );
    for other in [
        ir(0, "fn @root() -> () { entry: ret }")?,
        r::Program::supplied(
            at(0),
            r::MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            root.original().function().clone(),
        )?,
    ] {
        assert_eq!(
            compare(&other, &contract, 3).expect_err("substituted root"),
            "original call root mismatch"
        );
        assert_eq!(
            ReplayService::cuts(&other, &contract, &case, &[], &[], 0, 3)
                .expect_err("substituted root"),
            "original call root mismatch"
        );
    }
    let mut plan = spec::SiteAxiomPlan::default();
    plan.callee_bodies
        .insert(at(4), child.original().function().clone().into());
    contract.site_axioms = Some(plan.into());
    assert!(
        compare(&root, &contract, 3)
            .expect_err("unbound plan")
            .contains("site axioms")
    );
    assert!(
        ReplayService::cuts(&root, &contract, &case, &[], &[], 0, 3)
            .expect_err("unbound plan")
            .contains("site axioms")
    );
    Ok(())
}

#[test]
fn original_replay_requires_bound_predicates_and_checks_additional_live_guards() -> Test {
    let predicate = |source| {
        r::Predicate::check(
            ir(8, source)?.shared_original(),
            Box::default(),
            r::Moment::Entry,
            &Default::default(),
            &[],
        )
    };
    let yes = predicate("fn @yes() -> bv1 { entry: ret 1:bv1 }")?;
    let no = predicate("fn @no() -> bv1 { entry: ret 0:bv1 }")?;
    let requires = |p: &r::Predicate| {
        Some(wire::PreconditionRecord {
            conjuncts: vec![wire::RequirementRecord::Predicate(wire::PredicateRecord {
                body: *r::ir_key(p.body().function()).bytes(),
                arguments: vec![],
            })],
        })
    };
    let witness = |body: &r::OriginalBodies| r::Witness {
        subject: body.subject(),
        initial: Default::default(),
        replies: Box::default(),
    };

    let mut d = domain();
    d.requires = requires(&no);
    let unbound =
        r::OriginalBodies::new(at(0), [ir(0, ID)?], observation(&d), d, Default::default())?;
    assert!(matches!(
        unbound.replay(witness(&unbound), None, Default::default()),
        Err(r::Refusal::UnprovedGuard)
    ));

    use arch_common::registers::gba::{LR, SP, THUMB};
    let entry = Address {
        context: THUMB,
        pc: 0x0800_0000,
    };
    let bx_lr = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        entry.pc,
        &0x4770_u16.to_le_bytes(),
        entry,
    )?;
    let d = wire::Domain {
        registers: [(SP, 0x0300_7f00_u32), (LR, 0x0800_1001)]
            .into_iter()
            .map(|(reg, value)| wire::RegisterDomain {
                reg,
                width: Width::B32,
                init: wire::RegisterInit::Fixed {
                    bytes: value.to_le_bytes().to_vec(),
                },
            })
            .collect(),
        requires: requires(&yes),
        ..domain()
    };
    let mut o = observation(&d);
    o.registers = Box::default();
    o.returned = Box::default();
    let build = |body: &r::Program, additional| {
        let mut conjuncts = vec![
            r::Requirement::StackCongruent,
            r::Requirement::Predicate(yes.clone()),
            r::Requirement::ValidReturnToken,
        ];
        conjuncts.extend(additional);
        r::OriginalBodies::new(
            entry,
            [body.clone()],
            o.clone(),
            d.clone(),
            r::Precondition {
                conjuncts: conjuncts.into(),
            },
        )
    };
    let specialized = r::Program::lift(
        r::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &Specialized,
        entry.pc,
        &0x4770_u16.to_le_bytes(),
        entry,
    )?;
    let valid = build(&bx_lr, None)?;
    let restricted = build(&specialized, None)?;
    assert_eq!(valid.subject(), restricted.subject());
    let run = ReplayService::entry(&valid, witness(&valid), None, Default::default())?;
    assert_eq!(run.identity(), valid.identity());
    assert_eq!(run.identity().wire(), valid.subject());
    assert_eq!(run.identity().originals(), &[SubjectKey::new(&bx_lr)]);
    let independence = r::ReplayClaim::Independent {
        point: r::ReplayPoint {
            owner: entry,
            site: Site::Term(BlockId(0)),
            phase: r::Phase::Before,
            occurrence: 0,
        },
        probe: r::Probe::Reached,
        varied: Default::default(),
    };
    assert!(matches!(
        valid.refute_pair(
            &restricted,
            [witness(&valid), witness(&restricted)],
            &independence,
            r::InputCoupling::Exact,
            Default::default(),
        ),
        r::Answer::Inconclusive(r::Refusal::BodyMismatch)
    ));
    let pair = ReplayService::coupled(
        &valid,
        &restricted,
        [witness(&valid), witness(&restricted)],
        r::InputCoupling::Exact,
        Default::default(),
    )?;
    assert!(!pair.differs());
    let (first, second) = pair.runs();
    assert_eq!(first.identity(), run.identity());
    assert_eq!(
        second.identity().originals(),
        &[SubjectKey::new(&specialized)]
    );
    assert_ne!(first.identity(), second.identity());
    assert_eq!(
        first.observation().target,
        Some(Address {
            context: THUMB,
            pc: 0x0800_1000
        })
    );
    let excluded = build(&bx_lr, Some(r::Requirement::Predicate(no)))?;
    assert_eq!(
        valid.identity().originals(),
        excluded.identity().originals()
    );
    assert_ne!(valid.identity(), excluded.identity());
    assert!(matches!(
        excluded.replay(witness(&excluded), None, Default::default()),
        Err(r::Refusal::UnprovedGuard)
    ));
    Ok(())
}

fn choice(visit: u32, value: u16) -> spec::ChoiceEntry {
    spec::ChoiceEntry {
        binary: true,
        root_context: 0,
        root_pc: 0x1000,
        call_path: vec![],
        site_is_term: false,
        site_block: 1,
        site_index: 0,
        visit,
        width: 16,
        value,
    }
}

#[test]
fn replay_records_dynamic_choices_visits_and_rejects_incomplete_or_out_of_domain_runs() -> Test {
    let program = ir(
        0x1000,
        "fn @draw() -> bv16 { entry: jump head(1:bv1,0:bv16)
        head(%again:bv1,%sum:bv16): %v:bv16 = read_input[0,bv16]
        %next:bv16 = add %sum,%v
        br_if %again,head(0:bv1,%next),done
        done: ret %next }",
    )?;
    let reference = parse("fn @ref() -> bv16 { entry: ret 11:bv16 }")?;
    let mut contract = spec::Contract {
        symbolic_undefined_flags: true,
        outputs: vec![(spec::Output::Return(0), spec::Output::Return(0))],
        ..Default::default()
    };
    let case = spec::Case {
        registers: Default::default(),
        memory: vec![],
    };
    let draws = [choice(0, 7), choice(1, 5)];
    let compare = |tape: &[spec::ChoiceEntry]| {
        ReplayService::compare(&program, &reference, &contract, &case, tape, 4)
    };
    let replay = compare(&[draws[1].clone(), draws[0].clone()])?;
    assert_eq!(replay.choices, draws);
    assert_eq!(replay.actual.outputs[0].low_u64(), 12);
    assert!(replay.differs());
    assert!(compare(&draws[..1]).is_err());
    let mut wrong_root = draws.clone();
    for draw in &mut wrong_root {
        draw.root_pc = 0;
    }
    assert!(compare(&wrong_root).is_err());
    assert!(ReplayService::cuts(&program, &contract, &case, &wrong_root, &[], 0, 4).is_err());
    assert!(compare(&[draws[0].clone(), draws[0].clone()]).is_err());
    assert!(compare(&[draws[0].clone(), draws[1].clone(), choice(2, 1)]).is_err());
    let cuts = |visits, blocks| {
        ReplayService::cuts(
            &program,
            &contract,
            &case,
            &draws,
            &[BlockId(1)],
            visits,
            blocks,
        )
    };
    let visits = cuts(2, 4)?;
    assert_eq!(
        visits
            .iter()
            .map(|v| v.params[1].low_u64())
            .collect::<Vec<_>>(),
        [0, 7]
    );
    assert!(cuts(1, 4).is_err());
    assert!(cuts(2, 3).is_err());
    contract.registers.insert(
        RegId(0),
        spec::WordInit::Fixed(Bits::from_u64(Width::B8, 1)),
    );
    assert!(ReplayService::compare(&program, &reference, &contract, &case, &draws, 4).is_err());
    let live = spec::Case {
        registers: [(RegId(0), Bits::from_u64(Width::B8, 1))].into(),
        memory: vec![],
    };
    let false_predicate = r::Predicate::check(
        ir(8, "fn @never() -> bv1 { entry: ret 0:bv1 }")?.shared_original(),
        Box::default(),
        r::Moment::Entry,
        &Default::default(),
        &[],
    )?;
    contract.requires = Some(r::Precondition {
        conjuncts: Box::new([r::Requirement::Predicate(false_predicate)]),
    });
    assert!(
        ReplayService::compare(&program, &reference, &contract, &live, &draws, 4)
            .expect_err("guard")
            .contains("preconditions")
    );
    assert!(
        ReplayService::cuts(&program, &contract, &live, &draws, &[], 0, 4)
            .expect_err("guard")
            .contains("preconditions")
    );
    Ok(())
}

#[test]
fn paired_replay_runs_the_original_callee_and_couples_real_host_draws() -> Test {
    let build = |increment| -> Result<_, r::Refusal> {
        let root = ir(
            0,
            "fn @root() -> bv8 { entry: call 0:bv32, 4:bv64, next
            next: %r:bv8 = read_reg[0,bv8]\n ret %r }",
        )?;
        let callee = ir(
            4,
            &format!(
                "fn @child() -> () {{ entry: %v:bv8 = read_input[3,bv8]
            %y:bv8 = add %v, {increment}:bv8\n write_reg[0,bv8] %y\n ret }}"
            ),
        )?;
        let d = domain();
        r::OriginalBodies::new(
            at(0),
            [root, callee],
            observation(&d),
            d,
            Default::default(),
        )
    };
    let left = build(1)?;
    let right = build(2)?;
    let witness = |body: &r::OriginalBodies, draw| -> Result<_, r::Refusal> {
        let call = r::CallOccurrence {
            site: *body.invocation(at(0), BlockId(0), at(4))?.site(),
            occurrence: 0,
        };
        let key = r::EventKey {
            invocation: r::InvocationPath(Box::new([call])),
            site: Site::Inst(BlockId(0), 0),
            ordinal: 0,
        };
        Ok(r::Witness {
            subject: body.subject(),
            initial: Default::default(),
            replies: Box::new([r::RecordedReply {
                key,
                reply: r::Reply::Input {
                    source: 3,
                    value: Bits::from_u64(Width::B8, draw),
                },
            }]),
        })
    };
    let point = r::ReplayPoint {
        owner: at(4),
        site: Site::Inst(BlockId(0), 1),
        phase: r::Phase::After,
        occurrence: 0,
    };
    let prefix = ReplayService::entry(&left, witness(&left, 9)?, Some(point), Default::default())?;
    assert_eq!(
        prefix.observation().value(r::Probe::Result(0)),
        Some(Bits::from_u64(Width::B8, 10))
    );
    assert_eq!(
        ScopedEvidence::ConcreteReplay(&prefix).grade(),
        EvidenceGrade::ConcreteReplay
    );
    assert_eq!(prefix.observation().exit, None);
    let pair = |b, draw| {
        ReplayService::coupled(
            &left,
            b,
            [
                witness(&left, 9).expect("left"),
                witness(b, draw).expect("right"),
            ],
            r::InputCoupling::Exact,
            Default::default(),
        )
    };
    let result = pair(&right, 9)?;
    assert!(result.differs());
    let (first, second) = result.runs();
    assert_eq!(first.observation().returned[0].low_u64(), 10);
    assert_eq!(second.observation().returned[0].low_u64(), 11);
    assert_eq!(first.consumed_replies()[0].key.ordinal, 0);
    assert!(!pair(&left, 9)?.differs());
    assert!(matches!(pair(&right, 10), Err(r::Refusal::HostMismatch)));
    assert!(matches!(
        ReplayService::entry(
            &left,
            witness(&left, 9)?,
            None,
            r::ReplayLimits { steps: 1, depth: 0 }
        ),
        Err(r::Refusal::Budget(_))
    ));
    Ok(())
}
