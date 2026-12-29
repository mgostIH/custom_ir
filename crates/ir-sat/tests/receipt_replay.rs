//! Original-body replay: no proof producer or replacement function in the oracle.
use ir_core::{
    ast::{BarrierReason, Bits, BlockId, ContextId, RegId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_sat::receipt::*;
use std::sync::Arc;
use wire::{Domain, Region, RegionKind};

fn at(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
fn byte(v: u64) -> Bits {
    Bits::from_u64(Width::B8, v)
}
fn domain() -> Domain {
    Domain {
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
fn observation(d: &Domain) -> Observation {
    Observation {
        registers: Box::new([RegId(0)]),
        returned: Box::new([]),
        words: Box::new([]),
        exits: ExitObservation::AllFinite,
        host: HostContract {
            address: AddressRule::Flat64,
            immutable_write: ImmutableWrite::FaultWholeAccess,
            fault: FaultPolicy::ObservableFirstAccess,
            stack: StackPolicy::Flat,
            events: EventPolicy::OrderedHost,
            memory: MemoryObservation::PublicAtEventsAndFinal,
            mapping: d.key(),
            policy_version: VERSION.memory,
        },
    }
}
fn ir(pc: u64, s: &str) -> Program {
    Program::supplied(
        at(pc),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        parse(s).expect("IR"),
    )
    .expect("verified")
}
fn bodies(s: &str, children: &[(u64, &str)]) -> OriginalBodies {
    let root = ir(0, s);
    let d = domain();
    let mut o = observation(&d);
    o.returned = root.original().function().returns.clone().into();
    OriginalBodies::new(
        at(0),
        std::iter::once(root).chain(children.iter().map(|&(pc, s)| ir(pc, s))),
        o,
        d,
        Precondition::default(),
    )
    .expect("closure")
}
fn witness(b: &OriginalBodies, v: u64) -> Witness {
    Witness {
        subject: b.subject(),
        initial: InitialState {
            registers: [(RegId(0), byte(v))].into(),
            ..Default::default()
        },
        replies: Box::new([]),
    }
}
fn input(site: Site, ordinal: u64, v: u64) -> RecordedReply {
    RecordedReply {
        key: EventKey {
            invocation: InvocationPath::default(),
            site,
            ordinal,
        },
        reply: Reply::Input {
            source: 3,
            value: byte(v),
        },
    }
}
fn run(b: &OriginalBodies, w: Witness) -> Result<ReplayedRun, Refusal> {
    b.replay(w, None, ReplayLimits::default())
}
fn event_bodies(src: &str, policy: EventPolicy) -> OriginalBodies {
    let d = domain();
    let mut o = observation(&d);
    o.host.events = policy;
    match policy {
        EventPolicy::Reject | EventPolicy::OrderedStores => {
            o.host.immutable_write = ImmutableWrite::RejectContractViolation;
            o.host.fault = FaultPolicy::RequireCompletion;
            o.host.memory = MemoryObservation::Selected;
        }
        EventPolicy::HiddenHost => {
            o.host.immutable_write = ImmutableWrite::IgnoreCoveredBytes;
            o.host.fault = FaultPolicy::NormalExecutions;
            o.host.memory = MemoryObservation::None;
        }
        EventPolicy::TrapNotifications => o.host.memory = MemoryObservation::None,
        EventPolicy::OrderedHost => (),
    }
    OriginalBodies::new(at(0), [ir(0, src)], o, d, Precondition::default()).expect("event contract")
}

#[test]
fn forbidden_notifications_and_inputs_are_not_silent_transitions() {
    for policy in [EventPolicy::Reject, EventPolicy::OrderedStores] {
        let draw = input(Site::Inst(BlockId(0), 0), 0, 9);
        for (op, reply) in [("trap[2]", None), ("%v:bv8 = read_input[3,bv8]", Some(draw))] {
            let b = event_bodies(&format!("fn @blocked() -> () {{ entry: {op}\n ret }}"), policy);
            let mut w = witness(&b, 0);
            w.replies = reply.into_iter().collect();
            assert!(matches!(run(&b, w), Err(Refusal::Invalid(e)) if e.contains("host request not permitted")));
            assert!(matches!(Transition::new(&b).check(), Err(Refusal::UnsupportedOperation)));
        }
    }
}

#[test]
fn hidden_events_still_advance_host_ordinals_without_consuming_trap_replies() -> Result<(), Refusal> {
    use ir_core::ast::TrapReason::Arch;
    use ir_sat::equiv::ObservationKind::{ReadInput, Trap};
    let draw = "%first:bv8 = read_input[3,bv8]";
    let program = |prefix: &str| format!("fn @draw() -> () {{ entry:
        {prefix}
        %last:bv8 = read_input[3,bv8]
        write_reg[0,bv8] %last
        ret }}");
    let prefix = format!("{draw}\n trap[2]");
    for policy in [EventPolicy::OrderedHost, EventPolicy::TrapNotifications, EventPolicy::HiddenHost] {
        let b = event_bodies(&program(&prefix), policy);
        let mut w = witness(&b, 0);
        w.replies = Box::new([input(Site::Inst(BlockId(0), 0), 0, 11), input(Site::Inst(BlockId(0), 2), 2, 22)]);
        let result = run(&b, w.clone())?;
        assert_eq!(result.observation().registers[&RegId(0)], byte(22));
        let events: Vec<_> = result.observation().events.iter().map(|e| (e.key.ordinal, e.request)).collect();
        let input = ReadInput(3, Width::B8);
        let trap = Trap(Arch(2));
        if policy == EventPolicy::OrderedHost {
            assert_eq!(events, [(0, input), (1, trap), (2, input)]);
        } else if policy == EventPolicy::TrapNotifications {
            assert_eq!(events, [(1, trap)]);
        } else {
            assert!(events.is_empty());
        }
        w.replies[1].key.ordinal = 1;
        assert!(matches!(run(&b, w), Err(Refusal::Invalid(e)) if e.contains("reply occurrence mismatch")));

        let compare = |prefix: &str| Transition::new(&b).check_model(ir(0, &program(prefix)).original());
        // A hidden read's source is not observable. The second read is still
        // coupled by its host ordinal, independent of the visible event count.
        let mismatch = Err(Refusal::UnavailableProof);
        let changed_read = compare(&prefix.replace("[3,bv8]", "[4,bv8]"));
        let changed_trap = compare(&prefix.replace("trap[2]", "trap[3]"));
        let moved_trap = compare(&format!("trap[2]\n {draw}"));
        if policy == EventPolicy::OrderedHost {
            assert_eq!(changed_read, mismatch);
        } else {
            changed_read?;
        }
        if policy == EventPolicy::HiddenHost {
            changed_trap?;
            moved_trap?;
        } else {
            assert_eq!(changed_trap, mismatch);
            assert_eq!(moved_trap, mismatch);
        }
        assert_eq!(compare(draw), mismatch);
    }
    Ok(())
}

const CALLER: &str = "fn @root() -> (bv8,bv8,bv8) { entry:
  %live:bv8 = read_reg[0,bv8]
  call 0:bv32, 4:bv64, next(%live)
 next(%arg:bv8):
  %n:bv8 = add %live,%arg
  %first:bv8 = read_mem[bv8,le,align=1] 8:bv64
  call 0:bv32, 4:bv64, done
 done:
  %last:bv8 = read_reg[0,bv8]
  ret %n,%first,%last }";
const MIDDLE: &str = "fn @middle() -> () { entry: call 0:bv32, 8:bv64, end\n end: ret }";
const LEAF: &str = "fn @leaf() -> () { entry:
  %v:bv8 = read_input[3,bv8]
  write_reg[0,bv8] %v
  write_mem[bv8,le,align=1] 8:bv64,%v
  ret }";
#[test]
fn suspended_ssa_live_ins_edge_arguments_ram_and_nested_cursor() -> Result<(), Refusal> {
    let b = bodies(CALLER, &[(4, MIDDLE), (8, LEAF)]);
    let mut w = witness(&b, 7);
    let occurrence = |caller, block, target| -> Result<_, Refusal> {
        Ok(CallOccurrence {
            site: *b.invocation(at(caller), BlockId(block), at(target))?.site(),
            occurrence: 0,
        })
    };
    let mut tape = Vec::new();
    for i in 0..2 {
        let mut r = input(Site::Inst(BlockId(0), 0), i, 31 + i);
        r.key.invocation = InvocationPath(Box::new([
            occurrence(0, i as u32, 4)?,
            occurrence(4, 0, 8)?,
        ]));
        tape.push(r);
    }
    w.replies = tape.into();
    let result = run(&b, w.clone())?;
    assert_eq!(
        result.observation().returned.as_ref(),
        [byte(14), byte(31), byte(32)]
    );
    assert_eq!(result.observation().memory[&8], 32);
    assert_eq!(result.observation().events[1].memory[&8], 31);
    assert_eq!(result.observation().events[0].key.ordinal, 0);
    assert_eq!(result.observation().events[1].key.ordinal, 1);
    for limits in [
        ReplayLimits { steps: 7, depth: 2 },
        ReplayLimits {
            steps: 100,
            depth: 1,
        },
    ] {
        assert!(matches!(
            b.replay(w.clone(), None, limits),
            Err(Refusal::Budget(_))
        ));
    }
    let mut wrong = w.clone();
    wrong.replies[1].key.invocation = w.replies[0].key.invocation.clone();
    assert!(run(&b, wrong).is_err());
    w.replies[1].key.invocation.0[1].occurrence = 1;
    assert!(run(&b, w).is_err());
    Ok(())
}

#[test]
fn dynamic_replies_device_request_and_barrier_bank_are_checked() -> Result<(), Refusal> {
    let b = bodies(
        "fn @draw() -> (bv8,bv8) { entry: jump draw(1:bv1,0:bv8)
    draw(%again:bv1,%sum:bv8): %v:bv8 = read_input[3,bv8]
      %next:bv8 = add %sum,%v
      br_if %again,draw(0:bv1,%next),done
    done: barrier[fence]
      %r:bv8 = read_reg[0,bv8]
      ret %next,%r }",
        &[],
    );
    let mut w = witness(&b, 1);
    let draw = Site::Inst(BlockId(1), 0);
    let mut barrier = input(Site::Inst(BlockId(2), 0), 2, 0);
    barrier.reply = Reply::Barrier {
        reason: BarrierReason::Fence,
        registers: [(RegId(0), byte(1))].into(),
    };
    w.replies = Box::new([input(draw, 0, 5), input(draw, 1, 7), barrier]);
    let r = run(&b, w.clone())?;
    assert_eq!(r.observation().returned.as_ref(), [byte(12), byte(1)]);
    assert_eq!(r.observation().events[2].registers[&RegId(0)], byte(1));
    for i in 0..10 {
        let mut bad = w.clone();
        match i {
            0 => {
                bad.replies[0].reply = Reply::Input {
                    source: 3,
                    value: Bits::from_u64(Width::B32, 5),
                }
            }
            1 => {
                bad.replies[0].reply = Reply::Input {
                    source: 4,
                    value: byte(5),
                }
            }
            2 => bad.replies.swap(0, 1),
            3 => bad.replies[0].key.site = Site::Term(BlockId(1)),
            4 => bad.replies = bad.replies[..2].into(),
            5 => bad.replies = [&bad.replies[..], &bad.replies[..1]].concat().into(),
            6 => bad.replies[2].reply = Reply::Barrier {
                reason: BarrierReason::Fence, registers: [(RegId(0), byte(42))].into(),
            },
            7 => bad.replies[0].reply = bad.replies[2].reply.clone(),
            8 => {
                bad.replies[2].reply = Reply::Barrier {
                    reason: BarrierReason::Fence,
                    registers: Default::default(),
                }
            }
            _ => {
                bad.replies[2].reply = Reply::Barrier {
                    reason: BarrierReason::Arch(1),
                    registers: [(RegId(0), byte(42))].into(),
                }
            }
        }
        assert!(run(&b, bad).is_err(), "mutation {i}");
    }
    Ok(())
}

#[test]
fn synthetic_device_poststate_cannot_refute_an_assertion() {
    let b = bodies("fn @device() -> () { entry: device_write[9,bv8] 7:bv8\n ret }", &[]);
    let mut w = witness(&b, 1);
    let mut reply = input(Site::Inst(BlockId(0), 0), 0, 0);
    reply.reply = Reply::Device { port: 9, payload: Some(byte(7)), value: None, registers: [(RegId(0),byte(23))].into() };
    w.replies = Box::new([reply]);
    let claim = ReplayClaim::Equals { point: None, probe: Probe::Register(RegId(0)), expected: byte(1) };
    assert!(matches!(b.refute(w, &claim, &byte(23), Default::default()), Answer::Inconclusive(_)));
}

#[test]
fn exact_phase_entry_reachability_and_model_agreement_before_refutation() {
    let b = bodies(
        "fn @p() -> () { entry: %in:bv8 = read_reg[0,bv8]
        %always:bv1 = eq %in,%in
        br_if %always,live,cut
        live: write_reg[0,bv8] 9:bv8
        ret
        cut: write_reg[0,bv8] 8:bv8
        ret }",
        &[],
    );
    let w = witness(&b, 1);
    let point = ReplayPoint {
        owner: at(0),
        site: Site::Inst(BlockId(1), 0),
        phase: Phase::After,
        occurrence: 0,
    };
    let check = |p, model, expected| {
        b.refute(
            w.clone(),
            &ReplayClaim::Equals {
                point: Some(p),
                probe: Probe::Register(RegId(0)),
                expected: byte(expected),
            },
            &byte(model),
            Default::default(),
        )
    };
    let Answer::Refuted(c) = check(point, 9, 8) else {
        panic!("missing concrete failure")
    };
    assert_eq!(c.runs().0.observation().exit, None);
    assert_eq!(c.violation(), &Violation::Assertion);
    for (p, value, expected) in [
        (point, 7, 8),
        (point, 9, 9),
        (
            ReplayPoint {
                phase: Phase::Before,
                ..point
            },
            9,
            8,
        ),
        (
            ReplayPoint {
                site: Site::Inst(BlockId(2), 0),
                ..point
            },
            8,
            9,
        ),
        (
            ReplayPoint {
                occurrence: 1,
                ..point
            },
            9,
            8,
        ),
    ] {
        assert!(matches!(check(p, value, expected), Answer::Inconclusive(_)));
    }
}

#[test]
fn missing_original_havoc_infinite_loop_and_stale_child_are_not_witnesses() {
    assert!(matches!(
        OriginalBodies::new(
            at(0),
            [],
            observation(&domain()),
            domain(),
            Precondition::default()
        ),
        Err(Refusal::BodyMismatch)
    ));
    let b = bodies(MIDDLE, &[]);
    assert_eq!(
        run(&b, witness(&b, 0)).expect_err("missing callee"),
        Refusal::UnresolvedTarget
    );
    let b = bodies(
        MIDDLE,
        &[(
            8,
            "fn @dead() -> () {entry: %x:bv8 = havoc[bv8]\n write_reg[0,bv8] %x\n ret }",
        )],
    );
    assert!(run(&b, witness(&b, 0)).is_err());
    let changed = bodies(MIDDLE, &[(8, "fn @other() -> () {entry: ret }")]);
    assert_eq!(
        run(&changed, witness(&b, 0)).expect_err("changed child"),
        Refusal::BodyMismatch
    );
    let looping = bodies(
        "fn @forever() -> () { entry: jump more\n more: jump more }",
        &[],
    );
    let claim = ReplayClaim::Equals {
        point: None,
        probe: Probe::Register(RegId(0)),
        expected: byte(2),
    };
    assert!(matches!(
        looping.refute(
            witness(&looping, 1),
            &claim,
            &byte(1),
            ReplayLimits { steps: 4, depth: 1 }
        ),
        Answer::Inconclusive(Refusal::Budget(_))
    ));
}

#[test]
fn child_fault_and_unmatched_exit_never_enter_continuation() -> Result<(), Refusal> {
    let caller = "fn @caller() -> () {entry: call 0:bv32, 4:bv64, next\n next: write_mem[bv8,le,align=1] 2:bv64, 99:bv8\n ret }";
    for end in [
        "indirect_jump 0:bv32, 7:bv64",
        "write_mem[bv16,be,align=2] 3:bv64, 5:bv16\n ret",
    ] {
        let b = bodies(
            caller,
            &[(
                4,
                &format!(
                    "fn @child() -> () {{entry: write_mem[bv8,le,align=1] 1:bv64, 11:bv8\n {end} }}"
                ),
            )],
        );
        let r = run(&b, witness(&b, 1))?;
        assert_eq!(r.observation().memory, [(1, 11)].into());
        if end.starts_with("indirect") {
            assert_eq!(r.observation().exit, Some(Exit::Indirect(at(7))));
        } else {
            assert!(matches!(
                r.observation().exit,
                Some(Exit::Fault(Fault {
                    address: 3,
                    write: true,
                    ..
                }))
            ));
        }
    }
    Ok(())
}

#[test]
fn replay_identity_binds_unvisited_bodies_in_canonical_order() -> Result<(), Refusal> {
    let program = |pc| ir(pc, "fn @p() -> () { entry: ret }");
    let build = |order: [u64; 3]| {
        let d = domain();
        OriginalBodies::new(at(4), order.map(program), observation(&d), d, Default::default())
    };
    let a = build([8, 0, 4])?;
    let b = build([4, 8, 0])?;
    let replayed = run(&a, witness(&a, 0))?;
    assert_eq!(replayed.identity(), b.identity());
    assert!(replayed.identity().originals().iter().map(|p| p.entry()).eq([at(4), at(0), at(8)]));
    Ok(())
}

#[test]
fn paired_value_and_returning_bypass_enforce_unselected_bits_and_inputs() {
    let b = bodies(
        "fn @pair() -> () {entry: %v:bv8 = read_reg[0,bv8]
      %skip:bv1 = eq %v,0:bv8
      br_if %skip,done,hit
      hit: %draw:bv8 = read_input[3,bv8]
        %out:bv8 = add %v,%draw
        jump done
      done: ret }",
        &[],
    );
    let point = ReplayPoint {
        owner: at(0),
        site: Site::Inst(BlockId(1), 1),
        phase: Phase::After,
        occurrence: 0,
    };
    let claim = ReplayClaim::Independent {
        point,
        probe: Probe::Result(0),
        varied: [(Dimension::Register(RegId(0)), byte(3))].into(),
    };
    let make = |v, draw| {
        let mut w = witness(&b, v);
        w.replies = Box::new([input(Site::Inst(BlockId(1), 0), 0, draw)]);
        w
    };
    let pair = |a, c, coupling| b.refute_pair(&b, [a, c], &claim, coupling, Default::default());
    for (other, expected) in [
        (2, Violation::ValueDependence),
        (0, Violation::ExecutionDependence),
    ] {
        let Answer::Refuted(c) = pair(make(1, 5), make(other, 5), InputCoupling::SharedStream)
        else {
            panic!("not reproduced")
        };
        assert_eq!(c.violation(), &expected);
        assert!(c.runs().1.is_some());
    }
    for other in [make(0, 5), make(4, 5), make(1, 6), make(2, 6)] {
        assert!(matches!(
            pair(make(1, 5), other, InputCoupling::Exact),
            Answer::Inconclusive(_)
        ));
    }
    let mut changed = make(2, 5);
    changed.initial.memory.insert(33, 7);
    let mut specified = make(1, 5);
    specified.initial.default_byte = Some(0);
    assert!(matches!(
        pair(specified, changed, InputCoupling::Exact),
        Answer::Inconclusive(_)
    ));
    assert!(matches!(
        pair(make(1, 5), make(0, 6), InputCoupling::SharedStream),
        Answer::Inconclusive(_)
    ));
}

#[test]
fn suffix_draws_are_per_channel_not_site_or_global_ordinal() {
    let a = bodies("fn @a() -> () { entry: %x:bv8 = read_input[3,bv8]\n ret }", &[]);
    let b = bodies("fn @b() -> () { entry: %y:bv8 = read_input[4,bv8]\n %x:bv8 = read_input[3,bv8]\n ret }", &[]);
    let mut left = witness(&a, 0);
    let mut right = witness(&b, 0);
    let mut other = input(Site::Inst(BlockId(0),0), 0, 0);
    other.reply = Reply::Input { source: 4, value: byte(7) };
    right.replies = Box::new([other.clone(), input(Site::Inst(BlockId(0),1),1,9)]);
    other.key.ordinal = 1;
    left.replies = Box::new([input(Site::Inst(BlockId(0),0),0,9), other]);
    let pair = |w| a.refute_pair(&b, [w, right.clone()], &ReplayClaim::Equivalent(b.subject()),
        InputCoupling::SharedStream, Default::default());
    assert!(matches!(run(&a, left.clone()), Err(Refusal::Invalid(_))));
    let Answer::Refuted(counter) = pair(left.clone()) else { panic!("coupled suffix") };
    let paired = ir_sat::proof::ReplayService::coupled(
        &a, &b, [left.clone(), right.clone()], InputCoupling::SharedStream, Default::default(),
    ).expect("coupled suffix");
    assert!(paired.differs());
    for first in [paired.runs().0, counter.runs().0] {
        assert_eq!(&*first.witness().replies, &left.replies[..1]);
        let standalone = run(&a, first.witness().clone()).expect("normalized witness");
        assert_eq!(standalone.observation(), first.observation());
        assert_eq!(standalone.trace(), first.trace());
    }
    left.replies[1].reply = Reply::Input { source: 4, value: byte(8) };
    assert!(matches!(pair(left), Answer::Inconclusive(Refusal::HostMismatch)));
}

#[test]
fn paired_completion_shares_unselected_cells_and_rejects_free_immutable_drift() {
    let d = Domain {
        regions: vec![Region {
            span: ByteSpan::absolute(42, 1).expect("span"),
            kind: RegionKind::ReadOnly,
            bytes: vec![(0xa0, 15)],
        }],
        ..domain()
    };
    let p = ir(
        0,
        "fn @p(%x:bv8) -> () { entry:
        %v:bv8 = read_mem[bv8,le,align=1] 42:bv64
        %n:bv8 = read_reg[0,bv8]
        %r:bv8 = add %v,%n
        ret }",
    );
    let b =
        OriginalBodies::new(at(0), [p], observation(&d), d, Default::default()).expect("closure");
    let claim = ReplayClaim::Independent {
        point: ReplayPoint {
            owner: at(0),
            site: Site::Inst(BlockId(0), 2),
            phase: Phase::After,
            occurrence: 0,
        },
        probe: Probe::Result(0),
        varied: [(Dimension::Register(RegId(0)), byte(1))].into(),
    };
    let mut a = witness(&b, 0);
    a.initial.memory.insert(42, 0xa7);
    a.initial.params = Box::new([byte(9)]);
    let mut c = witness(&b, 1);
    let pair = |a, c| b.refute_pair(&b, [a, c], &claim, InputCoupling::Exact, Default::default());
    let Answer::Refuted(counter) = pair(a.clone(), c.clone()) else {
        panic!("shared completion")
    };
    let second = counter.runs().1.expect("paired").witness();
    assert_eq!(second.initial.params, a.initial.params);
    assert_eq!(second.initial.memory[&42], 0xa7);
    c.initial.memory.insert(42, 0xa1);
    assert!(matches!(
        pair(a, c),
        Answer::Inconclusive(Refusal::HostMismatch)
    ));
}

#[test]
fn relational_immutable_overlay_fault_identity_and_opaque_response() {
    let make = |value| {
        let d = Domain {
            regions: vec![Region {
                span: ByteSpan::absolute(8, 1).expect("span"),
                kind: RegionKind::ReadOnly,
                bytes: vec![(value, 0)],
            }],
            ..domain()
        };
        OriginalBodies::new(at(0),[ir(0,"fn @side() -> () {entry: %x:bv8 = read_mem[bv8,le,align=1] 8:bv64\nwrite_reg[0,bv8] %x\nret }")],observation(&d),d,Precondition::default()).expect("overlay")
    };
    let (a, b) = (make(1), make(2));
    let check = |a: &OriginalBodies, b: &OriginalBodies, w1, w2| {
        a.refute_pair(
            b,
            [w1, w2],
            &ReplayClaim::Equivalent(b.subject()),
            InputCoupling::Exact,
            Default::default(),
        )
    };
    assert!(matches!(
        check(&a, &b, witness(&a, 0), witness(&b, 0)),
        Answer::Refuted(_)
    ));
    let fault = |p| {
        bodies(
            &format!(
                "fn @side() -> () {{ entry: %x:bv16 = read_mem[bv16,le,align=2] {p}:bv64\nret }}"
            ),
            &[],
        )
    };
    let (a, b) = (fault(1), fault(3));
    assert!(matches!(
        check(&a, &b, witness(&a, 0), witness(&b, 0)),
        Answer::Refuted(_)
    ));
    let a = bodies("fn @device() -> () { entry: barrier[fence]\n ret }", &[]);
    let shifted = bodies(
        "fn @shifted() -> () { entry: %i:bv8 = read_input[3,bv8]\n barrier[fence]\n ret }",
        &[],
    );
    let response = |v| {
        let mut w = witness(&a, 0);
        let mut r = input(Site::Inst(BlockId(0), 0), 0, 0);
        r.reply = Reply::Barrier {
            reason: BarrierReason::Fence,
            registers: [(RegId(0), byte(v))].into(),
        };
        w.replies = Box::new([r]);
        w
    };
    assert!(matches!(
        check(&a, &a, response(1), response(2)),
        Answer::Inconclusive(_)
    ));
    let shifted_response = |v| {
        let mut w = witness(&shifted, 0);
        let mut r = response(v).replies[0].clone();
        r.key.ordinal = 1;
        r.key.site = Site::Inst(BlockId(0), 1);
        w.replies = Box::new([input(Site::Inst(BlockId(0), 0), 0, 7), r]);
        w
    };
    assert!(matches!(
        check(&a, &shifted, response(0), shifted_response(2)),
        Answer::Inconclusive(Refusal::Invalid(_))
    ));
    assert!(matches!(
        check(&shifted, &a, shifted_response(0), response(0)),
        Answer::Refuted(_)
    ));
}

#[test]
fn completion_range_immutable_bits_and_entry_guard() -> Result<(), Refusal> {
    let d = Domain {
        registers: vec![wire::RegisterDomain {
            reg: RegId(0),
            width: Width::B32,
            init: wire::RegisterInit::Full,
        }],
        regions: vec![Region {
            span: ByteSpan::absolute(42, 1).expect("span"),
            kind: RegionKind::ReadOnly,
            bytes: vec![(0xa0, 15)],
        }],
        gba: false,
        target: None,
        requires: None,
    };
    let f = parse("fn @guard(%d:bv32) -> bv1 { entry: %ok:bv1 = ule 4:bv32,%d\nret %ok }")?;
    let guard = Predicate::check(
        Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(f).expect("guard")),
        Box::new([ValueSource::Register {
            when: Moment::Entry,
            reg: RegId(0),
        }]),
        Moment::Entry,
        &[(RegId(0), Width::B32)].into(),
        &[],
    )?;
    let p = ir(
        0,
        "fn @entry(%arg:bv8) -> () {entry: write_reg[0,bv32] 0:bv32\n ret }",
    );
    let b = OriginalBodies::new(
        at(0),
        [p],
        observation(&d),
        d,
        Precondition {
            conjuncts: Box::new([Requirement::Predicate(guard)]),
        },
    )?;
    for divisor in [0, 3, 4, 25, u32::MAX] {
        let mut w = witness(&b, 0);
        w.initial
            .registers
            .insert(RegId(0), Bits::from_u64(Width::B32, divisor.into()));
        if divisor < 4 {
            assert_eq!(run(&b, w).expect_err("guard false"), Refusal::UnprovedGuard);
            continue;
        }
        let result = run(&b, w.clone())?;
        assert_eq!(result.witness().initial.params.as_ref(), [byte(0)]);
        assert_eq!(result.witness().initial.memory[&42], 0xa0);
        assert_eq!(result.observation().registers[&RegId(0)].low_u64(), 0);
        w.initial.memory.insert(42, 0x90);
        assert!(run(&b, w).is_err());
    }
    assert!(run(&b, witness(&b, 8)).is_err());
    Ok(())
}
