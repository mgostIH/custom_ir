//! Exercising the binder through genuine packages; no synthetic checked tokens.
use super::*;
use ir_core::{
    ast::{BlockId, Op, Term, TrapReason},
    verified::OwnedVerifiedFunction,
};
use std::sync::Arc;
const CALL: &str = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
const CHILD: &str = "fn @inc() -> () {entry: %x:bv8 = read_reg[0,bv8]\n %y:bv8 = add %x,1:bv8\n write_reg[0,bv8] %y\n ret }";
fn body(src: &str) -> OwnedVerifiedFunction {
    OwnedVerifiedFunction::verify(parse(src).expect(src)).expect("verified IR")
}
fn req(pc: u64, src: &str, lo: u64, hi: u64) -> Request {
    let mut r = request(pc, src, ExactSmtUnsat);
    let init = if lo == hi {
        wire::RegisterInit::Fixed { bytes: vec![lo as u8] }
    } else if lo == 0 && hi == 255 {
        wire::RegisterInit::Full
    } else {
        wire::RegisterInit::Range { lo: vec![lo as u8], hi: vec![hi as u8] }
    };
    r.domain.registers[0] = wire::RegisterDomain { reg: RegId(0), width: Width::B8, init };
    r.model = Arc::new(body(src));
    r
}
fn plan(rs: &[Request]) -> Plan {
    let dir = Package::new(rs);
    admit(&dir.0, rs).expect("closed plan")
}
fn resolver(root: &Request, children: &[&Request]) -> OriginalBodies {
    let d = root.domain.clone();
    let observation = Observation {
        registers: d.registers.iter().map(|r| r.reg).collect(),
        words: Box::new([ByteSpan::absolute(16, 2).expect("checked guard fixture")]),
        returned: Box::new([]),
        exits: ExitObservation::ReturnAndTarget,
        host: HostContract {
            address: AddressRule::Flat64,
            immutable_write: ImmutableWrite::RejectContractViolation,
            fault: FaultPolicy::RequireCompletion,
            stack: StackPolicy::Flat,
            events: EventPolicy::OrderedStores,
            memory: MemoryObservation::Selected,
            mapping: d.key(),
            policy_version: VERSION.memory,
        },
    };
    OriginalBodies::new(
        root.program.entry(),
        std::iter::once(root.program.clone()).chain(children.iter().map(|r| r.program.clone())),
        observation,
        d,
        Default::default(),
    )
    .expect("resolver")
}
fn guarded(lo: u64, hi: u64) -> (OriginalBodies, Plan) {
    let mut child = req(4, CHILD, 0, 0);
    // Correct only on the checked guard. Executing it on the residual would
    // erase exactly the counterexample tested below.
    child.model = Arc::new(body(
        "fn @one() -> () { entry: write_reg[0,bv8] 1:bv8\nret }",
    ));
    (resolver(&req(0, CALL, lo, hi), &[&child]), plan(&[child]))
}
#[test]
fn returned_application_writes_reach_the_caller_and_paired_replay() -> Result<(), String> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::ast::Operand;
    use ir_passes::ReadOnlyImage;
    use ir_sat::{check, dep};
    use std::borrow::Cow;
    let root = req(0, "fn @root() -> () { entry:
        write_mem[bv8,le,align=1] 16:bv64, 77:bv8
        call 0:bv32,4:bv64,done
        done:
        %v:bv8 = read_mem[bv8,le,align=1] 16:bv64
        %r:bv8 = read_reg[0,bv8]
        ret }", 0, 3);
    let child = req(4, "fn @store() -> () { entry:
        %x:bv8 = read_reg[0,bv8]
        write_mem[bv8,le,align=1] 16:bv64, %x
        write_reg[0,bv8] 5:bv8
        ret }", 0, 3);
    let image = ReadOnlyImage::new(&[])?;
    let f = root.program.original().function();
    let prepare = || PreparedFunction::new(Cow::Borrowed(f), &image, None, true);
    let prepared = prepare()?;
    let checked = Arc::new(plan(&[child])).path_calls(&root.program, &prepared).map_err(|e| e.to_string())?;
    let scope = check::Scope::new(&prepared, Default::default()).with_calls(&checked)?;
    assert!(check::Scope::new(&prepare()?, Default::default()).with_calls(&checked).is_err());
    let out = |i: usize| Operand::Value(f.blocks[1].insts[i].results[0].id);
    let at = BlockId(1);
    assert_eq!(check::assert(&scope, at, &out(1), check::Cmp::Eq, check::Rhs::constant(5))?,check::Verdict::Proved);
    let varied = dep::analyze(&scope, at, &out(0), dep::Input::Register(RegId(0), None))?;
    let dep::Verdict::ValueDependent { first, second } = varied else { return Err(format!("{varied:?}")); };
    for w in [&first, &*second] { assert_eq!(w.values[0], w.registers[&RegId(0)]); }
    assert_ne!(first.values, second.values);
    assert_eq!(dep::analyze(&scope,at,&out(0),dep::Input::Memory{address:16,bytes:1})?,dep::Verdict::Independent);
    Ok(())
}

#[test]
fn returning_application_is_a_real_bypass_not_an_unresolved_exit() -> Result<(), String> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::ast::{Bits, Operand};
    use ir_passes::ReadOnlyImage;
    use ir_sat::{check, dep};
    use std::borrow::Cow;
    let root = req(0, "fn @root() -> () { entry:
        %x:bv8 = read_reg[0,bv8]
        %c:bv1 = eq %x,0:bv8
        br_if %c, observed, bypass
        observed: ret
        bypass: call 0:bv32,4:bv64,done
        done: ret }", 0, 1);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(root.program.original().function()),&image,None,true)?;
    let calls = Arc::new(plan(&[req(4,CHILD,0,1)])).path_calls(&root.program,&prepared).map_err(|e| e.to_string())?;
    let scope = check::Scope::new(&prepared,Default::default()).with_calls(&calls)?;
    let decision = dep::analyze(&scope,BlockId(1),&Operand::Imm(Bits::from_u64(Width::B8, 1)),dep::Input::Register(RegId(0),None))?;
    let dep::Verdict::ExecutionDependent { reaches, exits } = decision else { return Err(format!("{decision:?}")); };
    assert_eq!(reaches.registers[&RegId(0)].low_u64(),0);
    assert_ne!(exits.registers[&RegId(0)].low_u64(),0);
    Ok(())
}

#[test]
fn binary_queries_use_the_live_owner_and_aggregate_invocation_limits() -> Result<(), String> {
    use spec::{Byte, Case, Contract, ExactLimits, Output, Reach, WordInit};
    use ir_core::ast::Bits;
    let root = req(0, CALL, 0, 3);
    let f = root.program.original().function();
    let leaf = req(4, "fn @leaf() -> () { entry: %x:bv8 = read_mem[bv8,le,align=1] 16:bv64\n ret }", 0, 3);
    let checked = plan(&[leaf]);
    let mut c = Contract {
        registers: [(RegId(0),WordInit::Fixed(Bits::from_u64(Width::B8, 0)))].into(),
        regions: vec![spec::Region::absolute(16, vec![Byte::fixed(3)], spec::RegionKind::Ram).expect("valid region")],
        outputs: vec![(Output::Register(RegId(0)), Output::Register(RegId(0)))],
        ..Default::default()
    };
    c.calls = Some(Arc::new(checked.calls(&root.program, &c).map_err(|e| e.to_string())?));
    let range = 16..17;
    let ranges = std::slice::from_ref(&range);
    assert!(matches!(spec::reachable_access(f, &c, Default::default(), None, ranges)?, Reach::Reached(())));
    assert!(matches!(spec::reachable_access(f, &c, Default::default(), Some(&[(BlockId(0),0)]), ranges)?, Reach::Unreachable { .. }));
    let foreign = parse(&CALL.replace("4:bv64", "8:bv64"))?;
    assert!(spec::reachable_call(&foreign,&c,Default::default()).is_err());
    assert!(spec::reachable_access(&foreign,&c,Default::default(),None,ranges).is_err());
    for (max_blocks,max_states) in [(2,3),(3,2)] {
        let limits = ExactLimits { max_blocks, max_states, ..Default::default() };
        assert!(spec::reachable_call(f,&c,limits).is_err());
    }
    let limits = ExactLimits { max_blocks: 3, max_states: 3, ..Default::default() };
    assert!(matches!(spec::reachable_call(f,&c,limits)?, Reach::Unreachable { .. }));
    let case = Case { registers: [(RegId(0),Bits::from_u64(Width::B8,0))].into(), memory: vec![vec![3]] };
    assert!(spec::replay(f,&parse(RET)?,&c,&case,2).is_err());
    let (a,b) = spec::replay(f,&parse(RET)?,&c,&case,3)?;
    assert_eq!(a,b);
    c.regions[0].span.base = Base::Absolute(32);
    assert!(spec::reachable_call(f,&c,limits).is_err());
    Ok(())
}

#[test]
fn residual_nested_call_is_open_even_on_a_root_only_watch() -> Result<(), Refusal> {
    use ir_core::ast::Bits;
    let root = req(0, CALL, 0, 1);
    let child = req(4, "fn @leaf() -> () { entry: %x:bv8 = read_reg[0,bv8]\n %z:bv1 = eq %x,0:bv8\n br_if %z, done, other\n other: call 0:bv32,8:bv64,done\n done: ret }",0,0);
    let mut c = spec::Contract { registers: [(RegId(0),spec::WordInit::Fixed(Bits::from_u64(Width::B8,0)))].into(),
        preserved: vec![RegId(0)], ..Default::default() };
    let checked = plan(&[Request::verification(child.program,parse(RET)?,c.clone(),ExactSmtUnsat)?]);
    c.registers.insert(RegId(0),spec::WordInit::Fixed(Bits::from_u64(Width::B8,1)));
    c.calls = Some(Arc::new(checked.calls(&root.program,&c)?));
    let f = root.program.original().function();
    assert!(matches!(spec::reachable_call(f,&c,Default::default())?, spec::Reach::Reached((BlockId(1),_))));
    assert!(spec::reachable_access(f,&c,Default::default(),Some(&[]),&[]).is_err());
    Ok(())
}

#[test]
fn incompatible_child_interfaces_are_rejected_before_lowering() {
    let root = req(0,CALL,0,3);
    let child = req(4,"fn @value() -> bv8 { entry: ret 1:bv8 }",0,3);
    assert!(matches!(plan(&[child]).calls(&root.program,&Default::default()), Err(Refusal::UnsupportedObservation)));
    let root = req(0, "fn @root() -> () { entry: write_reg[0,bv32] 1:bv32\n call 0:bv32,4:bv64,done\n done: ret }",0,3);
    assert!(matches!(plan(&[req(4,CHILD,0,3)]).calls(&root.program,&Default::default()), Err(Refusal::AbiMismatch)));
}

#[test]
fn elimination_telemetry_distinguishes_false_guard_mixed_arms_nested_and_force_original() -> Result<(), String> {
    use ir_core::ast::Bits;
    use spec::{Contract, EliminationTelemetry, ExactLimits, Output, WordInit, exact_with_telemetry};

    let caller_ir = "fn @caller() -> () { entry: call 0:bv32, 4:bv64, done\n done: ret }";
    let root = req(0, caller_ir, 0, 3);
    let leaf = req(4, CHILD, 0, 3);
    let checked = plan(&[leaf]);

    // False guard: r0=10 is outside [0, 3].
    let mut c_false = Contract {
        registers: [(RegId(0), WordInit::Fixed(Bits::from_u64(Width::B8, 10)))].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Register(RegId(0)))],
        ..Default::default()
    };
    c_false.calls = Some(Arc::new(checked.calls(&root.program, &c_false).map_err(|e| e.to_string())?));
    let mut t_false = EliminationTelemetry::default();
    let _ = exact_with_telemetry(
        root.program.original().function(),
        &parse(CHILD)?,
        &c_false,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut t_false),
    )?;
    assert_eq!(t_false.eliminated_callee_activations, 0);
    assert_eq!(t_false.original_callee_activations, 1);
    assert_eq!(t_false.guarded_original_activations, 0);

    // Mixed arms: r0 in [0, 5] spans both guarded [0, 3] and complement [4, 5].
    let mut c_mixed = Contract {
        registers: [(RegId(0), WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B8, 5))?)].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Register(RegId(0)))],
        ..Default::default()
    };
    c_mixed.calls = Some(Arc::new(checked.calls(&root.program, &c_mixed).map_err(|e| e.to_string())?));
    let mut t_mixed = EliminationTelemetry::default();
    let _ = exact_with_telemetry(
        root.program.original().function(),
        &parse(CHILD)?,
        &c_mixed,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut t_mixed),
    )?;
    assert!(t_mixed.original_callee_activations >= 1);
    assert!(t_mixed.terms_created > 0);

    // force_original always forces 0 eliminated activations and records refusal.
    let mut t_forced = EliminationTelemetry::default();
    let _ = exact_with_telemetry(
        root.program.original().function(),
        &parse(CHILD)?,
        &c_mixed,
        ExactLimits { force_original: true, ..ExactLimits::default() },
        &mut Vec::new(),
        Some(&mut t_forced),
    )?;
    assert_eq!(t_forced.eliminated_callee_activations, 0);
    assert!(t_forced.original_callee_activations >= 1);
    assert!(t_forced.elimination_refusals.get("force_original").copied().unwrap_or(0) >= 1);

    // Sequential double-call accumulates callee activations across both sites.
    let twice_ir = "fn @twice() -> () { entry: call 0:bv32, 4:bv64, mid\n mid: call 0:bv32, 4:bv64, done\n done: ret }";
    let twice_root = req(0, twice_ir, 0, 3);
    let mut c_twice = Contract {
        registers: [(RegId(0), WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B8, 3))?)].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Register(RegId(0)))],
        ..Default::default()
    };
    c_twice.calls = Some(Arc::new(checked.calls(&twice_root.program, &c_twice).map_err(|e| e.to_string())?));
    let mut t_twice = EliminationTelemetry::default();
    let _ = exact_with_telemetry(
        twice_root.program.original().function(),
        &parse(CHILD)?,
        &c_twice,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut t_twice),
    );
    // Entry range is asserted in the solver domain rather than `state.path`,
    // so both arms remain syntactically reachable at each of the two call sites (2 + 2 = 4).
    assert_eq!(t_twice.eliminated_callee_activations, 0);
    assert_eq!(t_twice.original_callee_activations, 4);

    // Budget abort at max_states=1 must not count a phantom callee activation.
    let mut t_clip = EliminationTelemetry::default();
    let clip_res = exact_with_telemetry(
        root.program.original().function(),
        &parse(CHILD)?,
        &c_mixed,
        ExactLimits { max_states: 1, ..ExactLimits::default() },
        &mut Vec::new(),
        Some(&mut t_clip),
    );
    assert!(clip_res.is_err(), "max_states=1 should clip before entering callee");
    assert_eq!(t_clip.original_callee_activations, 0);
    assert_eq!(t_clip.projected_callee_activations, 0);
    assert_eq!(t_clip.eliminated_callee_activations, 0);
    Ok(())
}

#[test]
fn nonreturning_bound_transfer_is_not_an_independence_proof() -> Result<(), Refusal> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::ast::{Bits, Operand};
    use ir_passes::ReadOnlyImage;
    use ir_sat::{check,dep};
    use std::borrow::Cow;
    let child = req(4, "fn @jump() -> () { entry: indirect_jump 0:bv32, 99:bv64 }",0,1);
    let c = spec::Contract { registers: [(RegId(0),spec::WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B8, 1))?)].into(),
        preserved: vec![RegId(0)], binary_exit: spec::BinaryExit::Indirect(at(99)), ..Default::default() };
    let checked = Arc::new(plan(&[Request::verification(child.program,parse(RET)?,c,ExactSmtUnsat)?]));
    assert_eq!(checked.receipt(at(4)).expect("jump").statement().claim().exits.finite, [FiniteExit::Indirect].into());
    let root = req(0,"fn @root() -> () { entry: %x:bv8 = read_reg[0,bv8]\n %z:bv1 = eq %x,0:bv8\n br_if %z,hit,skip\n hit: ret\n skip: call 0:bv32,4:bv64,done\n done: ret }",0,1);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(root.program.original().function()),&image,None,true)?;
    let calls = checked.path_calls(&root.program,&prepared)?;
    let scope = check::Scope::new(&prepared,Default::default()).with_calls(&calls)?;
    let value = Operand::Imm(Bits::from_u64(Width::B8, 1));
    assert!(matches!(dep::analyze(&scope,BlockId(1),&value,dep::Input::Register(RegId(0),None))?, dep::Verdict::Unknown(_)));
    Ok(())
}

#[test]
fn nested_rom_load_does_not_invent_an_initial_ram_byte() -> Result<(), Refusal> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::ast::Operand;
    use ir_passes::ReadOnlyImage;
    use ir_sat::{check,dep};
    use std::borrow::Cow;
    let root = req(0,"fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: %v:bv8 = read_reg[0,bv8]\n ret }",0,3);
    let child = req(4,"fn @read() -> () { entry: %x:bv8 = read_reg[0,bv8]\n %b:bv8 = read_mem[bv8,le,align=1] 16:bv64\n %v:bv8 = add %x,%b\n write_reg[0,bv8] %v\n ret }",0,3);
    let image = ReadOnlyImage::new(&[(16,&[77])])?;
    let f = root.program.original().function();
    let prepared = PreparedFunction::new(Cow::Borrowed(f),&image,None,true)?;
    let calls = Arc::new(plan(&[child])).path_calls(&root.program,&prepared)?;
    let scope = check::Scope::new(&prepared,Default::default()).with_calls(&calls)?;
    let value = Operand::Value(f.blocks[1].insts[0].results[0].id);
    let decision = dep::analyze(&scope,BlockId(1),&value,dep::Input::Register(RegId(0),None))?;
    let dep::Verdict::ValueDependent { first, second } = decision else { panic!("{decision:?}") };
    for run in [&first, &*second] { assert!(!run.memory.contains_key(&16)); }
    Ok(())
}

#[test]
fn g01_whole_domain_discharges() {
    let (b, p) = guarded(0, 0);
    let r = Transition::new(&b)
        .with_plan(&p)
        .without_fallback(at(4))
        .check()
        .expect("checked guard fixture");
    assert!(matches!(
        r.decisions(),
        [BindingDecision {
            applied: Some(_),
            discharged: true,
            ..
        }]
    ));
}
#[test]
fn g02_false_uses_original_only() {
    let (b, p) = guarded(1, 2);
    let r = Transition::new(&b)
        .with_plan(&p)
        .check()
        .expect("checked guard fixture");
    assert!(matches!(
        r.decisions(),
        [BindingDecision { applied: None, .. }]
    ));
}
#[test]
fn g03_both_arms_contribute() {
    let (b, p) = guarded(0, 1);
    let t = Transition::new(&b).with_plan(&p);
    let r = t.check().expect("checked guard fixture");
    assert!(matches!(
        r.decisions(),
        [
            BindingDecision {
                applied: Some(_),
                discharged: false,
                ..
            },
            BindingDecision { applied: None, .. }
        ]
    ));
    t.check_model(&body(CHILD)).expect("checked guard fixture");
}
#[test]
fn g04_only_complement_violates() {
    let (b, p) = guarded(0, 1);
    let m = body("fn @bad() -> () { entry: write_reg[0,bv8] 1:bv8\nret }");
    assert_eq!(
        Transition::new(&b).with_plan(&p).check_model(&m),
        Err(Refusal::UnavailableProof)
    );
}
#[test]
fn g05_feasible_missing_complement() {
    let (b, p) = guarded(0, 1);
    assert!(matches!(
        Transition::new(&b)
            .with_plan(&p)
            .without_fallback(at(4))
            .check(),
        Err(Refusal::UnavailableComplement)
    ));
}
#[test]
fn g06_prior_application_updates_register_and_fixed_byte_guards() {
    let first = req(
        4,
        "fn @store() -> () { entry: write_mem[bv8,le,align=1] 17:bv64,2:bv8\n ret }",
        0,
        0,
    );
    let second = req(8, CHILD, 0, 0);
    let root = req(
        0,
        "fn @root() -> () { entry: call 0:bv32,4:bv64,next\n next: call 0:bv32,8:bv64,end\n end:ret }",
        0,
        0,
    );
    let b = resolver(&root, &[&first, &second]);
    let p = plan(&[first, second]);
    let r = Transition::new(&b)
        .with_plan(&p)
        .check()
        .expect("checked guard fixture");
    assert!(matches!(
        r.decisions(),
        [
            BindingDecision {
                applied: Some(_),
                ..
            },
            BindingDecision { applied: None, .. }
        ]
    ));
}
fn predicate(src: &str, args: Vec<Moment>) -> Predicate {
    Predicate::check(
        Arc::new(body(src)),
        args.into_iter()
            .map(|when| ValueSource::Register {
                when,
                reg: RegId(0),
            })
            .collect(),
        Moment::Exit,
        &[(RegId(0), Width::B8)].into(),
        &[],
    )
    .expect("checked guard fixture")
}
#[test]
fn g07_overwritten_divisor_uses_entry_snapshot() {
    let source = "fn @divide() -> () { entry: %x:bv8 = read_reg[0,bv8]\n %y:bv8 = udiv 20:bv8,%x\n write_reg[0,bv8] %y\n ret }";
    let p = plan(&[req(4, source, 1, 5)]);
    let pred = |a| {
        predicate(
            "fn @p(%x:bv8,%y:bv8) -> bv1 { entry: %v:bv8 = udiv 20:bv8,%x\n %ok:bv1 = eq %v,%y\n ret %ok }",
            vec![a, Moment::Exit],
        )
    };
    let relation = p
        .normal_returns(at(4), pred(Moment::Entry))
        .expect("checked guard fixture");
    assert_eq!(
        relation.evidence().dependencies()[0].proof,
        p.receipt(at(4)).expect("checked guard fixture").root()
    );
    assert!(matches!(
        p.normal_returns(at(4), pred(Moment::Exit)),
        Err(Refusal::UnavailableProof)
    ));
}
#[test]
fn g08_cut_reestablishes_guards_and_freshens_transitive_effects() {
    let (b, p) = guarded(0, 0);
    let t = Transition::new(&b).with_plan(&p);
    let inv = |v| Precondition {
        conjuncts: Box::new([Requirement::Predicate(predicate(
            &format!("fn @p(%x:bv8) -> bv1 {{ entry: %ok:bv1 = eq %x,{v}:bv8\n ret %ok }}"),
            vec![Moment::Entry],
        ))]),
    };
    assert!(t.check().expect("checked guard fixture").decisions()[0].discharged);
    // The mutable entry initialization at 17 is no longer a fact either.
    let zero = t
        .analyze_cut(BlockId(0), &inv(0))
        .expect("checked guard fixture");
    assert!(zero[0].applied.is_some() && !zero[0].discharged && zero[1].applied.is_none());
    let one = t
        .analyze_cut(BlockId(0), &inv(1))
        .expect("checked guard fixture");
    assert!(matches!(&one[..], [BindingDecision { applied: None, .. }]));
}
#[test]
fn g09_overlap_uses_stable_claim_order() {
    let a = req(4, CHILD, 0, 1);
    let c = req(4, CHILD, 0, 2);
    let b = resolver(&req(0, CALL, 0, 3), &[&a]);
    let (p, q) = (plan(&[a]), plan(&[c]));
    let one = Transition::new(&b)
        .with_plan(&p)
        .with_plan(&q)
        .check()
        .expect("checked guard fixture");
    let two = Transition::new(&b)
        .with_plan(&q)
        .with_plan(&p)
        .check()
        .expect("checked guard fixture");
    assert_eq!(one.decisions(), two.decisions());
    assert_eq!(
        one.decisions()[0].applied,
        [&p, &q]
            .iter()
            .map(|p| p
                .receipt(at(4))
                .expect("checked guard fixture")
                .statement()
                .id())
            .min()
    );
    assert!(
        one.decisions()
            .last()
            .expect("checked guard fixture")
            .applied
            .is_none()
    );
}
#[test]
fn g10_computed_target_retains_unchecked_and_unknown_context() {
    let src = "fn @root() -> () {entry: %x:bv8 = read_reg[0,bv8]\n %pc:bv64 = zext[bv64] %x\n call 0:bv32,%pc,done\n done:ret }";
    let a = req(4, CHILD, 4, 5);
    let c = req(5, RET, 4, 5);
    let root = req(0, src, 4, 5);
    let p = plan(std::slice::from_ref(&a));
    let b = resolver(&root, &[&a, &c]);
    let r = Transition::new(&b)
        .with_plan(&p)
        .check()
        .expect("checked guard fixture");
    assert!(matches!(
        r.decisions(),
        [
            BindingDecision {
                applied: Some(_),
                ..
            },
            BindingDecision { applied: None, .. }
        ]
    ));
    let b = resolver(&root, &[&a]);
    assert!(matches!(
        Transition::new(&b).with_plan(&p).check(),
        Err(Refusal::UnavailableComplement)
    ));
    let wrong = req(0, &CALL.replace("0:bv32", "1:bv32"), 4, 5);
    let b = resolver(&wrong, &[&a]);
    assert!(Transition::new(&b).with_plan(&p).check().is_err());
}
#[test]
fn g11_nested_original_fallback_binds_child_independently() {
    let root = req(0, CALL, 0, 2);
    let mut middle = req(4, &CALL.replace("4:bv64", "8:bv64"), 0, 0);
    middle.model = Arc::new(body(CHILD));
    let a = req(8, CHILD, 0, 0);
    let c = req(8, CHILD, 1, 1);
    let b = resolver(&root, &[&middle, &c]);
    let p = plan(&[middle, a]);
    let q = plan(&[c]);
    let r = Transition::new(&b)
        .with_plan(&p)
        .with_plan(&q)
        .check()
        .expect("checked guard fixture");
    assert_eq!(
        r.decisions()
            .iter()
            .map(|d| (d.target.pc, d.applied.is_some()))
            .collect::<Vec<_>>(),
        [(4, true), (4, false), (8, true), (8, false)]
    );
}
#[test]
fn g12_three_levels_share_updated_pointer_and_memory() {
    let root = req(
        0,
        "fn @root() -> () { entry: call 0:bv32,4:bv64,next\n next: %p:bv8 = read_reg[0,bv8]\n %v:bv8 = read_mem[bv8,le,align=1] %p\n write_reg[0,bv8] %v\nret }",
        0,
        1,
    );
    let mid = req(4, &CALL.replace("4:bv64", "8:bv64"), 0, 1);
    let leaf = req(
        8,
        "fn @leaf() -> () { entry: write_reg[0,bv8] 16:bv8\n write_mem[bv8,le,align=1] 16:bv64,42:bv8\nret }",
        0,
        1,
    );
    let b = resolver(&root, &[&mid, &leaf]);
    let p = plan(&[leaf]);
    let t = Transition::new(&b).with_plan(&p);
    let r = t.check().expect("checked guard fixture");
    assert_eq!(r.visited(), [at(0), at(4), at(8)]);
    assert!(!r.excludes(at(8)));
    t.check_model(&body("fn @model() -> () {entry: write_reg[0,bv8] 42:bv8\n write_mem[bv8,le,align=1] 16:bv64,42:bv8\nret }")).expect("checked guard fixture");
    assert_eq!(t.check_frame(&ByteFootprint::Empty), Err(Refusal::Overlap));
}
#[test]
fn g13_reentry_cannot_prove_site_exclusion() {
    let b = resolver(
        &req(0, CALL, 0, 1),
        &[&req(4, &CALL.replace("4:bv64", "0:bv64"), 0, 1)],
    );
    assert!(matches!(
        Transition::new(&b).check(),
        Err(Refusal::CyclicDependency)
    ));
}
#[test]
fn g14_noncontinuation_exit_propagates() {
    let child = "fn @escape() -> () { entry: indirect_jump 0:bv32,7:bv64 }";
    let b = resolver(
        &req(
            0,
            &CALL.replace("done: ret", "done: write_reg[0,bv8] 11:bv8\n ret"),
            0,
            1,
        ),
        &[&req(4, child, 0, 1)],
    );
    let t = Transition::new(&b);
    t.check_model(&body(child)).expect("checked guard fixture");
    assert!(matches!(t.check(), Err(Refusal::OpenControl)));
    assert!(t.check_model(&body(RET)).is_err());
}
#[test]
fn g15_recursive_mutual_and_unranked_cycle_refuse() {
    for (root, children) in [
        (CALL, vec![req(4, CALL, 0, 1)]),
        (CALL, vec![req(4, &CALL.replace("4:bv64", "0:bv64"), 0, 1)]),
        (
            "fn @loop() -> () { entry: jump head\n head:jump head }",
            vec![],
        ),
    ] {
        let b = resolver(&req(0, root, 0, 1), &children.iter().collect::<Vec<_>>());
        assert!(matches!(
            Transition::new(&b).check(),
            Err(Refusal::OpenControl | Refusal::CyclicDependency)
        ));
    }
}
#[test]
fn g16_application_identity_includes_body_host_and_continuation() {
    let child = req(4, CHILD, 0, 1);
    let root = req(0, CALL, 0, 1);
    let identity = |r: &Request, c: &Request| {
        resolver(r, &[c])
            .invocation(at(0), BlockId(0), at(4))
            .expect("checked guard fixture")
            .id()
    };
    let id = identity(&root, &child);
    assert_ne!(id, identity(&root, &req(4, RET, 0, 1)));
    assert_ne!(id, identity(&req(0, CALL, 0, 2), &child));
    assert_ne!(
        id,
        identity(
            &req(
                0,
                &CALL.replace("done: ret", "done: jump next\n next:ret"),
                0,
                1
            ),
            &child
        )
    );
    let p = plan(&[child]);
    let drift = resolver(&root, &[&req(4, RET, 0, 1)]);
    assert!(matches!(
        Transition::new(&drift).with_plan(&p).check(),
        Err(Refusal::BodyMismatch)
    ));
}
#[test]
fn identical_values_do_not_hide_missing_terminal_paths() {
    let b = resolver(&req(0, RET, 0, 1), &[]);
    let t = Transition::new(&b);
    let src = "fn @partial() -> () {entry: %x:bv8 = read_reg[0,bv8]\n %ok:bv1 = eq %x,0:bv8\n br_if %ok,yes,no\n yes:ret\n no:jump no }";
    let mut f = parse(src).expect("checked guard fixture");
    assert!(t.check_model(&body(src)).is_err());
    f.blocks[2].term = Term::TrapExit(TrapReason::Arch(17));
    assert!(
        t.check_model(&OwnedVerifiedFunction::verify(f).expect("checked guard fixture"))
            .is_err()
    );
}
#[test]
fn weakening_does_not_promote_a_final_byte_to_trace_preservation() {
    let restore = "fn @restore() -> () { entry: write_mem[bv8,le,align=1] 17:bv64,0:bv8\n write_mem[bv8,le,align=1] 17:bv64,3:bv8\n ret }";
    let mut child = req(4, restore, 0, 3);
    child.model = Arc::new(body(RET));
    let parent = caller(0, 4, ExactSmtUnsat);
    let p = plan(&[parent, child]);
    assert!(matches!(
        p.byte_frame(at(4), ByteFootprint::Empty),
        Err(Refusal::Overlap)
    ));
    let span = |a| ByteSpan::absolute(a, 1).expect("checked guard fixture");
    let frame = p
        .byte_frame(
            at(4),
            ByteFootprint::bounded(vec![span(17)]).expect("checked guard fixture"),
        )
        .expect("checked guard fixture");
    assert_eq!(
        frame.evidence().dependencies()[0].proof,
        p.receipt(at(4)).expect("checked guard fixture").root()
    );
    assert!(matches!(
        p.preserve(at(0), BlockId(0), at(4), &frame, Box::new([span(17)])),
        Err(Refusal::Overlap)
    ));
    let good = p
        .preserve(at(0), BlockId(0), at(4), &frame, Box::new([span(16)]))
        .expect("checked guard fixture");
    assert_eq!(good.protected(), [span(16)]);
    let escape = "fn @escape() -> () {entry: %p:bv8 = read_reg[0,bv8]\n write_mem[bv8,le,align=1] 17:bv64,%p\n ret }";
    let child = req(4, escape, 0, 3);
    let mut parent = caller(0, 4, ExactSmtUnsat);
    parent.model = Arc::clone(&child.model);
    let p = plan(&[parent, child]);
    let frame = p
        .byte_frame(
            at(4),
            ByteFootprint::bounded(vec![span(17)]).expect("checked guard fixture"),
        )
        .expect("checked guard fixture");
    assert!(matches!(
        p.preserve(at(0), BlockId(0), at(4), &frame, Box::new([span(16)])),
        Err(Refusal::Capture)
    ));
}
#[test]
fn scalar_compilation_captures_parallel_inputs_without_havoc() {
    let scalar = body("fn @pair(%x:bv8,%y:bv8) -> (bv8,bv8) {entry: ret %y,%x }");
    let word = spec::MemoryWord::absolute(16, Width::B8, ir_core::ast::Endian::Little).expect("valid word");
    let compiled = compile_scalar(
        &scalar,
        &[spec::Source::Register(RegId(0)), spec::Source::Memory(word)],
        &[ScalarOutput::Register(RegId(0)), ScalarOutput::Memory(word)],
    )
    .expect("checked guard fixture");
    assert!(
        !compiled
            .function()
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::Havoc(_)))
    );
    let root = req(
        0,
        "fn @swap() -> () {entry: %r:bv8 = read_reg[0,bv8]\n %m:bv8 = read_mem[bv8,le,align=1] 16:bv64\n write_mem[bv8,le,align=1] 16:bv64,%r\n write_reg[0,bv8] %m\n ret }",
        0,
        3,
    );
    Transition::new(&resolver(&root, &[]))
        .check_model(&compiled)
        .expect("checked guard fixture");
}
