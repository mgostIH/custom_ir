//! Real publisher, rechecker, invocation binder and independent guest replay.
use super::*;
use ir_core::ast::{Bits, Endian};
use ir_sat::equiv::{RamContract, RamLimits, verify_ram_equivalence};
use spec::{Byte, Contract, EliminationTelemetry, ExactLimits, Output, Source, Verdict, WordInit};
use std::sync::Arc;

const ROOT: &str = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
const ONE: &str = "fn @one() -> bv8 { entry: ret 1:bv8 }";
const ZERO: &str = "fn @zero() -> bv8 { entry: ret 0:bv8 }";
const SCRATCH: &str = "fn @leaf() -> () { entry:
    write_mem[bv8,le,align=1] 16:bv64,7:bv8
    write_reg[0,bv8] 1:bv8
    ret }";
fn scalar() -> Contract {
    Contract { registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))], ..Default::default() }
}
fn fixed(v: u64) -> WordInit { WordInit::Fixed(Bits::from_u64(Width::B8, v)) }
fn memory() -> Result<Contract, String> {
    Ok(Contract { regions: vec![spec::Region::absolute(16, vec![Byte::ANY], spec::RegionKind::Ram)?], ..scalar() })
}
fn program(pc: u64, body: &str) -> Program { request(pc, body, ExactSmtUnsat).program }
fn child(body: &str, rhs: &str, c: Contract) -> Result<Request, Refusal> {
    Request::verification(program(4, body), parse(rhs)?, c, ExactSmtUnsat)
}
fn checked(rs: &[Request]) -> Result<Plan, Refusal> {
    let package = Package::new(rs);
    admit(&package.0, rs)
}
fn run(plan: &Plan, root: &str, rhs: &str, mut c: Contract, limits: ExactLimits) -> Result<(Verdict, EliminationTelemetry), Refusal> {
    let root = program(0, root);
    c.calls = Some(Arc::new(plan.calls(&root, &c)?));
    let mut t = EliminationTelemetry::default();
    let v = spec::exact_with_telemetry(root.original().function(), &parse(rhs)?, &c, limits, &mut Vec::new(), Some(&mut t))?;
    Ok((v, t))
}

#[test]
fn multi_block_elimination_reduces_the_original_proof_not_just_activation_counts() -> Result<(), Refusal> {
    let leaf = "fn @leaf() -> () { entry:
        %x:bv8 = read_reg[0,bv8]
        %a:bv8 = xor %x,85:bv8
        %b:bv8 = and %x,85:bv8
        %carry:bv8 = add %b,%b
        %sum:bv8 = add %a,%carry
        write_reg[0,bv8] %sum
        ret }";
    let rhs = "fn @pure(%x:bv8) -> bv8 { entry:
        %zero:bv1 = eq %x,0:bv8
        br_if %zero, literal, compute
        literal: ret 85:bv8
        compute: %sum:bv8 = add %x,85:bv8
        ret %sum }";
    let c = Contract { spec_args: vec![Source::Register(RegId(0))], ..scalar() };
    let r = child(leaf, rhs, c.clone())?;
    let package = Package::new(std::slice::from_ref(&r));
    let plan = session(&package.0, |_| Ok(r.program.clone()))?;
    let original = plan.original(at(4)).expect("original");
    assert!(std::ptr::eq(original, plan.receipt(at(4)).expect("receipt").statement().claim().model.as_ref()));
    for drat in [false, true] {
        let measure = |force_original| -> Result<_, Refusal> {
            let (v, t) = run(&plan, ROOT, rhs, c.clone(), ExactLimits { drat, force_original, exhaustive_limit: 0, ..Default::default() })?;
            assert!(matches!(v, Verdict::ProvedEquivalent { .. }));
            Ok(t)
        };
        let a = measure(true)?;
        let b = measure(false)?;
        assert_eq!(a.eliminated_callee_activations, 0);
        assert_eq!(b.eliminated_callee_activations, 1, "{b:?}");
        assert!(b.original_callee_activations < a.original_callee_activations);
        assert!(b.terms_created < a.terms_created && b.reachable_terms < a.reachable_terms, "{a:?} {b:?}");
        assert!(if drat { b.clauses < a.clauses } else { b.gates < a.gates }, "{a:?} {b:?}");
    }
    Ok(())
}

#[test]
fn live_r3_and_branch_flag_clobbers_replay_original_differences() -> Result<(), Refusal> {
    for (write, continuation, reg, width) in [
        ("write_reg[3,bv8] 7:bv8", "%x:bv8 = read_reg[3,bv8]\n write_reg[0,bv8] %x\n ret", 3, Width::B8),
        ("write_reg[17,bv1] 1:bv1", "%carry:bv1 = read_reg[17,bv1]\n br_if %carry, yes, no\n yes: ret\n no: write_reg[0,bv8] 0:bv8\n ret", 17, Width::B1),
    ] {
        let leaf = format!("fn @leaf() -> () {{ entry: {write}\n write_reg[0,bv8] 1:bv8\n ret }}");
        let root = format!("fn @root() -> () {{ entry: call 0:bv32,4:bv64,done\n done: {continuation} }}");
        let plan = checked(&[child(&leaf, ONE, scalar())?])?;
        let mut c = scalar();
        c.registers.insert(RegId(reg), WordInit::Fixed(Bits::from_u64(width, 0)));
        let (v, t) = run(&plan, &root, ZERO, c, Default::default())?;
        let Verdict::Counterexample(w) = v else { panic!("lost live clobber") };
        assert_ne!(w.binary_outputs.outputs, w.spec_outputs.outputs);
        assert_eq!(t.elimination_refusals.get("live_clobber"), Some(&1));
        assert_eq!(t.eliminated_callee_activations, 0);
    }
    Ok(())
}

#[test]
fn fault_edge_precedes_normal_register_kill_and_scratch_store() -> Result<(), Refusal> {
    let leaf = SCRATCH.replace("ret }", "write_reg[3,bv8] 9:bv8\n ret }");
    let plan = checked(&[child(&leaf, ONE, memory()?)?])?;
    let mut c = memory()?;
    c.registers.insert(RegId(3), fixed(0));
    c.preserved.push(RegId(3));
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done
        done: write_mem[bv8,le,align=1] 16:bv64,0:bv8
        write_reg[3,bv8] 0:bv8
        ret }";
    let (v, t) = run(&plan, root, ONE, c.clone(), Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }));
    assert_eq!(t.elimination_refusals.get("live_clobber"), Some(&1));
    let fault = root.replace("16:bv64", "17:bv64");
    assert!(run(&plan, &fault, ONE, c, Default::default()).is_err());
    Ok(())
}

#[test]
fn pending_scratch_requires_committed_overwrite_on_every_path() -> Result<(), Refusal> {
    let plan = checked(&[child(SCRATCH, ONE, memory()?)?])?;
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done
        done: write_mem[bv8,le,align=1] 16:bv64,0:bv8
        %b:bv8 = read_mem[bv8,le,align=1] 16:bv64
        write_reg[0,bv8] %b
        ret }";
    let (v, t) = run(&plan, root, ZERO, memory()?, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }));
    assert_eq!(t.eliminated_callee_activations, 1);
    assert_eq!(t.original_callee_activations, 0);
    let conditional = root.replace("done:", "done: %cond:bv1 = read_reg[2,bv1]\n br_if %cond, store, read\n store:")
        .replace("%b:bv8", "jump read\n read: %b:bv8");
    let mut c = memory()?;
    c.registers.insert(RegId(2), WordInit::Full(Width::B1));
    c.regions[0].bytes[0] = Byte::fixed(0);
    let (v, t) = run(&plan, &conditional, ZERO, c, Default::default())?;
    let Verdict::Counterexample(w) = v else { panic!("conditional kill lost the non-store edge") };
    assert_eq!(w.binary_outputs.outputs[0].low_u64(), 7);
    assert_eq!(t.guarded_original_activations, 1);
    Ok(())
}

#[test]
fn simultaneous_relative_outputs_use_frozen_child_entry_even_after_base_changes() -> Result<(), Refusal> {
    let span = ByteSpan { base: Base::EntryReg(RegId(1)), displacement: 0, len: std::num::NonZeroU64::MIN };
    let word = spec::MemoryWord { span, endian: Endian::Little };
    let mut c = scalar();
    c.registers.insert(RegId(1), WordInit::Full(Width::B64));
    c.regions.push(spec::Region { span, bytes: vec![Byte::ANY], kind: spec::RegionKind::Ram });
    c.spec_args = vec![Source::Register(RegId(0)), Source::Memory(word)];
    c.outputs = vec![(Output::Register(RegId(1)), Output::Return(0)),
        (Output::Register(RegId(0)), Output::Return(1)), (Output::Memory(word), Output::Return(2))];
    let leaf = "fn @swap() -> () { entry:
        %p:bv64 = read_reg[1,bv64]
        %v:bv8 = read_reg[0,bv8]
        %b:bv8 = read_mem[bv8,le,align=1] %p
        write_reg[1,bv64] 0:bv64
        write_reg[0,bv8] %b
        write_mem[bv8,le,align=1] %p,%v
        ret }";
    let rhs = "fn @swap_spec(%v:bv8,%b:bv8) -> (bv64,bv8,bv8) { entry: ret 0:bv64,%b,%v }";
    let plan = checked(&[child(leaf, rhs, c.clone())?])?;
    let (v, t) = run(&plan, ROOT, rhs, c, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }));
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    assert_eq!(t.original_callee_activations, 0);
    Ok(())
}

#[test]
fn stale_scratch_cannot_satisfy_the_next_receipt_guard() -> Result<(), Refusal> {
    let mut guarded = memory()?;
    guarded.regions[0].bytes[0] = Byte::fixed(0);
    let read = "fn @read() -> () { entry: %b:bv8 = read_mem[bv8,le,align=1] 16:bv64\n write_reg[0,bv8] %b\n ret }";
    let plan = checked(&[child(SCRATCH, ONE, memory()?)?,
        Request::verification(program(8, read), parse(ZERO)?, guarded.clone(), ExactSmtUnsat)?])?;
    let root = ROOT.replace("done: ret", "done: call 0:bv32,8:bv64,end\n end: ret");
    let (v, t) = run(&plan, &root, ZERO, guarded, Default::default())?;
    let Verdict::Counterexample(w) = v else { panic!("stale guard") };
    assert_eq!(w.binary_outputs.outputs[0].low_u64(), 7);
    assert!(t.guarded_original_activations > 0);
    Ok(())
}

#[test]
fn host_input_observes_scratch_before_overwrite_and_fault() -> Result<(), Refusal> {
    let plan = checked(&[child(SCRATCH, ONE, memory()?)?])?;
    for prefix in ["%v:bv8 = read_input[1,bv8]", "write_mem[bv16,le,align=2] 17:bv64,0:bv16"] {
        let src = format!("fn @root() -> () {{ entry: call 0:bv32,4:bv64,done\n done: {prefix}\n write_mem[bv8,le,align=1] 16:bv64,0:bv8\n ret }}");
        let root = program(0, &src);
        let ram = plan.ram_calls(&root, RamHost::Direct(None))?;
        let right = parse(&src.replace("call 0:bv32,4:bv64,done", "write_reg[0,bv8] 1:bv8\n jump done"))?;
        let w = verify_ram_equivalence(ram.original(), &right, &RamContract { calls: [Some(&ram), None], private_stack: None },
            Default::default())?.expect("visible prefix difference");
        if prefix.starts_with('%') {
            assert_eq!(w.left.host_state[&0].memory[&16], 7);
            assert_ne!(w.left.host_state, w.right.host_state);
            assert_eq!(w.left.memory, w.right.memory);
        } else {
            assert_eq!(w.left.memory[&16], 7);
            assert_ne!(w.left.memory, w.right.memory);
        }
    }
    Ok(())
}

#[test]
fn guard_missing_in_only_second_inductive_case_replans() -> Result<(), Refusal> {
    let mut narrow = scalar();
    narrow.registers.insert(RegId(0), fixed(0));
    let leaf = "fn @inc() -> () { entry: %x:bv8 = read_reg[0,bv8]\n %v:bv8 = add %x,1:bv8\n write_reg[0,bv8] %v\n ret }";
    let plan = checked(&[child(leaf, ONE, narrow)?])?;
    let root = "fn @root() -> () { entry: jump head(1:bv8)
        head(%n:bv8): write_reg[0,bv8] %n
        call 0:bv32,4:bv64,check
        check: %end:bv1 = eq %n,0:bv8
        br_if %end, done, more
        more: %prev:bv8 = sub %n,1:bv8
        jump head(%prev)
        done: ret }";
    let c = Contract { loops: induction().loops, ..scalar() };
    for drat in [true, false] {
        let (v, t) = run(&plan, root, ONE, c.clone(), ExactLimits { drat, ..Default::default() })?;
        assert!(matches!(v, Verdict::ProvedEquivalent { .. }));
        assert_eq!(t.elimination_refusals.get("uncovered_projection"), Some(&1), "{t:?}");
        assert_eq!(t.eliminated_callee_activations, 0);
        assert_eq!(t.guarded_original_activations, 1);
    }
    Ok(())
}

fn x86_program(pc: u64, body: &str) -> Program {
    Program::supplied(at(pc), MachineKind::X86SysVElf64, &arch_common::abi::SYSV, parse(body).expect(body)).expect("x86 program")
}

#[test]
fn hidden_undefined_choices_never_shift_following_caller_witness() -> Result<(), Refusal> {
    let leaf = "fn @leaf() -> () { entry: %u:bv16 = read_input[0,bv16]\n write_reg[0,bv8] 1:bv8\n ret }";
    let root_src = ROOT.replace("done: ret", "done: %u:bv16 = read_input[0,bv16]\n %b:bv8 = trunc[bv8] %u\n write_reg[0,bv8] %b\n ret");
    let c = Contract { symbolic_undefined_flags: true, ..scalar() };
    // A supplied GBA fixture must not publish symbolic undefined flags.
    assert!(child(leaf, ONE, c.clone()).is_err());
    let leaf_req = Request::verification(x86_program(4, leaf), parse(ONE)?, c.clone(), ExactSmtUnsat)?;
    let plan = checked(&[leaf_req])?;
    for force_original in [true, false] {
        let root = x86_program(0, &root_src);
        let mut rc = c.clone();
        rc.calls = Some(Arc::new(plan.calls(&root, &rc)?));
        let mut t = EliminationTelemetry::default();
        let v = spec::exact_with_telemetry(root.original().function(), &parse(ZERO)?, &rc, ExactLimits { force_original, ..Default::default() }, &mut Vec::new(), Some(&mut t))?;
        let Verdict::Counterexample(w) = v else { panic!("missing original caller choice") };
        assert_ne!(w.binary_outputs.outputs[0].low_u64(), 0);
        assert!(!w.undef_flags.is_empty(), "counterexample must persist keyed undefined-flag tape");
        let (bin_out, spec_out) = spec::replay_with_choices(root.original().function(), &parse(ZERO)?, &rc, &w.inputs, 128, &w.undef_flags)?;
        assert_eq!((bin_out, spec_out), (w.binary_outputs, w.spec_outputs));
        assert_eq!(t.eliminated_callee_activations, u64::from(!force_original));
    }
    Ok(())
}

#[test]
fn independently_replaced_frame_closure_dependency_and_host_fail_readmission() -> Result<(), Refusal> {
    let leaf = child(SCRATCH, ONE, memory()?)?;
    let rs = [leaf, Request::verification(program(0, ROOT), parse(ONE)?, memory()?, ExactSmtUnsat)?];
    for kind in [ObligationKind::Control, ObligationKind::Frame, ObligationKind::Exit] {
        let p = Package::new(&rs);
        p.change(|proof| proof.obligations.retain(|o| o.kind != kind));
        p.rejects(&rs);
    }
    let p = Package::new(&rs);
    p.change(|proof| proof.dependencies[0].proof[0] ^= 1);
    p.rejects(&rs);
    let p = Package::new(&rs);
    let path = file(&p.0, "subjects", &p.manifest().nodes[0].subject, "json");
    let mut subject: wire::SubjectRecord = wire::decode(&fs::read(&path)?)?;
    subject.host[0] ^= 1;
    fs::write(path, wire::encode(&subject)?)?;
    p.rejects(&rs);
    Ok(())
}

#[test]
fn ram_eliminates_only_complete_flat_outputs_not_gba_or_visible_input() -> Result<(), Refusal> {
    let limits = RamLimits { max_blocks: 2, ..Default::default() };
    for (gba, input) in [(false, false), (true, false), (false, true)] {
        let root = if input { x86_program(0, ROOT) } else { program(0, ROOT) };
        let mut c = scalar();
        let mut leaf = "fn @leaf() -> () { entry: write_reg[0,bv8] 1:bv8\n ret }".to_owned();
        let mut rhs = ONE;
        if gba { c.binary_bus = spec::Bus::Gba; }
        else if input {
            c.symbolic_undefined_flags = true;
            leaf = leaf.replace("entry:", "entry: %u:bv16 = read_input[0,bv16]\n");
        } else {
            c = memory()?;
            let word = spec::MemoryWord { span: c.regions[0].span, endian: Endian::Little };
            c.outputs.push((Output::Memory(word), Output::Return(1)));
            leaf = SCRATCH.into();
            rhs = "fn @pair() -> (bv8,bv8) { entry: ret 1:bv8,7:bv8 }";
        }
        let leaf_req = if input {
            Request::verification(x86_program(4, &leaf), parse(rhs)?, c, ExactSmtUnsat)?
        } else {
            child(&leaf, rhs, c)?
        };
        let plan = checked(&[leaf_req])?;
        let ram = plan.ram_calls(&root, RamHost::Direct(None))?;
        let compare = |limits| verify_ram_equivalence(ram.original(), &parse(&leaf)?,
            &RamContract { calls: [Some(&ram), None], private_stack: None }, limits);
        if gba || input {
            assert!(compare(limits).expect_err("must enter original").contains("budget"));
            assert!(compare(RamLimits::default())?.is_none());
        } else {
            assert!(compare(limits)?.is_none());
        }
    }
    Ok(())
}

/// Mutant #6: caller modifies a masked input byte before calling a receipted
/// leaf; the rechecked child guard fails on the modified byte and falls back
/// to the original body rather than projecting the producer's entry sample.
#[test]
fn mutant_06_caller_modifying_masked_byte_before_call_rechecks_guard() -> Result<(), Refusal> {
    let mut c = Contract {
        registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        regions: vec![spec::Region::absolute(16, vec![Byte { value: 0x02, free: 0xfc }], spec::RegionKind::Ram)?],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Default::default()
    };
    let leaf = "fn @leaf() -> () { entry: %b:bv8 = read_mem[bv8,le,align=1] 16:bv64\n write_reg[0,bv8] %b\n ret }";
    let leaf_spec = "fn @leaf_spec(%b:bv8) -> bv8 { entry: ret %b }";
    c.spec_args = vec![Source::Memory(spec::MemoryWord { span: c.regions[0].span, endian: Endian::Little })];
    let plan = checked(&[child(leaf, leaf_spec, c.clone())?])?;
    // Caller clears bit 1 of byte 16 (violating masked byte 0x02/0xfc) before calling leaf.
    let root = "fn @root() -> () { entry: write_mem[bv8,le,align=1] 16:bv64, 0x00:bv8\n call 0:bv32,4:bv64,done\n done: ret }";
    let wrong_spec = "fn @spec() -> bv8 { entry: ret 0x02:bv8 }";
    let root_c = Contract {
        registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        regions: vec![spec::Region::absolute(16, vec![Byte { value: 0x02, free: 0xfc }], spec::RegionKind::Ram)?],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Default::default()
    };
    let (v, t) = run(&plan, root, wrong_spec, root_c, ExactLimits::default())?;
    let Verdict::Counterexample(w) = v else { panic!("expected replayed counterexample, got {v:?}") };
    assert_eq!(w.binary_outputs.outputs[0].low_u64(), 0x00);
    assert_eq!(t.eliminated_callee_activations, 0);
    assert!(t.original_callee_activations > 0);
    Ok(())
}

#[test]
fn interprocedural_read_after_kill_allows_multi_call_elimination() -> Result<(), Refusal> {
    // Call 1 clobbers r3 (unpreserved). Call 2 unconditionally full-width writes r3
    // before reading it, then returns r3 in r0. Both calls must eliminate!
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let c2 = "fn @c2() -> () { entry: write_reg[3,bv8] 9:bv8\n %x:bv8 = read_reg[3,bv8]\n write_reg[0,bv8] %x\n ret }";
    let nine = "fn @nine() -> bv8 { entry: ret 9:bv8 }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,mid\n mid: call 0:bv32,8:bv64,done\n done: ret }";
    let plan = checked(&[
        Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?,
        Request::verification(program(8, c2), parse(nine)?, scalar(), ExactSmtUnsat)?,
    ])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(3), fixed(0));
    let (v, t) = run(&plan, root, nine, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 2, "{t:?}");
    assert_eq!(t.original_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn interprocedural_conditional_kill_keeps_register_live() -> Result<(), Refusal> {
    // Call 1 clobbers r3 = 7. Call 2 conditionally writes r3 = 9 (never reads r3).
    // Caller then reads r3 into r0 and compares against 9 (the kill arm), so only
    // the missed no-write branch (where call 1's 7 survives) witnesses a mismatch.
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let c2 = "fn @c2() -> () { entry:
        %f:bv1 = read_reg[2,bv1]
        write_reg[0,bv8] 1:bv8
        br_if %f, kill, skip
        kill: write_reg[3,bv8] 9:bv8
        ret
        skip: ret }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,mid
        mid: call 0:bv32,8:bv64,done
        done: %x:bv8 = read_reg[3,bv8]
        write_reg[0,bv8] %x
        ret }";
    let nine = "fn @nine() -> bv8 { entry: ret 9:bv8 }";
    let mut rc = scalar();
    rc.registers.insert(RegId(2), WordInit::Full(Width::B1));
    rc.registers.insert(RegId(3), fixed(9));
    // Bind c2 as a replay-only checked receipt (no spec_args or output on r3) so
    // only backward interprocedural liveness can keep r3 live across call 1.
    let mut c2_contract = scalar();
    c2_contract.registers.insert(RegId(2), WordInit::Full(Width::B1));
    let plan = checked(&[
        Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?,
        Request::verification(program(8, c2), parse(ONE)?, c2_contract, ExactSmtUnsat)?,
    ])?;
    let (v, t) = run(&plan, root, nine, rc, Default::default())?;
    let Verdict::Counterexample(w) = v else { panic!("lost live conditional clobber: {v:?}") };
    assert_eq!(w.binary_outputs.outputs[0].low_u64(), 7);
    // Both calls are refused: c2 writes r3 while r3 is live in `done`, and c1
    // writes r3 while r3 survives backward through c2's no-write arm.
    assert_eq!(t.elimination_refusals.get("live_clobber"), Some(&2), "{t:?}");
    Ok(())
}

#[test]
fn nested_guard_register_demand_prevents_earlier_clobber() -> Result<(), Refusal> {
    // Call 1 clobbers r3. Call 2's receipt guard requires r3 == 0 (even though c2
    // itself writes r0 = 1 without reading r3). Call 1 must stay refused!
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let c2 = "fn @c2() -> () { entry: write_reg[0,bv8] 1:bv8\n ret }";
    let mut g2 = scalar();
    g2.registers.insert(RegId(3), fixed(0));
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,mid\n mid: call 0:bv32,8:bv64,done\n done: ret }";
    let plan = checked(&[
        Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?,
        Request::verification(program(8, c2), parse(ONE)?, g2, ExactSmtUnsat)?,
    ])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(3), fixed(0));
    let (v, t) = run(&plan, root, ONE, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.elimination_refusals.get("live_clobber"), Some(&1), "{t:?}");
    Ok(())
}

#[test]
fn trap_exit_does_not_taint_unrelated_scratch_register() -> Result<(), Refusal> {
    // Canonical-address-style split: `br_if %flag, trap, ok` where `trap` is `TrapExit`.
    // Call 1 clobbers dead r3; trap_exit must not dump `&all` into demand and block elimination.
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done
        done: %flag:bv1 = read_reg[2,bv1]
        br_if %flag, trap, ok
        trap: trap_exit[7]
        ok: ret }";
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
    rc.registers.insert(RegId(3), fixed(0));
    let (v, t) = run(&plan, root, ONE, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    assert_eq!(t.original_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn trap_op_does_not_taint_unrelated_scratch_register() -> Result<(), Refusal> {
    // Canonical-address-style split with `Op::Trap(Arch(3))` followed by `TrapExit`:
    // Call 1 clobbers dead r3; `Op::Trap` cuts and discards the path in `spec::exact`
    // without reading registers, so it must not dump `&all` and block elimination.
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done
        done: %flag:bv1 = read_reg[2,bv1]
        br_if %flag, trap, ok
        trap: trap[3]
        trap_exit[7]
        ok: ret }";
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
    rc.registers.insert(RegId(3), fixed(0));
    let (v, t) = run(&plan, root, ONE, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    assert_eq!(t.original_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn unconstrained_full_init_register_absent_from_caller_eliminates() -> Result<(), Refusal> {
    // Callee writes r2 before anything reads it and declares unconstrained r2: Full(B8),
    // which the caller's entry bank does not carry. Both `required_entry_registers`
    // and `child_guard` skip it safely.
    let c1 = "fn @c1() -> () { entry: write_reg[2,bv8] 7:bv8\n %x:bv8 = read_reg[2,bv8]\n write_reg[0,bv8] 1:bv8\n ret }";
    let mut c1_contract = scalar();
    c1_contract.registers.insert(RegId(2), WordInit::Full(Width::B8));
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, c1_contract, ExactSmtUnsat)?])?;
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
    let (v, t) = run(&plan, root, ONE, scalar(), Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    assert_eq!(t.original_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn unconstrained_full_init_register_read_by_callee_requires_entry_register() -> Result<(), Refusal> {
    // P0 regression: callee declares unconstrained r2: Full(B8) and reads r2 (dead read)
    // before writing it. When r2 is absent from the caller's entry bank, `force_original`
    // refuses on missing ReadReg(r2). Checked elimination must NOT bypass it and prove
    // equivalent; it must match `force_original` by failing on the original body.
    let c1 = "fn @c1() -> () { entry: %dead:bv8 = read_reg[2,bv8]\n write_reg[0,bv8] 1:bv8\n ret }";
    let mut c1_contract = scalar();
    c1_contract.registers.insert(RegId(2), WordInit::Full(Width::B8));
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, c1_contract, ExactSmtUnsat)?])?;
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
    let orig = run(&plan, root, ONE, scalar(), ExactLimits { force_original: true, ..Default::default() });
    let checked_run = run(&plan, root, ONE, scalar(), Default::default());
    assert!(matches!(orig, Err(Refusal::Invalid(ref m)) if m.contains("register 2")), "{orig:?}");
    assert!(matches!(checked_run, Err(Refusal::Invalid(ref m)) if m.contains("register 2")), "{checked_run:?}");
    Ok(())
}

#[test]
fn unresolved_subcall_falls_back_conservatively_to_all_live() -> Result<(), Refusal> {
    // Call 1 clobbers r3. After call 1, an unreachable (dead under r2 == 0) branch
    // has an unbound subcall (target 12 without a binding in `plan`). Original-body
    // replay never enters `sub`, while `live.rs` sees `plan.site == None` on `sub`
    // and falls back conservatively to `all`, refusing call 1 with `live_clobber`.
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,mid
        mid: %f:bv1 = read_reg[2,bv1]
        br_if %f, sub, done
        sub: call 0:bv32,12:bv64,done
        done: ret }";
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
    rc.registers.insert(RegId(3), fixed(0));
    let (_, t) = run(&plan, root, ONE, rc, Default::default())?;
    assert_eq!(t.elimination_refusals.get("live_clobber"), Some(&1), "{t:?}");
    assert_eq!(t.eliminated_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn wrapper_calling_initializing_leaf_does_not_require_absent_register() -> Result<(), Refusal> {
    // Sol P2 #4 / Astra P2 #4: wrapper calls a leaf that unconditionally writes r2
    // before reading it, and wrapper declares unconstrained r2: Full(B8). When r2 is
    // absent from the outer caller, neither wrapper nor leaf requires incoming r2.
    let leaf = "fn @leaf() -> () { entry: write_reg[2,bv8] 5:bv8\n %x:bv8 = read_reg[2,bv8]\n write_reg[0,bv8] %x\n ret }";
    let five = "fn @five() -> bv8 { entry: ret 5:bv8 }";
    let leaf_plan = checked(&[Request::verification(program(8, leaf), parse(five)?, scalar(), ExactSmtUnsat)?])?;
    let wrapper = "fn @wrapper() -> () { entry: call 0:bv32,8:bv64,done\n done: ret }";
    let mut wrapper_c = scalar();
    wrapper_c.registers.insert(RegId(2), WordInit::Full(Width::B8));
    wrapper_c.calls = Some(Arc::new(leaf_plan.calls(&program(4, wrapper), &wrapper_c)?));
    let plan = checked(&[
        Request::verification(program(8, leaf), parse(five)?, scalar(), ExactSmtUnsat)?,
        Request::verification(program(4, wrapper), parse(five)?, wrapper_c, ExactSmtUnsat)?,
    ])?;
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
    let (v, t) = run(&plan, root, five, scalar(), Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    assert_eq!(t.original_callee_activations, 0, "{t:?}");
    Ok(())
}

#[test]
fn diamond_dag_liveness_terminates_linearly_with_unbound_leaf() -> Result<(), Refusal> {
    // Astra P1 #2 + Sol P1 #1: depth-18 diamond DAG where each level calls the next
    // level twice and one branch reads a distinct register, ending at a dead unbound
    // call. Per-callee (gen, exit_pass, fault_pass) summaries run in milliseconds
    // instead of blowing up O(2^18).
    let depth = 18u64;
    let mut reqs = Vec::new();
    let leaf_pc = 4 + depth * 4;
    let leaf = "fn @leaf() -> () { entry: %f:bv1 = read_reg[2,bv1]
        br_if %f, miss, ok
        miss: call 0:bv32,9999:bv64,ok
        ok: write_reg[0,bv8] 1:bv8
        ret }";
    let mut leaf_c = scalar();
    leaf_c.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
    reqs.push(Request::verification(program(leaf_pc, leaf), parse(ONE)?, leaf_c, ExactSmtUnsat)?);
    for level in (0..depth).rev() {
        let pc = 4 + level * 4;
        let next = pc + 4;
        let reg = 10 + (level % 8);
        let body = format!(
            "fn @l{level}() -> () {{ entry: %f:bv1 = read_reg[2,bv1]
                br_if %f, left, right
                left: call 0:bv32,{next}:bv64,lcont
                lcont: %v:bv8 = read_reg[{reg},bv8]
                write_reg[0,bv8] 1:bv8
                ret
                right: call 0:bv32,{next}:bv64,rcont
                rcont: write_reg[0,bv8] 1:bv8
                ret }}"
        );
        let mut c = scalar();
        c.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
        c.registers.insert(RegId(reg as u16), fixed(0));
        reqs.push(Request::verification(program(pc, &body), parse(ONE)?, c, ExactSmtUnsat)?);
    }
    let plan = checked(&reqs)?;
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }";
    let mut rc = scalar();
    rc.registers.insert(RegId(2), WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
    for reg in 10..18 {
        rc.registers.insert(RegId(reg), fixed(0));
    }
    let (v, t) = run(&plan, root, ONE, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    Ok(())
}

#[test]
fn unmapped_body_full_write_kills_register_after_call() -> Result<(), Refusal> {
    // On an unmapped (non-machine) body there is no architectural width map, so
    // `write_reg[3,bv8]` is treated as a full-width kill before `read_reg[3,bv8]`.
    // Mapped partial-width refusal is covered by `live::tests`.
    let c1 = "fn @c1() -> () { entry: write_reg[3,bv8] 7:bv8\n write_reg[0,bv8] 1:bv8\n ret }";
    let root = "fn @root() -> () { entry: call 0:bv32,4:bv64,done
        done: write_reg[3,bv8] 9:bv8
        %x:bv8 = read_reg[3,bv8]
        write_reg[0,bv8] %x
        ret }";
    let plan = checked(&[Request::verification(program(4, c1), parse(ONE)?, scalar(), ExactSmtUnsat)?])?;
    let mut rc = scalar();
    rc.registers.insert(RegId(3), fixed(0));
    let nine = "fn @nine() -> bv8 { entry: ret 9:bv8 }";
    let (v, t) = run(&plan, root, nine, rc, Default::default())?;
    assert!(matches!(v, Verdict::ProvedEquivalent { .. }), "{v:?}");
    assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
    Ok(())
}
