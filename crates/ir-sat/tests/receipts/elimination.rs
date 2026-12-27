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
fn receipt_differential_samples_and_records_live_flags_across_calls() -> Result<(), Refusal> {
    let leaf = "fn @leaf() -> () { entry: %u:bv16 = read_input[0,bv16]\n %z:bv16 = xor %u,%u\n %b:bv8 = trunc[bv8] %z\n write_reg[0,bv8] %b\n ret }";
    let root = x86_program(0, &ROOT.replace("done: ret", "done: %u:bv16 = read_input[0,bv16]\n %b:bv8 = trunc[bv8] %u\n write_reg[0,bv8] %b\n ret"));
    let mut c = Contract { symbolic_undefined_flags: true, ..scalar() };
    let plan = checked(&[Request::verification(x86_program(4, leaf), parse(ZERO)?, c.clone(), ExactSmtUnsat)?])?;
    c.calls = Some(Arc::new(plan.calls(&root, &c)?));
    let f = root.original().function();
    let rhs = parse(ONE)?;
    let opts = spec::DifferentialOptions { cases: 1, ..Default::default() };
    let Verdict::Counterexample(w) = spec::differential(f, &rhs, &c, opts)? else { panic!("sample mismatch") };
    assert_eq!(w.undef_flags.len(), 2);
    assert!(spec::replay(f, &rhs, &c, &w.inputs, 128).is_err());
    assert!(spec::replay_with_choices(f, &rhs, &c, &w.inputs, 128, &w.undef_flags[1..]).is_err());
    let replay = spec::replay_with_choices(f, &rhs, &c, &w.inputs, 128, &w.undef_flags)?;
    assert_eq!(replay, (w.binary_outputs, w.spec_outputs));
    Ok(())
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

fn chain_scalar_callee(blocks: usize, delta: u8, extra_insts: &str) -> String {
    let mut src = format!("fn @chain() -> () {{\nentry:\n  %v0:bv8 = read_reg[0, bv8]\n  {extra_insts}\n  jump b1\n");
    for i in 1..blocks {
        let prev = i - 1;
        src.push_str(&format!("b{i}:\n  %v{i}:bv8 = add %v{prev}, 1:bv8\n"));
        if i + 1 < blocks {
            src.push_str(&format!("  jump b{}\n", i + 1));
        } else {
            // Adjust final step so total sum equals delta regardless of block count.
            let rem = delta.wrapping_sub(blocks.saturating_sub(1) as u8);
            src.push_str(&format!("  %out:bv8 = add %v{i}, {rem}:bv8\n  write_reg[0, bv8] %out\n  ret\n"));
        }
    }
    src.push('}');
    src
}

fn add_spec(delta: u8) -> String {
    format!("fn @add_delta(%x:bv8) -> bv8 {{ entry: %y:bv8 = add %x, {delta}:bv8\n ret %y }}")
}

fn scalar_arg_contract() -> Contract {
    Contract {
        spec_args: vec![Source::Register(RegId(0))],
        ..scalar()
    }
}

#[test]
fn comparison_scalar_projection_beats_budget_and_matches_original() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as CmpContract, Proof, Verdict as CmpVerdict, compare};
    let leaf = chain_scalar_callee(20, 85, "write_reg[3, bv8] 7:bv8");
    let root_src = "fn @root() -> bv8 { entry: call 0:bv32, 4:bv64, done\n done: %r:bv8 = read_reg[0, bv8]\n ret %r }";
    let inline_src = "fn @inline() -> bv8 { entry: %x:bv8 = read_reg[0, bv8]\n %y:bv8 = add %x, 85:bv8\n write_reg[0, bv8] %y\n ret %y }";
    let root = program(0, root_src);
    let leaf_prog = program(4, &leaf);
    let inline = parse(inline_src)?;
    let req = child(&leaf, &add_spec(85), scalar_arg_contract())?;
    let pkg = Package::new(std::slice::from_ref(&req));
    let plan = admit(&pkg.0, &[req])?;
    let cmp = CmpContract::default();
    let projected = plan.ram_calls(&root, RamHost::Comparison(&cmp, &cmp.sides[0]))?;
    let original = RamPlan::originals(root.clone(), [leaf_prog])?;

    let tight = RamLimits { max_blocks: 8, ..Default::default() };
    let v_proj_tight = compare(projected.original(), &inline, &CmpContract { calls: [Some(&projected), None], ..Default::default() }, tight);
    assert!(matches!(v_proj_tight, CmpVerdict::Equivalent(Proof::Complete)), "{v_proj_tight:?}");
    let (v_orig_tight, stats) = ir_sat::compare::compare_with_stats(original.original(), &inline,
        &CmpContract { calls: [Some(&original), None], ..Default::default() }, tight);
    assert!(matches!(v_orig_tight, CmpVerdict::Unknown { kind: "budget", .. }), "{v_orig_tight:?}");
    let failed = stats.projection_telemetry.totals();
    assert_eq!((failed.attempted, failed.failed_attempts()), (1, 1));
    assert_eq!((failed.projected_activations, failed.original_activations), (0, 0));

    let wide = RamLimits { max_blocks: 64, ..Default::default() };
    let v_proj_wide = compare(projected.original(), &inline, &CmpContract { calls: [Some(&projected), None], ..Default::default() }, wide);
    let v_orig_wide = compare(original.original(), &inline, &CmpContract { calls: [Some(&original), None], ..Default::default() }, wide);
    assert!(matches!(v_proj_wide, CmpVerdict::Equivalent(Proof::Complete)), "{v_proj_wide:?}");
    assert!(matches!(v_orig_wide, CmpVerdict::Equivalent(Proof::Complete)), "{v_orig_wide:?}");
    Ok(())
}

#[test]
fn comparison_preserves_partial_and_nested_originals() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as Cmp, Verdict as ResultKind, compare_with_stats};
    let mut loop_request = induction();
    loop_request.loops[0].variant = None;
    let partial = Request::verification(loop_request.program, parse(RET)?, Contract {
        registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        preserved: vec![RegId(0)], loops: loop_request.loops, ..Default::default()
    }, ExactInductive)?;
    let caller = program(0, "fn @enter() -> () { entry: call 0:bv32,24:bv64,done\n done: ret }");
    let plan = checked(&[partial])?;
    let c = Cmp::default();
    let calls = plan.ram_calls(&caller, RamHost::Comparison(&c, &c.sides[0]))?;
    let nop = parse("fn @nop() -> () { entry: ret }")?;
    let (v, stats) = compare_with_stats(calls.original(), &nop, &Cmp { calls: [Some(&calls), None], ..c }, Default::default());
    assert!(matches!(v, ResultKind::Equivalent(_)), "{v:?}");
    let partial = stats.projection_telemetry.totals();
    assert_eq!(partial.refusals.get("not_closed_total"), Some(&1), "{partial:?}");

    let inner = Request::verification(program(8, "fn @leaf() -> () { entry: write_reg[0,bv8] 1:bv8\n ret }"),
        parse(ONE)?, scalar(), ExactSmtUnsat)?;
    let outer = child("fn @mid() -> () { entry: call 0:bv32,8:bv64,done\n done: ret }", ONE, scalar())?;
    let plan = checked(&[inner, outer])?;
    let c = Cmp { registers: [RegId(0)].into(), ..Default::default() };
    let calls = plan.ram_calls(&program(0, ROOT), RamHost::Comparison(&c, &c.sides[0]))?;
    let zero = parse("fn @zero() -> () { entry: write_reg[0,bv8] 0:bv8\n ret }")?;
    let (v, stats) = compare_with_stats(calls.original(), &zero, &Cmp { calls: [Some(&calls), None], ..c }, Default::default());
    let ResultKind::Divergent(d) = v else { panic!("lost nested original: {v:?}") };
    assert_eq!(d.replay.left.registers[&RegId(0)].low_u64(), 1);
    let counts = stats.projection_telemetry.totals();
    assert_eq!(counts.refusals.get("nested_call"), Some(&1), "{counts:?}");
    assert_eq!((counts.original_activations, counts.projected_activations), (1, 1));
    Ok(())
}

#[test]
fn comparison_scalar_projection_composes_with_phased_lockstep() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as CmpContract, Observe, Proof, Verdict as CmpVerdict, compare};
    let leaf_dead = chain_scalar_callee(20, 3, "write_reg[3, bv8] 7:bv8");
    let leaf_clean = chain_scalar_callee(20, 3, "");
    let call_1x = "fn @loop1(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          call 0:bv32, 4:bv64, back
        back:
          %next:bv32 = sub %rem, 1:bv32
          jump header(%next)
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let call_2x = "fn @loop2(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          call 0:bv32, 4:bv64, mid
        mid:
          call 0:bv32, 4:bv64, back
        back:
          %next:bv32 = sub %rem, 2:bv32
          jump header(%next)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          call 0:bv32, 4:bv64, exit
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let inline_1x = "fn @in1(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %x:bv8 = read_reg[0, bv8]
          %y:bv8 = add %x, 3:bv8
          write_reg[0, bv8] %y
          %next:bv32 = sub %rem, 1:bv32
          jump header(%next)
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let inline_2x = "fn @in2(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %x:bv8 = read_reg[0, bv8]
          %y:bv8 = add %x, 6:bv8
          write_reg[0, bv8] %y
          %next:bv32 = sub %rem, 2:bv32
          jump header(%next)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %tx:bv8 = read_reg[0, bv8]
          %ty:bv8 = add %tx, 3:bv8
          write_reg[0, bv8] %ty
          ret %ty
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let tight = RamLimits { max_blocks: 12, ..Default::default() };
    let req_dead = child(&leaf_dead, &add_spec(3), scalar_arg_contract())?;
    let pkg_dead = Package::new(std::slice::from_ref(&req_dead));
    let plan_dead = admit(&pkg_dead.0, &[req_dead])?;
    let leaf_dead_prog = program(4, &leaf_dead);

    // Both 2:1 (call_1x vs inline_2x) and 1:2 (call_2x vs inline_1x) prove under tight budget.
    for (observe, root_src, other_src, want_strides) in [
        (Observe::Return, call_1x, inline_2x, [2, 1]),
        (Observe::Return, call_2x, inline_1x, [1, 2]),
        (Observe::Ram, call_1x, inline_2x, [2, 1]),
    ] {
        let root = program(0, root_src);
        let other = parse(other_src)?;
        let cmp = CmpContract { observe, ..Default::default() };
        let projected = plan_dead.ram_calls(&root, RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let original = RamPlan::originals(root, [leaf_dead_prog.clone()])?;
        let v_proj = compare(projected.original(), &other, &CmpContract { observe, calls: [Some(&projected), None], ..Default::default() }, tight);
        assert!(
            matches!(v_proj, CmpVerdict::Equivalent(Proof::PhasedLockstep { strides, .. }) if strides == want_strides),
            "{observe:?} {want_strides:?}: {v_proj:?}"
        );
        let v_orig = compare(original.original(), &other, &CmpContract { observe, calls: [Some(&original), None], ..Default::default() }, tight);
        assert!(matches!(v_orig, CmpVerdict::Unknown { .. }), "original must hit budget: {v_orig:?}");
    }

    // Observe::Events with device_write in caller loop: omitted r3 forces fallback;
    // an omitted-free scalar callee projects cleanly alongside the host response tape.
    let ev_call_1x = "fn @ev_loop1(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %b:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b
          call 0:bv32, 4:bv64, back
        back:
          %next:bv32 = sub %rem, 1:bv32
          jump header(%next)
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let ev_inline_2x = "fn @ev_in2(%n:bv32) -> bv8 {
        entry: jump header(%n)
        header(%rem:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b0
          %x0:bv8 = read_reg[0, bv8]
          %y0:bv8 = add %x0, 3:bv8
          write_reg[0, bv8] %y0
          %b1:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b1
          %x1:bv8 = read_reg[0, bv8]
          %y1:bv8 = add %x1, 3:bv8
          write_reg[0, bv8] %y1
          %next:bv32 = sub %rem, 2:bv32
          jump header(%next)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_input[1, bv8]
          device_write[2, bv8] %bt
          %xt:bv8 = read_reg[0, bv8]
          %yt:bv8 = add %xt, 3:bv8
          write_reg[0, bv8] %yt
          ret %yt
        exit:
          %out:bv8 = read_reg[0, bv8]
          ret %out
    }";
    let ev_root = program(0, ev_call_1x);
    let ev_other = parse(ev_inline_2x)?;
    let cmp_ev = CmpContract { observe: Observe::Events, ..Default::default() };
    let proj_ev_dead = plan_dead.ram_calls(&ev_root, RamHost::Comparison(&cmp_ev, &cmp_ev.sides[0]))?;
    let v_ev_dead = compare(proj_ev_dead.original(), &ev_other, &CmpContract { observe: Observe::Events, calls: [Some(&proj_ev_dead), None], ..Default::default() }, tight);
    assert!(matches!(v_ev_dead, CmpVerdict::Unknown { .. }), "device_write must keep omitted r3 live: {v_ev_dead:?}");

    let req_clean = child(&leaf_clean, &add_spec(3), scalar_arg_contract())?;
    let pkg_clean = Package::new(std::slice::from_ref(&req_clean));
    let plan_clean = admit(&pkg_clean.0, &[req_clean])?;

    // Both rem and r0 initially equal their entry terms. The first step
    // breaks these equalities; the rebuilt step keeps cross-side equality.
    // Only the latter owns an activation, including when forced original.
    let c = CmpContract::default();
    let calls = plan_clean.ram_calls(&program(0, call_1x), RamHost::Comparison(&c, &c.sides[0]))?;
    let other = parse(inline_1x)?;
    for force_original in [false, true] {
        let c = CmpContract { calls: [Some(&calls), None], force_original, ..Default::default() };
        let (v, stats) = ir_sat::compare::compare_with_stats(calls.original(), &other, &c, RamLimits::default());
        assert!(matches!(v, CmpVerdict::Equivalent(Proof::Lockstep { .. })), "{v:?}");
        let t = stats.projection_telemetry.totals();
        assert_eq!((t.attempted, t.failed_attempts()), (2, 1), "{t:?}");
        assert_eq!(t.projected_activations, u64::from(!force_original));
        assert_eq!(t.original_activations, u64::from(force_original));
        assert_eq!(t.refusals.get("forced_original"), force_original.then_some(&1));
    }

    // An always-odd auxiliary slot suggests peeling the scalar for even n.
    // At n=0 it exits before the peer reaches its cut, so that peel loses.
    let peel = parse(&inline_2x.replace("entry: jump", "entry: %odd_slot:bv32 = or %n, 1:bv32\n jump"))?;
    let c = CmpContract { calls: [Some(&calls), None], ..Default::default() };
    let phased = |peer| {
        let (v, stats) = ir_sat::compare::compare_with_stats(calls.original(), peer, &c, tight);
        assert!(matches!(v, CmpVerdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");
        let t = stats.projection_telemetry.totals();
        assert_eq!((t.projected_activations, t.original_activations), (2, 0), "{t:?}");
        assert!(t.refusals.is_empty(), "{t:?}");
        t.failed_attempts()
    };
    assert_eq!(phased(&peel), phased(&parse(inline_2x)?) + 1);

    let proj_ev_clean = plan_clean.ram_calls(&ev_root, RamHost::Comparison(&cmp_ev, &cmp_ev.sides[0]))?;
    let v_ev_clean = compare(proj_ev_clean.original(), &ev_other, &CmpContract { observe: Observe::Events, calls: [Some(&proj_ev_clean), None], ..Default::default() }, tight);
    assert!(
        matches!(v_ev_clean, CmpVerdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })),
        "omitted-free scalar callee must compose with Observe::Events phased lockstep: {v_ev_clean:?}"
    );
    Ok(())
}

#[derive(Default)]
struct RegOnlyHost {
    regs: std::collections::BTreeMap<RegId, Bits>,
}
impl ir_eval::MachineEnv for RegOnlyHost {
    fn event(&mut self, event: ir_eval::Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            ir_eval::Event::ReadReg(id, _) => Ok(self.regs.get(&id).cloned()),
            ir_eval::Event::WriteReg(id, v) => {
                self.regs.insert(id, v.clone());
                Ok(None)
            }
            other @ (ir_eval::Event::ReadMem(..)
            | ir_eval::Event::WriteMem(..)
            | ir_eval::Event::ReadInput(..)
            | ir_eval::Event::DeviceRead(..)
            | ir_eval::Event::DeviceWrite(..)
            | ir_eval::Event::Barrier(_)
            | ir_eval::Event::Trap(_)) => Err(format!("unexpected event {other:?}")),
        }
    }
}

#[test]
fn comparison_scalar_projection_mutated_output_replays_original() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as CmpContract, Verdict as CmpVerdict, compare};
    let leaf = chain_scalar_callee(16, 85, "write_reg[3, bv8] 7:bv8");
    let root_src = "fn @root() -> bv8 { entry: call 0:bv32, 4:bv64, done\n done: %r:bv8 = read_reg[0, bv8]\n ret %r }";
    let mutated_inline = parse("fn @mutated() -> bv8 { entry: %x:bv8 = read_reg[0, bv8]\n %y:bv8 = add %x, 86:bv8\n write_reg[0, bv8] %y\n ret %y }")?;
    let root = program(0, root_src);
    let leaf_fn = parse(&leaf)?;
    let req = child(&leaf, &add_spec(85), scalar_arg_contract())?;
    let pkg = Package::new(std::slice::from_ref(&req));
    let plan = admit(&pkg.0, &[req])?;
    let cmp = CmpContract::default();
    let projected = plan.ram_calls(&root, RamHost::Comparison(&cmp, &cmp.sides[0]))?;

    // Too small for original-callee replay: fails closed rather than returning a fake witness.
    let v_tight = compare(
        projected.original(),
        &mutated_inline,
        &CmpContract { calls: [Some(&projected), None], ..Default::default() },
        RamLimits { max_blocks: 8, ..Default::default() },
    );
    assert!(matches!(v_tight, CmpVerdict::Unknown { kind: "budget", .. }), "{v_tight:?}");

    // With replay budget, returns a Divergent verdict replayed through the original callee.
    let v_div = compare(
        projected.original(),
        &mutated_inline,
        &CmpContract { calls: [Some(&projected), None], ..Default::default() },
        RamLimits { max_blocks: 32, ..Default::default() },
    );
    let CmpVerdict::Divergent(d) = v_div else {
        panic!("expected replayed Divergent, got {v_div:?}");
    };
    let mut host = RegOnlyHost { regs: d.replay.registers.clone() };
    let eval_exit = ir_eval::Executable::new(&leaf_fn)?.start(&[])?.run(&mut host, 64)?;
    assert_eq!(eval_exit, ir_eval::Exit::Return(vec![]));
    let orig_r0 = host.regs[&RegId(0)].clone();
    let ir_sat::equiv::RamExit::Return(left_ret) = &d.replay.left.exit else {
        panic!("expected return on left: {:?}", d.replay.left.exit);
    };
    let ir_sat::equiv::RamExit::Return(right_ret) = &d.replay.right.exit else {
        panic!("expected return on right: {:?}", d.replay.right.exit);
    };
    assert_eq!(left_ret[0], orig_r0);
    assert_eq!(right_ret[0].low_u64(), orig_r0.low_u64().wrapping_add(1) & 0xff);
    assert_eq!(d.replay.left.registers[&RegId(3)], host.regs[&RegId(3)]);
    assert_eq!(d.replay.left.registers[&RegId(3)].low_u64(), 7);
    Ok(())
}

#[test]
fn comparison_scalar_projection_negative_controls_fall_back_to_original() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as CmpContract, Side, Table, Verdict as CmpVerdict, compare};
    let tight = RamLimits { max_blocks: 8, ..Default::default() };
    let wide = RamLimits { max_blocks: 64, ..Default::default() };
    let root_src = "fn @root() -> bv8 { entry: call 0:bv32, 4:bv64, done\n done: %r:bv8 = read_reg[0, bv8]\n ret %r }";
    let inline_85 = parse("fn @in85() -> bv8 { entry: %x:bv8 = read_reg[0, bv8]\n %y:bv8 = add %x, 85:bv8\n write_reg[0, bv8] %y\n ret %y }")?;

    // 1. Missing entry input: spec_args references r5 declared on callee contract but absent from caller/callee IR.
    {
        let leaf = chain_scalar_callee(20, 85, "");
        let mut c = scalar_arg_contract();
        c.registers.insert(RegId(5), WordInit::Full(Width::B8));
        c.spec_args.push(Source::Register(RegId(5)));
        let req = child(&leaf, "fn @ignore(%x:bv8, %unused:bv8) -> bv8 { entry: %y:bv8 = add %x, 85:bv8\n ret %y }", c)?;
        let pkg = Package::new(std::slice::from_ref(&req));
        let plan = admit(&pkg.0, &[req])?;
        let cmp = CmpContract::default();
        let ram = plan.ram_calls(&program(0, root_src), RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(ram.original(), &inline_85, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "missing input must fall back: {vt:?}");
        let vw = compare(ram.original(), &inline_85, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, wide);
        assert!(matches!(vw, CmpVerdict::Equivalent(_)), "{vw:?}");
    }

    // 2. Live omitted 8-bit register and 1-bit flag must fall back and replay real clobber.
    // Pre-initialize each clobbered cell to 0 so erasing the clobber would falsely prove Equivalent.
    for (pre_init, write, read, reg, width) in [
        ("write_reg[3, bv8] 0:bv8", "write_reg[3, bv8] 7:bv8", "%c:bv8 = read_reg[3, bv8]\n ret %c", RegId(3), Width::B8),
        ("write_reg[17, bv1] 0:bv1", "write_reg[17, bv1] 1:bv1", "%c:bv1 = read_reg[17, bv1]\n br_if %c, yes, no\n yes: ret 1:bv8\n no: ret 0:bv8", RegId(17), Width::B1),
    ] {
        let leaf = chain_scalar_callee(20, 85, write);
        let root = program(0, &format!("fn @root() -> bv8 {{ entry: {pre_init}\n call 0:bv32, 4:bv64, done\n done: {read} }}"));
        let zero_rhs = parse("fn @zero() -> bv8 { entry: ret 0:bv8 }")?;
        let req = child(&leaf, &add_spec(85), scalar_arg_contract())?;
        let pkg = Package::new(std::slice::from_ref(&req));
        let plan = admit(&pkg.0, &[req])?;
        let cmp = CmpContract::default();
        let ram = plan.ram_calls(&root, RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(ram.original(), &zero_rhs, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "reg {} must fall back: {vt:?}", reg.0);
        let vw = compare(ram.original(), &zero_rhs, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, wide);
        let CmpVerdict::Divergent(d) = vw else { panic!("lost live clobber on reg {}: {vw:?}", reg.0) };
        let expected = if width == Width::B8 { 7 } else { 1 };
        let ir_sat::equiv::RamExit::Return(ret) = &d.replay.left.exit else { panic!("{:?}", d.replay.left.exit) };
        assert_eq!(ret[0].low_u64(), expected);
    }

    // 3. Eventful callees: symbolic_undefined_flags + ReadInput(0, B16) and DeviceWrite.
    {
        let ev_leaf = chain_scalar_callee(20, 85, "%u:bv16 = read_input[0, bv16]");
        let ev_c = Contract { symbolic_undefined_flags: true, ..scalar_arg_contract() };
        let req = Request::verification(x86_program(4, &ev_leaf), parse(&add_spec(85))?, ev_c, ExactSmtUnsat)?;
        let pkg = Package::new(std::slice::from_ref(&req));
        let plan = admit(&pkg.0, &[req])?;
        let cmp = CmpContract::default();
        let ram = plan.ram_calls(&x86_program(0, root_src), RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(ram.original(), &inline_85, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "input_events must fall back: {vt:?}");
        let vw = compare(ram.original(), &inline_85, &CmpContract { calls: [Some(&ram), None], ..Default::default() }, wide);
        assert!(matches!(vw, CmpVerdict::Equivalent(_)), "{vw:?}");

        // A DeviceWrite callee cannot obtain a verification Producer; bound as an
        // original body it must stay concrete and preserve the observable event.
        let dev_leaf = chain_scalar_callee(20, 85, "device_write[2, bv8] 4:bv8");
        let dev_ram = RamPlan::originals(program(0, root_src), [program(4, &dev_leaf)])?;
        let ev_cmp = CmpContract { observe: ir_sat::compare::Observe::Events, calls: [Some(&dev_ram), None], ..Default::default() };
        let vt = compare(dev_ram.original(), &inline_85, &ev_cmp, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "device_write must stay concrete: {vt:?}");
        let vw = compare(dev_ram.original(), &inline_85, &ev_cmp, wide);
        assert!(matches!(vw, CmpVerdict::Divergent(_)), "device_write event must remain visible: {vw:?}");
    }

    // 4. Memory-reading and memory-writing callees fall back in comparison.
    {
        let span = ByteSpan::absolute(16, 1).expect("span");
        let word = spec::MemoryWord { span, endian: Endian::Little };
        let rd_leaf = chain_scalar_callee(20, 85, "%b:bv8 = read_mem[bv8, le, align=1] 16:bv64");
        let mut rd_c = scalar_arg_contract();
        rd_c.regions.push(spec::Region { span, bytes: vec![Byte::ANY], kind: spec::RegionKind::Ram });
        let rd_req = child(&rd_leaf, &add_spec(85), rd_c)?;
        let rd_pkg = Package::new(std::slice::from_ref(&rd_req));
        let rd_plan = admit(&rd_pkg.0, &[rd_req])?;
        let cmp = CmpContract::default();
        let rd_ram = rd_plan.ram_calls(&program(0, root_src), RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(rd_ram.original(), &inline_85, &CmpContract { calls: [Some(&rd_ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "memory reader must fall back: {vt:?}");

        let wr_leaf = chain_scalar_callee(20, 85, "write_mem[bv8, le, align=1] 16:bv64, 7:bv8");
        let mut wr_c = scalar_arg_contract();
        wr_c.regions.push(spec::Region { span, bytes: vec![Byte::ANY], kind: spec::RegionKind::Ram });
        wr_c.outputs.push((Output::Memory(word), Output::Return(1)));
        let wr_spec = "fn @wr_spec(%x:bv8) -> (bv8, bv8) { entry: %y:bv8 = add %x, 85:bv8\n ret %y, 7:bv8 }";
        let wr_req = child(&wr_leaf, wr_spec, wr_c)?;
        let wr_pkg = Package::new(std::slice::from_ref(&wr_req));
        let wr_plan = admit(&wr_pkg.0, &[wr_req])?;
        let cmp_ram = CmpContract { observe: ir_sat::compare::Observe::Ram, ..Default::default() };
        let wr_ram_obs = wr_plan.ram_calls(&program(0, root_src), RamHost::Comparison(&cmp_ram, &cmp_ram.sides[0]))?;
        let vt = compare(wr_ram_obs.original(), &inline_85, &CmpContract { observe: ir_sat::compare::Observe::Ram, calls: [Some(&wr_ram_obs), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "memory writer must fall back: {vt:?}");
        let vw = compare(wr_ram_obs.original(), &inline_85, &CmpContract { observe: ir_sat::compare::Observe::Ram, calls: [Some(&wr_ram_obs), None], ..Default::default() }, wide);
        let CmpVerdict::Divergent(d) = vw else { panic!("memory write must remain visible: {vw:?}") };
        assert_eq!(d.replay.left.memory[&16], 7);
    }

    // 5. Conditional theorem (premise != empty) and closed entry precondition (requires != None).
    {
        let leaf = chain_scalar_callee(20, 85, "");
        let mut cond_req = child(&leaf, &add_spec(85), scalar_arg_contract())?;
        cond_req.premises.push(Axiom::Pure(PureSymbol {
            id: SymbolId::new(1, 2),
            arguments: Box::new([Width::B8]),
            results: Box::new([Width::B1]),
        }));
        let cond_pkg = Package::new(std::slice::from_ref(&cond_req));
        let cond_plan = session(&cond_pkg.0, |_| Ok(cond_req.program.clone()))?;
        let cmp = CmpContract::default();
        let cond_ram = cond_plan.ram_calls(&program(0, root_src), RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(cond_ram.original(), &inline_85, &CmpContract { calls: [Some(&cond_ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "conditional receipt must fall back: {vt:?}");

        let pred_fn = parse("fn @nz(%x:bv8) -> bv1 { entry: %z:bv1 = ne %x, 0:bv8\n ret %z }")?;
        let pred = Predicate::check(
            Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(pred_fn).map_err(|e| Refusal::Invalid(e.to_string()))?),
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
            Moment::Entry,
            &[(RegId(0), Width::B8)].into(),
            &[],
        )?;
        let pre_c = Contract {
            requires: Some(Precondition { conjuncts: Box::new([Requirement::Predicate(pred)]) }),
            ..scalar_arg_contract()
        };
        let pre_req = child(&leaf, &add_spec(85), pre_c)?;
        let pre_pkg = Package::new(std::slice::from_ref(&pre_req));
        let pre_plan = admit(&pre_pkg.0, &[pre_req])?;
        let pre_ram = pre_plan.ram_calls(&program(0, root_src), RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let vt = compare(pre_ram.original(), &inline_85, &CmpContract { calls: [Some(&pre_ram), None], ..Default::default() }, tight);
        assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "precondition receipt must fall back: {vt:?}");
    }

    // 6. Host incompatibilities: canonical_48, private_stack, overlay Table, and ReadOnlyImage.
    {
        let leaf = chain_scalar_callee(20, 85, "");
        let req = child(&leaf, &add_spec(85), scalar_arg_contract())?;
        let pkg = Package::new(std::slice::from_ref(&req));
        let plan = admit(&pkg.0, &[req])?;
        let root = program(0, root_src);
        let ranges = [(0x4000u64, &[1u8, 2, 3, 4][..])];
        let image = ir_passes::ReadOnlyImage::new(&ranges)?;
        let cases: [(&str, CmpContract<'_>); 4] = [
            ("canonical_48", CmpContract { canonical_48: true, ..Default::default() }),
            ("private_stack", CmpContract {
                entry_widths: [(RegId(4), Width::B64)].into(),
                private_stack: Some(ir_sat::equiv::PrivateStack { sp: RegId(4), frame: 16, alignment: 8 }),
                ..Default::default()
            }),
            ("overlay_table", CmpContract {
                sides: [Side { table: Some(Table { base: 0x4000, bytes: vec![1, 2] }), ..Default::default() }, Side::default()],
                ..Default::default()
            }),
            ("overlay_image", CmpContract {
                sides: [Side { image: (&image).into(), ..Default::default() }, Side::default()],
                ..Default::default()
            }),
        ];
        for (name, mut c) in cases {
            let ram = plan.ram_calls(&root, RamHost::Comparison(&c, &c.sides[0]))?;
            c.calls = [Some(&ram), None];
            let vt = compare(ram.original(), &inline_85, &c, tight);
            assert!(matches!(vt, CmpVerdict::Unknown { kind: "budget", .. }), "{name} must fall back: {vt:?}");
            let vw = compare(ram.original(), &inline_85, &c, wide);
            assert!(matches!(vw, CmpVerdict::Equivalent(_)), "{name} under wide budget: {vw:?}");
        }
    }

    // 7. Real Thumb machine-lifted callee stays concrete in comparison.
    {
        let thumb_bytes = |halfwords: &[u16]| -> Vec<u8> {
            halfwords.iter().flat_map(|h| h.to_le_bytes()).collect()
        };
        let thumb = arch_common::registers::gba::THUMB;
        let entry = Address { context: thumb, pc: 0x0800_0000 };
        let callee_entry = Address { context: thumb, pc: 0x0800_0010 };
        // Single image: caller at 0x08000000 (`push {r1, lr}; bl 0x08000010; pop {r1, r2}; bx r2`),
        // padding at 0x0800000a..0x08000010, callee at 0x08000010 (`movs r0, #1; bx lr`).
        // At 0x08000002, PC+4 is 0x08000006; + 2 * 5 = 0x08000010.
        let image = thumb_bytes(&[
            0xb502, 0xf000, 0xf805, 0xbc06, 0x4710,
            0x0000, 0x0000, 0x0000,
            0x2001, 0x4770,
        ]);
        let caller_sites = [
            Address { context: thumb, pc: entry.pc },
            Address { context: thumb, pc: entry.pc + 2 },
            Address { context: thumb, pc: entry.pc + 6 },
            Address { context: thumb, pc: entry.pc + 8 },
        ];
        let caller = Program::linked(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            entry.pc,
            &image,
            entry,
            &caller_sites,
        )?;
        let callee_sites = [
            Address { context: thumb, pc: callee_entry.pc },
            Address { context: thumb, pc: callee_entry.pc + 2 },
        ];
        let callee = Program::linked(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            entry.pc,
            &image,
            callee_entry,
            &callee_sites,
        )?;
        let inline = Program::linked(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            entry.pc,
            &thumb_bytes(&[0x2001, 0x4770]),
            entry,
            &[entry, Address { context: thumb, pc: entry.pc + 2 }],
        )?;
        let ram = RamPlan::originals(caller, [callee])?;
        let inline_ram = RamPlan::originals(inline, [])?;
        let cmp = CmpContract {
            registers: [RegId(0)].into(),
            private_stack: Some(ir_sat::equiv::PrivateStack {
                sp: arch_common::registers::gba::SP,
                frame: 16,
                alignment: 8,
            }),
            calls: [Some(&ram), Some(&inline_ram)],
            ..Default::default()
        };
        let vt = compare(ram.original(), inline_ram.original(), &cmp, RamLimits { max_blocks: 1, ..Default::default() });
        assert!(matches!(vt, CmpVerdict::Unknown { .. }), "machine callee must remain concrete: {vt:?}");
        let vw = compare(ram.original(), inline_ram.original(), &cmp, wide);
        assert!(matches!(vw, CmpVerdict::Equivalent(_)), "thumb caller vs inline: {vw:?}");
    }
    Ok(())
}

#[test]
fn comparison_falls_back_when_admitted_spec_has_unlowerable_wide_adc() -> Result<(), Refusal> {
    use ir_sat::compare::{Contract as CmpContract, Proof, Verdict as CmpVerdict, compare};
    let leaf_src = "fn @leaf_one() -> () { entry: write_reg[0, bv8] 1:bv8\n ret }";
    let root = program(0, "fn @root() -> bv8 { entry: call 0:bv32, 4:bv64, done\n done: %r:bv8 = read_reg[0, bv8]\n ret %r }");
    let inline_one = parse("fn @one_inline() -> bv8 { entry: write_reg[0, bv8] 1:bv8\n ret 1:bv8 }")?;
    for (name, wide_spec) in [
        (
            "bv65535_adc",
            "fn @wide_adc() -> bv8 {
                entry: br_if 0:bv1, dead, live
                dead:
                  %r:bv65535, %c:bv1, %o:bv1 = adc 0:bv65535, 0:bv65535, 0:bv1
                  ret 0:bv8
                live:
                  ret 1:bv8
            }",
        ),
        (
            "bv65535_clz",
            "fn @wide_clz() -> bv8 {
                entry: br_if 0:bv1, dead, live
                dead:
                  %x:bv65535 = clz 0:bv65535
                  ret 0:bv8
                live:
                  ret 1:bv8
            }",
        ),
        (
            "bv65535_udiv",
            "fn @wide_udiv() -> bv8 {
                entry: br_if 0:bv1, dead, live
                dead:
                  %x:bv65535 = udiv 1:bv65535, 1:bv65535
                  ret 0:bv8
                live:
                  ret 1:bv8
            }",
        ),
        (
            "bv65535_lanemap_udiv",
            "fn @wide_lm() -> bv8 {
                entry: br_if 0:bv1, dead, live
                dead:
                  %x:bv65535 = lane_map[bv65535, udiv] 1:bv65535, 1:bv65535
                  ret 0:bv8
                live:
                  ret 1:bv8
            }",
        ),
    ] {
        let req = child(leaf_src, wide_spec, scalar())?;
        let pkg = Package::new(std::slice::from_ref(&req));
        let plan = admit(&pkg.0, &[req])?;
        let cmp = CmpContract::default();
        let ram = plan.ram_calls(&root, RamHost::Comparison(&cmp, &cmp.sides[0]))?;
        let v = compare(
            ram.original(),
            &inline_one,
            &CmpContract { calls: [Some(&ram), None], ..Default::default() },
            RamLimits { max_blocks: 32, ..Default::default() },
        );
        assert!(
            matches!(v, CmpVerdict::Equivalent(Proof::Complete)),
            "{name} in admitted spec must fall back cleanly instead of allocating or returning Unknown: {v:?}"
        );
    }
    Ok(())
}
