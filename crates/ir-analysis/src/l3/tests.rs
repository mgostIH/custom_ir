use std::{fs, path::PathBuf, sync::atomic::{AtomicUsize, Ordering}};

use arch_common::{Lifter, Window, image_sha1};
use ir_core::{provenance::SourceInst, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv};

use crate::project::{ByteRange, CodeRange, Manifest, Project, RegisterBinding, SummaryBus, SummaryFootprint, ValueConstraint, VerifiedSummary};

use super::*;

mod cleanup;

const GBA_CALLER: Address = Address { context: arch_gba::THUMB, pc: 0x0800_0100 };
const GBA_HELPER: Address = Address { context: arch_gba::THUMB, pc: 0x0800_0120 };
const MIPS_CALLER: Address = Address { context: arch_mips::MIPS, pc: 0x1000 };
const MIPS_HELPER: Address = Address { context: arch_mips::MIPS, pc: 0x1020 };
const THUMB_ZERO: &[u8] = &[0, 0x29, 0, 0xd1, 0, 0x20, 0x70, 0x47]; // cmp r1,#0; bne +0; mov r0,#0; bx lr
// ARMv4T low-register copies use LSLS #0 (sets N/Z); low-to-low high-register MOV is reserved.
const THUMB_SWAP: &[u8] = &[0x02, 0x00, 0x08, 0x00, 0x11, 0x00, 0x70, 0x47];
const THUMB_LOAD: &[u8] = &[0, 0x68, 0x70, 0x47]; // ldr r0,[r0]; bx lr
const MIPS_ID: &[u8] = &[0, 0x80, 0x10, 0x25, 0x03, 0xe0, 0, 8, 0, 0, 0, 0];
const TOTAL_SPEC: &str = "fn @total(%a: bv32, %b: bv32) -> bv32 {
entry:
    %zero: bv1 = eq %b, 0:bv32
    %r: bv32 = select %zero, 0:bv32, %a
    ret %r
}";
const PARTIAL_SPEC: &str = "fn @covered(%a: bv32, %b: bv32) -> bv32 {
entry:
    ret %a
}";

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn contract(abi: &Abi<'_>, args: usize, results: usize) -> SummaryContract {
    let binding = |&r: &RegId| RegisterBinding { register: r.0, width: abi.pointer_width.bits() };
    SummaryContract {
        domain: "fixture scalar ABI".into(), test_domain: "offline test fixture".into(),
        parameters: abi.args.iter().take(args).map(binding).collect(),
        results: abi.results.iter().take(results).map(binding).collect(),
        preserved: abi.callee_saved.iter().copied().chain([abi.stack_pointer]).collect::<BTreeSet<_>>()
            .into_iter().map(|r| r.0).collect(),
        clobbers: vec![], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::OrdinaryMemory,
    }
}

// Exercise the real load/bind path. Fixture receipts are inputs to the substitution
// tests; their differential status is intentionally not an equivalence oracle.
fn bound(
    abi: &Abi<'_>, target: Address, bytes: &[u8], spec: &str, contract: SummaryContract, reads: Vec<ByteRange>,
) -> Result<BoundSummaries, String> {
    bound_with_footprint(abi, target, bytes, spec, contract, SummaryFootprint {
        memory_reads: reads, ..SummaryFootprint::default()
    })
}

fn bound_with_footprint(
    abi: &Abi<'_>, target: Address, bytes: &[u8], spec: &str, contract: SummaryContract,
    mut footprint: SummaryFootprint,
) -> Result<BoundSummaries, String> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let scratch = loop {
        let path = std::env::temp_dir().join(format!("ir-l3-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        match fs::create_dir(&path) {
            Ok(()) => break Scratch(path),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.to_string()),
        }
    };
    let (isa, abi_name) = match abi.name {
        "win64" => ("x86", "win64"),
        "o32" => ("mips", "o32"),
        _ => ("gba", "aapcs"),
    };
    let manifest = Manifest {
        load_base: None,
        version: 1, sha1: image_sha1(bytes).iter().map(|b| format!("{b:02x}")).collect(),
        isa: isa.into(), abi: abi_name.into(), contracts: vec![], rule_packs: vec![],
        code: vec![CodeRange { context: target.context.0, start: target.pc, end: target.pc + bytes.len() as u64 }], memory: vec![],
        linked_libraries: vec![],
    };
    footprint.register_reads.extend(contract.parameters.iter().map(|r| r.register));
    footprint.register_writes.extend(contract.results.iter().map(|r| r.register));
    let row = VerifiedSummary::seal(target.into(), bytes, bytes, "specs/scalar.ir".into(), spec, contract,
        Verification::CraneliftDifferential { cases: 4, seed: 0 }, footprint, abi)?;
    fs::create_dir_all(scratch.0.join("facts/specs")).map_err(|e| e.to_string())?;
    fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&manifest).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    fs::write(scratch.0.join("facts/summaries.jsonl"), format!("{}\n", serde_json::to_string(&row).map_err(|e| e.to_string())?)).map_err(|e| e.to_string())?;
    fs::write(scratch.0.join("facts/specs/scalar.ir"), spec).map_err(|e| e.to_string())?;
    Project::load(&scratch.0)?.bind_summaries(bytes, isa, abi_name, abi, |a, len| {
        if a == target && len == bytes.len() as u64 { Ok(bytes) } else { Err("unexpected fixture address".into()) }
    })
}

#[derive(Default)]
struct Probe {
    regs: BTreeMap<RegId, Bits>,
    stores: Vec<(u64, Bits)>,
    snapshots: Vec<BTreeMap<RegId, Bits>>,
}

impl MachineEnv for Probe {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        match e {
            Event::ReadReg(r, w) => Ok(Some(self.regs.get(&r).cloned().unwrap_or(Bits::from_u64(w, 0)))),
            Event::WriteReg(r, value) => { self.regs.insert(r, value.clone()); Ok(None) }
            Event::WriteMem(addr, _, value) => { self.stores.push((addr, value.clone())); Ok(None) }
            Event::Trap(_) | Event::Barrier(_) => {
                self.snapshots.push(self.regs.clone());
                Ok(None)
            }
            e @ (Event::ReadMem(..) | Event::ReadInput(..) | Event::DeviceRead(..) | Event::DeviceWrite(..)) =>
                Err(format!("unexpected fixture event {e:?}")),
        }
    }
}

fn caller(before: &str, after: &str) -> Result<Function, String> {
    parse(&format!("fn @caller() -> bv32 {{
entry:
    {before}
    call 1:bv32, 0x08000120:bv32, cont
cont:
    {after}
    %result: bv32 = read_reg[0, bv32]
    ret %result
}}"))
}

fn run(f: &Function, env: &mut Probe) -> Result<Exit, String> {
    Executable::new(f)?.start(&[])?.run(env, 256)
}

fn provenance(site: Site, at: Address) -> Provenance {
    BTreeMap::from([(site, vec![SourceInst { address: at, bytes: Box::from([0, 0]) }].into())])
}

#[test]
fn inserts_actual_dag_and_preserves_nonprivate_store_witness() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 2, 1);
    c.preserved.push(1);
    let bound = bound(abi, GBA_HELPER, THUMB_ZERO, TOTAL_SPEC, c, vec![])?;
    let mut f = caller("", "%x: bv32 = read_reg[0, bv32]\nwrite_mem[bv32, le, align=1] 0x02000000:bv32, %x")?;
    let store_pc = Address { pc: GBA_CALLER.pc + 4, ..GBA_CALLER };
    let mut p = provenance(Site::Term(BlockId(0)), GBA_CALLER);
    p.extend(provenance(Site::Inst(BlockId(1), 1), store_pc));
    let result = substitute(&mut f, &p, abi, &bound)?;
    assert_eq!(result.applied.len(), 1);
    assert_eq!(result.applied[0].mode, ApplicationMode::Empirical);
    assert_eq!(result.applied[0].pc, Some(GBA_CALLER));
    assert!(!result.applied[0].guarded);
    assert!(result.retained.is_empty());
    assert!(f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Select));
    assert!(result.provenance.iter().any(|(site, bundle)| {
        matches!(*site, Site::Inst(b, i) if matches!(f.blocks[b.0 as usize].insts[i].op, Op::WriteMem(_)))
            && bundle[0].address == store_pc
    }));
    for (a, b, out) in [(0x8000_0000, 0, 0), (0xffff_ffff, 1, 0xffff_ffff), (17, 0xffff_ffff, 17)] {
        let mut env = Probe::default();
        env.regs.insert(RegId(0), Bits::from_u64(Width::B32, a));
        env.regs.insert(RegId(1), Bits::from_u64(Width::B32, b));
        let expected = Bits::from_u64(Width::B32, out);
        assert_eq!(run(&f, &mut env)?, Exit::Return(vec![expected.clone()]));
        assert_eq!(env.stores, [(0x02000000, expected)]);
    }
    Ok(())
}

#[test]
fn zero_is_rejected_if_outside_domain_and_unknown_keeps_original_call() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 2, 1);
    c.preserved.push(1);
    c.preconditions.push(ValuePrecondition { register: 1, width: 32, constraint: ValueConstraint::NonZero });
    let bound = bound(abi, GBA_HELPER, THUMB_ZERO, PARTIAL_SPEC, c, vec![])?;
    for (value, disposition) in [("", "guarded"), ("write_reg[1, bv32] 7:bv32", "proved"), ("write_reg[1, bv32] 0:bv32", "excluded")] {
        let mut f = caller(value, "")?;
        let before = f.clone();
        let p = provenance(Site::Term(BlockId(0)), GBA_CALLER);
        let result = substitute(&mut f, &p, abi, &bound)?;
        match disposition {
            "guarded" => {
                assert!(result.applied[0].guarded);
                assert_eq!(result.retained[0].pc, Some(GBA_CALLER));
                assert!(result.provenance.iter().any(|(site, bundle)| {
                    matches!(*site, Site::Term(b) if matches!(f.blocks[b.0 as usize].term, Term::Call { .. }))
                        && bundle[0].address == GBA_CALLER
                }));
                for b in [0, 8] {
                    let mut env = Probe::default();
                    env.regs.insert(RegId(0), Bits::from_u64(Width::B32, 5));
                    env.regs.insert(RegId(1), Bits::from_u64(Width::B32, b));
                    let program = Executable::new(&f)?;
                    let mut machine = program.start(&[])?;
                    let exit = machine.run(&mut env, 256)?;
                    if b == 0 {
                        assert_eq!(exit, Exit::Call(GBA_HELPER));
                        env.regs.insert(RegId(0), Bits::from_u64(Width::B32, 0));
                        assert_eq!(machine.run(&mut env, 256)?, Exit::Return(vec![Bits::from_u64(Width::B32, 0)]));
                    } else { assert_eq!(exit, Exit::Return(vec![Bits::from_u64(Width::B32, 5)])); }
                }
            }
            "proved" => { assert!(!result.applied[0].guarded); assert!(result.retained.is_empty()); }
            _ => { assert_eq!(before, f); assert!(result.retained[0].reason.contains("excluded")); }
        }
    }
    Ok(())
}

#[test]
fn private_stack_substitution_requires_the_image_bus() -> Result<(), String> {
    // movs r0,#0; movs r1,#1; mov r2,sp; subs r2,#4; strh r0,[r2];
    // adds r2,#1; strh r1,[r2]; subs r2,#1; ldrb r0,[r2]; bx lr.
    // The second store overlaps the first byte on GBA, but not on Flat.
    const STACK: &[u8] = &[0, 0x20, 1, 0x21, 0x6a, 0x46, 4, 0x3a, 0x10, 0x80,
        1, 0x32, 0x11, 0x80, 1, 0x3a, 0x10, 0x78, 0x70, 0x47];
    let abi = &arch_gba::AAPCS;
    for (bus, result, applies) in [(SummaryBus::OrdinaryMemory, 0, false), (SummaryBus::Gba, 1, true)] {
        let mut c = contract(abi, 0, 1);
        c.clobbers.extend([1, 2]);
        c.stack = SummaryStack::AbiPrivate { below_sp: 4 };
        c.bus = bus;
        let spec = format!("fn @stack() -> bv32 {{ entry: ret {result}:bv32 }}");
        let bound = bound(abi, GBA_HELPER, STACK, &spec, c, vec![])?;
        let mut f = caller("", "write_reg[1, bv32] 0:bv32")?;
        let (_, strict) = explain_calls(&f, &Provenance::new(), abi, &bound, Projection::NoPrivateStack, &CalleeInputs::default())?;
        assert!(strict[0].reason.contains("4 bytes below call SP"), "{strict:?}");
        let (eligible, private) = explain_calls(&f, &Provenance::new(), abi, &bound, Projection::AbiPrivate, &CalleeInputs::default())?;
        assert_eq!(eligible.len(), usize::from(applies));
        if !applies { assert!(private[0].reason.contains("different or unbound bus"), "{private:?}"); }
        let report = substitute_with_projection(&mut f, &Provenance::new(), abi, &bound, Projection::AbiPrivate)?;
        assert_eq!(report.applied.len(), usize::from(applies), "{bus:?}: {:?}", report.retained);
        if applies {
            assert_eq!(run(&f, &mut Probe::default())?, Exit::Return(vec![Bits::from_u64(Width::B32, result)]));
        } else {
            assert!(report.retained[0].reason.contains("bus"), "{:?}", report.retained);
            assert!(f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })));
        }
    }
    Ok(())
}

#[test]
fn observed_flags_opaque_events_and_stateful_calls_stay_executable() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 2, 1);
    c.preserved.push(1);
    c.clobbers.push(16);
    c.bus = SummaryBus::Gba;
    c.stack = SummaryStack::AbiPrivate { below_sp: 4 };
    let bound_scalar = bound(abi, GBA_HELPER, THUMB_ZERO, TOTAL_SPEC, c, vec![])?;
    let source = Provenance::new();
    let mut f = caller("", "")?;
    assert!(substitute(&mut f, &source, abi, &bound_scalar)?.retained[0].reason.contains("private stack"));
    for after in ["%n: bv1 = read_reg[16, bv1]", "barrier[fence]", "write_reg[16, bv1] 0:bv1\n%n: bv1 = read_reg[16, bv1]"] {
        let mut f = caller("", after)?;
        let retained = !after.starts_with("write_reg");
        let (_, reasons) = explain_calls(&f, &source, abi, &bound_scalar, Projection::AbiPrivate, &CalleeInputs::default())?;
        if after.starts_with("read") || after.starts_with("%n") {
            assert!(reasons[0].reason.contains("r16"), "{reasons:?}");
        } else if after.starts_with("barrier") {
            assert!(reasons[0].reason.contains("opaque event"), "{reasons:?}");
        } else {
            assert!(reasons.is_empty(), "{reasons:?}");
        }
        let report = substitute_with_projection(&mut f, &source, abi, &bound_scalar, Projection::AbiPrivate)?;
        assert_eq!(report.applied.is_empty(), retained, "{after}: {:?}", report.retained);
    }
    let mut c = contract(abi, 1, 1);
    c.preserved.push(1);
    let spec = "fn @load(%a: bv32) -> bv32 {
        entry:
            %v: bv32 = read_mem[bv32, le, align=1] %a
            ret %v
    }";
    let stateful = bound(abi, GBA_HELPER, THUMB_LOAD, spec, c, vec![ByteRange { start: 0x02000000, end: 0x02000004 }])?;
    let mut f = caller("", "")?;
    let original = f.clone();
    let report = substitute_with_projection(&mut f, &source, abi, &stateful, Projection::AbiPrivate)?;
    assert_eq!(f, original);
    assert!(report.retained[0].reason.contains("L2"));
    Ok(())
}

const X86_HELPER: Address = Address { context: arch_x86::LONG, pc: 0x2000 };
const XMM0: RegId = RegId(32);

#[test]
fn returning_an_unmodeled_fp_lane_retains_the_machine_call() -> Result<(), String> {
    // The test IR models the call/return directly, without machine stack effects.
    let abi = &Abi { return_address: arch_common::ReturnAddress::None, call_return_stack_adjust: 0, ..arch_x86::WIN64 };
    let f = parse("fn @caller() -> () {
        entry: call 0:bv32, 0x2000:bv64, done
        done: ret
    }")?;
    for preserved in [false, true] {
        let mut c = contract(abi, 1, 1);
        if preserved { c.preserved.push(XMM0.0); }
        let summaries = bound(abi, X86_HELPER, &[0x48, 0x89, 0xc8, 0xc3], // mov rax, rcx; ret
            "fn @id(%arg: bv64) -> bv64 { entry: ret %arg }", c, vec![])?;
        for projection in [Projection::NoPrivateStack, Projection::AbiPrivate] {
            let mut caller = f.clone();
            let report = substitute_with_projection(&mut caller, &Provenance::new(), abi, &summaries, projection)?;
            assert_eq!(report.applied.len(), usize::from(preserved), "{:?}", report.retained);
            assert_eq!(caller.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })), !preserved);
            if !preserved {
                assert!(report.retained[0].reason.contains("unmodeled register outputs: r32"));
            }
        }
    }
    Ok(())
}

#[test]
fn unavailable_call_can_consume_an_unmodeled_fp_result() -> Result<(), String> {
    let abi = &Abi { return_address: arch_common::ReturnAddress::None, call_return_stack_adjust: 0, ..arch_x86::WIN64 };
    let summaries = bound(abi, X86_HELPER, &[0x48, 0x89, 0xc8, 0xc3], // mov rax, rcx; ret
        "fn @id(%arg: bv64) -> bv64 { entry: ret %arg }", contract(abi, 1, 1), vec![])?;
    for (overwrite, substitutes) in [("", false), ("write_reg[32, bv128] 0:bv128", true)] {
        let mut f = parse(&format!("fn @caller() -> () {{
            entry: call 0:bv32, 0x2000:bv64, next
            next:
                write_reg[1, bv64] 0:bv64
                write_reg[2, bv64] 0:bv64
                write_reg[8, bv64] 0:bv64
                write_reg[9, bv64] 0:bv64
                write_reg[33, bv128] 0:bv128
                write_reg[34, bv128] 0:bv128
                write_reg[35, bv128] 0:bv128
                {overwrite}
                call 0:bv32, 0x3000:bv64, done
            done:
                write_reg[32, bv128] 0:bv128
                ret
        }}"))?;
        let report = substitute_with_projection(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
        assert_eq!(report.applied.len(), usize::from(substitutes), "{:?}", report.retained);
        assert_eq!(f.blocks.iter().any(|b| destination(&b.term) == Some(X86_HELPER)), !substitutes);
        if !substitutes {
            assert!(report.retained.iter().any(|site| site.callee == Some(X86_HELPER)
                && site.reason.contains("unmodeled register outputs: r32")), "{:?}", report.retained);
        }
    }
    Ok(())
}

#[test]
fn stateful_fp_clobber_is_not_a_definite_write() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let mut c = contract(abi, 1, 1);
    c.clobbers.push(XMM0.0);
    let summaries = bound_with_footprint(abi, X86_HELPER, &[0x48, 0x8b, 0x01, 0xc3], // mov rax, [rcx]; ret
        "fn @load(%ptr: bv64) -> bv64 {
            entry: %value: bv64 = read_mem[bv64, le, align=1] %ptr
            ret %value
        }", c, SummaryFootprint {
            relative_reads: vec![crate::project::RelativeRange { register: 1, start: 0, end: 8 }],
            register_writes: vec![XMM0.0],
            ..SummaryFootprint::default()
        })?;
    let f = parse("fn @caller() -> () {
        entry: call 0:bv32, 0x2000:bv64, done
        done: ret
    }")?;
    let entry = Address { pc: 0x1000, ..X86_HELPER };
    let analysis = analyze(&BTreeMap::from([(entry, f)]), abi, 100_000, &BTreeMap::new(),
        crate::frame::FrameContract::StrictFlatMemory, None, &summaries)?;
    let site = analysis.calls[&(entry, BlockId(0))].stateful.as_ref().and_then(StatefulCall::interface)
        .ok_or("stateful receipt was not applied")?;
    assert!(site.outputs.contains(&XMM0));
    assert_eq!(site.definite, BTreeSet::from([RegId(0)]));
    Ok(())
}

#[test]
fn lifted_thumb_call_rebinds_parallel_results_and_refuses_other_mode() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let bound = bound(abi, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", contract(abi, 2, 2), vec![])?;
    let mut lifted = arch_gba::Gba.lift(Window { address: GBA_CALLER, bytes: &[0, 0xf0, 0x0e, 0xf8] })?;
    let call = lifted.exits.direct_call().expect("Thumb BL").block;
    crate::view::attach_call(&mut lifted, abi.pointer_width)?;
    lifted.function.blocks.last_mut().expect("resume").term = Term::Return(vec![]);
    let mut wrong = lifted.function.clone();
    let Term::Call { ref mut context, .. } = wrong.blocks[call.0 as usize].term else { panic!("expected Call"); };
    *context = Operand::Imm(Bits::from_u64(Width::B32, u64::from(arch_gba::ARM.0)));
    let report = substitute(&mut wrong, &lifted.provenance, abi, &bound)?;
    assert_eq!(report.retained[0].callee.map(|a| a.context), Some(arch_gba::ARM));
    let report = substitute(&mut lifted.function, &lifted.provenance, abi, &bound)?;
    assert_eq!(report.applied[0].callee, GBA_HELPER);
    assert_eq!(report.applied[0].pc.map(|a| a.pc), Some(GBA_CALLER.pc));
    let mut env = Probe::default();
    for (r, value) in [(0, 7), (1, 23)] { env.regs.insert(RegId(r), Bits::from_u64(Width::B32, value)); }
    assert_eq!(run(&lifted.function, &mut env)?, Exit::Return(vec![]));
    assert_eq!(env.regs[&RegId(0)].low_u64(), 23);
    assert_eq!(env.regs[&RegId(1)].low_u64(), 7);
    Ok(())
}

/// A receipt may return an ABI argument register outside the ABI results (here r2,
/// a copy of r0); a callee-saved or non-argument result register is refused when sealing.
#[test]
fn receipts_may_return_abi_argument_registers() -> Result<(), String> {
    const COPY: &[u8] = &[0x02, 0x00, 0x70, 0x47]; // lsls r2,r0,#0; bx lr
    let abi = &arch_gba::AAPCS;
    let spec = "fn @copy(%a: bv32) -> (bv32, bv32) { entry: ret %a, %a }";
    let with_result = |register: u16| {
        let mut c = contract(abi, 1, 1);
        c.results.push(RegisterBinding { register, width: 32 });
        c.preserved.retain(|&r| r != register);
        c.preserved.push(1);
        bound(abi, GBA_HELPER, COPY, spec, c, vec![])
    };
    for register in [4, 12] {
        let error = with_result(register).err().ok_or("a callee-saved or scratch result register was accepted")?;
        assert!(error.contains("incompatible ABI register/width"), "{error}");
    }
    let bound = with_result(2)?;
    let mut f = caller("", "%copy: bv32 = read_reg[2, bv32]\nwrite_mem[bv32, le, align=1] 0x02000000:bv32, %copy")?;
    let result = substitute(&mut f, &provenance(Site::Term(BlockId(0)), GBA_CALLER), abi, &bound)?;
    assert_eq!((result.applied.len(), result.retained.len()), (1, 0), "{:?}", result.retained.iter().map(|r| &r.reason).collect::<Vec<_>>());
    let mut env = Probe::default();
    env.regs.insert(RegId(0), Bits::from_u64(Width::B32, 0x1234));
    assert_eq!(run(&f, &mut env)?, Exit::Return(vec![Bits::from_u64(Width::B32, 0x1234)]));
    assert_eq!(env.stores, [(0x02000000, Bits::from_u64(Width::B32, 0x1234))]);
    Ok(())
}

#[test]
fn lifted_mips_call_reads_argument_after_delay_slot() -> Result<(), String> {
    let abi = &arch_mips::O32;
    let mut c = contract(abi, 1, 1);
    c.preserved.push(3);
    c.preserved.extend(abi.fp_results.iter().map(|r| r.0));
    let bound = bound(abi, MIPS_HELPER, MIPS_ID,
        "fn @word(%a: bv64) -> bv64 { entry: ret %a }", c, vec![])?;
    // jal 0x1020; addiu $a0,$zero,19 (the delay slot supplies the input).
    let mut lifted = arch_mips::Vr4300.lift(Window { address: MIPS_CALLER, bytes: &[0x0c, 0, 4, 8, 0x24, 4, 0, 19] })?;
    crate::view::attach_call(&mut lifted, abi.pointer_width)?;
    lifted.function.blocks.last_mut().expect("resume").term = Term::Return(vec![]);
    let report = substitute(&mut lifted.function, &lifted.provenance, abi, &bound)?;
    assert_eq!(report.applied[0].callee, MIPS_HELPER);
    let mut env = Probe::default();
    assert_eq!(run(&lifted.function, &mut env)?, Exit::Return(vec![]));
    assert_eq!(env.regs[&RegId(2)].low_u64(), 19);
    Ok(())
}

#[test]
fn branch_refinement_covers_the_call_and_rebinds_spec_phis() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 2, 1);
    c.preserved.push(1);
    c.preconditions.push(ValuePrecondition { register: 1, width: 32, constraint: ValueConstraint::NonZero });
    let spec = "fn @covered(%a: bv32, %b: bv32) -> bv32 {
        entry:
            %small: bv1 = ult %a, %b
            br_if %small, lhs(%a), rhs
        lhs(%q: bv32):
            ret %q
        rhs:
            ret %a
    }";
    let summaries = bound(abi, GBA_HELPER, THUMB_ZERO, spec, c, vec![])?;
    let mut f = parse("fn @conditional() -> bv32 {
        entry:
            %divisor: bv32 = read_reg[1, bv32]
            %zero: bv1 = eq %divisor, 0:bv32
            br_if %zero, exit, invoke
        invoke:
            call 1:bv32, 0x08000120:bv32, after
        after:
            %r: bv32 = read_reg[0, bv32]
            ret %r
        exit:
            ret 0:bv32
    }")?;
    let report = substitute(&mut f, &Provenance::new(), abi, &summaries)?;
    assert_eq!(report.applied.len(), 1);
    assert!(!report.applied[0].guarded);
    assert!(report.applied[0].reason.contains("proved at call site"));
    for (a, b, out) in [(7, 0, 0), (7, 2, 7), (7, 8, 7)] {
        let mut env = Probe::default();
        for (reg, value) in [(0, a), (1, b)] {
            env.regs.insert(RegId(reg), Bits::from_u64(Width::B32, value));
        }
        assert_eq!(run(&f, &mut env)?, Exit::Return(vec![Bits::from_u64(Width::B32, out)]));
    }
    Ok(())
}

#[test]
fn covered_retained_call_does_not_invent_additional_register_consumption() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let summaries = bound(abi, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", contract(abi, 2, 2), vec![])?;
    let mut f = parse("fn @chain() -> () {
        entry:
            call 1:bv32, 0x08000120:bv32, second
        second:
            write_reg[16, bv1] 0:bv1
            write_reg[14, bv32] 0x08000105:bv32
            call 1:bv32, 0x08000120:bv32, after
        after:
            %n: bv1 = read_reg[16, bv1]
            ret
    }")?;
    let report = substitute(&mut f, &Provenance::new(), abi, &summaries)?;
    assert_eq!(report.applied.len(), 1);
    assert_eq!(report.applied[0].site, Site::Term(BlockId(0)));
    assert_eq!(report.retained.len(), 1);
    assert!(report.retained[0].reason.contains("r16"));
    Ok(())
}

#[test]
fn exact_and_empirical_receipt_statuses_do_not_claim_local_reverification() {
    let exact = Verification::ExactSatDrat { cnf_sha1: String::new(), drat_sha1: String::new() };
    assert_eq!(ApplicationMode::from(&exact), ApplicationMode::Exact);
    assert!(ApplicationMode::from(&exact).to_string().contains("not independently rechecked"));
    let empirical = Verification::CraneliftDifferential { cases: 1, seed: 0 };
    assert_eq!(ApplicationMode::from(&empirical), ApplicationMode::Empirical);
    assert!(ApplicationMode::from(&empirical).to_string().contains("not a proof"));
}

#[test]
fn actual_native_leaf_can_narrow_call_inputs_but_not_passthrough() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let external = Address { pc: 0x0800_0140, ..GBA_HELPER };
    let next = Address { pc: external.pc + 2, ..external };
    let units = BTreeMap::from([
        (external, arch_gba::Gba.lift(Window { address: external, bytes: &[0, 0x21] })?), // movs r1,#0
        (next, arch_gba::Gba.lift(Window { address: next, bytes: &[0x70, 0x47] })?), // bx lr
    ]);
    let mut support = crate::discover::Discovery::default();
    support.functions.insert(external, crate::view::link_calls(external, units, abi)?);
    let inputs = CalleeInputs::recover(&support, abi)?;
    assert_eq!(inputs.get(&external), Some(&BTreeSet::new()));
    let summaries = bound(abi, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", contract(abi, 2, 2), vec![])?;
    for (after, expected) in [("", true), ("%old: bv32 = read_reg[2, bv32]\nwrite_mem[bv32, le, align=4] 0x02000000:bv32, %old", false)] {
        let mut f = parse(&format!("fn @chain() -> () {{
            entry:
                call 1:bv32, 0x08000120:bv32, second
            second:
                write_reg[14, bv32] 0x08000105:bv32
                call 1:bv32, 0x08000140:bv32, after
            after:
                {after}
                ret
        }}"))?;
        let before = f.clone();
        let report = substitute_with_projection(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
        assert!(report.applied.is_empty(), "unproved residual accepts every ABI argument");
        assert_eq!(before, f);
        let report = substitute_with_inputs(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate, &inputs)?;
        assert_eq!(report.applied.len(), usize::from(expected));
        assert!(report.retained.iter().any(|r| r.callee == Some(external)));
        if !expected { assert!(report.retained[0].reason.contains("r2")); }
    }
    support.diagnostics.push(crate::discover::Diagnostic {
        function: external, source: external, target: None, kind: crate::discover::DiagnosticKind::BlockLimit,
    });
    assert!(CalleeInputs::recover(&support, abi)?.get(&external).is_none());
    Ok(())
}

#[test]
fn support_inputs_follow_forwarded_arguments_and_fail_closed_at_opaque_boundaries() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let at = |pc| Address { pc, ..GBA_HELPER };
    let mut support = crate::discover::Discovery::default();
    for (pc, body) in [
        (0x08000140, "call 1:bv32, 0x08000150:bv32, done\n done:\n ret"),
        (0x08000150, "%incoming: bv32 = read_reg[2, bv32]\n ret"),
        (0x08000160, "indirect_jump 1:bv32, 0x08000150:bv32"),
        (0x08000170, "barrier[fence]\n ret"),
        (0x08000180, "call 1:bv32, 0x08000190:bv32, done\n done:\n ret"),
    ] {
        support.functions.insert(at(pc), parse(&format!("fn @support() -> () {{\n entry:\n {body}\n}}"))?);
    }
    let inputs = CalleeInputs::recover(&support, abi)?;
    assert_eq!(inputs.get(&at(0x08000140)), Some(&BTreeSet::from([RegId(2)])));
    assert_eq!(inputs.get(&at(0x08000150)), Some(&BTreeSet::from([RegId(2)])));
    for pc in [0x08000160, 0x08000170, 0x08000180] {
        assert!(inputs.get(&at(pc)).is_none());
    }
    Ok(())
}

#[test]
fn an_unavailable_nested_call_does_not_hide_preceding_overwrites() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let at = |pc| Address { pc, ..GBA_HELPER };
    let wrapper = at(0x0800_0140);
    let child = at(0x0800_0160);
    // movs r2,#0; movs r3,#0; bl child; bx lr. The unadmitted child
    // may read every register, but it receives the freshly assigned r2/r3.
    let code: [u8; 10] = [0, 0x22, 0, 0x23, 0, 0xf0, 0x0c, 0xf8, 0x70, 0x47];
    for max_functions in [1, 2] {
        let found = crate::discover::discover(
            &[wrapper], abi, &[], crate::discover::Limits { max_functions, ..Default::default() }, |address| {
                let Some(offset) = address.pc.checked_sub(wrapper.pc).filter(|&n| n < code.len() as u64) else {
                    return Ok(None);
                };
                arch_gba::Gba.lift(Window { address, bytes: &code[offset as usize..] }).map(Some)
            }, None,
        )?;
        assert!(found.diagnostics.iter().any(|d| d.function == wrapper && d.target == Some(child)));
        let inputs = CalleeInputs::recover(&found, abi)?;
        assert_eq!(inputs.get(&wrapper), Some(&BTreeSet::from([RegId(0), RegId(1)])));
        assert_eq!(inputs.get(&child), None);
    }
    Ok(())
}

#[test]
fn dead_scalar_result_does_not_make_its_input_live_at_a_preceding_call() -> Result<(), String> {
    // lsls r2,r3,#0; movs r3,#7; bx lr.
    const COPY: &[u8] = &[0x1a, 0x00, 0x07, 0x23, 0x70, 0x47];
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 1, 1);
    c.parameters.push(RegisterBinding { register: 3, width: 32 });
    c.results.push(RegisterBinding { register: 2, width: 32 });
    c.preserved.push(1);
    c.clobbers.push(3);
    let summaries = bound(abi, GBA_HELPER, COPY,
        "fn @pair(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %a, %b }", c, vec![])?;
    for (after, expected) in [
        ("ret", 2),
        ("%second: bv32 = read_reg[2, bv32]\nwrite_mem[bv32, le, align=4] 0x02000000:bv32, %second\nret", 1),
    ] {
        let mut f = parse(&format!("fn @pair_chain() -> () {{
            entry: call 1:bv32, 0x08000120:bv32, second
            second: call 1:bv32, 0x08000120:bv32, done
            done: {after}
        }}"))?;
        let report = substitute_with_projection(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
        assert_eq!(report.applied.len(), expected, "{:?}", report.retained);
        if expected == 1 { assert!(report.retained[0].reason.ends_with("r3")); }
    }
    Ok(())
}

#[test]
fn support_scan_includes_the_native_body_of_a_guarded_receipt() -> Result<(), String> {
    // movs r2,#0; movs r3,#0; bx lr.
    const CLEAR: &[u8] = &[0, 0x22, 0, 0x23, 0x70, 0x47];
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 1, 1);
    c.preserved.push(1);
    c.clobbers.extend([2, 3]);
    c.preconditions.push(ValuePrecondition { register: 0, width: 32, constraint: ValueConstraint::NonZero });
    let summaries = bound(abi, GBA_HELPER, CLEAR,
        "fn @id(%a: bv32) -> bv32 { entry: ret %a }", c, vec![])?;
    let mut caller = crate::discover::Discovery::default();
    caller.functions.insert(GBA_CALLER, parse("fn @chain(%unknown: bv32) -> () {
        entry: write_reg[0, bv32] 1:bv32
            call 1:bv32, 0x08000120:bv32, second
        second: write_reg[0, bv32] %unknown
            write_reg[14, bv32] 0x08000109:bv32
            call 1:bv32, 0x08000120:bv32, after
        after: ret
    }")?);
    caller.provenance.insert(GBA_CALLER, Provenance::new());
    let frame = crate::frame::FrameContract::AbiPrivateLocals;
    let support = crate::view::support_inputs(&caller, abi, frame, Some(&summaries), |roots, limits| {
        crate::discover::discover(roots, abi, &[], limits, |address| {
            let Some(offset) = address.pc.checked_sub(GBA_HELPER.pc).filter(|&n| n < CLEAR.len() as u64) else {
                return Ok(None);
            };
            arch_gba::Gba.lift(Window { address, bytes: &CLEAR[offset as usize..] }).map(Some)
        }, None)
    });
    assert_eq!(support.direct, [(GBA_HELPER, vec![])]);
    let prepared = crate::view::prepare_module(&caller, abi, frame, crate::view::IrView::Canonical, Some(&summaries), support)?;
    let log = prepared.summary.expect("projection with bound receipts");
    assert_eq!(log.applied.len(), 2, "{:?}", log.retained);
    assert!(!log.applied[0].1.guarded);
    assert!(log.applied[1].1.guarded);
    Ok(())
}

#[test]
fn report_tracks_a_guard_fallback_eliminated_by_regenerated_register_ssa() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 2, 2);
    c.preconditions.push(ValuePrecondition { register: 0, width: 32, constraint: ValueConstraint::NonZero });
    let summaries = bound(abi, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", c, vec![])?;
    let mut f = parse("fn @chain() -> () {
        entry:
            write_reg[0, bv32] 7:bv32
            write_reg[1, bv32] 9:bv32
            call 1:bv32, 0x08000120:bv32, second
        second:
            write_reg[2, bv32] 0:bv32
            write_reg[3, bv32] 0:bv32
            write_reg[14, bv32] 0x08000105:bv32
            call 1:bv32, 0x08000120:bv32, after
        after:
            ret
    }")?;
    let report = substitute_with_projection(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
    assert_eq!(report.applied.len(), 2);
    assert!(!report.applied[1].guarded);
    assert!(report.applied[1].reason.contains("eliminated the fallback"));
    assert!(report.retained.is_empty());
    assert!(f.blocks.iter().all(|b| !matches!(b.term, Term::Call { .. })));
    Ok(())
}

/// A Thumb `GetMonData2`-style switch: `cmp r0,#n-1; bhi; lsls r0,#2; ldr r1,=table;
/// ldr r0,[r1,r0]; bx r0`, each arm `movs r0,#k; bx lr`. Its only ABI input is r0.
fn thumb_switch(arms: usize) -> (Address, Vec<u8>, Vec<u8>, Vec<u8>) {
    const SWITCH: u64 = 0x0800_0200;
    const TABLE: u32 = 0x0800_1000;
    let mut code: Vec<u16> = vec![
        0x2800 | (arms as u16 - 1), // cmp r0, #arms-1
        0xd803,                     // bhi fallback
        0x0080,                     // lsls r0, r0, #2
        0x4902,                     // ldr r1, [pc, #8]
        0x5808,                     // ldr r0, [r1, r0]
        0x4700,                     // bx r0
        0x4770,                     // fallback: bx lr
        0x46c0,                     // nop
        0, 0,                       // literal (readonly below)
        0x46c0, 0x46c0, 0x46c0, 0x46c0, 0x46c0, 0x46c0,
    ];
    let first_arm = SWITCH + 2 * code.len() as u64;
    let mut table = Vec::new();
    for k in 0..arms {
        table.extend(((first_arm + 4 * k as u64) as u32 | 1).to_le_bytes());
        code.extend([0x2000 | k as u16, 0x4770]); // movs r0, #k; bx lr
    }
    let bytes = code.into_iter().flat_map(u16::to_le_bytes).collect();
    (Address { context: arch_gba::THUMB, pc: SWITCH }, bytes, TABLE.to_le_bytes().to_vec(), table)
}

#[test]
fn wide_switch_tables_close_in_the_auxiliary_scan_and_unblock_scalar_substitution() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let summaries = bound(abi, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", contract(abi, 2, 2), vec![])?;
    for arms in [17, 70] {
        let (switch, code, literal, table) = thumb_switch(arms);
        let readonly: &[(u64, &[u8])] = &[(switch.pc + 16, &literal), (0x0800_1000, &table)];
        let decode = |address: Address| -> Result<Option<arch_common::Lifted>, String> {
            let Some(offset) = address.pc.checked_sub(switch.pc).filter(|&o| (o as usize) < code.len()) else {
                return Ok(None);
            };
            arch_gba::Gba.lift(Window { address, bytes: &code[offset as usize..] }).map(Some)
        };
        // The old 16-target auxiliary bound fails closed: every ABI argument may be read.
        let narrow = crate::discover::Limits { max_indirect_targets: 16, ..crate::view::SUPPORT_LIMITS };
        let found = crate::discover::discover(&[switch], abi, readonly, narrow, decode, None)?;
        assert!(CalleeInputs::recover(&found, abi)?.get(&switch).is_none(), "{arms} arms");
        // The current bound closes the table and proves only r0 is consumed.
        let mut caller = crate::discover::Discovery::default();
        caller.functions.insert(GBA_CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                call 1:bv32, 0x08000120:bv32, second
            second:
                write_reg[14, bv32] 0x08000105:bv32
                call 1:bv32, {:#x}:bv32, after
            after:
                ret
        }}", switch.pc))?);
        let support = crate::view::support_inputs(&caller, abi, crate::frame::FrameContract::AbiPrivateLocals, Some(&summaries),
            |roots, limits| crate::discover::discover(roots, abi, readonly, limits, decode, None));
        assert_eq!(support.diagnostic, None);
        assert_eq!(support.limits, Some(crate::view::SUPPORT_LIMITS));
        assert_eq!(support.direct, [(switch, vec![0])], "{arms} arms");
        let found = crate::discover::discover(&[switch], abi, readonly, crate::view::SUPPORT_LIMITS, decode, None)?;
        let inputs = CalleeInputs::recover(&found, abi)?;
        assert_eq!(inputs.get(&switch), Some(&BTreeSet::from([RegId(0)])));
        let mut f = caller.functions[&GBA_CALLER].clone();
        let blocked = substitute_with_projection(&mut f.clone(), &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
        assert!(blocked.applied.is_empty(), "unproved residual accepts every ABI argument");
        let report = substitute_with_inputs(&mut f, &Provenance::new(), abi, &summaries, Projection::AbiPrivate, &inputs)?;
        assert_eq!(report.applied.len(), 1, "{arms} arms: {:?}", report.retained);
    }
    Ok(())
}
