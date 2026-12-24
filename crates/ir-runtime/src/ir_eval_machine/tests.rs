use super::*;
use ir_protocol::{Epoch, ImageDigest, MemoryMap, Placement, TokenEncoding};
use crate::engines::{BoundaryKind, DiffConfig, DiffSide, DifferentialReport, DivergenceKind, StackWindow, diff_exec, find_branch_divergence};
use arch_common::{Window, Lifter, Isa};

fn lifter(target: MachineTarget) -> &'static dyn Lifter {
    match target.profile().isa() {
        Isa::X86_64 => &arch_x86::X86,
        Isa::Gba => &arch_gba::Gba,
        Isa::MipsO32 => &arch_mips::Vr4300,
    }
}
use ir_core::ast::{Binding, Block, BlockId, Edge, Inst, Op, ValueId};

use ir_core::{MemoryContract, observation::{ExecutionPolicy, HostBus, ReadPolicy}};

fn policy(addressing: Addressing, io: IoPolicy) -> ObservationContract {
    ObservationContract::instruction(ExecutionPolicy::new(MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, addressing, io, HostBus::GenericBus)).expect("instruction policy")
}
static FLAT: std::sync::LazyLock<ObservationContract> = std::sync::LazyLock::new(|| policy(Addressing::Flat, IoPolicy::Ordinary));
static GBA: std::sync::LazyLock<ObservationContract> = std::sync::LazyLock::new(|| policy(Addressing::GbaPhysical, IoPolicy::ExternalBoundary));

const ENTRY: Coord = Coord { context: 0, addr: 0x80 };
const SP: RegId = arch_common::registers::x86::RSP;
const RAX: RegId = RegId(0);
const RDI: RegId = RegId(7);
const RETURN: ReturnGoal = ReturnGoal::StackSlot { sp: SP, offset: 0, width: Width::B64, endian: Endian::Little, encoding: TokenEncoding::ReturnToken };
const STACK: u64 = 0x7000_0000_0000;
const DATA: u64 = 0x7100_0000_0000;

fn n(width: Width, value: u64) -> Operand { Operand::Imm(Bits::from_u64(width, value)) }

fn contract() -> ImageContract {
    ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([5; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } }
}

fn program(insts: Vec<Inst>, term: Term) -> BTreeMap<Coord, Function> {
    [(ENTRY, Function { name: "body".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts, term }] })].into()
}

fn initial(coord: Coord) -> PartialState {
    let mut mem = MemoryMap::default();
    mem.insert(STACK - 16, vec![0x3c; 16], true).expect("stack below entry");
    mem.insert(STACK, 0x7200_0000_0000u64.to_le_bytes().to_vec(), true).expect("return token");
    mem.insert(STACK + 8, vec![0x3c; 8], true).expect("stack above entry");
    mem.insert(DATA, vec![0x44; 8], true).expect("destination");
    PartialState { chase_ends: vec![], location: coord.into(), epoch: Epoch(0), regs: [(RAX, Bits::from_u64(Width::B64, 9)), (RDI, Bits::from_u64(Width::B64, DATA)), (SP, Bits::from_u64(Width::B64, STACK))].into(), mem }
}

fn write_inst(addr: u64, value: Operand) -> Inst {
    Inst { op: Op::WriteMem(Access { width: Width::B64, endian: Endian::Little, align: 1 }), results: vec![], args: vec![n(Width::B64, addr), value] }
}

fn watch() -> ProbeSpec {
    ProbeSpec { trigger: Trigger::MemAccess { span: AddrSpan { start: DATA, len: 8 }, access: AccessKind::Write }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream }
}

#[test]
fn native_x86_pie_returns_to_stack_token_and_preserves_runtime_data() {
    let mut image = contract();
    image.placement = Placement { static_base: 0x5555_5555_4000, runtime_base: 0x5600_0000_0000, mapping_spans: vec![AddrSpan { start: 0x5600_0000_0010, len: 16 }] };
    let static_base = image.placement.static_base;
    let at = |rva| Coord { context: 0, addr: static_base + rva };
    let lift = |rva, bytes: &[u8]| lifter(image.target).lift(Window { address: Coord { context: 0, addr: image.placement.runtime_base + rva }.into(), bytes }).expect("native lift");
    let program = BTreeMap::from([(at(0x10), lift(0x10, &[0x48, 0x89, 0x07])), (at(0x13), lift(0x13, &[0xc3]))]);
    let mut machine = IrEvalMachine::new(image, (&program, &*FLAT), initial(at(0x10))).expect("replay");
    let id = machine.install(watch()).expect("watch data");
    let entry = machine.install(ProbeSpec { trigger: Trigger::Exec(at(0x10)), projections: vec![Projection::Regs(vec![RAX])], mode: ProbeMode::Break }).expect("break on first instruction");
    let stop = machine.run(RunUntil::Return(RETURN)).expect("entry breakpoint");
    assert_eq!((stop.reason, stop.steps), (StopReason::ProbeHit(entry), 0));
    let stop = machine.run(RunUntil::Return(RETURN)).expect("execute and return");
    let runtime_return = 0x7200_0000_0000;
    let target = TargetAddr::External { context: 0, addr: runtime_return };
    assert_eq!(stop.reason, StopReason::Returned(target));
    assert_eq!(stop.location, target);
    let state = machine.snapshot(&StateQuery { regs: vec![SP, arch_common::registers::x86::RIP], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] }).expect("returned snapshot");
    assert_eq!(state.location, target);
    assert_eq!(state.regs[&arch_common::registers::x86::RIP].low_u64(), runtime_return);
    assert_eq!(state.regs[&SP].low_u64(), STACK + 8);
    assert_eq!(state.mem.read_exact(DATA, 8), Ok(9u64.to_le_bytes().to_vec()));
    let events = machine.drain_events().expect("observations");
    assert!(events.windows(2).all(|pair| pair[0].epoch < pair[1].epoch));
    assert_eq!(events.iter().filter(|e| matches!(e.payload, EventPayload::Hit { .. })).count(), 1);
    let write = events.iter().find(|e| e.probe_id == id).expect("write event");
    assert!(matches!(&write.payload, EventPayload::MemAccess { coord, delta: Some(WriteDelta { old_bytes: old, new_bytes: new }), .. } if *coord == at(0x10) && old == &[0x44; 8] && new == &9u64.to_le_bytes()));
    let next = machine.run(RunUntil::Exit).expect("return cursor remains outside the image");
    assert_eq!((next.reason, next.steps), (StopReason::ExternalBoundary(Boundary::UnmappedCode(target)), 0));
}

#[test]
fn checkpoints_preserve_in_flight_ssa_without_rewinding_epochs() {
    let binding = Binding { id: ValueId(0), width: Width::B64 };
    let load = Inst { op: Op::ReadReg(RAX, Width::B64), results: vec![binding], args: vec![] };
    let program = program(vec![load, write_inst(DATA, Operand::Value(binding.id))], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(contract(), (&program, &*FLAT), initial(ENTRY)).expect("machine");
    m.install(watch()).expect("watch");
    assert_eq!(m.run(RunUntil::Steps(1)).expect("capture SSA").reason, StopReason::StepLimit);
    let checkpoint = m.checkpoint().expect("checkpoint in middle of a block");
    let delta = StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, 3))].into(), ..StateDelta::default() };
    m.apply(&delta).expect("mutate architectural register after lifting read");
    let first = m.run(RunUntil::Exit).expect("complete");
    let state = m.snapshot(&StateQuery { regs: vec![RAX], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] }).expect("written state");
    assert_eq!(state.regs[&RAX].low_u64(), 3);
    assert_eq!(state.mem.read_exact(DATA, 8), Ok(9u64.to_le_bytes().to_vec()));
    m.restore(checkpoint).expect("restore mid-block");
    let second = m.run(RunUntil::Exit).expect("repeat complete");
    assert!(second.epoch > first.epoch);
    assert_eq!(second.steps, first.steps);
    assert_eq!(m.snapshot(&StateQuery { regs: vec![RAX], mem_spans: vec![] }).expect("restored reg").regs[&RAX].low_u64(), 9);
}

#[test]
fn rejected_checkpoint_preserves_execution_and_leaves_capacity_available() {
    let body = program(vec![], Term::Return(vec![]));
    let mut seed = initial(ENTRY);
    let bytes = 8192;
    seed.mem.insert(DATA, vec![0x42; bytes], true).expect("data mapping");
    let limit = CheckpointBudget { max_checkpoints: 1, max_total_bytes: bytes };
    let mut machine = IrEvalMachine::new(contract(), (&body, &*FLAT), seed).expect("machine").with_checkpoint_budget(limit);
    let query = StateQuery { regs: vec![RAX], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: bytes as u64 })] };
    let before = machine.snapshot(&query).expect("before");
    let Err(RuntimeError::CheckpointBudgetExceeded {
        limit_checkpoints: 1, limit_bytes, active_checkpoints: 0, active_bytes: 0, requested_bytes,
    }) = machine.checkpoint() else { panic!("expected byte budget rejection"); };
    assert_eq!(limit_bytes, bytes as u64);
    assert!(requested_bytes > bytes as u64);
    let after = machine.snapshot(&query).expect("after");
    assert_eq!(after, PartialState { epoch: Epoch(before.epoch.0 + 1), ..before.clone() });

    let mut machine = machine.with_checkpoint_budget(CheckpointBudget { max_total_bytes: requested_bytes.try_into().expect("local byte count"), ..limit });
    let checkpoint = machine.checkpoint().expect("rejected checkpoint consumed no space");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::CheckpointBudgetExceeded { active_checkpoints: 1, active_bytes, .. }) if active_bytes == requested_bytes));
    machine = machine.with_checkpoint_budget(limit);
    machine.apply(&StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, 3))].into(), mem: vec![(DATA, vec![0xff])], ..StateDelta::default() }).expect("mutate");
    machine.restore(checkpoint).expect("tightening the budget preserves saved state");
    let restored = machine.snapshot(&query).expect("restored");
    assert_eq!(restored.mem, before.mem);
    assert_eq!(restored.regs, before.regs);
    machine.release_checkpoint(checkpoint).expect("release");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::CheckpointBudgetExceeded { active_checkpoints: 0, active_bytes: 0, .. })));
}

#[test]
fn checkpoint_byte_limit_charges_preallocated_ssa_bucket_growth() {
    let bucket_bytes = 8192 * size_of::<(ValueId, Bits)>();
    let budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: bucket_bytes };
    for bindings in [3584, 3585] {
        let insts = (0..bindings).map(|id| Inst {
            op: Op::ReadReg(RAX, Width::B64),
            results: vec![Binding { id: ValueId(id), width: Width::B64 }],
            args: vec![],
        }).collect();
        let body = program(insts, Term::Return(vec![]));
        let mut machine = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine").with_checkpoint_budget(budget);
        // Only one value is bound, but the live frame reserves the whole table.
        assert_eq!(machine.run(RunUntil::Steps(1)).expect("start frame").steps, 1);
        let result = machine.checkpoint();
        if bindings == 3584 {
            machine.release_checkpoint(result.expect("4096 buckets fit")).expect("release");
        } else {
            assert!(matches!(result, Err(RuntimeError::CheckpointBudgetExceeded { active_checkpoints: 0, requested_bytes, .. })
                if requested_bytes >= (bucket_bytes + 8192) as u64));
        }
    }
}

#[test]
fn hole_is_reported_for_a_crossing_load_and_store_before_any_write() {
    let access = Access { width: Width::B64, endian: Endian::Little, align: 1 };
    let load = Inst { op: Op::ReadMem(access), results: vec![Binding { id: ValueId(0), width: Width::B64 }], args: vec![n(Width::B64, DATA)] };
    for inst in [load, write_inst(DATA, n(Width::B64, 33))] {
        let body = program(vec![inst], Term::Return(vec![]));
        let mut initial = initial(ENTRY);
        initial.mem = MemoryMap::default();
        initial.mem.insert(DATA, vec![0xab; 3], true).expect("prefix");
        initial.mem.insert(DATA + 5, vec![0xba; 3], true).expect("suffix");
        let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial).expect("machine");
        let stop = m.run(RunUntil::Exit).expect("typed stop");
        assert_eq!(stop.reason, StopReason::MissingMemorySpan(AddrSpan { start: DATA + 3, len: 2 }));
        let checked = m.snapshot(&StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 3 })] }).expect("prefix remains readable");
        assert_eq!(checked.mem.read_exact(DATA, 3), Ok(vec![0xab; 3]));
    }
}

#[test]
fn call_boundary_and_transfer_use_the_taken_destination() {
    let caller = Function { name: "caller".into(), params: vec![], returns: vec![], blocks: vec![
        Block { params: vec![], insts: vec![], term: Term::Call { context: n(Width::B32, 0), target: n(Width::B64, 0x200), continuation: Edge { block: BlockId(1), args: vec![] } } },
        Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
    ] };
    let callee = Coord { addr: 0x200, ..ENTRY };
    let mut body = BTreeMap::from([(ENTRY, caller), (callee, Function { name: "callee".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![write_inst(DATA, n(Width::B64, 17))], term: Term::Return(vec![]) }] })]);
    let mut seed = initial(ENTRY);
    seed.regs.insert(RFLAGS, Bits::from_u64(Width::B64, 0x203));
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), seed).expect("machine");
    let id = m.install(ProbeSpec { trigger: Trigger::CallBoundary(ENTRY), projections: vec![Projection::Regs(vec![RAX, RFLAGS, arch_common::registers::x86::CF]), Projection::TransferTarget], mode: ProbeMode::Stream }).expect("scalar call samples");
    assert_eq!(m.run(RunUntil::Trigger(id)).expect("stop before callee body").reason, StopReason::ProbeHit(id));
    let events = m.drain_events().expect("call events");
    assert!(matches!(events[0].payload, EventPayload::Transfer { dst: TargetAddr::Module(dst), kind: TransferKind::DirectCall, .. } if dst == callee));
    assert!(matches!(&events[1].payload, EventPayload::CallSample { site: ENTRY, callee: TargetAddr::Module(t), regs, .. }
        if *t == callee && regs[&RAX] == 9 && regs[&RFLAGS] == 0x203 && regs[&arch_common::registers::x86::CF] == 1));
    assert_eq!(events[0].epoch, events[1].epoch);
    assert_eq!(m.run(RunUntil::Exit).expect("return to root").reason, StopReason::Exited(0));
    body.remove(&callee);
    let mut seed = initial(ENTRY);
    seed.regs.insert(RDI, Bits::from_u64(Width::B64, DATA));
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), seed).expect("machine");
    let brk = m.install(ProbeSpec { trigger: Trigger::CallBoundary(ENTRY), projections: vec![Projection::Count, Projection::ReceiverVptr { reg: RDI, offset: 0x100, vptr_offset: None }], mode: ProbeMode::Stream }).expect("call without GPR capture");
    assert_eq!(m.run(RunUntil::Trigger(brk)).expect("trigger before call frontier").reason, StopReason::ProbeHit(brk));
    assert_eq!(m.run(RunUntil::Exit).expect("unmapped call").reason, StopReason::ExternalBoundary(Boundary::ExternalCall(TargetAddr::External { context: callee.context, addr: callee.addr })));
    let events = m.drain_events().expect("events");
    assert!(!events.iter().any(|e| matches!(e.payload, EventPayload::CallSample { .. })));
    assert!(events.iter().any(|e| matches!(e.payload, EventPayload::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(_), .. })));
}

#[test]
fn abstract_return_restores_the_architectural_pc_before_continuation_reads() {
    let callee = Coord { addr: 0x200, ..ENTRY };
    let mut body = program(vec![], Term::Call { context: n(Width::B32, 0), target: n(Width::B64, callee.addr), continuation: Edge { block: BlockId(1), args: vec![] } });
    let pc = Binding { id: ValueId(0), width: Width::B64 };
    body.get_mut(&ENTRY).expect("caller").blocks.push(Block { params: vec![], insts: vec![
        Inst { op: Op::ReadReg(arch_common::registers::x86::RIP, Width::B64), results: vec![pc], args: vec![] },
        Inst { op: Op::WriteReg(RAX, Width::B64), results: vec![], args: vec![Operand::Value(pc.id)] },
    ], term: Term::Return(vec![]) });
    body.insert(callee, Function { name: "callee".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![], term: Term::Return(vec![]) }] });
    let mut machine = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("replay");
    assert_eq!(machine.run(RunUntil::Exit).expect("complete").reason, StopReason::Exited(0));
    let state = machine.snapshot(&StateQuery { regs: vec![RAX, arch_common::registers::x86::RIP], mem_spans: vec![] }).expect("caller state");
    assert_eq!(state.regs[&RAX].low_u64(), ENTRY.addr);
    assert_eq!(state.regs[&RAX], state.regs[&arch_common::registers::x86::RIP]);
}

#[test]
fn link_boundary_matches_captured_target_and_rejects_rewritten_link() {
    let link = RegId(14);
    let dst = Coord { context: 1, addr: 0x600 };
    let body = program(vec![], Term::IndirectJump { context: n(Width::B32, 1), target: n(Width::B32, dst.addr) });
    let mut c = contract();
    c.target = MachineTarget::GBA;
    let mut initial = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(0), regs: BTreeMap::new(), mem: MemoryMap::default() };
    initial.regs.insert(link, Bits::from_u64(Width::B32, dst.addr | 1));
    let mut m = IrEvalMachine::new(c.clone(), (&body, &*FLAT), initial.clone()).expect("link replay");
    let goal = RunUntil::Return(ReturnGoal::Register { reg: link, encoding: TokenEncoding::ReturnToken });
    let target = TargetAddr::External { context: 1, addr: dst.addr };
    assert_eq!(m.run(goal).expect("return").reason, StopReason::Returned(target));
    initial.regs.insert(link, Bits::from_u64(Width::B32, dst.addr)); // ARM, not Thumb.
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), initial).expect("changed link");
    assert_eq!(m.run(goal).expect("different execution mode").reason, StopReason::ExternalBoundary(Boundary::ExternalJump(target)));
}

#[test]
fn matching_a_stack_target_without_consuming_its_token_is_not_a_return() {
    let dst = Coord { addr: 0x7200_0000_0000, ..ENTRY };
    let move_sp = Inst { op: Op::WriteReg(SP, Width::B64), results: vec![], args: vec![n(Width::B64, STACK + 8)] };
    let body = program(vec![move_sp], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, dst.addr) });
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Return(RETURN)).expect("jump").reason, StopReason::ExternalBoundary(Boundary::ExternalJump(TargetAddr::External { context: 0, addr: dst.addr })));
}

#[test]
fn changing_rip_selects_a_new_unit_without_running_the_old_body() {
    let after = Coord { addr: ENTRY.addr + 16, ..ENTRY };
    let mut p = program(vec![write_inst(DATA, n(Width::B64, 1))], Term::Return(vec![]));
    p.insert(after, Function { name: "redirect".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![write_inst(DATA, n(Width::B64, 2))], term: Term::Return(vec![]) }] });
    let mut m = IrEvalMachine::new(contract(), (&p, &*FLAT), initial(ENTRY)).expect("machine");
    m.apply(&StateDelta { regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, after.addr))].into(), ..StateDelta::default() }).expect("redirect");
    assert_eq!(m.run(RunUntil::Exit).expect("redirected exit").location, after.into());
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] };
    assert_eq!(m.snapshot(&query).expect("written value").mem.read_exact(DATA, 8), Ok(2u64.to_le_bytes().to_vec()));
}

#[test]
fn guest_exception_is_not_a_signal_and_notification_is_not_an_exit() {
    let gp = TrapReason::Arch(2);
    let notify = Inst { op: Op::Trap(gp), results: vec![], args: vec![] };
    let body = program(vec![notify, write_inst(DATA, n(Width::B64, 17))], Term::TrapExit(gp));
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine");
    let reason = m.run(RunUntil::Exit).expect("architectural trap").reason;
    assert_eq!(reason, StopReason::Fault(FaultKind::Trap(gp)));
    assert_ne!(reason, StopReason::Fault(FaultKind::Signal(2)));
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] };
    assert_eq!(m.snapshot(&query).expect("committed state").mem.read_exact(DATA, 8), Ok(17u64.to_le_bytes().to_vec()));
}

#[test]
fn syscall_and_host_io_are_explicit_execution_boundaries() {
    let c = contract();
    let system = lifter(c.target).lift(Window { address: ENTRY.into(), bytes: &[0x0f, 0x05] }).expect("syscall provenance");
    let lifts = BTreeMap::from([(ENTRY, system)]);
    let mut m = IrEvalMachine::new(c.clone(), (&lifts, &*FLAT), initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Exit).expect("syscall frontier").reason, StopReason::Fault(FaultKind::Syscall));
    let device = Inst { op: Op::DeviceRead(0, Width::B8), results: vec![Binding { id: ValueId(0), width: Width::B8 }], args: vec![] };
    let body = program(vec![device], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Exit).expect("device frontier").reason, StopReason::ExternalBoundary(Boundary::HostOp(ENTRY)));
}

#[test]
fn branches_and_diff_detect_a_changed_write_without_losing_entry_capture() {
    let c = contract();
    let binding = Binding { id: ValueId(0), width: Width::B64 };
    let read = Inst { op: Op::ReadReg(RAX, Width::B64), results: vec![binding], args: vec![] };
    let a = program(vec![read, write_inst(DATA, Operand::Value(binding.id))], Term::Return(vec![]));
    let b = program(vec![write_inst(DATA, n(Width::B64, 11))], Term::Return(vec![]));
    let mut live = IrEvalMachine::new(c.clone(), (&a, &*FLAT), initial(ENTRY)).expect("live");
    live.install(watch()).expect("probe writes");
    let delta = |n| StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, n))].into(), ..StateDelta::default() };
    let crate::engines::Comparison::Diverged(divergence) = find_branch_divergence(&mut live, &delta(1), &delta(2), RunUntil::Exit).expect("branch replay") else { panic!("different write"); };
    assert_eq!((divergence.index, divergence.kind), (0, DivergenceKind::WriteDelta));
    assert!(matches!(live.restore(CheckpointId(1)), Err(RuntimeError::UnknownCheckpoint(CheckpointId(1)))));
    let abstract_return = ReturnGoal::Address(Coord { addr: ENTRY.addr + 1, ..ENTRY });
    let config = DiffConfig { final_regs: vec![RAX, RAX], mem_spans: vec![AddrSpan { start: DATA, len: 8 }], stack_window: Some(StackWindow { sp: SP, below: 8, above: 8 }), ..Default::default() };
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c.clone(), (&b, &*FLAT), state), abstract_return, &config).expect("differential run");
    assert_eq!(report, DifferentialReport::Mismatch { chase_ends: vec![], reg_diffs: vec![], mem_diffs: vec![crate::engines::MemDiff { addr: DATA, live: vec![9], ir: vec![11] }] });
    let mut live = IrEvalMachine::new(c.clone(), (&a, &*FLAT), initial(ENTRY)).expect("live");
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c.clone(), (&a, &*FLAT), state), abstract_return, &config).expect("match");
    assert!(matches!(report, DifferentialReport::ExactMatch { checked_regs, mem_bytes_checked: 24, .. } if checked_regs == [RAX]));
    let mut live = IrEvalMachine::new(c.clone(), (&a, &*FLAT), initial(ENTRY)).expect("live");
    let config = DiffConfig { mem_spans: vec![], ..config };
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c, (&a, &*FLAT), state), abstract_return, &config).expect("capture omits destination");
    assert_eq!(report, DifferentialReport::StoppedAtBoundary { side: DiffSide::Ir, kind: BoundaryKind::MissingMemorySpan(AddrSpan { start: DATA, len: 8 }) });
}

fn lift(c: &ImageContract, at: Coord, bytes: &[u8]) -> Lifted {
    let runtime = c.placement.static_to_runtime(at.addr).expect("mapped runtime address");
    lifter(c.target).lift(Window { address: Coord { addr: runtime, ..at }.into(), bytes }).expect("lift unit")
}

fn sparse(coord: Coord, regs: impl IntoIterator<Item = (RegId, Bits)>) -> PartialState {
    PartialState { chase_ends: vec![], location: coord.into(), epoch: Epoch(0), regs: regs.into_iter().collect(), mem: MemoryMap::default() }
}

#[test]
fn intact_native_return_token_does_not_prove_an_external_call() {
    let c = contract();
    let next = Coord { addr: ENTRY.addr + 16, ..ENTRY };
    let body = BTreeMap::from([
        (ENTRY, lift(&c, ENTRY, &[0xe8, 11, 0, 0, 0])), // call next
        (next, lift(&c, next, &[0xff, 0xe0])), // jmp rax
    ]);
    let mut machine = IrEvalMachine::new(c, (&body, &*FLAT), initial(ENTRY)).expect("native replay");
    let dst = TargetAddr::External { context: 0, addr: 9 };
    assert_eq!(machine.run(RunUntil::Exit).expect("jump").reason, StopReason::ExternalBoundary(Boundary::ExternalJump(dst)));
}

#[test]
fn raw_pie_target_cannot_alias_a_static_return() {
    let static_base = 0x5555_5555_4000;
    let runtime_base = 0x5600_0000_0000;
    let at = Coord { context: 0, addr: static_base + 8 };
    let expected = Coord { context: 0, addr: static_base + 0x20 };
    let placement = Placement { static_base, runtime_base, mapping_spans: vec![AddrSpan { start: runtime_base, len: 0x100 }] };
    let image = ImageContract { placement, ..contract() };
    let body = Function { name: "jump".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![],
        term: Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, expected.addr) } }] };
    let map = BTreeMap::from([(at, body)]);
    let mut m = IrEvalMachine::new(image, (&map, &*FLAT), sparse(at, [])).expect("machine");
    let id = m.install(ProbeSpec { trigger: Trigger::Transfer { at, kind: TransferKind::IndirectJump }, projections: vec![Projection::TransferTarget], mode: ProbeMode::Break }).expect("probe");
    let until = RunUntil::Return(ReturnGoal::Address(expected));
    assert_eq!(m.run(until).expect("break before frontier").reason, StopReason::ProbeHit(id));
    assert_eq!(m.run(until).expect("not a return").reason, StopReason::ExternalBoundary(Boundary::ExternalJump(TargetAddr::External { context: 0, addr: expected.addr })));
    let events = m.drain_events().expect("events");
    assert!(matches!(events[0].payload, EventPayload::Transfer { dst: TargetAddr::External { context: 0, addr }, .. } if addr == expected.addr));
}

#[test]
fn gba_unaligned_transfers_use_physical_bus_addresses_and_rotate_load() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let load_at = Coord { addr: 0x0800_0000, ..ENTRY };
    let store_at = Coord { addr: load_at.addr + 4, ..load_at };
    let body = BTreeMap::from([(load_at, lift(&c, load_at, &0xe591_0000u32.to_le_bytes())), (store_at, lift(&c, store_at, &0xe582_0000u32.to_le_bytes()))]);
    let data = 0x0200_0000;
    let mut seed = sparse(load_at, [(RegId(1), Bits::from_u64(Width::B32, data + 1)), (RegId(2), Bits::from_u64(Width::B32, data + 0x13))]);
    seed.mem.insert(data, vec![0x11, 0x22, 0x33, 0x44], false).expect("read-only source");
    seed.mem.insert(data + 0x10, vec![0; 4], true).expect("write destination");
    let mut m = IrEvalMachine::new(c, (&body, &*GBA), seed).expect("machine");
    let destination = AddrSpan { start: data + 0x10, len: 4 };
    let id = m.install(ProbeSpec { trigger: Trigger::MemAccess { span: destination, access: AccessKind::Write }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream }).expect("physical watch");
    assert_eq!(m.run(RunUntil::Trigger(id)).expect("store").reason, StopReason::ProbeHit(id));
    let state = m.snapshot(&StateQuery { regs: vec![RegId(0)], mem_spans: vec![MemSpanQuery::Absolute(destination)] }).expect("post store");
    assert_eq!(state.regs[&RegId(0)].low_u64(), 0x1144_3322);
    assert_eq!(state.mem.read_exact(destination.start, 4), Ok(vec![0x22, 0x33, 0x44, 0x11]));
}

#[test]
fn mips_link_match_uses_pre_slot_target_and_each_instruction_is_observed_once() {
    let c = ImageContract { target: MachineTarget::MIPS_O32, ..contract() };
    let slot = Coord { addr: ENTRY.addr + 4, ..ENTRY };
    let lr = RegId(31);
    // jr $ra; addiu $ra,$ra,4
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[3, 0xe0, 0, 8, 0x27, 0xff, 0, 4]))]);
    let seed = sparse(ENTRY, [(lr, Bits::from_u64(Width::B64, 0x300))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), seed).expect("machine");
    for at in [ENTRY, slot] {
        m.install(ProbeSpec { trigger: Trigger::Exec(at), projections: vec![Projection::Count], mode: ProbeMode::Stream }).expect("instruction probe");
    }
    let id = m.install(ProbeSpec { trigger: Trigger::Transfer { at: ENTRY, kind: TransferKind::IndirectJump }, projections: vec![Projection::TransferTarget], mode: ProbeMode::Break }).expect("return transfer probe");
    let until = RunUntil::Return(ReturnGoal::Register { reg: lr, encoding: TokenEncoding::ReturnToken });
    assert_eq!(m.run(until).expect("probe precedence").reason, StopReason::ProbeHit(id));
    let target = TargetAddr::External { context: 0, addr: 0x300 };
    assert_eq!(m.run(until).expect("saved return").reason, StopReason::Returned(target));
    assert_eq!(m.run(until).expect("external after deferred return").reason, StopReason::ExternalBoundary(Boundary::UnmappedCode(target)));
    assert_eq!(m.snapshot(&StateQuery { regs: vec![lr], mem_spans: vec![] }).expect("post slot").regs[&lr].low_u64(), 0x304);
    let observed: Vec<_> = m.drain_events().expect("executed sources").into_iter().filter_map(|e| if let EventPayload::Hit { coord, .. } = e.payload { Some(coord) } else { None }).collect();
    assert_eq!(observed, [ENTRY, slot]);
}

#[test]
fn all_fetched_bytes_are_mapped_including_executed_delay_slot() {
    let c = ImageContract { placement: Placement { mapping_spans: vec![AddrSpan { start: ENTRY.addr, len: 2 }], ..contract().placement }, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[0x48, 0x89, 0x07]))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), initial(ENTRY)).expect("machine");
    let stop = m.run(RunUntil::Exit).expect("incomplete native fetch");
    assert_eq!((stop.steps, stop.reason), (0, StopReason::MissingMemorySpan(AddrSpan { start: ENTRY.addr + 2, len: 1 })));
    let c = ImageContract { target: MachineTarget::MIPS_O32, placement: Placement { mapping_spans: vec![AddrSpan { start: ENTRY.addr, len: 6 }], ..contract().placement }, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[3, 0xe0, 0, 8, 0x27, 0xff, 0, 4]))]);
    let lr = RegId(31);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), sparse(ENTRY, [(lr, Bits::from_u64(Width::B64, 0x300))])).expect("MIPS");
    assert_eq!(m.run(RunUntil::Exit).expect("partial delay slot fetch").reason, StopReason::MissingMemorySpan(AddrSpan { start: ENTRY.addr + 6, len: 2 }));
    assert_eq!(m.snapshot(&StateQuery { regs: vec![lr], mem_spans: vec![] }).expect("before slot").regs[&lr].low_u64(), 0x300);
}

#[test]
fn changed_loader_unit_never_reuses_another_functions_executable() {
    let first = program(vec![], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, ENTRY.addr) });
    let second = program(vec![write_inst(DATA, n(Width::B64, 27))], Term::Return(vec![]));
    let visits = std::cell::Cell::new(0);
    let loader = |at| {
        let n = visits.get();
        visits.set(n + 1);
        if n == 0 { first.get(&at).map(|f| IrUnit::standalone(f, &FLAT)) } else { second.get(&at).map(|f| IrUnit::standalone(f, &FLAT)) }
    };
    let mut m = IrEvalMachine::new(contract(), loader, initial(ENTRY)).expect("machine").with_fuel(6);
    assert_eq!(m.run(RunUntil::Exit).expect("second body").reason, StopReason::Exited(0));
    let mem = m.snapshot(&StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] }).expect("state").mem;
    assert_eq!(mem.read_exact(DATA, 8), Ok(27u64.to_le_bytes().to_vec()));
}

#[test]
fn bare_ir_return_cannot_fabricate_architectural_return_and_binds_abstract_results() {
    let mut body = program(vec![], Term::Return(vec![n(Width::B64, 25)]));
    body.get_mut(&ENTRY).expect("entry").returns = vec![Width::B64];
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Return(RETURN)).expect("reject bare return").reason, StopReason::Fault(FaultKind::ReturnAddressMismatch));
    let outputs = [RAX];
    let load = |at| body.get(&at).map(|function| IrUnit { outputs: &outputs, ..IrUnit::standalone(function, &FLAT) });
    let mut m = IrEvalMachine::new(contract(), load, initial(ENTRY)).expect("machine");
    let target = Coord { addr: ENTRY.addr + 16, ..ENTRY };
    assert_eq!(m.run(RunUntil::Return(ReturnGoal::Address(target))).expect("abstract return").reason, StopReason::Returned(target.into()));
    assert_eq!(m.return_values(), &[Bits::from_u64(Width::B64, 25)]);
    assert_eq!(m.snapshot(&StateQuery { regs: vec![RAX], mem_spans: vec![] }).expect("bound result").regs[&RAX].low_u64(), 25);
}

#[test]
fn thumb_stack_return_uses_tag_and_the_actual_loaded_ssa_token() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let mut seed = sparse(ENTRY, [(arch_common::registers::gba::SP, Bits::from_u64(Width::B32, 0x200))]);
    seed.mem.insert(0x200, vec![1, 6, 0, 0], true).expect("tagged token");
    let original = Binding { id: ValueId(0), width: Width::B32 };
    let masked = Binding { id: ValueId(1), width: Width::B32 };
    let read = Inst { op: Op::ReadMem(Access { width: Width::B32, endian: Endian::Little, align: 1 }), results: vec![original], args: vec![n(Width::B32, 0x200)] };
    let mask = Inst { op: Op::Binary(ir_core::ast::Binary::And), results: vec![masked], args: vec![Operand::Value(original.id), n(Width::B32, 0xffff_fffe)] };
    let sp = Inst { op: Op::WriteReg(arch_common::registers::gba::SP, Width::B32), results: vec![], args: vec![n(Width::B32, 0x204)] };
    let destination = TargetAddr::External { context: 1, addr: 0x600 };
    for (target, expected) in [(Operand::Value(masked.id), StopReason::Returned(destination)),
        (n(Width::B32, 0x600), StopReason::ExternalBoundary(Boundary::ExternalJump(destination)))] {
        let body = program(vec![read.clone(), mask.clone(), sp.clone()], Term::IndirectJump { context: n(Width::B32, 1), target });
        let mut m = IrEvalMachine::new(c.clone(), (&body, &*FLAT), seed.clone()).expect("machine");
        let boundary = ReturnGoal::StackSlot { sp: arch_common::registers::gba::SP, offset: 0, width: Width::B32, endian: Endian::Little, encoding: TokenEncoding::ReturnToken };
        assert_eq!(m.run(RunUntil::Return(boundary)).expect("stack boundary").reason, expected);
    }
}

#[test]
fn mips_pointer_sampling_reads_four_big_endian_bytes_and_sign_extends() {
    let c = ImageContract { target: MachineTarget::MIPS_O32, ..contract() };
    let receiver = RegId(4);
    let sample = 0x8123_4567u32;
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[0, 0, 0, 0x0c]))]);
    let mut seed = sparse(ENTRY, [(receiver, Bits::from_u64(Width::B64, DATA))]);
    seed.mem.insert(DATA, sample.to_be_bytes().to_vec(), false).expect("vptr cell");
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), seed).expect("machine");
    m.install(ProbeSpec { trigger: Trigger::Exec(ENTRY), projections: vec![Projection::ReceiverVptr { reg: receiver, offset: 0, vptr_offset: None }], mode: ProbeMode::Stream }).expect("vptr probe");
    assert_eq!(m.run(RunUntil::Exit).expect("syscall").reason, StopReason::Fault(FaultKind::Syscall));
    assert!(m.drain_events().expect("events").iter().any(|e| matches!(e.payload, EventPayload::VptrSample { vptr: ObservedVptr::External(0xffff_ffff_8123_4567), .. })));
}

#[test]
fn invalid_execution_coordinates_neither_commit_deltas_nor_enter_mapped_units() {
    for (target, pc) in [(MachineTarget::X86_SYSV, 0x0000_8000_0000_0000),
        (MachineTarget::MIPS_O32, 2), (MachineTarget::GBA, 0x0800_0002)]
    {
        let width = target.profile().register_pointer_width();
        let mut body = program(vec![], Term::IndirectJump { context: n(Width::B32, 0), target: n(width, pc) });
        let return_unit = program(vec![], Term::Return(vec![])).remove(&ENTRY).expect("return");
        if target == MachineTarget::GBA {
            body.insert(Coord { context: 1, addr: pc }, return_unit.clone());
        }
        body.insert(Coord { addr: pc, ..ENTRY }, return_unit);
        let mut seed = sparse(ENTRY, []);
        seed.mem.insert(0x1000, vec![1], true).expect("data");
        let mut m = IrEvalMachine::new(ImageContract { target, ..contract() }, (&body, &*FLAT), seed).expect("machine");
        let before = m.state.state.clone();
        let mut delta = StateDelta { regs: [(target.bank().pc, Bits::from_u64(width, pc))].into(),
            mem: vec![(0x1000, vec![2])], ..Default::default() };
        assert!(matches!(m.apply(&delta), Err(RuntimeError::InvalidAddress(addr)) if addr == pc));
        assert_eq!(m.state.state, before);
        let stop = m.run(RunUntil::Exit).expect("transfer fault");
        assert_eq!((stop.reason, stop.location), (StopReason::Fault(FaultKind::InvalidAddress), ENTRY.into()));
        if target == MachineTarget::GBA {
            let mode = arch_common::registers::gba::T;
            delta.regs.insert(mode, Bits::from_u64(Width::B1, 1));
            m.apply(&delta).expect("halfword-aligned Thumb PC");
            delta.regs.remove(&target.bank().pc);
            delta.regs.insert(mode, Bits::from_u64(Width::B1, 0));
            assert!(matches!(m.apply(&delta), Err(RuntimeError::InvalidAddress(_))));
            assert_eq!(m.state.state.location, Coord { context: 1, addr: pc }.into());
            assert_eq!(m.run(RunUntil::Exit).expect("Thumb unit").reason, StopReason::Exited(0));
        }
    }
}

#[test]
fn aggregate_flags_are_protocol_views_not_machine_ir_cells() {
    use ir_core::observation::{StatusBinding, StatusSlot};
    let cf = arch_common::registers::x86::CF;
    let layout = ReplayLayout::new([StatusBinding::new(StatusSlot::new(0).expect("slot"), cf)], []).expect("layout");
    let obs = ObservationContract::replay(ExecutionPolicy::new(MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::PlainRam), layout).expect("replay");
    let body = BTreeMap::from([(ENTRY, ir_core::text::parse("fn @alias() -> bv64 {
        entry:
            %old: bv64 = read_reg[65535, bv64]
            write_status[0] 1:bv1, 1:bv1
            %new: bv64 = read_reg[65535, bv64]
            ret %new
    }").expect("flags"))]);
    let mut m = IrEvalMachine::new(contract(), (&body, &obs), sparse(ENTRY, [])).expect("machine");
    m.apply(&StateDelta { regs: [(RFLAGS, Bits::from_u64(Width::B64, 0x202))].into(), ..Default::default() }).expect("flags delta");
    assert!(matches!(m.run(RunUntil::Exit), Err(RuntimeError::InvalidProgram(_, msg)) if msg.contains("physical register")));
    let state = m.snapshot(&StateQuery { regs: vec![RFLAGS, cf], ..Default::default() }).expect("aggregate snapshot");
    assert_eq!((state.regs[&RFLAGS].low_u64(), state.regs[&cf].low_u64()), (0x202, 0));
}

#[test]
fn applying_pc_and_mode_selects_gba_and_mips_contexts() {
    for (arch, initial_context, target_context) in [(MachineTarget::GBA, 0, 1), (MachineTarget::MIPS_O32, 1, 1)] {
        let c = ImageContract { target: arch, ..contract() };
        let at = Coord { context: initial_context, ..ENTRY };
        let target = Coord { context: target_context, addr: ENTRY.addr + 8 };
        let mut body = program(vec![], Term::Return(vec![]));
        let f = body.remove(&ENTRY).expect("entry fixture");
        body.insert(target, f);
        let mut m = IrEvalMachine::new(c, (&body, &*FLAT), sparse(at, [])).expect("machine");
        let mut regs = BTreeMap::from([(arch.bank().pc, Bits::from_u64(arch.profile().register_pointer_width(), target.addr))]);
        if arch.profile().isa() == arch_common::Isa::Gba { regs.insert(arch_common::registers::gba::T, Bits::from_u64(Width::B1, 1)); }
        m.apply(&StateDelta { regs, ..StateDelta::default() }).expect("redirect");
        assert_eq!(m.snapshot(&StateQuery::default()).expect("position").location, target.into());
        assert_eq!(m.run(RunUntil::Exit).expect("target entry").reason, StopReason::Exited(0));
    }
}

#[test]
fn invalid_flags_and_vector_call_sample_are_rejected_before_execution() {
    let flag = arch_common::registers::x86::CF;
    let regs = [(RFLAGS, Bits::from_u64(Width::B64, 0x202)), (flag, Bits::from_u64(Width::B1, 1))];
    let body = program(vec![], Term::Return(vec![]));
    assert!(matches!(IrEvalMachine::new(contract(), (&body, &*FLAT), sparse(ENTRY, regs.clone())), Err(RuntimeError::ContradictoryFlags(r)) if r == flag));
    assert!(matches!(IrEvalMachine::new(contract(), (&body, &*FLAT), sparse(ENTRY, [(flag, Bits::from_u64(Width::B8, 1))])), Err(RuntimeError::RegisterWidth { reg, .. }) if reg == flag));
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), sparse(ENTRY, [regs[0].clone()])).expect("machine");
    assert!(matches!(m.apply(&StateDelta { regs: regs.into(), ..StateDelta::default() }), Err(RuntimeError::ContradictoryFlags(r)) if r == flag));
    let bad = ProbeSpec { trigger: Trigger::CallBoundary(ENTRY), projections: vec![Projection::Regs(vec![RegId(32)])], mode: ProbeMode::Break };
    assert!(matches!(m.install(bad), Err(RuntimeError::InvalidProbe)));
    let s = m.snapshot(&StateQuery { regs: vec![flag, RFLAGS], mem_spans: vec![] }).expect("unchanged flags");
    assert_eq!(s.regs[&flag].low_u64(), s.regs[&RFLAGS].low_u64() & 1);
}

#[test]
fn unsupported_x86_rflags_profile_rejected_at_init_and_apply() {
    let body = program(vec![], Term::Return(vec![]));
    for bad_rflags in [0x0020_0202u64, 0x0004_0202, 0x0000_4202, 0x0000_0302, 0x0000_0002, 0] {
        let seed = sparse(ENTRY, [(RFLAGS, Bits::from_u64(Width::B64, bad_rflags))]);
        let err = IrEvalMachine::new(contract(), (&body, &*FLAT), seed)
            .err()
            .expect("unsupported RFLAGS rejected at init");
        assert!(
            matches!(err, RuntimeError::Protocol(ir_protocol::ProtocolError::InvalidValue)),
            "bad_rflags={bad_rflags:#x}: {err}"
        );
    }
    let mut m = IrEvalMachine::new(
        contract(),
        (&body, &*FLAT),
        sparse(ENTRY, [(RFLAGS, Bits::from_u64(Width::B64, 0x0246))]),
    )
    .expect("supported CPL3 RFLAGS profile");
    let err = m
        .apply(&StateDelta {
            regs: [(RFLAGS, Bits::from_u64(Width::B64, 0x0020_0202))].into(),
            ..Default::default()
        })
        .expect_err("unsupported RFLAGS rejected at apply");
    assert!(matches!(err, RuntimeError::Protocol(ir_protocol::ProtocolError::InvalidValue)));
    let snap = m
        .snapshot(&StateQuery { regs: vec![RFLAGS], mem_spans: vec![] })
        .expect("snapshot after rejected apply");
    assert_eq!(snap.regs[&RFLAGS].low_u64(), 0x0246);
}

#[test]
fn uncaptured_probe_projection_does_not_stop_a_committed_store() {
    let body = program(vec![write_inst(DATA, n(Width::B64, 17))], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine");
    let mut spec = watch();
    spec.projections.extend([Projection::Regs(vec![RAX]), Projection::MemSlice { base: RDI, offset: 0x100, len: 2 }]);
    let id = m.install(spec).expect("watch");
    assert_eq!(m.run(RunUntil::Trigger(id)).expect("done store").reason, StopReason::ProbeHit(id));
    assert_eq!(m.run(RunUntil::Exit).expect("continue after missing projection").reason, StopReason::Exited(0));
    let events = m.drain_events().expect("events");
    assert!(matches!(&events[0].payload, EventPayload::MemAccess { delta: Some(WriteDelta { new_bytes: bytes, .. }), .. } if bytes[0] == 17));
    assert!(matches!(&events[1].payload, EventPayload::RegCapture { location: TargetAddr::Module(ENTRY), regs } if regs[&RAX].low_u64() == 9));
    assert!(matches!(events[2].payload, EventPayload::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(AddrSpan { start, len: 2 }), .. } if start == DATA+0x100));
}

#[test]
fn thumb_paired_call_observes_one_instruction_not_a_suffix_entry() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let start = Coord { context: 1, addr: 0x0800_0000 };
    let suffix = Coord { addr: start.addr + 2, ..start };
    let body = BTreeMap::from([(start, lift(&c, start, &[0, 0xf0, 0, 0xf8]))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), sparse(start, [])).expect("machine");
    for at in [start, suffix] {
        m.install(ProbeSpec { trigger: Trigger::Exec(at), projections: vec![Projection::Count], mode: ProbeMode::Stream }).expect("execution probe");
    }
    assert!(matches!(m.run(RunUntil::Exit).expect("call").reason, StopReason::ExternalBoundary(Boundary::ExternalCall(_))));
    let hits: Vec<_> = m.drain_events().expect("events").into_iter().filter_map(|e| if let EventPayload::Hit { coord, .. } = e.payload { Some(coord) } else { None }).collect();
    assert_eq!(hits, [start]);
}

#[test]
fn coincident_taken_and_not_taken_targets_keep_their_control_semantics() {
    // All three branches explicitly target the same address as their not-taken exit.
    let x86 = ([0x75, 0].to_vec(), arch_common::registers::x86::ZF, Width::B1, 0, 1);
    let gba = (0x1aff_ffffu32.to_le_bytes().to_vec(), arch_common::registers::gba::Z, Width::B1, 0, 1);
    let mips = (vec![0x14, 0x80, 0, 1, 0, 0, 0, 0], RegId(4), Width::B64, 1, 0);
    for (arch, (bytes, reg, width, taken_value, skipped_value)) in [(MachineTarget::X86_SYSV, x86), (MachineTarget::GBA, gba), (MachineTarget::MIPS_O32, mips)] {
        let c = ImageContract { target: arch, ..contract() };
        let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &bytes))]);
        let target = TargetAddr::External { context: 0, addr: ENTRY.addr + bytes.len() as u64 };
        for (value, boundary) in [(taken_value, Boundary::ExternalJump(target)), (skipped_value, Boundary::UnmappedCode(target))] {
            let mut m = IrEvalMachine::new(c.clone(), (&body, &*FLAT), sparse(ENTRY, [(reg, Bits::from_u64(width, value))])).expect("native conditional branch");
            assert_eq!(m.run(RunUntil::Exit).expect("resolved conditional").reason, StopReason::ExternalBoundary(boundary));
        }
    }
}

#[test]
fn explicit_link_return_to_the_next_instruction_is_not_fallthrough() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &0xe12f_ff1eu32.to_le_bytes()))]); // BX LR
    let addr = ENTRY.addr + 4;
    let seed = sparse(ENTRY, [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, addr))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), seed).expect("native link return");
    let run = RunUntil::Return(ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken });
    assert_eq!(m.run(run).expect("executed BX").reason, StopReason::Returned(TargetAddr::External { context: 0, addr }));
}

#[test]
fn queue_full_preserves_breakpoint_before_the_paired_return() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &0xe12f_ff1eu32.to_le_bytes()))]);
    let addr = ENTRY.addr + 64;
    let seed = sparse(ENTRY, [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, addr))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), seed).expect("native link replay");
    let probe = m.install(ProbeSpec { trigger: Trigger::Transfer { at: ENTRY, kind: TransferKind::IndirectJump }, projections: vec![Projection::TransferTarget], mode: ProbeMode::Break }).expect("break on the return");
    let prior = RuntimeEvent { epoch: Epoch(0), probe_id: ProbeId(1), payload: EventPayload::Hit { coord: ENTRY, regs: BTreeMap::new() } };
    // A prior batch leaves room for the transfer, but not its accompanying stop.
    let cost = prior.retained_bytes();
    for _ in 1..(MAX_QUEUED_EVENT_BYTES / cost) { m.events.push(prior.clone()); }
    let run = RunUntil::Return(ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken });
    assert!(matches!(m.run(run), Err(RuntimeError::EventQueueFull)));
    let prior = m.drain_events().expect("drain prior observations");
    assert!(matches!(prior.last().map(|e| &e.payload), Some(EventPayload::Transfer { .. })));
    assert_eq!(m.run(run).expect("retry breakpoint").reason, StopReason::ProbeHit(probe));
    assert_eq!(m.run(run).expect("return after breakpoint").reason, StopReason::Returned(TargetAddr::External { context: 0, addr }));
}

#[test]
fn stream_overflow_does_not_hide_a_later_break_on_the_same_return() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &0xe12f_ff1eu32.to_le_bytes()))]); // BX LR
    let addr = ENTRY.addr + 64;
    let seed = sparse(ENTRY, [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, addr))]);
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), seed).expect("native link replay");
    let stream = ProbeSpec::transfer(ENTRY, TransferKind::IndirectJump);
    let first = m.install(stream.clone()).expect("stream the return");
    let second = m.install(ProbeSpec { mode: ProbeMode::Break, ..stream }).expect("break on the return");
    let prior = RuntimeEvent {
        epoch: Epoch(0),
        probe_id: first,
        payload: EventPayload::Hit { coord: ENTRY, regs: BTreeMap::new() },
    };
    for _ in 0..MAX_QUEUED_EVENT_BYTES / prior.retained_bytes() {
        m.events.push(prior.clone());
    }
    let run = RunUntil::Return(ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken });
    assert!(matches!(m.run(run), Err(RuntimeError::EventQueueFull)));
    let events = m.drain_events().expect("drain prior observations");
    assert_eq!(events.last(), Some(&prior));
    assert_eq!(m.run(run).expect("pending breakpoint").reason, StopReason::ProbeHit(second));
    assert_eq!(m.run(run).expect("pending return").reason,
        StopReason::Returned(TargetAddr::External { context: 0, addr }));
}

#[test]
fn conditional_fallthrough_is_not_an_external_jump_or_link_return() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let body = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &0x1a00_0002u32.to_le_bytes()))]); // BNE
    let boundary = RunUntil::Return(ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken });
    let fallthrough = ENTRY.addr + 4;
    for (zero, boundary) in [
        (1, Boundary::UnmappedCode(TargetAddr::External { context: 0, addr: fallthrough })),
        (0, Boundary::ExternalJump(TargetAddr::External { context: 0, addr: ENTRY.addr + 16 })),
    ] {
        let regs = [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, fallthrough)), (arch_common::registers::gba::Z, Bits::from_u64(Width::B1, zero))];
        let mut m = IrEvalMachine::new(c.clone(), (&body, &*FLAT), sparse(ENTRY, regs)).expect("ARM replay");
        assert!(m.run(RunUntil::Return(ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken })).is_ok_and(|stop| stop.reason == StopReason::ExternalBoundary(boundary)));
    }
    let body = program(vec![], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(c, (&body, &*FLAT), sparse(ENTRY, [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, fallthrough))])).expect("abstract replay");
    assert_eq!(m.run(boundary).expect("reject SSA return").reason, StopReason::Fault(FaultKind::ReturnAddressMismatch));
}

#[test]
fn stack_token_flows_only_through_the_taken_ssa_block_parameter_edges() {
    let dst = 0x7200_0000_0000;
    let bind = |id| Binding { id: ValueId(id), width: Width::B64 };
    let val = |id| Operand::Value(ValueId(id));
    let edge = |block, arg| Edge { block: BlockId(block), args: vec![arg] };
    for take_token in [false, true] {
        let function = Function { name: "return_via_phi".into(), params: vec![], returns: vec![], blocks: vec![
            Block { params: vec![], insts: vec![
                Inst { results: vec![bind(0)], op: Op::ReadMem(Access { width: Width::B64, endian: Endian::Little, align: 8 }), args: vec![n(Width::B64, STACK)] },
                Inst { results: vec![], op: Op::WriteReg(SP, Width::B64), args: vec![n(Width::B64, STACK + 8)] },
            ], term: Term::Jump(edge(1, val(0))) },
            Block { params: vec![bind(1)], insts: vec![], term: Term::BranchIf { cond: n(Width::B1, u64::from(take_token)), yes: edge(2, val(1)), no: edge(2, n(Width::B64, dst)) } },
            Block { params: vec![bind(2)], insts: vec![], term: Term::IndirectJump { context: n(Width::B32, 0), target: val(2) } },
        ] };
        let body = BTreeMap::from([(ENTRY, function)]);
        let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("partial state");
        let target = TargetAddr::External { context: 0, addr: dst };
        let expected = if take_token { StopReason::Returned(target) } else { StopReason::ExternalBoundary(Boundary::ExternalJump(target)) };
        assert_eq!(m.run(RunUntil::Return(RETURN)).expect("follow evaluated CFG").reason, expected);
    }
}

#[test]
fn gba_standalone_ir_uses_explicit_access_and_native_io_stops_before_writing() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let ram = 0x0200_0000;
    let io = 0x0400_0000;
    let store = Inst { op: Op::WriteMem(Access { width: Width::B32, endian: Endian::Big, align: 1 }), results: vec![], args: vec![n(Width::B32, ram + 1), n(Width::B32, 0x1234_5678)] };
    let body = program(vec![store], Term::Return(vec![]));
    let mut seed = sparse(ENTRY, [(RegId(0), Bits::from_u64(Width::B32, 0x1234_5678)), (RegId(1), Bits::from_u64(Width::B32, io + 1))]);
    seed.mem.insert(ram, vec![0; 5], true).expect("abstract data");
    seed.mem.insert(io, vec![9; 4], true).expect("mapped I/O must not become RAM");
    let mut m = IrEvalMachine::new(c.clone(), (&body, &*FLAT), seed.clone()).expect("abstract machine");
    assert_eq!(m.run(RunUntil::Exit).expect("abstract big-endian write").reason, StopReason::Exited(0));
    let capture = |addr, len| StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: addr, len })] };
    assert_eq!(m.snapshot(&capture(ram, 5)).expect("RAM").mem.read_exact(ram, 5), Ok(vec![0, 0x12, 0x34, 0x56, 0x78]));
    for opcode in [0xe581_0000u32, 0xe591_0000] { // STR/LDR through r1
        let lifted = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &opcode.to_le_bytes()))]);
        let mut m = IrEvalMachine::new(c.clone(), (&lifted, &*GBA), seed.clone()).expect("native machine");
        assert_eq!(m.run(RunUntil::Exit).expect("device boundary").reason, StopReason::ExternalBoundary(Boundary::HostOp(ENTRY)));
        assert_eq!(m.snapshot(&capture(io, 4)).expect("unchanged mapped capture").mem.read_exact(io, 4), Ok(vec![9; 4]));
    }
}

#[test]
fn replay_rejects_conflicting_entry_pc_and_machine_mode() {
    let body = program(vec![], Term::Return(vec![]));
    for (arch, context) in [(MachineTarget::X86_SYSV, 0), (MachineTarget::MIPS_O32, 1), (MachineTarget::GBA, 1)] {
        let c = ImageContract { target: arch, placement: Placement { runtime_base: 0x2000, ..contract().placement }, ..contract() };
        let at = Coord { context, ..ENTRY };
        let pc = arch.bank().pc;
        let seed = |value| sparse(at, [(pc, Bits::from_u64(arch.profile().register_pointer_width(), value))]);
        assert!(matches!(IrEvalMachine::new(c.clone(), (&body, &*FLAT), seed(at.addr)), Err(RuntimeError::InconsistentPosition(coord)) if coord == at));
        assert!(IrEvalMachine::new(c.clone(), (&body, &*FLAT), seed(0x2000 + at.addr)).is_ok());
        if arch.profile().isa() == arch_common::Isa::Gba {
            let mode = sparse(at, [(arch_common::registers::gba::T, Bits::from_u64(Width::B1, 0))]);
            assert!(matches!(IrEvalMachine::new(c, (&body, &*FLAT), mode), Err(RuntimeError::InconsistentPosition(coord)) if coord == at));
        }
    }
}

#[test]
fn repeated_provenance_instruction_breaks_each_time_around_a_loop() {
    let body = program(vec![write_inst(DATA, n(Width::B64, 10))], Term::Jump(Edge { block: BlockId(0), args: vec![] }));
    let mut provenance = Provenance::new();
    for site in [Site::Inst(BlockId(0), 0), Site::Term(BlockId(0))] {
        provenance.insert(site, vec![ir_core::provenance::SourceInst { address: ENTRY.into(), bytes: vec![0x90].into() }].into());
    }
    let load = |at| body.get(&at).map(|function| IrUnit { provenance: Some(&provenance), ..IrUnit::standalone(function, &FLAT) });
    let mut m = IrEvalMachine::new(contract(), load, initial(ENTRY)).expect("loop");
    let id = m.install(ProbeSpec { trigger: Trigger::Exec(ENTRY), projections: vec![Projection::Count], mode: ProbeMode::Break }).expect("execution breakpoint");
    for expected_steps in [0, 2, 2] {
        let stop = m.run(RunUntil::Trigger(id)).expect("break on instruction entry");
        assert_eq!((stop.reason, stop.steps), (StopReason::ProbeHit(id), expected_steps));
    }
}

#[test]
fn queued_event_budget_stops_repeat_captures_and_recovers_after_drain() {
    let body = program(vec![], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, ENTRY.addr) });
    let mut seed = initial(ENTRY);
    let len = ir_protocol::MAX_MEM_SLICE_BYTES;
    seed.mem.insert(DATA, vec![7; len as usize], true).expect("capture backing");
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), seed).expect("replay").with_fuel(512);
    let spec = |len| ProbeSpec { trigger: Trigger::Exec(ENTRY), projections: vec![Projection::MemSlice { base: RDI, offset: 0, len }], mode: ProbeMode::Stream };
    assert!(matches!(m.install(spec(len + 1)), Err(RuntimeError::InvalidProbe)));
    m.install(spec(len)).expect("bounded capture");
    assert!(matches!(m.run(RunUntil::Exit), Err(RuntimeError::EventQueueFull)));
    assert!(matches!(m.run(RunUntil::Exit), Err(RuntimeError::EventQueueFull)));
    let events = m.drain_events().expect("retain queued observations");
    for pair in events.chunks(2) {
        assert!(matches!(pair, [RuntimeEvent { epoch: a, payload: EventPayload::Hit { .. }, .. },
            RuntimeEvent { epoch: b, payload: EventPayload::Snapshot { .. }, .. }] if a == b));
    }
    let used = events.iter().map(RuntimeEvent::retained_bytes).sum::<usize>();
    assert!(used <= MAX_QUEUED_EVENT_BYTES && used + events[0].retained_bytes() + events[1].retained_bytes() > MAX_QUEUED_EVENT_BYTES);
    assert_eq!(m.run(RunUntil::Steps(2)).expect("execution resumes after drain").reason, StopReason::StepLimit);
    assert!(m.drain_events().expect("resumed captures").iter().any(|e| matches!(e.payload, EventPayload::Snapshot { .. })));
}

#[test]
fn diff_distinguishes_external_arm_and_thumb_returns_with_the_same_address() {
    let c = ImageContract { target: MachineTarget::GBA, ..contract() };
    let addr = 0x600;
    let body = program(vec![], Term::IndirectJump { context: n(Width::B32, 1), target: n(Width::B32, addr) });
    let seed = sparse(ENTRY, [(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, addr | 1))]);
    let goal = ReturnGoal::Register { reg: arch_common::registers::gba::LR, encoding: TokenEncoding::ReturnToken };
    let mut live = IrEvalMachine::new(c.clone(), (&body, &*FLAT), seed).expect("Thumb return");
    let report = diff_exec(&mut live, |s| Ok(ReturnReport(IrEvalMachine::new(c.clone(), (&body, &*FLAT), s)?, Some(TargetAddr::External { context: 0, addr }))), goal, &DiffConfig::default()).expect("wrong mode");
    assert_eq!(report, DifferentialReport::StoppedAtBoundary { side: DiffSide::Ir, kind: BoundaryKind::Fault(FaultKind::ReturnAddressMismatch) });
}

#[test]
fn diff_checks_native_stack_pointer_even_when_not_explicitly_requested() {
    let c = contract();
    let a = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[0xc3]))]);
    let b = BTreeMap::from([(ENTRY, lift(&c, ENTRY, &[0xc2, 8, 0]))]);
    let mut live = IrEvalMachine::new(c.clone(), (&a, &*FLAT), initial(ENTRY)).expect("live");
    let report = diff_exec(&mut live, |s| IrEvalMachine::new(c.clone(), (&b, &*FLAT), s), RETURN, &DiffConfig::default()).expect("caller pop mismatch");
    assert_eq!(report, DifferentialReport::Mismatch { chase_ends: vec![], reg_diffs: vec![crate::engines::RegDiff { reg: SP, live: Bits::from_u64(Width::B64, STACK + 8), ir: Bits::from_u64(Width::B64, STACK + 16) }], mem_diffs: vec![] });
    let mut live = IrEvalMachine::new(c.clone(), (&a, &*FLAT), initial(ENTRY)).expect("live");
    let report = diff_exec(&mut live, |s| IrEvalMachine::new(c, (&a, &*FLAT), s), RETURN, &DiffConfig::default()).expect("equal stack return");
    assert!(matches!(report, DifferentialReport::ExactMatch { checked_regs, checked_spans, .. } if checked_regs == [SP] && checked_spans == [AddrSpan { start: STACK, len: 8 }]));
}

#[test]
fn branch_failure_drains_observations_and_releases_the_checkpoint() {
    let first = program(vec![write_inst(DATA, n(Width::B64, 10))], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, ENTRY.addr + 1) });
    let invalid = Function { name: "untyped".into(), params: vec![], returns: vec![], blocks: vec![] };
    let mut body = first;
    body.insert(Coord { addr: ENTRY.addr + 1, ..ENTRY }, invalid);
    let mut m = IrEvalMachine::new(contract(), (&body, &*FLAT), initial(ENTRY)).expect("machine");
    m.install(watch()).expect("write observer");
    let result = find_branch_divergence(&mut m, &StateDelta::default(), &StateDelta::default(), RunUntil::Exit);
    assert!(matches!(result, Err(RuntimeError::InvalidProgram(..))));
    assert!(m.drain_events().expect("no residual branch events").is_empty());
    assert!(matches!(m.restore(CheckpointId(1)), Err(RuntimeError::UnknownCheckpoint(CheckpointId(1)))));
}

#[test]
fn branch_cleanup_failure_is_reported_and_failed_restore_releases_the_checkpoint() {
    let bad = BTreeMap::from([(ENTRY, Function { name: "untyped".into(), params: vec![], returns: vec![], blocks: vec![] })]);
    let seed = PartialState { epoch: Epoch(u64::MAX - 1), ..initial(ENTRY) };
    let mut m = IrEvalMachine::new(contract(), (&bad, &*FLAT), seed).expect("high epoch")
        .with_checkpoint_budget(CheckpointBudget { max_checkpoints: 1, max_total_bytes: usize::MAX });
    let result = find_branch_divergence(&mut m, &StateDelta::default(), &StateDelta::default(), RunUntil::Exit);
    assert!(matches!(result, Err(RuntimeError::EpochExhausted)), "restore failure must take precedence over invalid IR");
    let id = m.checkpoint().expect("failed restore released the only checkpoint slot");
    m.release_checkpoint(id).expect("release replacement checkpoint");
}

#[test]
fn branch_panic_restores_and_releases_the_checkpoint_and_drains_observations() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let next = ENTRY.addr + 1;
    let body = program(vec![write_inst(DATA, n(Width::B64, 10))], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, next) });
    let load = |at: Coord| {
        assert!(at.addr != next, "branch execution panicked");
        body.get(&at).map(|f| IrUnit::standalone(f, &FLAT))
    };
    let mut m = IrEvalMachine::new(contract(), load, initial(ENTRY)).expect("machine")
        .with_checkpoint_budget(CheckpointBudget { max_checkpoints: 1, max_total_bytes: usize::MAX });
    m.install(watch()).expect("write observer");
    let delta = StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, 12))].into(), ..StateDelta::default() };
    let panic = catch_unwind(AssertUnwindSafe(|| find_branch_divergence(&mut m, &delta, &delta, RunUntil::Exit)))
        .expect_err("branch panic propagates");
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"branch execution panicked"));
    let state = m.snapshot(&StateQuery { regs: vec![RAX], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] }).expect("restored state");
    assert_eq!(state.regs[&RAX].low_u64(), 9);
    assert_eq!(state.mem.read_exact(DATA, 8), Ok(vec![0x44; 8]));
    assert!(m.drain_events().expect("no residual branch events").is_empty());
    let id = m.checkpoint().expect("unwind released the only checkpoint slot");
    m.release_checkpoint(id).expect("release replacement checkpoint");
}

struct ReturnReport<M>(M, Option<TargetAddr>);
impl<M: ObservableMachine> ObservableMachine for ReturnReport<M> {
    fn contract(&self) -> &ImageContract { self.0.contract() }
    fn snapshot(&mut self, q: &StateQuery) -> Result<PartialState, RuntimeError> { self.0.snapshot(q) }
    fn install(&mut self, p: ProbeSpec) -> Result<ProbeId, RuntimeError> { self.0.install(p) }
    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> { self.0.remove(id) }
    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        let mut stop = self.0.run(until)?;
        if let Some(target) = self.1 { stop.reason = StopReason::Returned(target); }
        Ok(stop)
    }
    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { self.0.drain_events() }
}

#[test]
fn diff_checks_the_reported_return_target_on_each_side_not_just_stop_coord() {
    let c = contract();
    let body = program(vec![], Term::Return(vec![]));
    let expected = Coord { addr: ENTRY.addr + 1, ..ENTRY };
    for side in [DiffSide::Live, DiffSide::Ir] {
        let wrong = TargetAddr::Module(Coord { addr: ENTRY.addr + 2, ..ENTRY });
        let mut live = ReturnReport(IrEvalMachine::new(c.clone(), (&body, &*FLAT), initial(ENTRY)).expect("live"), (side == DiffSide::Live).then_some(wrong));
        let report = diff_exec(&mut live, |s| Ok(ReturnReport(IrEvalMachine::new(c.clone(), (&body, &*FLAT), s)?, (side == DiffSide::Ir).then_some(wrong))), ReturnGoal::Address(expected), &DiffConfig::default()).expect("wrong reported target");
        assert_eq!(report, DifferentialReport::StoppedAtBoundary { side, kind: BoundaryKind::Fault(FaultKind::ReturnAddressMismatch) });
    }
}

#[test]
fn control_does_not_choose_addressing_or_mmio() {
    for lifted in [false, true] {
        for addressing in [Addressing::Flat, Addressing::GbaPhysical] {
            for io in [IoPolicy::Ordinary, IoPolicy::ExternalBoundary] {
                for base in [0x0200_0000, 0x0400_0000] {
                    for offset in [0, 1] {
                        for kind in [MemoryOp::Read, MemoryOp::Write] {
                            bus_case(lifted, addressing, io, base, offset, kind);
                        }
                    }
                }
            }
        }
    }
}

fn bus_case(lifted: bool, addressing: Addressing, io: IoPolicy, base: u64, offset: u64, kind: MemoryOp) {
    let image = ImageContract { target: MachineTarget::GBA, ..contract() };
    let observation = policy(addressing, io);
    let physical = addressing == Addressing::GbaPhysical;
    let access = Access { width: Width::B32, endian: if physical { Endian::Little } else { Endian::Big }, align: 1 };
    let addr = n(Width::B32, base + offset);
    let (insts, watch) = match kind {
        MemoryOp::Read => (vec![
            Inst { op: Op::ReadMem(access), results: vec![Binding { id: ValueId(0), width: Width::B32 }], args: vec![addr] },
            Inst { op: Op::WriteReg(RegId(0), Width::B32), results: vec![], args: vec![Operand::Value(ValueId(0))] },
        ], AccessKind::Read),
        MemoryOp::Write => (vec![Inst { op: Op::WriteMem(access), results: vec![], args: vec![addr, n(Width::B32, 0x1122_3344)] }], AccessKind::Write),
    };
    let body = program(insts, Term::Return(vec![])).remove(&ENTRY).expect("body");
    let unit = Lifted::new(body, Default::default(), 4);
    let loader = |at| (at == ENTRY).then(|| if lifted { IrUnit::lifted(&unit, &observation) }
        else { IrUnit::standalone(&unit.function, &observation) });
    let mut seed = sparse(ENTRY, [(RegId(0), Bits::from_u64(Width::B32, 0))]);
    let mut bytes = vec![1, 2, 3, 4, 5];
    seed.mem.insert(base, bytes.clone(), true).expect("RAM");
    let mut machine = IrEvalMachine::new(image, loader, seed).expect("machine");
    let span = AddrSpan { start: base, len: 5 };
    machine.install(ProbeSpec { trigger: Trigger::MemAccess { span, access: watch },
        projections: vec![Projection::Count], mode: ProbeMode::Stream }).expect("watch");
    let stop = machine.run(RunUntil::Exit).expect("execute");
    let events = machine.drain_events().expect("observations");
    let mut accesses = events.iter().filter_map(|event| match event.payload {
        EventPayload::MemAccess { addr, width, kind, .. } => Some((addr, width, kind)),
        EventPayload::Hit { .. }
        | EventPayload::RegCapture { .. }
        | EventPayload::Transfer { .. }
        | EventPayload::WatchHit { .. }
        | EventPayload::CallSample { .. }
        | EventPayload::VptrSample { .. }
        | EventPayload::Snapshot { .. }
        | EventPayload::Stop { .. }
        | EventPayload::ProjectionOmitted { .. }
        | EventPayload::ObjectMapped { .. } => None,
    });
    let state = machine.snapshot(&StateQuery { regs: vec![RegId(0)], mem_spans: vec![MemSpanQuery::Absolute(span)] }).expect("snapshot");
    if base == 0x0400_0000 && io == IoPolicy::ExternalBoundary {
        assert_eq!(stop.reason, StopReason::ExternalBoundary(Boundary::HostOp(ENTRY)));
        assert_eq!(accesses.next(), None);
        assert_eq!(state.regs[&RegId(0)].low_u64(), 0);
    } else {
        assert_eq!(stop.reason, StopReason::Exited(0));
        let at = if physical { 0 } else { offset as usize };
        assert_eq!(accesses.next(), Some((base + at as u64, 4, kind)));
        assert_eq!(accesses.next(), None);
        if kind == MemoryOp::Read {
            // The GBA bus returns the physical word. ARM rotation, when
            // requested by an instruction, is an explicit lifted IR operation.
            let expected = if physical { 0x0403_0201 } else if offset == 0 { 0x0102_0304 } else { 0x0203_0405 };
            assert_eq!(state.regs[&RegId(0)].low_u64(), expected);
        } else {
            bytes[at..at + 4].copy_from_slice(if physical { &[0x44, 0x33, 0x22, 0x11] } else { &[0x11, 0x22, 0x33, 0x44] });
        }
    }
    assert_eq!(state.mem.read_exact(base, 5), Ok(bytes));
}

#[test]
fn checkpoint_restores_logical_validity_without_exposing_or_aliasing_the_carrier() {
    use ir_core::observation::{StatusBinding, StatusSlot};
    let reg = arch_common::registers::x86::ZF;
    let slot = StatusSlot::new(0).expect("slot");
    let layout = ReplayLayout::new([StatusBinding::new(slot, reg)], []).expect("layout");
    let observation = ObservationContract::replay(ExecutionPolicy::new(MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::PlainRam), layout).expect("replay");
    let function = ir_core::text::parse("fn @flags() -> () {
        entry:
            invalidate[0]
            write_status[0] 1:bv1, 1:bv1
            require_valid[0]
            ret
    }").expect("flags");
    let program = BTreeMap::from([(ENTRY, function)]);
    let mut machine = IrEvalMachine::new(contract(), (&program, &observation), sparse(ENTRY,
        [(reg, Bits::from_u64(Width::B1, 0))])).expect("machine");
    let query = StateQuery { regs: vec![reg], mem_spans: vec![] };
    machine.run(RunUntil::Steps(1)).expect("invalidate");
    let before = machine.checkpoint().expect("checkpoint");
    for _ in 0..2 {
        assert!(!machine.observations().valid(slot));
        assert!(matches!(machine.snapshot(&query), Err(RuntimeError::MissingRegister(r)) if r == reg));
        machine.run(RunUntil::Steps(1)).expect("publish");
        assert!(machine.observations().valid(slot));
        assert_eq!(machine.snapshot(&query).expect("valid").regs[&reg].low_u64(), 1);
        machine.restore(before).expect("restore");
    }
}

#[test]
fn total_read_contract_is_rejected_on_partial_host() {
    let total = ObservationContract::canonical(MemoryContract::PreciseFaults, HostBus::GenericBus);
    let body = program(vec![], Term::Return(vec![]));
    let mut machine = IrEvalMachine::new(contract(), (&body, &total), sparse(ENTRY, [])).expect("machine");
    assert!(matches!(
        machine.run(RunUntil::Exit),
        Err(RuntimeError::InvalidProgram(_, ref msg)) if msg.contains("total-read")
    ));
}

#[test]
fn apply_redirect_clears_suspended_ir_and_native_callers() {
    let callee_pc = Coord { context: 0, addr: ENTRY.addr + 0x20 };
    let redirect_pc = Coord { context: 0, addr: ENTRY.addr + 0x40 };
    let caller = Function {
        name: "caller".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Call {
                    context: n(Width::B32, 0),
                    target: n(Width::B64, callee_pc.addr),
                    continuation: Edge { block: BlockId(1), args: vec![] },
                },
            },
            Block {
                params: vec![],
                insts: vec![write_inst(DATA, n(Width::B64, 0xdead))],
                term: Term::Return(vec![]),
            },
        ],
    };
    let callee = Function {
        name: "callee".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA, n(Width::B64, 1))],
            term: Term::Return(vec![]),
        }],
    };
    let redirected = Function {
        name: "redirected".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA, n(Width::B64, 0x42))],
            term: Term::Return(vec![]),
        }],
    };
    let map = BTreeMap::from([(ENTRY, caller), (callee_pc, callee), (redirect_pc, redirected)]);
    let mut m = IrEvalMachine::new(contract(), (&map, &*FLAT), initial(ENTRY)).expect("machine");
    // Step into callee, suspending caller on the unified Caller stack.
    assert_eq!(m.run(RunUntil::Steps(1)).expect("call").reason, StopReason::StepLimit);
    assert_eq!(m.state.callers.len(), 1);
    let delta = StateDelta {
        regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, redirect_pc.addr))].into(),
        ..StateDelta::default()
    };
    m.apply(&delta).expect("redirect mid-call");
    assert!(m.state.callers.is_empty(), "redirect must discard suspended callers");
    assert_eq!(m.run(RunUntil::Exit).expect("run redirected").reason, StopReason::Exited(0));
    let snap = m.snapshot(&StateQuery { mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })], ..Default::default() }).expect("snap");
    assert_eq!(snap.mem.read_exact(DATA, 8), Ok(0x42u64.to_le_bytes().to_vec()));
}

#[test]
fn observation_boundary_metamorphic_equivalence() {
    // Compare architectural state & memory across repeated single-stepping vs full run,
    // call suspension, checkpoint restoration, fault-before-commit, missing registers,
    // and GBA delayed/mode transfers (never comparing raw fuel counts).
    let callee_pc = Coord { context: 0, addr: ENTRY.addr + 0x20 };
    let caller = Function {
        name: "caller".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Call {
                    context: n(Width::B32, 0),
                    target: n(Width::B64, callee_pc.addr),
                    continuation: Edge { block: BlockId(1), args: vec![] },
                },
            },
            Block {
                params: vec![],
                insts: vec![write_inst(DATA, n(Width::B64, 0x99))],
                term: Term::Return(vec![]),
            },
        ],
    };
    let callee = Function {
        name: "callee".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA + 8, n(Width::B64, 0x11))],
            term: Term::Return(vec![]),
        }],
    };
    let map = BTreeMap::from([(ENTRY, caller), (callee_pc, callee)]);
    let mut seed = initial(ENTRY);
    seed.mem.insert(DATA + 8, vec![0x55; 8], true).expect("callee cell");
    let query = StateQuery {
        regs: vec![RAX, SP],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 16 })],
    };
    let mut whole = IrEvalMachine::new(contract(), (&map, &*FLAT), seed.clone()).expect("whole");
    let whole_stop = whole.run(RunUntil::Exit).expect("whole run");
    let whole_snap = whole.snapshot(&query).expect("whole snap");
    assert_eq!(whole_snap.mem.read_exact(DATA, 8), Ok(0x99u64.to_le_bytes().to_vec()));
    assert_eq!(whole_snap.mem.read_exact(DATA + 8, 8), Ok(0x11u64.to_le_bytes().to_vec()));

    let mut stepped = IrEvalMachine::new(contract(), (&map, &*FLAT), seed).expect("stepped");
    let mut saved = None;
    let stepped_stop = loop {
        let stop = stepped.run(RunUntil::Steps(1)).expect("step");
        if saved.is_none() && stepped.state.callers.len() == 1 {
            saved = Some(stepped.checkpoint().expect("mid-call checkpoint"));
        }
        if stop.reason != StopReason::StepLimit {
            break stop;
        }
    };
    let stepped_snap = stepped.snapshot(&query).expect("stepped snap");
    assert_eq!(whole_stop.reason, stepped_stop.reason);
    assert_eq!(whole_snap.regs, stepped_snap.regs);
    assert_eq!(stepped_snap.mem.read_exact(DATA, 16), whole_snap.mem.read_exact(DATA, 16));

    // Restore mid-call checkpoint and finish — architectural result must match.
    stepped.restore(saved.expect("checkpoint")).expect("restore");
    assert_eq!(stepped.run(RunUntil::Exit).expect("replay from checkpoint").reason, whole_stop.reason);
    let restored_snap = stepped.snapshot(&query).expect("restored snap");
    assert_eq!(whole_snap.regs, restored_snap.regs);
    assert_eq!(restored_snap.mem.read_exact(DATA, 16), whole_snap.mem.read_exact(DATA, 16));

    // Fault-before-commit & missing register: write after missing-reg read must never commit.
    let bad = Binding { id: ValueId(0), width: Width::B64 };
    let fault_prog = program(
        vec![
            Inst { op: Op::ReadReg(RegId(1), Width::B64), results: vec![bad], args: vec![] },
            write_inst(DATA, Operand::Value(bad.id)),
        ],
        Term::Return(vec![]),
    );
    let mut fm_full = IrEvalMachine::new(contract(), (&fault_prog, &*FLAT), initial(ENTRY)).expect("fault full");
    let mut fm_step = IrEvalMachine::new(contract(), (&fault_prog, &*FLAT), initial(ENTRY)).expect("fault step");
    assert_eq!(fm_full.run(RunUntil::Exit).expect("full fault").reason, StopReason::Fault(FaultKind::MissingRegister(RegId(1))));
    assert_eq!(fm_step.run(RunUntil::Steps(1)).expect("step fault").reason, StopReason::Fault(FaultKind::MissingRegister(RegId(1))));
    assert_eq!(fm_full.snapshot(&StateQuery { mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })], ..Default::default() }).expect("full mem").mem.read_exact(DATA, 8), Ok(vec![0x44; 8]));
    assert_eq!(fm_step.snapshot(&StateQuery { mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })], ..Default::default() }).expect("step mem").mem.read_exact(DATA, 8), Ok(vec![0x44; 8]));

    // Delayed transfer (MIPS delay slot): single-stepped vs full run agree on final architectural state.
    let mips = ImageContract { target: MachineTarget::MIPS_O32, ..contract() };
    let base = Coord { context: 0, addr: 0x100 };
    let lift_mips = |addr, words: &[u32]| {
        let mut bytes = Vec::with_capacity(words.len() * 4);
        for w in words { bytes.extend_from_slice(&w.to_be_bytes()); }
        lifter(mips.target).lift(Window { address: Coord { context: 0, addr }.into(), bytes: &bytes }).expect("mips lift")
    };
    // b +8 (offset 1 from delay slot), addiu $v0, $zero, 7 in delay slot
    let branch = lift_mips(base.addr, &[0x1000_0001, 0x2402_0007]);
    let dest = Coord { context: 0, addr: base.addr + 8 };
    let ret_word = lift_mips(dest.addr, &[0x03e0_0008, 0x0000_0000]); // jr $ra; nop
    let combined = BTreeMap::from([(base, branch), (dest, ret_word)]);
    let r2 = RegId(2);
    let ra = RegId(31);
    let mips_seed = sparse(base, [(r2, Bits::from_u64(Width::B64, 0)), (ra, Bits::from_u64(Width::B64, 0x400))]);
    let mips_query = StateQuery { regs: vec![r2, arch_common::registers::mips::PC], mem_spans: vec![] };
    let mut mw = IrEvalMachine::new(mips.clone(), (&combined, &*FLAT), mips_seed.clone()).expect("mips whole");
    let mut ms = IrEvalMachine::new(mips, (&combined, &*FLAT), mips_seed).expect("mips step");
    let mw_stop = mw.run(RunUntil::Exit).expect("mips full");
    let ms_stop = loop {
        let stop = ms.run(RunUntil::Steps(1)).expect("mips tick");
        if stop.reason != StopReason::StepLimit { break stop; }
    };
    let mw_snap = mw.snapshot(&mips_query).expect("mw");
    let ms_snap = ms.snapshot(&mips_query).expect("ms");
    assert_eq!(mw_stop.reason, ms_stop.reason);
    assert_eq!(mw_snap.regs[&r2].low_u64(), 7, "delay slot addiu $v0, $zero, 7 must execute");
    assert_eq!(mw_snap.regs[&arch_common::registers::mips::PC].low_u64(), 0x400);
    assert_eq!(mw_snap.regs, ms_snap.regs);
}

#[test]
fn apply_redirect_clears_mixed_native_and_ir_stack_and_checkpoint_restores_both() {
    // Lifted x86 `call +0x10` (Caller::Native) -> standalone IR callee (Caller::Ir) -> leaf -> redirect!
    let native_entry = ENTRY;
    let ir_callee = Coord { context: 0, addr: ENTRY.addr + 0x15 };
    let leaf = Coord { context: 0, addr: ENTRY.addr + 0x40 };
    let redirect = Coord { context: 0, addr: ENTRY.addr + 0x60 };
    let call_bytes = [0xe8, 0x10, 0x00, 0x00, 0x00]; // call rel32 -> ENTRY + 0x15
    let native_lift = lifter(MachineTarget::X86_SYSV)
        .lift(Window { address: native_entry.into(), bytes: &call_bytes })
        .expect("lifted x86 call");
    let native_resume = Coord { context: 0, addr: ENTRY.addr + 5 };
    let ir_body = Function {
        name: "ir_callee".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Call {
                    context: n(Width::B32, 0),
                    target: n(Width::B64, leaf.addr),
                    continuation: Edge { block: BlockId(1), args: vec![] },
                },
            },
            Block {
                params: vec![],
                insts: vec![write_inst(DATA, n(Width::B64, 0xbeef))],
                term: Term::Return(vec![]),
            },
        ],
    };
    let leaf_body = Function {
        name: "leaf".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA + 8, n(Width::B64, 0x22))],
            term: Term::Return(vec![]),
        }],
    };
    let resume_body = Function {
        name: "resume".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA, n(Width::B64, 0xface))],
            term: Term::Return(vec![]),
        }],
    };
    let redirect_body = Function {
        name: "redirect".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![write_inst(DATA, n(Width::B64, 0x77))],
            term: Term::Return(vec![]),
        }],
    };
    let loader = |at: Coord| -> Option<IrUnit<'_>> {
        if at == native_entry { return Some(IrUnit::lifted(&native_lift, &FLAT)); }
        if at == ir_callee { return Some(IrUnit::standalone(&ir_body, &FLAT)); }
        if at == leaf { return Some(IrUnit::standalone(&leaf_body, &FLAT)); }
        if at == native_resume { return Some(IrUnit::standalone(&resume_body, &FLAT)); }
        if at == redirect { return Some(IrUnit::standalone(&redirect_body, &FLAT)); }
        None
    };
    let mut seed = initial(native_entry);
    seed.mem.insert(DATA + 8, vec![0; 8], true).expect("leaf cell");
    let mut m = IrEvalMachine::new(contract(), loader, seed).expect("machine");
    // Advance until both Caller::Native and Caller::Ir are suspended on the unified stack.
    for _ in 0..64 {
        if m.state.callers.len() == 2 { break; }
        let stop = m.run(RunUntil::Steps(1)).expect("step");
        assert_eq!(stop.reason, StopReason::StepLimit, "unexpected stop at callers={}: {stop:?}", m.state.callers.len());
    }
    assert_eq!(m.state.callers.len(), 2);
    assert!(matches!(m.state.callers[0], Caller::Native { .. }));
    assert!(matches!(m.state.callers[1], Caller::Ir(_)));
    let cp = m.checkpoint().expect("mixed-stack checkpoint");
    m.apply(&StateDelta {
        regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, redirect.addr))].into(),
        ..StateDelta::default()
    }).expect("redirect mixed stack");
    assert!(m.state.callers.is_empty());
    assert_eq!(m.run(RunUntil::Exit).expect("run redirect").reason, StopReason::Exited(0));
    let mem_q = StateQuery { mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 16 })], ..Default::default() };
    assert_eq!(m.snapshot(&mem_q).expect("redirected mem").mem.read_exact(DATA, 8), Ok(0x77u64.to_le_bytes().to_vec()));

    // Restoring the checkpoint reinstates both suspended callers and executes leaf -> ir_callee -> native_resume.
    m.restore(cp).expect("restore mixed stack");
    assert_eq!(m.state.callers.len(), 2);
    let stop = m.run(RunUntil::Exit).expect("run restored mixed stack");
    assert_eq!(stop.reason, StopReason::Exited(0));
    let restored_mem = m.snapshot(&mem_q).expect("restored mem");
    assert_eq!(restored_mem.mem.read_exact(DATA + 8, 8), Ok(0x22u64.to_le_bytes().to_vec()));
    assert_eq!(restored_mem.mem.read_exact(DATA, 8), Ok(0xfaceu64.to_le_bytes().to_vec()));
}

#[test]
fn apply_rejects_stale_entry_and_redirect_units_and_checkpoints_modified_spans() {
    let entry = ENTRY;
    let target = Coord { context: 0, addr: ENTRY.addr + 0x20 };
    let prov_for = |coord: Coord, bytes: &[u8]| -> Provenance {
        let mut map = Provenance::new();
        map.insert(Site::Term(BlockId(0)), vec![ir_core::provenance::SourceInst { address: coord.into(), bytes: bytes.to_vec().into() }].into());
        map
    };
    let entry_fn = Function {
        name: "entry".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block { params: vec![], insts: vec![], term: Term::Return(vec![]) }],
    };
    let target_fn = Function {
        name: "target".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block { params: vec![], insts: vec![], term: Term::Return(vec![]) }],
    };
    let entry_prov = prov_for(entry, &[0x90, 0xc3]);
    let target_prov = prov_for(target, &[0xc3]);
    let loader = |at: Coord| -> Option<IrUnit<'_>> {
        if at == entry {
            return Some(IrUnit { provenance: Some(&entry_prov), ..IrUnit::standalone(&entry_fn, &FLAT) });
        }
        if at == target {
            return Some(IrUnit { provenance: Some(&target_prov), ..IrUnit::standalone(&target_fn, &FLAT) });
        }
        None
    };

    let mut seed = initial(entry);
    seed.mem.insert(entry.addr, vec![0; 0x40], true).expect("writable captured code");
    let mut m = IrEvalMachine::new(contract(), loader, seed).expect("machine");
    let clean_cp = m.checkpoint().expect("clean checkpoint");

    // 1. Mutating entry bytes before first execution must prevent loading stale entry IR.
    m.apply(&StateDelta {
        mem: vec![(entry.addr, vec![0xeb, 0xfe])],
        ..StateDelta::default()
    }).expect("write before load");
    assert!(matches!(m.run(RunUntil::Exit), Err(RuntimeError::ReadOnlyMemory(_))));

    // 2. Restoring the clean checkpoint clears modified_spans and allows execution again.
    m.restore(clean_cp).expect("restore clean");

    // 3. Combined redirect + write overlapping the destination unit must fail atomically.
    let err = m.apply(&StateDelta {
        regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, target.addr))].into(),
        mem: vec![(target.addr, vec![0xcc])],
        ..StateDelta::default()
    }).expect_err("redirect+write rejected");
    assert!(matches!(err, RuntimeError::ReadOnlyMemory(_)), "{err:?}");
    let snap = m.snapshot(&StateQuery { regs: vec![arch_common::registers::x86::RIP], ..Default::default() }).expect("snap");
    assert_eq!(snap.regs[&arch_common::registers::x86::RIP].low_u64(), entry.addr);

    // 4. Writing destination first, checkpointing, then redirecting must remain rejected after restore.
    m.apply(&StateDelta {
        mem: vec![(target.addr, vec![0xcc])],
        ..StateDelta::default()
    }).expect("write target");
    let tainted_cp = m.checkpoint().expect("tainted cp");
    m.restore(clean_cp).expect("restore clean again");
    m.restore(tainted_cp).expect("restore tainted");
    let redir_err = m.apply(&StateDelta {
        regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, target.addr))].into(),
        ..StateDelta::default()
    }).expect_err("redirect to tainted unit rejected");
    assert!(matches!(redir_err, RuntimeError::ReadOnlyMemory(_)), "{redir_err:?}");
}
