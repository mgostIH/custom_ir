use super::*;
use crate::{Epoch, ImageDigest, MemoryMap, Placement, engines::{BoundaryKind, DiffConfig, DiffSide, DifferentialReport, DivergenceKind, StackWindow, diff_exec, find_branch_divergence}};
use arch_common::Window;
use ir_core::ast::{Binding, Block, BlockId, Edge, Inst, Op, ValueId};

const ENTRY: Coord = Coord { context: 0, addr: 0x80 };
const SP: RegId = arch_x86::RSP;
const RAX: RegId = RegId(0);
const RDI: RegId = RegId(7);
const RETURN: ReturnBoundary = ReturnBoundary::StackSlot { sp: SP, offset: 0, width: Width::B64, endian: Endian::Little };
const STACK: u64 = 0x7000_0000_0000;
const DATA: u64 = 0x7100_0000_0000;

fn n(width: Width, value: u64) -> Operand { Operand::Imm(Bits::from_u64(width, value)) }

fn contract() -> ImageContract {
    ImageContract { arch: Arch::X86_64, sha1: ImageDigest([5; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } }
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
    PartialState { coord, epoch: Epoch(0), regs: [(RAX, Bits::from_u64(Width::B64, 9)), (RDI, Bits::from_u64(Width::B64, DATA)), (SP, Bits::from_u64(Width::B64, STACK))].into(), mem }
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
    let lift = |rva, bytes: &[u8]| image.arch.lifter().lift(Window { address: Coord { context: 0, addr: image.placement.runtime_base + rva }.into(), bytes }).expect("native lift");
    let program = BTreeMap::from([(at(0x10), lift(0x10, &[0x48, 0x89, 0x07])), (at(0x13), lift(0x13, &[0xc3]))]);
    let mut machine = IrEvalMachine::new(image, &program, initial(at(0x10))).expect("replay");
    let id = machine.install(watch()).expect("watch data");
    let entry = machine.install(ProbeSpec { trigger: Trigger::Exec(at(0x10)), projections: vec![Projection::Regs(vec![RAX])], mode: ProbeMode::Break }).expect("break on first instruction");
    let stop = machine.run(RunUntil::Return(RETURN)).expect("entry breakpoint");
    assert_eq!((stop.reason, stop.steps), (StopReason::ProbeHit(entry), 0));
    let stop = machine.run(RunUntil::Return(RETURN)).expect("execute and return");
    let runtime_return = 0x7200_0000_0000;
    let expected = Coord { context: 0, addr: 0x5555_5555_4000 + (runtime_return - 0x5600_0000_0000) };
    assert_eq!(stop.reason, StopReason::Returned(expected));
    let state = machine.snapshot(&StateQuery { regs: vec![SP], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] }).expect("returned snapshot");
    assert_eq!(state.regs[&SP].low_u64(), STACK + 8);
    assert_eq!(state.mem.read_exact(DATA, 8), Ok(9u64.to_le_bytes().to_vec()));
    let events = machine.drain_events().expect("observations");
    assert!(events.windows(2).all(|pair| pair[0].epoch < pair[1].epoch));
    assert_eq!(events.iter().filter(|e| matches!(e.payload, EventPayload::Hit { .. })).count(), 1);
    let write = events.iter().find(|e| e.probe_id == id).expect("write event");
    assert!(matches!(&write.payload, EventPayload::MemAccess { coord, old_bytes: Some(old), new_bytes: Some(new), .. } if *coord == at(0x10) && old == &[0x44; 8] && new == &9u64.to_le_bytes()));
}

#[test]
fn checkpoints_preserve_in_flight_ssa_without_rewinding_epochs() {
    let binding = Binding { id: ValueId(0), width: Width::B64 };
    let load = Inst { op: Op::ReadReg(RAX, Width::B64), results: vec![binding], args: vec![] };
    let program = program(vec![load, write_inst(DATA, Operand::Value(binding.id))], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(contract(), &program, initial(ENTRY)).expect("machine");
    m.install(watch()).expect("watch");
    assert_eq!(m.run(RunUntil::Steps(1)).expect("capture SSA").reason, StopReason::StepLimit);
    let checkpoint = m.checkpoint().expect("checkpoint in middle of a block");
    let delta = StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, 3))].into(), mem: vec![] };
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
fn hole_is_reported_for_a_crossing_load_and_store_before_any_write() {
    let access = Access { width: Width::B64, endian: Endian::Little, align: 1 };
    let load = Inst { op: Op::ReadMem(access), results: vec![Binding { id: ValueId(0), width: Width::B64 }], args: vec![n(Width::B64, DATA)] };
    for inst in [load, write_inst(DATA, n(Width::B64, 33))] {
        let body = program(vec![inst], Term::Return(vec![]));
        let mut initial = initial(ENTRY);
        initial.mem = MemoryMap::default();
        initial.mem.insert(DATA, vec![0xab; 3], true).expect("prefix");
        initial.mem.insert(DATA + 5, vec![0xba; 3], true).expect("suffix");
        let mut m = IrEvalMachine::new(contract(), &body, initial).expect("machine");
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
    let mut m = IrEvalMachine::new(contract(), &body, initial(ENTRY)).expect("machine");
    let id = m.install(ProbeSpec { trigger: Trigger::CallBoundary(ENTRY), projections: vec![Projection::Regs(vec![RAX]), Projection::TransferTarget], mode: ProbeMode::Stream }).expect("call samples");
    assert_eq!(m.run(RunUntil::Trigger(id)).expect("stop before callee body").reason, StopReason::ProbeHit(id));
    let events = m.drain_events().expect("call events");
    assert!(matches!(&events[0].payload, EventPayload::CallSample { site: ENTRY, callee: t, regs, .. } if *t == callee && regs[&RAX] == 9));
    assert!(matches!(events[1].payload, EventPayload::Transfer { dst, kind: TransferKind::DirectCall, .. } if dst == callee));
    assert_eq!(m.run(RunUntil::Exit).expect("return to root").reason, StopReason::Exited(0));
    body.remove(&callee);
    let mut m = IrEvalMachine::new(contract(), &body, initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Exit).expect("unmapped call").reason, StopReason::ExternalBoundary(callee));
}

#[test]
fn link_boundary_matches_captured_target_and_rejects_rewritten_link() {
    let link = RegId(14);
    let dst = Coord { context: 1, addr: 0x600 };
    let body = program(vec![], Term::IndirectJump { context: n(Width::B32, 1), target: n(Width::B32, dst.addr) });
    let mut c = contract();
    c.arch = Arch::Gba;
    let mut initial = initial(ENTRY);
    initial.regs.insert(link, Bits::from_u64(Width::B32, dst.addr | 1));
    let mut m = IrEvalMachine::new(c.clone(), &body, initial.clone()).expect("link replay");
    let goal = RunUntil::Return(ReturnBoundary::LinkRegister { reg: link });
    assert_eq!(m.run(goal).expect("return").reason, StopReason::Returned(dst));
    initial.regs.insert(link, Bits::from_u64(Width::B32, 0x700));
    let mut m = IrEvalMachine::new(c, &body, initial).expect("changed link");
    assert_eq!(m.run(goal).expect("different target").reason, StopReason::ExternalBoundary(dst));
}

#[test]
fn matching_a_stack_target_without_consuming_its_token_is_not_a_return() {
    let dst = Coord { addr: 0x7200_0000_0000, ..ENTRY };
    let move_sp = Inst { op: Op::WriteReg(SP, Width::B64), results: vec![], args: vec![n(Width::B64, STACK + 8)] };
    let body = program(vec![move_sp], Term::IndirectJump { context: n(Width::B32, 0), target: n(Width::B64, dst.addr) });
    let mut m = IrEvalMachine::new(contract(), &body, initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Return(RETURN)).expect("jump").reason, StopReason::ExternalBoundary(dst));
}

#[test]
fn changing_rip_selects_a_new_unit_without_running_the_old_body() {
    let after = Coord { addr: ENTRY.addr + 16, ..ENTRY };
    let mut p = program(vec![write_inst(DATA, n(Width::B64, 1))], Term::Return(vec![]));
    p.insert(after, Function { name: "redirect".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![write_inst(DATA, n(Width::B64, 2))], term: Term::Return(vec![]) }] });
    let mut m = IrEvalMachine::new(contract(), &p, initial(ENTRY)).expect("machine");
    m.apply(&StateDelta { regs: [(arch_x86::RIP, Bits::from_u64(Width::B64, after.addr))].into(), mem: vec![] }).expect("redirect");
    assert_eq!(m.run(RunUntil::Exit).expect("redirected exit").coord, after);
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 8 })] };
    assert_eq!(m.snapshot(&query).expect("written value").mem.read_exact(DATA, 8), Ok(2u64.to_le_bytes().to_vec()));
}

#[test]
fn syscall_and_host_io_are_explicit_execution_boundaries() {
    let c = contract();
    let system = c.arch.lifter().lift(Window { address: ENTRY.into(), bytes: &[0x0f, 0x05] }).expect("syscall provenance");
    let lifts = BTreeMap::from([(ENTRY, system)]);
    let mut m = IrEvalMachine::new(c.clone(), &lifts, initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Exit).expect("syscall frontier").reason, StopReason::Fault(FaultKind::Syscall));
    let device = Inst { op: Op::DeviceRead(0, Width::B8), results: vec![Binding { id: ValueId(0), width: Width::B8 }], args: vec![] };
    let body = program(vec![device], Term::Return(vec![]));
    let mut m = IrEvalMachine::new(c, &body, initial(ENTRY)).expect("machine");
    assert_eq!(m.run(RunUntil::Exit).expect("device frontier").reason, StopReason::ExternalBoundary(ENTRY));
}

#[test]
fn branches_and_diff_detect_a_changed_write_without_losing_entry_capture() {
    let c = contract();
    let binding = Binding { id: ValueId(0), width: Width::B64 };
    let read = Inst { op: Op::ReadReg(RAX, Width::B64), results: vec![binding], args: vec![] };
    let a = program(vec![read, write_inst(DATA, Operand::Value(binding.id))], Term::Return(vec![]));
    let b = program(vec![write_inst(DATA, n(Width::B64, 11))], Term::Return(vec![]));
    let mut live = IrEvalMachine::new(c.clone(), &a, initial(ENTRY)).expect("live");
    live.install(watch()).expect("probe writes");
    let delta = |n| StateDelta { regs: [(RAX, Bits::from_u64(Width::B64, n))].into(), mem: vec![] };
    let divergence = find_branch_divergence(&mut live, &delta(1), &delta(2), RunUntil::Exit).expect("branch replay").expect("different write");
    assert_eq!((divergence.index, divergence.kind), (0, DivergenceKind::WriteDelta));
    let config = DiffConfig { final_regs: vec![RAX, RAX], mem_spans: vec![AddrSpan { start: DATA, len: 8 }], stack_window: Some(StackWindow { sp: SP, below: 8, above: 8 }), ..Default::default() };
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c.clone(), &b, state), RETURN, &config).expect("differential run");
    assert_eq!(report, DifferentialReport::Mismatch { reg_diffs: vec![], mem_diffs: vec![crate::engines::MemDiff { addr: DATA, live: vec![9], ir: vec![11] }] });
    let mut live = IrEvalMachine::new(c.clone(), &a, initial(ENTRY)).expect("live");
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c.clone(), &a, state), RETURN, &config).expect("match");
    assert!(matches!(report, DifferentialReport::ExactMatch { final_regs_checked: 1, mem_bytes_checked: 24, .. }));
    let mut live = IrEvalMachine::new(c.clone(), &a, initial(ENTRY)).expect("live");
    let config = DiffConfig { mem_spans: vec![], ..config };
    let report = diff_exec(&mut live, |state| IrEvalMachine::new(c, &a, state), RETURN, &config).expect("capture omits destination");
    assert_eq!(report, DifferentialReport::StoppedAtBoundary { side: DiffSide::Ir, kind: BoundaryKind::MissingMemorySpan(AddrSpan { start: DATA, len: 8 }) });
}
