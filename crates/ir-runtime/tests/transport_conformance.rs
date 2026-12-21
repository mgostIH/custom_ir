//! End-to-end transport exercises requiring an actual IR evaluator.
use std::{collections::BTreeMap, io::{self, Cursor, Read, Write}, sync::mpsc, thread};

use ir_core::ast::{Access, Bits, Block, Endian, Function, Inst, Op, Operand, RegId, Term, Width};
use ir_protocol::{AccessKind, AddrSpan, Capability, CheckpointBudget, CheckpointId, Coord, Epoch, EventPayload, ImageContract, ImageDigest, MAX_SNAPSHOT_BYTES, MachineTarget, MemSpanQuery, MemoryMap, MutableMachine, ObservableMachine, PartialState, Placement, ProbeId, ProbeMode, ProbeSpec, Projection, ProtocolError, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, Trigger};
use ir_protocol::transport::{CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, ServerLimits, TransportMachine, protocol::{Message, read_message, write_message}, serve, serve_mutable, serve_observable, serve_reversible};
use ir_runtime::{IrEvalMachine, engines::{Comparison, find_branch_divergence}};

const ARCH: MachineTarget = MachineTarget::X86_SYSV;
const ENTRY: Coord = Coord { context: 0, addr: 0x100 };
const DATA: u64 = 0x200;

static FLAT: std::sync::LazyLock<ir_core::observation::ObservationContract> = std::sync::LazyLock::new(|| {
    use ir_core::observation::{Addressing, ExecutionPolicy, HostBus, IoPolicy, ObservationContract, ReadPolicy};
    ObservationContract::instruction(ExecutionPolicy::new(
        ir_core::MemoryContract::PreciseFaults, ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus,
    )).expect("fallible instruction policy")
});

fn contract() -> ImageContract {
    ImageContract { target: ARCH, sha1: ImageDigest([0x42; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![AddrSpan { start: ENTRY.addr, len: 8 }] } }
}

fn encode(message: &Message) -> Vec<u8> {
    let mut bytes = vec![];
    write_message(&mut bytes, ARCH, message).expect("encode frame");
    bytes
}

struct PipeReader { receiver: mpsc::Receiver<Vec<u8>>, chunk: Cursor<Vec<u8>> }
impl Read for PipeReader {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() { return Ok(0); }
        if self.chunk.position() == self.chunk.get_ref().len() as u64 {
            let Ok(bytes) = self.receiver.recv() else { return Ok(0); };
            self.chunk = Cursor::new(bytes);
        }
        self.chunk.read(out)
    }
}

struct PipeWriter(mpsc::Sender<Vec<u8>>);
impl Write for PipeWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.is_empty() { return Ok(0); }
        // Force short writes and fragmented reads, even inside the header.
        let n = bytes.len().min(7);
        self.0.send(bytes[..n].to_vec()).map_err(|_| io::ErrorKind::BrokenPipe)?;
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}

fn pipe() -> (PipeReader, PipeWriter) {
    let (writer, receiver) = mpsc::channel();
    (PipeReader { receiver, chunk: Cursor::new(vec![]) }, PipeWriter(writer))
}

#[test]
fn every_machine_rpc_round_trips_against_in_process_execution() {
    let fn_map = BTreeMap::from([(ENTRY, Function { name: "write".into(), params: vec![], returns: vec![], blocks: vec![Block {
        params: vec![], insts: vec![Inst { op: Op::WriteMem(Access { width: Width::B8, endian: Endian::Little, align: 1 }), results: vec![], args: vec![Operand::Imm(Bits::from_u64(Width::B64, DATA)), Operand::Imm(Bits::from_u64(Width::B8, 7))] }], term: Term::Return(vec![]),
    }] })]);
    let mut mem = MemoryMap::default();
    mem.insert(DATA, vec![1, 0], true).expect("data mapping");
    let initial = PartialState { chase_ends: vec![], location: ENTRY.into(), regs: BTreeMap::new(), mem, epoch: Epoch(0) };
    let mut server = IrEvalMachine::new(contract(), (&fn_map, &*FLAT), initial).expect("create evaluator");
    let (server_rx, client_tx) = pipe();
    let (client_rx, server_tx) = pipe();
    thread::scope(|scope| {
        let remote = scope.spawn(|| serve(server_rx, server_tx, &mut server, Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("capabilities")));
        let mut client = TransportMachine::connect(client_rx, client_tx, &contract()).expect("negotiate");
        let probe = client.install(ProbeSpec { trigger: Trigger::MemAccess { span: AddrSpan { start: DATA, len: 1 }, access: AccessKind::Write }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream }).expect("install watch");
        let checkpoint = client.checkpoint().expect("checkpoint");
        client.apply(&StateDelta { mem: vec![(DATA, vec![5])], ..StateDelta::default() }).expect("mutate old byte");
        let stop = client.run(RunUntil::Trigger(probe)).expect("run to write");
        assert_eq!(stop.reason, StopReason::ProbeHit(probe));
        let events = client.drain_events().expect("events");
        assert!(matches!(&events[0].payload, EventPayload::MemAccess { delta: Some(ir_protocol::WriteDelta { old_bytes: old, new_bytes: new }), .. } if old == &[5] && new == &[7]));
        assert!(matches!(events[1].payload, EventPayload::Stop { reason: StopReason::ProbeHit(id), .. } if id == probe));
        let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 2 })] };
        assert_eq!(client.snapshot(&query).expect("after write").mem.read_exact(DATA, 2), Ok(vec![7, 0]));
        client.restore(checkpoint).expect("restore");
        client.release_checkpoint(checkpoint).expect("release checkpoint");
        assert!(matches!(client.restore(checkpoint), Err(RuntimeError::UnknownCheckpoint(id)) if id == checkpoint));
        let before = client.snapshot(&query).expect("restored");
        assert_eq!(before.mem.read_exact(DATA, 2), Ok(vec![1, 0]));
        assert!(before.epoch > stop.epoch);
        let absent = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA + 2, len: 1 })] };
        assert!(matches!(client.snapshot(&absent), Err(RuntimeError::MissingMemorySpan(AddrSpan { len: 1, .. }))));
        client.remove(probe).expect("remove watch");
        assert!(matches!(client.run(RunUntil::Trigger(probe)), Err(RuntimeError::UnknownProbe(id)) if id == probe));
        assert_eq!(client.run(RunUntil::Exit).expect("exit").reason, StopReason::Exited(0));
        drop(client);
        remote.join().expect("server thread").expect("serve through EOF");
    });
}

struct TypedBackend<M, const MUTATE: bool, const REVERSE: bool>(M);

impl<M: ObservableMachine, const MUTATE: bool, const REVERSE: bool> ObservableMachine for TypedBackend<M, MUTATE, REVERSE> {
    fn contract(&self) -> &ImageContract { self.0.contract() }
    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> { self.0.snapshot(query) }
    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> { self.0.install(spec) }
    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> { self.0.remove(id) }
    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> { self.0.run(until) }
    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { self.0.drain_events() }
}

impl<M: MutableMachine, const REVERSE: bool> MutableMachine for TypedBackend<M, true, REVERSE> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> { self.0.apply(delta) }
}

impl<M: ReversibleMachine, const MUTATE: bool> ReversibleMachine for TypedBackend<M, MUTATE, true> {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> { self.0.checkpoint() }
    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> { self.0.restore(id) }
    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> { self.0.release_checkpoint(id) }
}

#[test]
fn server_capability_matrix_dispatches_only_supported_requests() {
    let image = contract();
    let map = BTreeMap::from([(ENTRY, Function { name: "write".into(), params: vec![], returns: vec![], blocks: vec![Block {
        params: vec![], insts: vec![Inst { op: Op::WriteMem(Access { width: Width::B8, endian: Endian::Little, align: 1 }), results: vec![], args: vec![Operand::Imm(Bits::from_u64(Width::B64, DATA)), Operand::Imm(Bits::from_u64(Width::B8, 7))] }], term: Term::Return(vec![]),
    }] })]);
    let initial = || {
        let mut mem = MemoryMap::default();
        mem.insert(DATA, vec![1], true).expect("data mapping");
        PartialState { chase_ends: vec![], location: ENTRY.into(), regs: BTreeMap::new(), mem, epoch: Epoch(0) }
    };
    let machine = || IrEvalMachine::new(image.clone(), (&map, &*FLAT), initial()).expect("machine")
        .with_checkpoint_budget(CheckpointBudget { max_checkpoints: 1, max_total_bytes: 4096 });
    let id = CheckpointId(1);
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 1 })] };
    let turns = [Message::Hello { target: ARCH, sha1: image.sha1, static_base: 0 }, Message::Checkpoint, Message::Checkpoint,
        Message::Apply(StateDelta { mem: vec![(DATA, vec![5])], ..StateDelta::default() }),
        Message::Snapshot(query.clone()), Message::Run(RunUntil::Steps(1)), Message::Snapshot(query.clone()),
        Message::Restore(id), Message::ReleaseCheckpoint(id), Message::Restore(id), Message::Snapshot(query)];
    let wire: Vec<_> = turns.iter().flat_map(encode).collect();
    let limits = ServerLimits::default();
    for (mutate, reversible) in [(false, false), (true, false), (false, true), (true, true)] {
        let bits = CAP_OBSERVE | (if mutate { CAP_MUTATE } else { 0 }) | (if reversible { CAP_REVERSIBLE } else { 0 });
        let caps = Capabilities::from_bits(bits).expect("valid caps");
        let input = wire.as_slice();
        let mut output = vec![];
        match (mutate, reversible) {
            (false, false) => serve_observable(input, &mut output, &mut TypedBackend::<_, false, false>(machine()), limits),
            (true, false) => serve_mutable(input, &mut output, &mut TypedBackend::<_, true, false>(machine()), caps),
            (false, true) => serve_reversible(input, &mut output, &mut TypedBackend::<_, false, true>(machine()), caps, limits),
            (true, true) => serve(input, &mut output, &mut TypedBackend::<_, true, true>(machine()), caps),
        }.expect("serve through EOF");
        let mut output = output.as_slice();
        let mut reply = || read_message(&mut output, ARCH).expect("decode response").expect("response frame");
        let no_checkpoint = |message| matches!(message, Message::Error(RuntimeError::UnsupportedCapability(Capability::Reversible)));
        let byte = |message| {
            let Message::SnapshotResponse(state) = message else { panic!("snapshot response"); };
            state.mem.read_exact(DATA, 1).expect("observed data")[0]
        };
        assert!(matches!(reply(), Message::HelloResponse { capabilities, .. } if capabilities == caps));
        if reversible {
            assert!(matches!(reply(), Message::CheckpointResponse(saved) if saved == id));
            assert!(matches!(reply(), Message::Error(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: 1, limit_bytes: 4096, active_checkpoints: 1, active_bytes, requested_bytes,
            }) if active_bytes > 0 && active_bytes == requested_bytes));
        } else {
            assert!(no_checkpoint(reply()));
            assert!(no_checkpoint(reply()));
        }
        if mutate {
            assert!(matches!(reply(), Message::ApplyResponse));
        } else {
            assert!(matches!(reply(), Message::Error(RuntimeError::UnsupportedCapability(Capability::Mutate))));
        }
        assert_eq!(byte(reply()), if mutate { 5 } else { 1 });
        assert!(matches!(reply(), Message::RunResponse(StopReport { steps: 1, .. })));
        assert_eq!(byte(reply()), 7);
        if reversible {
            assert!(matches!(reply(), Message::RestoreResponse));
            assert!(matches!(reply(), Message::ReleaseCheckpointResponse));
            assert!(matches!(reply(), Message::Error(RuntimeError::UnknownCheckpoint(saved)) if saved == id));
        } else {
            assert!(no_checkpoint(reply()));
            assert!(no_checkpoint(reply()));
            assert!(no_checkpoint(reply()));
        }
        assert_eq!(byte(reply()), if reversible { 1 } else { 7 });
        assert!(output.is_empty());
    }
    let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("valid caps");
    assert!(matches!(serve_reversible(&[][..], io::sink(), &mut TypedBackend::<_, false, true>(machine()), caps, limits),
        Err(RuntimeError::UnsupportedCapability(Capability::Mutate))));
    assert!(matches!(serve_mutable(&[][..], io::sink(), &mut TypedBackend::<_, true, false>(machine()), caps),
        Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
}

struct Observations<M> {
    machine: M,
    snapshot: Option<PartialState>,
    queued: Vec<RuntimeEvent>,
    observe_restore: bool,
}
impl<M: ObservableMachine> ObservableMachine for Observations<M> {
    fn contract(&self) -> &ImageContract { self.machine.contract() }
    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        if let Some(state) = self.snapshot.take() { Ok(state) } else { self.machine.snapshot(query) }
    }
    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> { self.machine.install(spec) }
    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> { self.machine.remove(id) }
    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> { self.machine.run(until) }
    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        let mut events = std::mem::take(&mut self.queued);
        events.extend(self.machine.drain_events()?);
        Ok(events)
    }
}

impl<M: MutableMachine> MutableMachine for Observations<M> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> { self.machine.apply(delta) }
}

impl<M: ReversibleMachine> ReversibleMachine for Observations<M> {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> { self.machine.checkpoint() }
    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.machine.restore(id)?;
        if self.observe_restore {
            let state = self.machine.snapshot(&StateQuery::default())?;
            self.queued.push(hit(state.epoch.0));
        }
        Ok(())
    }
    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> { self.machine.release_checkpoint(id) }
}

#[test]
fn observable_server_discards_tainted_batch_after_an_unencodable_head() {
    let image = contract();
    let map = BTreeMap::from([(ENTRY, Function { name: "entry".into(), params: vec![], returns: vec![], blocks: vec![Block { params: vec![], insts: vec![], term: Term::Return(vec![]) }] })]);
    let seed = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(0), regs: BTreeMap::new(), mem: MemoryMap::default() };
    let m = IrEvalMachine::new(image.clone(), (&map, &*FLAT), seed.clone()).expect("machine");
    let capture = |index: u64, len| {
        let mut state = seed.clone();
        state.mem.insert(DATA + index * MAX_SNAPSHOT_BYTES, vec![index as u8; len], true).expect("captured bytes");
        state
    };
    let size = MAX_SNAPSHOT_BYTES as usize;
    let malformed = RuntimeEvent { epoch: Epoch(0), probe_id: ProbeId(0), payload: EventPayload::MemAccess {
        coord: ENTRY, addr: DATA, width: 2, kind: ir_protocol::MemoryOp::Write, delta: Some(ir_protocol::WriteDelta { old_bytes: vec![1], new_bytes: vec![] }),
    } };
    let queued = std::iter::once(malformed).chain((1..=2).map(|id| RuntimeEvent { epoch: Epoch(id), probe_id: ProbeId(id), payload: EventPayload::Snapshot {
        id: id.to_string(), state: capture(id, size - 4096), note: None,
    } })).collect();
    let mut observable = Observations { machine: m, snapshot: Some(capture(0, size + 1)), queued, observe_restore: false };
    let hello = Message::Hello { target: ARCH, sha1: image.sha1, static_base: 0 };
    let turns = [hello, Message::Restore(CheckpointId(1)), Message::Run(RunUntil::Steps(2)), Message::Snapshot(StateQuery::default()),
        Message::Run(RunUntil::Steps(1)), Message::DrainEvents, Message::DrainEvents, Message::DrainEvents, Message::DrainEvents];
    let input: Vec<_> = turns.iter().flat_map(encode).collect();
    let mut output = vec![];
    serve_observable(input.as_slice(), &mut output, &mut observable, ServerLimits { max_steps: 1 }).expect("observe-only session");
    let mut output = output.as_slice();
    let mut reply = || read_message(&mut output, ARCH).expect("valid response").expect("response frame");
    assert!(matches!(reply(), Message::HelloResponse { capabilities, .. } if capabilities.bits() == CAP_OBSERVE));
    assert!(matches!(reply(), Message::Error(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    assert!(matches!(reply(), Message::Error(RuntimeError::StepBudgetExceeded { requested: 2, max_steps: 1 })));
    assert!(matches!(reply(), Message::Error(RuntimeError::FrameTooLarge(_))));
    assert!(matches!(reply(), Message::RunResponse(StopReport { steps: 1, reason: StopReason::Exited(0), .. })));
    assert!(matches!(reply(), Message::Error(RuntimeError::Protocol(ProtocolError::InvalidValue))));
    for _ in 0..3 {
        assert!(matches!(reply(), Message::DrainEventsResponse { more: false, events } if events.is_empty()));
    }
}

#[test]
fn near_budget_server_drain_round_trips_into_one_complete_client_result() {
    let image = contract();
    let map = BTreeMap::<Coord, Function>::new();
    let seed = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(0), regs: BTreeMap::new(), mem: MemoryMap::default() };
    let machine = IrEvalMachine::new(image.clone(), (&map, &*FLAT), seed.clone()).expect("machine");
    let bytes = MAX_SNAPSHOT_BYTES as usize - 4096;
    let queued = (1..=2).map(|id| {
        let mut state = seed.clone();
        let data = DATA + id * MAX_SNAPSHOT_BYTES;
        state.mem.insert(data, vec![id as u8; bytes], false).expect("snapshot data");
        RuntimeEvent { epoch: Epoch(id), probe_id: ProbeId(id), payload: EventPayload::Snapshot { id: id.to_string(), state, note: None } }
    }).collect();
    let mut observer = Observations { machine, snapshot: None, queued, observe_restore: false };
    let turns = [Message::Hello { target: ARCH, sha1: image.sha1, static_base: 0 }, Message::DrainEvents, Message::DrainEvents, Message::DrainEvents];
    let input: Vec<_> = turns.iter().flat_map(encode).collect();
    let mut output = vec![];
    serve_observable(input.as_slice(), &mut output, &mut observer, ServerLimits::default()).expect("server");
    let mut client = TransportMachine::connect(Cursor::new(output), vec![], &image).expect("client");
    let events = client.drain_events().expect("aggregate both valid pages rather than discard them");
    for (event, id) in events.iter().zip([1, 2]) {
        let EventPayload::Snapshot { state, .. } = &event.payload else { panic!("snapshot"); };
        let addr = DATA + id * MAX_SNAPSHOT_BYTES;
        assert_eq!(state.mem.read_exact(addr + bytes as u64 - 1, 1), Ok(vec![id as u8]));
    }
    assert_eq!(events.iter().map(|e| e.epoch).collect::<Vec<_>>(), [Epoch(1), Epoch(2)]);
    assert!(client.drain_events().expect("drain exhausted").is_empty());
    let (_, requests) = client.into_streams();
    let mut input = requests.as_slice();
    assert!(matches!(read_message(&mut input, ARCH).expect("hello frame"), Some(Message::Hello { .. })));
    for _ in 0..3 {
        assert!(matches!(read_message(&mut input, ARCH).expect("poll"), Some(Message::DrainEvents)));
    }
    assert!(input.is_empty());
}

fn hit(epoch: u64) -> RuntimeEvent {
    RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload: EventPayload::Hit { coord: ENTRY, regs: BTreeMap::new() } }
}

#[test]
fn remote_branch_reclaims_checkpoint_after_bad_epoch_and_excludes_rewind_events() {
    let image = contract();
    let map = BTreeMap::from([(ENTRY, Function { name: "entry".into(), params: vec![], returns: vec![], blocks: vec![Block {
        params: vec![], insts: vec![], term: Term::Return(vec![]),
    }] })]);
    let seed = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(3), regs: BTreeMap::new(), mem: MemoryMap::default() };
    let machine = IrEvalMachine::new(image.clone(), (&map, &*FLAT), seed).expect("machine")
        .with_checkpoint_budget(CheckpointBudget { max_checkpoints: 1, max_total_bytes: 4096 });
    let mut server = Observations { machine, snapshot: None, queued: vec![hit(3), hit(2)], observe_restore: true };
    let (server_rx, client_tx) = pipe();
    let (client_rx, server_tx) = pipe();
    thread::scope(|scope| {
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("capabilities");
        let remote = scope.spawn(move || serve(server_rx, server_tx, &mut server, caps));
        let mut client = TransportMachine::connect(client_rx, client_tx, &image).expect("hello");
        let delta = StateDelta::default();
        assert!(matches!(find_branch_divergence(&mut client, &delta, &delta, RunUntil::Exit),
            Err(RuntimeError::NonMonotonicEventEpoch { previous: Epoch(3), current: Epoch(2) })));
        assert_eq!(find_branch_divergence(&mut client, &delta, &delta, RunUntil::Exit).expect("checkpoint slot reclaimed"), Comparison::Equal);
        assert!(client.drain_events().expect("final restore observations discarded").is_empty());
        drop(client);
        remote.join().expect("server thread").expect("serve through EOF");
    });
}

#[path = "../../ir-mgba-adapter/tests/support/mod.rs"]
mod mgba_rom;

fn check_mgba_divergence(machine: &mut (impl MutableMachine + ReversibleMachine)) {
    use ir_mgba_adapter::{GBA_IWRAM_BASE, GBA_ROM_BASE};
    use ir_protocol::{PRIMARY_INPUT_PORT, TargetAddr};
    use ir_runtime::engines::DivergenceKind;

    let query = StateQuery {
        regs: vec![RegId(0), RegId(3), RegId(15), arch_common::registers::gba::T],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 8).expect("IWRAM span"))],
    };
    let initial = machine.snapshot(&query).expect("initial snapshot");
    assert_eq!(initial.location, TargetAddr::Module(Coord { context: 0, addr: u64::from(GBA_ROM_BASE) }));

    let (bx, watch) = mgba_rom::install_branch_probes(machine);
    let idle = StateDelta { inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 0)]), ..StateDelta::default() };
    let press_a = StateDelta { inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 1)]), ..StateDelta::default() };

    // Negative check: identical inputs => no divergence (Equal or StepLimit Inconclusive).
    let eq = find_branch_divergence(machine, &idle, &idle, RunUntil::Steps(20)).expect("same keys diverge");
    assert!(matches!(eq, Comparison::Equal | Comparison::Inconclusive(_)), "unexpected same-key result: {eq:?}");
    assert_eq!(machine.snapshot(&query).expect("restored snapshot").regs, initial.regs);

    // Positive check: idle vs A pressed => Diverged (first write delta 0x22 vs 0x11 or indirect target!).
    let div = find_branch_divergence(machine, &idle, &press_a, RunUntil::Steps(20)).expect("diff keys diverge");
    match div {
        Comparison::Diverged(d) => assert!(
            matches!(d.kind, DivergenceKind::WriteDelta | DivergenceKind::ControlTarget),
            "unexpected divergence kind: {d:?}"
        ),
        Comparison::Equal | Comparison::Inconclusive(_) => {
            panic!("expected divergence between idle and A pressed, got {div:?}")
        }
    }
    assert_eq!(machine.snapshot(&query).expect("restored snapshot").regs, initial.regs);
    assert!(machine.drain_events().expect("drain").is_empty());

    machine.remove(watch).expect("remove watch");
    machine.remove(bx).expect("remove transfer probe");
}

#[test]
fn mgba_branch_divergence_in_process_and_over_irpb() {
    use ir_mgba_adapter::{MgbaConfig, MgbaMachine, is_available};
    if !is_available() {
        eprintln!("skipping mGBA branch divergence: libmgba unavailable");
        return;
    }
    let (path, _) = mgba_rom::write_temp_rom("divergence");
    let mut cfg = MgbaConfig::new(path.clone());
    cfg.checkpoint_budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: 16 * 1024 * 1024 };
    let mut machine = MgbaMachine::open(&cfg).expect("open mGBA");
    check_mgba_divergence(&mut machine);
    let image = machine.contract().clone();
    let (server_rx, client_tx) = pipe();
    let (client_rx, server_tx) = pipe();
    thread::scope(|scope| {
        let client = scope.spawn(move || {
            let mut client = TransportMachine::connect(client_rx, client_tx, &image).expect("hello");
            check_mgba_divergence(&mut client);
        });
        let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
        serve(server_rx, server_tx, &mut machine, caps).expect("serve mGBA");
        client.join().expect("mGBA client");
    });
    drop(machine);
    std::fs::remove_dir_all(path.parent().expect("test directory")).expect("clean up ROM");
}
