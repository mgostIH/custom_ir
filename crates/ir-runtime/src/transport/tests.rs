use std::{collections::BTreeMap, io::{self, Cursor}, sync::mpsc, thread};

use ir_core::ast::{Access, Bits, Block, Endian, Function, Inst, Op, Operand, RegId, Term, Width};

use super::*;
use arch_common::registers::x86::RFLAGS;
use crate::{AccessKind, AddrSpan, Coord, Epoch, EventPayload, ImageDigest, IrEvalMachine, MAX_MEM_SLICE_BYTES, MAX_SNAPSHOT_BYTES, MemSpanQuery, MemoryMap, ProbeMode, Projection, StopReason, TargetAddr, Trigger};
use protocol::{HEADER_BYTES, MAGIC, MAX_EVENTS_PER_DRAIN, MAX_FRAME_BYTES, MAX_MEM_SEGMENTS, MAX_PROJECTIONS_PER_PROBE, MAX_REGS_PER_MAP, VERSION, read_message};

const ARCH: MachineTarget = MachineTarget::X86_SYSV;
const ENTRY: Coord = Coord { context: 0, addr: 0x100 };
const DATA: u64 = 0x200;

fn contract() -> ImageContract {
    ImageContract { arch: ARCH, sha1: ImageDigest([0x42; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![AddrSpan { start: ENTRY.addr, len: 8 }] } }
}

fn encode(message: &Message) -> Vec<u8> {
    let mut bytes = vec![];
    write_message(&mut bytes, ARCH, message).expect("encode frame");
    bytes
}

fn frame(tag: u8, payload: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::from(MAGIC);
    bytes.extend([VERSION, tag, 0, 0]);
    bytes.extend((payload.len() as u32).to_le_bytes());
    bytes.extend(payload);
    bytes
}

fn malformed(bytes: &[u8]) -> ProtocolError {
    let mut input = bytes;
    let Err(RuntimeError::Protocol(error)) = read_message(&mut input, ARCH) else { panic!("expected a protocol error"); };
    error
}

#[test]
fn exact_header_and_x86_register_order() {
    let regs = [RegId(0), RegId(3), RegId(1), RegId(2), RegId(6), RegId(7), RegId(5), RegId(4), RegId(8), RegId(9), RegId(10), RegId(11), RegId(12), RegId(13), RegId(14), RegId(15), RegId(16), RFLAGS];
    let message = Message::Snapshot(StateQuery { regs: regs.to_vec(), mem_spans: vec![] });
    let bytes = encode(&message);
    assert_eq!(bytes[..HEADER_BYTES], [b'I', b'R', b'P', b'B', protocol::VERSION, 2, 0, 0, 44, 0, 0, 0]);
    assert_eq!(bytes[12..16], [18, 0, 0, 0]);
    assert_eq!(bytes[16..52].as_chunks::<2>().0.iter().copied().map(u16::from_le_bytes).collect::<Vec<_>>(), (0..18).collect::<Vec<_>>());
    let Some(Message::Snapshot(query)) = read_message(&mut bytes.as_slice(), ARCH).expect("decode") else { panic!("snapshot frame"); };
    assert_eq!(query.regs, regs);
    assert_eq!(protocol::wire_register(ARCH, arch_common::registers::x86::CF), Ok(0x8011));
    assert_eq!(protocol::native_register(ARCH, 0x8000), Err(ProtocolError::InvalidValue));
}

#[test]
fn checkpoint_budget_error_preserves_full_width_wire_values() {
    let fields = [u64::MAX - 1, u64::MAX, 1 << 35, 1 << 36, 1 << 37];
    let mut payload = vec![31];
    payload.extend(fields.into_iter().flat_map(u64::to_le_bytes));
    let bytes = frame(0xff, &payload);
    let Some(message @ Message::Error(RuntimeError::CheckpointBudgetExceeded {
        limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes,
    })) = read_message(&mut bytes.as_slice(), ARCH).expect("decode 64-bit diagnostic values") else { panic!("budget error"); };
    assert_eq!([limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes], fields);
    assert_eq!(encode(&message), bytes);
}

#[test]
fn malformed_headers_and_boundaries() {
    let good = encode(&Message::Run(RunUntil::Steps(77)));
    for size in 1..good.len() { assert_eq!(malformed(&good[..size]), ProtocolError::Truncated, "length {size}"); }
    let mut input = good.clone();
    input[0] = b'X';
    assert_eq!(malformed(&input), ProtocolError::WrongMagic);
    input[0] = b'I';
    input[4] = 9;
    assert_eq!(malformed(&input), ProtocolError::WrongVersion(9));
    input[4] = protocol::VERSION;
    input[6] = 1;
    assert_eq!(malformed(&input), ProtocolError::InvalidFlags(1));
    input[6] = 0;
    input[5] = 0x70;
    assert_eq!(malformed(&input), ProtocolError::UnknownMessage(0x70));
    input[5] = 0x05;
    input[8..12].copy_from_slice(&((MAX_FRAME_BYTES as u32) + 1).to_le_bytes());
    assert_eq!(malformed(&input[..HEADER_BYTES]), ProtocolError::Oversized(MAX_FRAME_BYTES as u64 + 1));
    assert!(read_message(&mut &[][..], ARCH).expect("clean EOF").is_none());
    let mut two = good;
    two.extend(encode(&Message::Checkpoint));
    let mut input = two.as_slice();
    assert!(matches!(read_message(&mut input, ARCH).expect("first"), Some(Message::Run(RunUntil::Steps(77)))));
    assert!(matches!(read_message(&mut input, ARCH).expect("second"), Some(Message::Checkpoint)));
}

#[test]
fn malformed_body_is_strict_without_excessive_allocation() {
    assert_eq!(malformed(&frame(0x05, &[4])), ProtocolError::InvalidValue);
    assert_eq!(malformed(&frame(0x08, &[0])), ProtocolError::TrailingBytes);
    assert_eq!(malformed(&frame(0x02, &[255; 4])), ProtocolError::Oversized(u64::from(u32::MAX)));
    // Apply: two register rows with a duplicate wire ID.
    let bad_map = [2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0];
    assert_eq!(malformed(&frame(0x07, &bad_map)), ProtocolError::InvalidValue);
    let bad_bits = [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0];
    assert_eq!(malformed(&frame(0x07, &bad_bits)), ProtocolError::InvalidValue);
    let bad_string = [21, 1, 0, 0, 0, 255];
    assert_eq!(malformed(&frame(0xff, &bad_string)), ProtocolError::InvalidUtf8);
    let oversize = Message::Apply(StateDelta { mem: vec![(0, vec![0; MAX_FRAME_BYTES])], ..StateDelta::default() });
    let mut output = vec![];
    assert!(matches!(write_message(&mut output, ARCH, &oversize), Err(RuntimeError::Protocol(ProtocolError::Oversized(_)))));
    assert!(output.is_empty(), "oversized encoding must not write a partial frame");
}

#[test]
fn nested_messages_preserve_variants_and_wide_values() {
    let mut mem = MemoryMap::default();
    mem.insert(DATA, vec![0x42, 0, 0xff], false).expect("range");
    mem.insert(DATA + 3, vec![1], true).expect("distinct permissions");
    let x = Bits::from_le_bytes(Width::new(128).expect("xmm width"), &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255]);
    let state = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(20), regs: [(RegId(32), x), (RFLAGS, Bits::from_u64(Width::B64, 0x202))].into(), mem };
    let dst = Coord { addr: ENTRY.addr + 1, ..ENTRY }.into();
    let payloads = [
        EventPayload::Hit { coord: ENTRY, regs: state.regs.clone() },
        EventPayload::Transfer { src: ENTRY, dst, kind: crate::TransferKind::IndirectCall, vptr: Some(crate::ObservedVptr::Module(ENTRY.addr + 64)), vptr_offset: Some(-16), owner: Some(ENTRY) },
        EventPayload::MemAccess { coord: ENTRY, addr: DATA, width: 2, kind: crate::MemoryOp::Write, delta: Some(crate::WriteDelta { old_bytes: vec![1, 2], new_bytes: vec![3, 4] }) },
        EventPayload::CallSample { site: ENTRY, callee: dst, regs: [(RegId(3), u64::MAX), (arch_common::registers::x86::CF, 1), (RFLAGS, 0x203)].into(), return_reg: Some(3), owner: None },
        EventPayload::RegCapture { location: ENTRY.into(), regs: state.regs.clone() },
        EventPayload::VptrSample { site: ENTRY, receiver_addr: DATA, vptr: crate::ObservedVptr::External(u64::MAX - 1), vptr_offset: None, vptr_at_load: true, owner: None },
        EventPayload::Snapshot { id: "capture".into(), state, note: Some("observé".into()) },
        EventPayload::WatchHit { stop_location: TargetAddr::External { context: 0, addr: DATA }, watched: AddrSpan { start: DATA, len: 2 }, trigger: AccessKind::ReadWrite, delta: None },
        EventPayload::Stop { location: ENTRY.into(), reason: StopReason::Returned(TargetAddr::External { context: 1, addr: DATA }) },
    ];
    let expected: Vec<_> = payloads.into_iter().enumerate().map(|(i, payload)| RuntimeEvent { epoch: Epoch(15 + i as u64), probe_id: ProbeId(7), payload }).collect();
    let bytes = encode(&Message::DrainEventsResponse { more: false, events: expected.clone() });
    let Some(Message::DrainEventsResponse { more: false, events }) = read_message(&mut bytes.as_slice(), ARCH).expect("events") else { panic!("event response"); };
    assert_eq!(events, expected);
    let spec = ProbeSpec { trigger: Trigger::Transfer { at: ENTRY, kind: crate::TransferKind::IndirectCall }, projections: vec![Projection::TransferTarget, Projection::ReceiverVptr { reg: RegId(7), offset: -8, vptr_offset: Some(12) }, Projection::MemSlice { base: RegId(7), offset: 99, len: 64 }], mode: ProbeMode::Break };
    let Some(Message::Install(decoded)) = read_message(&mut encode(&Message::Install(spec.clone())).as_slice(), ARCH).expect("probe") else { panic!("install request"); };
    assert_eq!(decoded, spec);
    let query = StateQuery { regs: vec![RegId(4)], mem_spans: vec![MemSpanQuery::PointerChase { reg: RegId(4), offsets: vec![-8, 19], mode: crate::ChaseMode::Required, node_len: 32, width: Width::B32, endian: Endian::Big, offset: -4, len: 12 }] };
    let Some(Message::Snapshot(decoded)) = read_message(&mut encode(&Message::Snapshot(query.clone())).as_slice(), ARCH).expect("state query") else { panic!("snapshot request"); };
    assert_eq!(decoded, query);
}

#[test]
fn handshake_is_fail_closed_for_digest_architecture_and_static_bias() {
    let expected = contract();
    let wrong = ImageContract { sha1: ImageDigest([8; 20]), ..expected.clone() };
    let both_wrong = ImageContract { arch: MachineTarget::GBA, ..wrong.clone() };
    let coordinate_wrong = ImageContract { placement: Placement { static_base: 0x4000, ..expected.placement.clone() }, ..expected.clone() };
    let hello = |contract| encode(&Message::HelloResponse { contract, capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("known capability"), objects: Vec::new() });
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(wrong)), Vec::new(), &expected), Err(RuntimeError::DigestMismatch { .. })));
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(both_wrong)), Vec::new(), &expected), Err(RuntimeError::ArchitectureMismatch { .. })));
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(coordinate_wrong)), Vec::new(), &expected), Err(RuntimeError::StaticPlacementMismatch { .. })));
}

#[test]
fn unadvertised_capabilities_never_send_a_request() {
    let bytes = encode(&Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() });
    let mut machine = TransportMachine::connect(Cursor::new(bytes), vec![], &contract()).expect("hello");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    assert!(matches!(machine.restore(CheckpointId(1)), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    assert!(matches!(machine.apply(&StateDelta::default()), Err(RuntimeError::UnsupportedCapability(Capability::Mutate))));
    let (_, bytes) = machine.into_streams();
    let mut wire = bytes.as_slice();
    assert!(matches!(read_message(&mut wire, ARCH).expect("hello"), Some(Message::Hello { arch: ARCH, .. })));
    assert!(wire.is_empty());
}

#[test]
fn unexpected_reply_poisons_the_session() {
    let mut bytes = encode(&Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() });
    bytes.extend(encode(&Message::RemoveResponse));
    let mut machine = TransportMachine::connect(Cursor::new(bytes), vec![], &contract()).expect("hello");
    assert!(matches!(machine.run(RunUntil::Steps(1)), Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse))));
    assert!(matches!(machine.run(RunUntil::Steps(1)), Err(RuntimeError::Protocol(ProtocolError::Closed))));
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
    let mut server = IrEvalMachine::new(contract(), &fn_map, initial).expect("create evaluator");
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
        assert!(matches!(&events[0].payload, EventPayload::MemAccess { delta: Some(crate::WriteDelta { old_bytes: old, new_bytes: new }), .. } if old == &[5] && new == &[7]));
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
    let machine = || IrEvalMachine::new(image.clone(), &map, initial()).expect("machine")
        .with_checkpoint_budget(crate::CheckpointBudget { max_checkpoints: 1, max_total_bytes: 4096 });
    let id = CheckpointId(1);
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 1 })] };
    let turns = [Message::Hello { arch: ARCH, sha1: image.sha1, static_base: 0 }, Message::Checkpoint, Message::Checkpoint,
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

#[test]
fn headers_reject_wrong_phase_before_reading_any_body() {
    let desired_body = MAX_FRAME_BYTES as u32;
    let mut bytes = frame(0x82, &[]);
    bytes[8..].copy_from_slice(&desired_body.to_le_bytes());
    assert!(matches!(TransportMachine::connect(Cursor::new(bytes), vec![], &contract()),
        Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse))));
}

#[test]
fn decoded_caps_and_architectural_values_are_checked_at_the_wire_boundary() {
    let count = |n: usize| (n as u32).to_le_bytes();
    let mut install = vec![0; 13]; // Exec tag plus Coord.
    install.extend(count(MAX_PROJECTIONS_PER_PROBE + 1));
    assert_eq!(malformed(&frame(0x03, &install)), ProtocolError::Oversized((MAX_PROJECTIONS_PER_PROBE + 1) as u64));
    let mut duplicate = vec![0; 13];
    duplicate.extend(count(2));
    duplicate.extend([0, 0, 0]); // Count, Count, Stream.
    assert_eq!(malformed(&frame(0x03, &duplicate)), ProtocolError::InvalidValue);
    assert_eq!(malformed(&frame(0x07, &count(MAX_REGS_PER_MAP + 1))), ProtocolError::Oversized((MAX_REGS_PER_MAP + 1) as u64));
    let mut state = vec![0; 17]; // TargetAddr then empty register map.
    state.extend(count(MAX_MEM_SEGMENTS + 1));
    assert_eq!(malformed(&frame(0x82, &state)), ProtocolError::Oversized((MAX_MEM_SEGMENTS + 1) as u64));
    let mut drain = vec![0];
    drain.extend(count(MAX_EVENTS_PER_DRAIN + 1));
    assert_eq!(malformed(&frame(0x86, &drain)), ProtocolError::Oversized((MAX_EVENTS_PER_DRAIN + 1) as u64));
    let mut bad_width = count(1).to_vec();
    bad_width.extend([16, 0, 1, 0, 1]); // RIP as one bit.
    bad_width.extend(count(0));
    assert_eq!(malformed(&frame(0x07, &bad_width)), ProtocolError::InvalidValue);
    let mut flags = count(2).to_vec();
    flags.extend([17, 0, 64, 0]);
    flags.extend(0u64.to_le_bytes()); // Aggregate with carry clear.
    flags.extend([0x11, 0x80, 1, 0, 1]); // Individual carry set.
    flags.extend(count(0));
    assert_eq!(malformed(&frame(0x07, &flags)), ProtocolError::InvalidValue);
    let valid = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::MemAccess { coord: ENTRY, addr: DATA, width: 1, kind: crate::MemoryOp::Write, delta: Some(crate::WriteDelta { old_bytes: vec![3], new_bytes: vec![8] }) } };
    let mut record = encode(&Message::DrainEventsResponse { more: false, events: vec![valid] });
    record[HEADER_BYTES + 42] = 2;
    assert_eq!(malformed(&record), ProtocolError::InvalidValue);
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
    let m = IrEvalMachine::new(image.clone(), &map, seed.clone()).expect("machine");
    let capture = |index: u64, len| {
        let mut state = seed.clone();
        state.mem.insert(DATA + index * MAX_SNAPSHOT_BYTES, vec![index as u8; len], true).expect("captured bytes");
        state
    };
    let size = MAX_SNAPSHOT_BYTES as usize;
    let malformed = RuntimeEvent { epoch: Epoch(0), probe_id: ProbeId(0), payload: EventPayload::MemAccess {
        coord: ENTRY, addr: DATA, width: 2, kind: crate::MemoryOp::Write, delta: Some(crate::WriteDelta { old_bytes: vec![1], new_bytes: vec![] }),
    } };
    let queued = std::iter::once(malformed).chain((1..=2).map(|id| RuntimeEvent { epoch: Epoch(id), probe_id: ProbeId(id), payload: EventPayload::Snapshot {
        id: id.to_string(), state: capture(id, size - 4096), note: None,
    } })).collect();
    let mut observable = Observations { machine: m, snapshot: Some(capture(0, size + 1)), queued, observe_restore: false };
    let hello = Message::Hello { arch: ARCH, sha1: image.sha1, static_base: 0 };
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
    let machine = IrEvalMachine::new(image.clone(), &map, seed.clone()).expect("machine");
    let bytes = MAX_SNAPSHOT_BYTES as usize - 4096;
    let queued = (1..=2).map(|id| {
        let mut state = seed.clone();
        let data = DATA + id * MAX_SNAPSHOT_BYTES;
        state.mem.insert(data, vec![id as u8; bytes], false).expect("snapshot data");
        RuntimeEvent { epoch: Epoch(id), probe_id: ProbeId(id), payload: EventPayload::Snapshot { id: id.to_string(), state, note: None } }
    }).collect();
    let mut observer = Observations { machine, snapshot: None, queued, observe_restore: false };
    let turns = [Message::Hello { arch: ARCH, sha1: image.sha1, static_base: 0 }, Message::DrainEvents, Message::DrainEvents, Message::DrainEvents];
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

#[test]
fn client_rejects_mismatched_runtime_pc_in_pie_snapshot_decoding() {
    let mut image = contract();
    image.placement.runtime_base = 0x2000;
    image.placement.mapping_spans[0].start += 0x2000;
    let hello = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() });
    for (pc, valid) in [(0x2000 + ENTRY.addr, true), (ENTRY.addr, false)] {
        let state = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(1), regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, pc))].into(), mem: MemoryMap::default() };
        let mut wire = hello.clone();
        wire.extend(encode(&Message::SnapshotResponse(state.clone())));
        let mut m = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
        let captured = m.snapshot(&StateQuery { regs: vec![arch_common::registers::x86::RIP], mem_spans: vec![] });
        if valid { assert_eq!(captured.expect("relocated snapshot"), state); }
        else { assert!(matches!(captured, Err(RuntimeError::Protocol(ProtocolError::InvalidValue)))); }
    }

    let mut payload = vec![0; 13];
    payload[1] = 1; // Thumb coordinate.
    payload.extend(1u32.to_le_bytes());
    payload.extend(arch_common::registers::gba::T.0.to_le_bytes());
    payload.extend([1, 0, 0]); // Width=1, T=0 (ARM).
    payload.extend([0; 16]); // Empty memory, epoch, no chases.
    let bytes = frame(0x82, &payload);
    assert!(matches!(read_message(&mut bytes.as_slice(), MachineTarget::GBA), Err(RuntimeError::Protocol(ProtocolError::InvalidValue))));
}
#[test]
fn wire_rejects_over_budget_requests_before_machine_execution() {
    let mut query = vec![0; 4]; // No registers.
    query.extend(2u32.to_le_bytes());
    for bytes in [MAX_SNAPSHOT_BYTES, 1] {
        query.push(0); // Absolute span.
        query.extend(DATA.to_le_bytes());
        query.extend(bytes.to_le_bytes());
    }
    assert_eq!(malformed(&frame(0x02, &query)), ProtocolError::Oversized(MAX_SNAPSHOT_BYTES + 1));
    let mut projection = vec![0; 13]; // Exec tag plus Coord.
    projection.extend(1u32.to_le_bytes());
    projection.push(4); // MemSlice.
    projection.extend([0; 10]); // RAX and offset zero.
    projection.extend((MAX_MEM_SLICE_BYTES + 1).to_le_bytes());
    projection.push(0);
    assert_eq!(malformed(&frame(0x03, &projection)), ProtocolError::InvalidValue);
    let mut snapshot = vec![0; 17]; // TargetAddr then empty register map.
    snapshot.extend(1u32.to_le_bytes());
    snapshot.extend([0; 9]); // Address and permission.
    snapshot.extend((MAX_SNAPSHOT_BYTES as u32 + 1).to_le_bytes());
    assert_eq!(malformed(&frame(0x82, &snapshot)), ProtocolError::Oversized(MAX_SNAPSHOT_BYTES + 1));
}

fn hit(epoch: u64) -> RuntimeEvent {
    RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload: EventPayload::Hit { coord: ENTRY, regs: BTreeMap::new() } }
}

fn page(more: bool, epochs: &[u64]) -> Message {
    Message::DrainEventsResponse { more, events: epochs.iter().copied().map(hit).collect() }
}

#[test]
fn drain_rejects_decreasing_epochs_within_and_between_pages() {
    let image = contract();
    let hello = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() });
    for pages in [
        vec![page(false, &[3, 2])],
        vec![page(true, &[3]), page(true, &[2]), page(false, &[4])],
    ] {
        let mut wire = hello.clone();
        wire.extend(pages.iter().flat_map(encode));
        wire.extend(encode(&page(false, &[5])));
        let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
        assert!(matches!(client.drain_events(), Err(RuntimeError::NonMonotonicEventEpoch { previous: Epoch(3), current: Epoch(2) })));
        assert_eq!(client.drain_events().expect("next intact batch"), [hit(5)]);
    }

    let mut wire = hello;
    wire.extend(encode(&page(true, &[2])));
    wire.extend(encode(&page(false, &[2, 3])));
    let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
    assert_eq!(client.drain_events().expect("epochs may be equal across pages"), [hit(2), hit(2), hit(3)]);
}

#[test]
fn drain_discards_prefix_and_continuation_after_a_framed_page_error() {
    let image = contract();
    let turns = [
        Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() },
        page(true, &[3]), Message::Error(RuntimeError::FrameTooLarge(12)), page(false, &[2]),
        page(false, &[5]),
    ];
    let wire: Vec<_> = turns.iter().flat_map(encode).collect();
    let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
    assert!(matches!(client.drain_events(), Err(RuntimeError::FrameTooLarge(12))));
    assert_eq!(client.drain_events().expect("next intact batch"), [hit(5)]);
}

#[test]
fn remote_branch_reclaims_checkpoint_after_bad_epoch_and_excludes_rewind_events() {
    use crate::{CheckpointBudget, engines::{Comparison, find_branch_divergence}};

    let image = contract();
    let map = BTreeMap::from([(ENTRY, Function { name: "entry".into(), params: vec![], returns: vec![], blocks: vec![Block {
        params: vec![], insts: vec![], term: Term::Return(vec![]),
    }] })]);
    let seed = PartialState { chase_ends: vec![], location: ENTRY.into(), epoch: Epoch(3), regs: BTreeMap::new(), mem: MemoryMap::default() };
    let machine = IrEvalMachine::new(image.clone(), &map, seed).expect("machine")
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

#[test]
fn terminal_more_pages_cannot_keep_a_drain_request_running() {
    let image = contract();
    let mut wire = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new() });
    let event = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Hit { coord: ENTRY, regs: BTreeMap::new() } };
    let page = encode(&Message::DrainEventsResponse { more: true, events: vec![event] });
    for _ in 0..protocol::MAX_DRAIN_PAGES { wire.extend(&page); }
    let mut m = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
    assert!(matches!(m.drain_events(), Err(RuntimeError::DrainPageLimit)));
    assert!(matches!(m.drain_events(), Err(RuntimeError::Protocol(ProtocolError::Closed))));
}

#[test]
fn disconnect_releases_unreleased_checkpoints_in_both_servers() {
    struct LeaseTracker {
        contract: ImageContract,
        next: u64,
        live: std::collections::BTreeSet<u64>,
    }
    impl ObservableMachine for LeaseTracker {
        fn contract(&self) -> &ImageContract { &self.contract }
        fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn remove(&mut self, _: ProbeId) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { Ok(Vec::new()) }
    }
    impl MutableMachine for LeaseTracker {
        fn apply(&mut self, _: &StateDelta) -> Result<(), RuntimeError> { Ok(()) }
    }
    impl ReversibleMachine for LeaseTracker {
        fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
            let id = self.next;
            self.next += 1;
            self.live.insert(id);
            Ok(CheckpointId(id))
        }
        fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
            if self.live.contains(&id.0) { Ok(()) } else { Err(RuntimeError::UnknownCheckpoint(id)) }
        }
        fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
            if self.live.remove(&id.0) { Ok(()) } else { Err(RuntimeError::UnknownCheckpoint(id)) }
        }
    }

    let c = contract();
    let mut requests = Vec::new();
    requests.extend(encode(&Message::Hello { arch: c.arch, sha1: c.sha1, static_base: c.placement.static_base }));
    requests.extend(encode(&Message::Checkpoint));
    requests.extend(encode(&Message::Checkpoint));
    requests.extend(encode(&Message::ReleaseCheckpoint(CheckpointId(1))));

    // serve_with_limits (Observe | Mutate | Reversible)
    let mut machine = LeaseTracker { contract: c.clone(), next: 1, live: Default::default() };
    let mut out = Vec::new();
    let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE).expect("caps");
    serve_with_limits(Cursor::new(&requests), &mut out, &mut machine, caps, ServerLimits::default()).expect("eof clean");
    assert!(machine.live.is_empty(), "serve_with_limits leaked checkpoints: {:?}", machine.live);

    // serve_reversible (Observe | Reversible)
    let mut machine = LeaseTracker { contract: c, next: 1, live: Default::default() };
    let mut out = Vec::new();
    let caps = Capabilities::from_bits(CAP_OBSERVE | CAP_REVERSIBLE).expect("caps");
    serve_reversible(Cursor::new(&requests), &mut out, &mut machine, caps, ServerLimits::default()).expect("eof clean");
    assert!(machine.live.is_empty(), "serve_reversible leaked checkpoints: {:?}", machine.live);
}

#[test]
fn state_delta_inputs_round_trip_and_reject_unsorted_ports() {
    let image = contract();
    let delta = StateDelta {
        inputs: BTreeMap::from([(0u32, 0x03feu64), (2u32, 0x1234_5678_9abc_def0u64)]),
        ..StateDelta::default()
    };
    let wire = encode(&Message::Apply(delta.clone()));
    assert_eq!(wire[4], protocol::VERSION);
    assert_eq!(protocol::VERSION, 4);
    let decoded = protocol::read_for_contract(&mut Cursor::new(&wire), &image).expect("decode").expect("frame");
    assert!(matches!(decoded, Message::Apply(got) if got == delta));

    // Reject UnsupportedInputPort round-trip.
    let err_wire = encode(&Message::Error(RuntimeError::UnsupportedInputPort(7)));
    let decoded_err = protocol::read_for_contract(&mut Cursor::new(&err_wire), &image).expect("decode err").expect("frame");
    assert!(matches!(decoded_err, Message::Error(RuntimeError::UnsupportedInputPort(7))));

    // Flip port order in raw wire payload (port 2 before port 0) -> InvalidValue.
    let mut bad = wire.clone();
    // body: tag(0) is in header[5]; regs len(4), mem len(4), inputs len(4), then (port:4, val:8) pairs.
    let base = protocol::HEADER_BYTES + 12;
    bad[base..base + 4].copy_from_slice(&2u32.to_le_bytes());
    bad[base + 12..base + 16].copy_from_slice(&0u32.to_le_bytes());
    assert!(matches!(
        protocol::read_for_contract(&mut Cursor::new(&bad), &image),
        Err(RuntimeError::Protocol(ProtocolError::InvalidValue))
    ));
}

#[test]
fn interrupt_boundary_round_trips_in_v4() {
    let image = contract();
    let loc = TargetAddr::Module(ENTRY);
    let report = StopReport {
        location: loc,
        epoch: Epoch(7),
        reason: StopReason::ExternalBoundary(crate::Boundary::Interrupt(loc)),
        steps: 12,
    };
    let wire = encode(&Message::RunResponse(report));
    assert_eq!(wire[4], 4);
    let decoded = protocol::read_for_contract(&mut Cursor::new(&wire), &image).expect("decode").expect("frame");
    assert!(matches!(decoded, Message::RunResponse(got) if got == report));
}
