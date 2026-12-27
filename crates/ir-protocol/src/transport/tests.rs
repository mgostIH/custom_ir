use std::{collections::BTreeMap, io::Cursor};

use ir_core::ast::{Bits, Endian, RegId, Width};

use super::*;
use arch_common::registers::x86::RFLAGS;
use crate::{AccessKind, AddrSpan, Coord, Epoch, EventPayload, ImageDigest, MAX_MEM_SLICE_BYTES, MAX_SNAPSHOT_BYTES, MemSpanQuery, MemoryMap, ProbeMode, Projection, StopReason, TargetAddr, Trigger};
use protocol::{HEADER_BYTES, MAGIC, MAX_EVENTS_PER_DRAIN, MAX_FRAME_BYTES, MAX_MEM_SEGMENTS, MAX_PROJECTIONS_PER_PROBE, MAX_REGS_PER_MAP, VERSION, read_message};

const ARCH: MachineTarget = MachineTarget::X86_SYSV;
const ENTRY: Coord = Coord { context: 0, addr: 0x100 };
const DATA: u64 = 0x200;

fn contract() -> ImageContract {
    ImageContract { target: ARCH, sha1: ImageDigest([0x42; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![AddrSpan { start: ENTRY.addr, len: 8 }] } }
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
    assert_eq!(bytes[..HEADER_BYTES], [b'I', b'R', b'P', b'B', 8, 2, 0, 0, 44, 0, 0, 0]);
    assert_eq!(bytes[12..16], [18, 0, 0, 0]);
    assert_eq!(bytes[16..52].as_chunks::<2>().0.iter().copied().map(u16::from_le_bytes).collect::<Vec<_>>(), (0..18).collect::<Vec<_>>());
    let Some(Message::Snapshot(query)) = read_message(&mut bytes.as_slice(), ARCH).expect("decode") else { panic!("snapshot frame"); };
    assert_eq!(query.regs, regs);
    assert_eq!(protocol::wire_register(ARCH, arch_common::registers::x86::CF), Ok(0x8011));
    assert_eq!(protocol::native_register(ARCH, 0x8000), Err(ProtocolError::InvalidValue));
}

#[test]
fn x86_extended_register_tag_cannot_alias_a_native_id() {
    for arch in [ARCH, MachineTarget::X86_WIN64] {
        assert_eq!(protocol::wire_register(arch, RFLAGS), Ok(17));
        assert_eq!(protocol::native_register(arch, 17), Ok(RFLAGS));
        for (reg, _) in arch.bank().physical() {
            let id = protocol::wire_register(arch, reg).expect("encodable register");
            assert_eq!(protocol::native_register(arch, id), Ok(reg));
            if reg.0 >= 17 {
                assert_eq!(id, 0x8000 | reg.0);
                assert_eq!(protocol::wire_register(arch, RegId(id)), Err(ProtocolError::InvalidValue));
            } else {
                assert_eq!(protocol::native_register(arch, 0x8000 | reg.0), Err(ProtocolError::InvalidValue));
            }
        }
    }
}

#[test]
fn version_five_is_rejected_without_consuming_the_body() {
    let mut bytes = frame(0x01, &[0xff; 29]);
    bytes[4] = 5;
    let mut input = bytes.as_slice();
    assert!(matches!(read_message(&mut input, ARCH), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(5)))));
    assert_eq!(input, &bytes[HEADER_BYTES..]);
}

#[test]
fn hello_and_image_require_a_bound_profile_triple() {
    use arch_common::{AbiId, BinaryFormat, Isa, TargetProfile};

    let image = contract();
    let hello = encode(&Message::Hello { target: ARCH, sha1: image.sha1, static_base: 0 });
    let response = encode(&Message::HelloResponse {
        contract: image, capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: vec![], attestation: AttestationReport::default(),
    });
    assert_eq!(&hello[..15], b"IRPB\x08\x01\0\0\x1f\0\0\0\x01\x01\x01");
    for (isa, format, abi, tags) in [
        (Isa::X86_64, BinaryFormat::Elf, AbiId::SysV, [1, 1, 1]),
        (Isa::X86_64, BinaryFormat::Pe, AbiId::Win64, [1, 2, 2]),
        (Isa::Gba, BinaryFormat::GbaRom, AbiId::Aapcs, [2, 3, 3]),
        (Isa::MipsO32, BinaryFormat::N64, AbiId::O32, [3, 4, 4]),
        (Isa::X86_64, BinaryFormat::Raw, AbiId::SysV, [1, 5, 1]),
        (Isa::X86_64, BinaryFormat::Raw, AbiId::Win64, [1, 5, 2]),
        (Isa::Gba, BinaryFormat::Raw, AbiId::Aapcs, [2, 5, 3]),
        (Isa::MipsO32, BinaryFormat::Raw, AbiId::O32, [3, 5, 4]),
    ] {
        let target = MachineTarget::bind(TargetProfile::for_format(isa, format).expect("profile"), abi).expect("ABI");
        for mut bytes in [hello.clone(), response.clone()] {
            bytes[12..15].copy_from_slice(&tags);
            let decoded = read_message(&mut bytes.as_slice(), ARCH).expect("valid triple").expect("frame");
            assert!(matches!(&decoded, Message::Hello { target: got, .. }
                | Message::HelloResponse { contract: ImageContract { target: got, .. }, .. } if *got == target));
            assert_eq!(encode(&decoded), bytes);
        }
    }
    for tags in [[1, 1, 2], [1, 2, 1], [1, 3, 1], [2, 1, 3], [3, 4, 3], [3, 5, 2], [4, 1, 1], [1, 6, 1], [1, 1, 5]] {
        for mut bytes in [hello.clone(), response.clone()] {
            bytes[12..15].copy_from_slice(&tags);
            assert_eq!(malformed(&bytes), ProtocolError::InvalidValue, "{tags:?}");
        }
    }
}

#[test]
fn return_goal_tags_source_widths_and_token_encodings_are_checked() {
    use crate::{ReturnGoal, TokenEncoding::{ReturnToken, StoredCodePointer}};

    let mut address = vec![2, 1];
    address.extend(ENTRY.context.to_le_bytes());
    address.extend(ENTRY.addr.to_le_bytes());
    let mut slot = vec![2, 3, 7, 0];
    slot.extend((-8i64).to_le_bytes());
    slot.extend([64, 0, 0, 0]);
    for (goal, body) in [
        (ReturnGoal::Abi, vec![2, 0]),
        (ReturnGoal::Address(ENTRY), address),
        (ReturnGoal::Register { reg: RegId(3), encoding: StoredCodePointer }, vec![2, 2, 1, 0, 1]),
        (ReturnGoal::StackSlot { sp: RegId(4), offset: -8, width: Width::B64, endian: Endian::Little, encoding: ReturnToken }, slot.clone()),
    ] {
        let request = RunUntil::Return(goal);
        let wire = frame(5, &body);
        assert_eq!(encode(&Message::Run(request)), wire);
        assert!(matches!(read_message(&mut wire.as_slice(), ARCH), Ok(Some(Message::Run(got))) if got == request));
    }
    assert_eq!(malformed(&frame(5, &[2, 2, 1, 0, 2])), ProtocolError::InvalidValue);
    for width in [0u16, 1, 8, 32, 63, 65, 128] {
        slot[12..14].copy_from_slice(&width.to_le_bytes());
        assert_eq!(malformed(&frame(5, &slot)), ProtocolError::InvalidValue);
    }
    slot[2..4].copy_from_slice(&29u16.to_le_bytes()); // MIPS SP
    slot[12..14].copy_from_slice(&32u16.to_le_bytes());
    slot[14] = 1; // Big endian
    let mips = |body: &[u8]| read_message(&mut frame(5, body).as_slice(), MachineTarget::MIPS_O32);
    assert!(matches!(mips(&slot), Err(RuntimeError::Protocol(ProtocolError::InvalidValue))));
    slot[15] = 1; // Stored pointer, not a live 64-bit return token.
    assert!(matches!(mips(&slot), Ok(Some(Message::Run(RunUntil::Return(ReturnGoal::StackSlot { encoding: StoredCodePointer, .. }))))));
    slot[12..14].copy_from_slice(&64u16.to_le_bytes());
    assert!(matches!(mips(&slot), Err(RuntimeError::Protocol(ProtocolError::InvalidValue))));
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
    let both_wrong = ImageContract { target: MachineTarget::GBA, ..wrong.clone() };
    let coordinate_wrong = ImageContract { placement: Placement { static_base: 0x4000, ..expected.placement.clone() }, ..expected.clone() };
    let hello = |contract| encode(&Message::HelloResponse { contract, capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("known capability"), objects: Vec::new(), attestation: AttestationReport::default() });
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(wrong)), Vec::new(), &expected), Err(RuntimeError::DigestMismatch { .. })));
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(both_wrong)), Vec::new(), &expected), Err(RuntimeError::ArchitectureMismatch { .. })));
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(coordinate_wrong)), Vec::new(), &expected), Err(RuntimeError::StaticPlacementMismatch { .. })));
}

#[test]
fn unadvertised_capabilities_never_send_a_request() {
    let bytes = encode(&Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() });
    let mut machine = TransportMachine::connect(Cursor::new(bytes), vec![], &contract()).expect("hello");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    assert!(matches!(machine.restore(CheckpointId(1)), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    assert!(matches!(machine.apply(&StateDelta::default()), Err(RuntimeError::UnsupportedCapability(Capability::Mutate))));
    let (_, bytes) = machine.into_streams();
    let mut wire = bytes.as_slice();
    assert!(matches!(read_message(&mut wire, ARCH).expect("hello"), Some(Message::Hello { target: ARCH, .. })));
    assert!(wire.is_empty());
}

#[test]
fn unexpected_reply_poisons_the_session() {
    let mut bytes = encode(&Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() });
    bytes.extend(encode(&Message::RemoveResponse));
    let mut machine = TransportMachine::connect(Cursor::new(bytes), vec![], &contract()).expect("hello");
    assert!(matches!(machine.run(RunUntil::Steps(1)), Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse))));
    assert!(matches!(machine.run(RunUntil::Steps(1)), Err(RuntimeError::Protocol(ProtocolError::Closed))));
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

#[test]
fn snapshot_requires_contiguous_coverage_across_permission_boundaries() {
    let query = StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan { start: DATA, len: 4 })] };
    for split in [None, Some(2), Some(3)] {
        let mut mem = MemoryMap::default();
        if let Some(offset) = split {
            mem.insert(DATA, vec![1, 2], false).expect("read-only prefix");
            mem.insert(DATA + offset, vec![3, 4], true).expect("writable suffix");
        }
        let state = PartialState { location: ENTRY.into(), regs: BTreeMap::new(), mem, epoch: Epoch(1), chase_ends: vec![] };
        let mut wire = encode(&Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: vec![], attestation: AttestationReport::default() });
        wire.extend(encode(&Message::SnapshotResponse(state.clone())));
        let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &contract()).expect("hello");
        let result = client.snapshot(&query);
        if split == Some(2) { assert_eq!(result.expect("covered"), state); }
        else { assert!(matches!(result, Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse)))); }
    }
}

#[test]
fn reversible_inventory_tracks_only_successful_checkpoint_operations() {
    let id = CheckpointId(7);
    let obj = LoadedObject { id: crate::ObjectId(1), digest: ImageDigest([1; 20]), runtime_base: DATA,
        spans: vec![AddrSpan { start: DATA, len: 8 }], name: None };
    let messages = [
        Message::HelloResponse { contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE | CAP_REVERSIBLE).expect("caps"), objects: vec![], attestation: AttestationReport::default() },
        Message::DrainEventsResponse { more: false, events: vec![] },
        Message::CheckpointResponse(id),
        Message::DrainEventsResponse { more: false, events: vec![RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(0),
            payload: EventPayload::ObjectMapped { object: obj.clone() } }] },
        Message::DrainEventsResponse { more: false, events: vec![] },
        Message::Error(RuntimeError::RemoteIo),
        Message::Error(RuntimeError::RemoteIo),
        Message::DrainEventsResponse { more: false, events: vec![] },
        Message::RestoreResponse,
        Message::DrainEventsResponse { more: false, events: vec![] },
        Message::ReleaseCheckpointResponse,
    ];
    let wire: Vec<_> = messages.iter().flat_map(encode).collect();
    let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &contract()).expect("hello");
    assert_eq!(client.checkpoint().expect("checkpoint"), id);
    client.drain_events().expect("branch A");
    assert_eq!(client.loaded_objects(), std::slice::from_ref(&obj));
    assert!(client.restore(id).is_err());
    assert_eq!(client.loaded_objects(), &[obj]);
    assert!(client.release_checkpoint(id).is_err());
    client.restore(id).expect("still live");
    assert!(client.drain_events().expect("branch B").is_empty());
    assert!(client.loaded_objects().is_empty());
    client.release_checkpoint(id).expect("release");
    assert!(matches!(client.restore(id), Err(RuntimeError::UnknownCheckpoint(saved)) if saved == id));
}

#[test]
fn client_rejects_mismatched_runtime_pc_in_pie_snapshot_decoding() {
    let mut image = contract();
    image.placement.runtime_base = 0x2000;
    image.placement.mapping_spans[0].start += 0x2000;
    let hello = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() });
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
    let hello = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() });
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
        Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() },
        page(true, &[3]), Message::Error(RuntimeError::FrameTooLarge(12)), page(false, &[2]),
        page(false, &[5]),
    ];
    let wire: Vec<_> = turns.iter().flat_map(encode).collect();
    let mut client = TransportMachine::connect(Cursor::new(wire), vec![], &image).expect("hello");
    assert!(matches!(client.drain_events(), Err(RuntimeError::FrameTooLarge(12))));
    assert_eq!(client.drain_events().expect("next intact batch"), [hit(5)]);
}

#[test]
fn terminal_more_pages_cannot_keep_a_drain_request_running() {
    let image = contract();
    let mut wire = encode(&Message::HelloResponse { contract: image.clone(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"), objects: Vec::new(), attestation: AttestationReport::default() });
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
    requests.extend(encode(&Message::Hello { target: c.target, sha1: c.sha1, static_base: c.placement.static_base }));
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
    assert_eq!(wire[4], 8);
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
fn signal_and_architectural_fault_use_distinct_wire_tags() {
    let round_trip = |fault| {
        let report = StopReport {
            location: TargetAddr::Module(ENTRY), epoch: Epoch(1),
            reason: StopReason::Fault(fault), steps: 1, events_truncated: false,
        };
        let wire = encode(&Message::RunResponse(report));
        let decoded = protocol::read_for_contract(&mut Cursor::new(&wire), &contract()).expect("decode");
        assert!(matches!(decoded, Some(Message::RunResponse(got)) if got == report));
        wire
    };
    let signal = round_trip(crate::FaultKind::Signal(2));
    let gp = round_trip(crate::FaultKind::Trap(crate::TrapReason::Arch(2)));
    assert_ne!(signal, gp);
}

#[test]
fn interrupt_boundary_and_signal_stop_round_trip_in_v8() {
    let image = contract();
    let loc = TargetAddr::Module(ENTRY);
    let report = StopReport {
        location: loc,
        epoch: Epoch(7),
        reason: StopReason::ExternalBoundary(crate::Boundary::Interrupt(loc)),
        steps: 12,
        events_truncated: false,
    };
    let wire = encode(&Message::RunResponse(report));
    assert_eq!(wire[4], 8);
    let decoded = protocol::read_for_contract(&mut Cursor::new(&wire), &image).expect("decode").expect("frame");
    assert!(matches!(decoded, Message::RunResponse(got) if got == report));

    let sig_stop = StopReport {
        location: loc,
        epoch: Epoch(8),
        reason: StopReason::SignalStop(10),
        steps: 0,
        events_truncated: true,
    };
    let sig_wire = encode(&Message::RunResponse(sig_stop));
    assert_eq!(sig_wire[4], 8);
    let sig_dec = protocol::read_for_contract(&mut Cursor::new(&sig_wire), &image).expect("decode").expect("frame");
    assert!(matches!(sig_dec, Message::RunResponse(got) if got == sig_stop));
}

#[test]
fn failed_run_refreshes_attestation_and_interrupted_recording_is_truncated() {
    struct DowngradingRun {
        contract: ImageContract,
        att: crate::AttestationReport,
        events: Vec<RuntimeEvent>,
    }
    impl ObservableMachine for DowngradingRun {
        fn contract(&self) -> &ImageContract { &self.contract }
        fn attestation(&self) -> crate::AttestationReport { self.att.clone() }
        fn snapshot(&mut self, _: &StateQuery) -> Result<PartialState, RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn install(&mut self, _: ProbeSpec) -> Result<ProbeId, RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn remove(&mut self, _: ProbeId) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
        fn run(&mut self, _: RunUntil) -> Result<StopReport, RuntimeError> {
            self.att.evidence_level = crate::EvidenceLevel::Unverified;
            self.att.verified_bytes = 0;
            self.att.detail = Some("downgraded on run failure".into());
            self.events.push(hit(1));
            Err(RuntimeError::RemoteIo)
        }
        fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
            Ok(std::mem::take(&mut self.events))
        }
    }
    let image = contract();
    let mut machine = DowngradingRun {
        contract: image.clone(),
        att: crate::AttestationReport::verified_at_stop(16),
        events: vec![],
    };
    let (client_in, server_out) = std::io::pipe().expect("pipe1");
    let (server_in, client_out) = std::io::pipe().expect("pipe2");
    let h = std::thread::spawn(move || {
        serve_observable(server_in, server_out, &mut machine, ServerLimits::default())
    });
    let mut client = TransportMachine::connect(client_in, client_out, &image).expect("connect");
    assert_eq!(client.attestation().evidence_level, crate::EvidenceLevel::VerifiedAtStop);
    assert!(matches!(client.run(RunUntil::Exit), Err(RuntimeError::RemoteIo)));
    assert_eq!(client.attestation().evidence_level, crate::EvidenceLevel::Unverified);
    assert_eq!(client.drain_events().expect("drain").len(), 1);
    drop(client);
    let _ = h.join();

    let stop = StopReport {
        location: TargetAddr::Module(ENTRY),
        epoch: Epoch(1),
        reason: StopReason::Interrupted,
        steps: 3,
        events_truncated: false,
    };
    let rec = crate::Recording::with_attestation(
        image,
        crate::AttestationReport::verified_at_stop(16),
        vec![],
        vec![],
        stop,
        crate::TruncationReason::EventLimit,
    );
    assert_eq!(rec.completeness, crate::Completeness::Truncated(crate::TruncationReason::EventLimit));
}
