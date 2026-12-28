use std::io::Cursor;

use super::{protocol::*, TransportMachine};
use crate::{
    AddrSpan, AttestationReport, Coord, Epoch, ImageContract, ImageDigest, MachineTarget,
    ObservableMachine, Placement, ProtocolError, RuntimeError, dynamic::*,
};

const ARCH: MachineTarget = MachineTarget::X86_SYSV;
const TEXT: AddrSpan = AddrSpan { start: 0x401000, len: 2 };
const DATA: AddrSpan = AddrSpan { start: 0x410000, len: 1 };
const WINDOW: CoverageWindow = CoverageWindow { first_frame: 13, frame_count: 7 };

fn contract() -> ImageContract {
    ImageContract {
        target: ARCH, sha1: ImageDigest([0xab; 20]),
        placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![TEXT] },
    }
}

fn hello(version: IrpbVersion) -> Vec<u8> {
    let mut wire = vec![];
    write_versioned(&mut wire, ARCH, version, &Message::HelloResponse {
        contract: contract(), capabilities: Capabilities::from_bits(CAP_OBSERVE).expect("observe"),
        objects: vec![], attestation: AttestationReport::default(),
    }).expect("server hello");
    wire
}

fn request() -> CodeSnapshotRequest {
    CodeSnapshotRequest { spans: vec![
        CodeRange { span: TEXT, kind: CodeSpanKind::Executable { context: 0 } },
        CodeRange { span: DATA, kind: CodeSpanKind::ReadOnly },
    ] }
}

fn capture(coverage: CoverageKind) -> CodeSnapshotCapture {
    CodeSnapshotCapture {
        coverage, epoch: Epoch(21),
        spans: vec![
            CapturedSpan {
                kind: CodeSpanKind::Executable { context: 0 }, bytes: vec![0x90, 0xc3],
                mapping: Mapping {
                    span: TEXT, backing_incarnation_id: u64::MAX, backing_offset: 1024,
                    permissions: MappingPermissions::RX, sharing_evidence: SharingEvidence::Anonymous,
                },
            },
            CapturedSpan {
                kind: CodeSpanKind::ReadOnly, bytes: vec![55],
                mapping: Mapping {
                    span: DATA, backing_incarnation_id: 2, backing_offset: 256,
                    permissions: MappingPermissions::R,
                    sharing_evidence: SharingEvidence::PrivateFile { backing_id: 34 },
                },
            },
        ],
    }
}

fn encode(message: V9Message) -> Vec<u8> {
    let mut wire = vec![];
    write_versioned(&mut wire, ARCH, IrpbVersion::V9, &Message::V9(message)).expect("encode");
    wire
}

#[test]
fn legacy_hello_is_identical_and_v9_is_never_sent_on_v8() {
    let mut legacy = b"IRPB\x08\x01\0\0\x1f\0\0\0\x01\x01\x01".to_vec();
    legacy.extend([0xab; 20]);
    legacy.extend([0; 8]);
    for offer in [IrpbVersion::V8, IrpbVersion::V9] {
        let mut client = TransportMachine::connect_negotiated(Cursor::new(hello(IrpbVersion::V8)), vec![], &contract(), offer)
            .expect("negotiate v8");
        assert_eq!(client.version(), IrpbVersion::V8);
        assert!(matches!(client.capture_code(&request()), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
        assert!(matches!(client.drain_mappings(), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
        assert!(matches!(client.coverage_bitmap(WINDOW), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
        assert_eq!(client.into_streams().1, legacy);
    }
    let mut out = vec![];
    let event = V9Message::DrainMappingsResponse(MappingBatch {
        first_sequence: 1, coverage: CoverageKind::JournalObserved,
        events: vec![MappingEvent { epoch: Epoch(1), change: MappingChange::MappingAdded(capture(CoverageKind::JournalObserved).spans[0].mapping) }],
    });
    assert!(matches!(write_message(&mut out, ARCH, &Message::V9(event)), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
    assert!(out.is_empty());
    assert!(matches!(TransportMachine::connect(Cursor::new(hello(IrpbVersion::V9)), vec![], &contract()),
        Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
}

#[test]
fn negotiated_version_and_response_binding_are_pinned() {
    let connect = |wire| TransportMachine::connect_negotiated(Cursor::new(wire), vec![], &contract(), IrpbVersion::V9).expect("v9");
    let mut wire = hello(IrpbVersion::V9);
    write_message(&mut wire, ARCH, &Message::DrainEventsResponse { more: false, events: vec![] }).expect("v8 reply");
    let mut client = connect(wire);
    assert_eq!(client.version(), IrpbVersion::V9);
    assert!(matches!(client.drain_events(), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(8)))));
    assert!(matches!(client.drain_mappings(), Err(RuntimeError::Protocol(ProtocolError::Closed))));

    let mut wrong = capture(CoverageKind::StopBoundaryOnly);
    wrong.spans[0].mapping.span.start += 1;
    let mut wire = hello(IrpbVersion::V9);
    wire.extend(encode(V9Message::CodeSnapshotCaptureResponse(wrong)));
    assert!(matches!(connect(wire).capture_code(&request()), Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse))));
    let mut wire = hello(IrpbVersion::V9);
    wire.extend(encode(V9Message::CoverageBitmapResponse(CoverageBitmap {
        window: CoverageWindow { first_frame: 14, ..WINDOW }, hits: vec![],
    })));
    assert!(matches!(connect(wire).coverage_bitmap(WINDOW), Err(RuntimeError::Protocol(ProtocolError::UnexpectedResponse))));
}

#[test]
fn server_gates_v9_tags_and_frames_mismatched_results_without_closing() {
    struct Peer(ImageContract, IrpbVersion);
    impl ObservableMachine for Peer {
        fn contract(&self) -> &ImageContract { &self.0 }
        fn irpb_version(&self) -> IrpbVersion { self.1 }
        fn snapshot(&mut self, _: &crate::StateQuery) -> Result<crate::PartialState, RuntimeError> {
            panic!("unexpected snapshot")
        }
        fn install(&mut self, _: crate::ProbeSpec) -> Result<crate::ProbeId, RuntimeError> {
            panic!("unexpected install")
        }
        fn remove(&mut self, _: crate::ProbeId) -> Result<(), RuntimeError> { panic!("unexpected remove") }
        fn run(&mut self, _: crate::RunUntil) -> Result<crate::StopReport, RuntimeError> { panic!("unexpected run") }
        fn drain_events(&mut self) -> Result<Vec<crate::RuntimeEvent>, RuntimeError> { Ok(vec![]) }
        fn coverage_bitmap(&mut self, mut window: CoverageWindow) -> Result<CoverageBitmap, RuntimeError> {
            window.first_frame += 1;
            Ok(CoverageBitmap { window, hits: vec![] })
        }
        fn capture_code(&mut self, _: &CodeSnapshotRequest) -> Result<CodeSnapshotCapture, RuntimeError> {
            let mut reply = capture(CoverageKind::StopBoundaryOnly);
            reply.spans.pop();
            Ok(reply)
        }
    }

    let mut handshake = vec![];
    write_message(&mut handshake, ARCH, &Message::Hello {
        target: ARCH, sha1: contract().sha1, static_base: 0,
    }).expect("hello");
    for tag in 0x0f..=0x11 {
        let mut input = handshake.clone();
        let mut header = encode(V9Message::CoverageBitmap(WINDOW));
        header[4] = PROTOCOL_VERSION;
        header[5] = tag;
        input.extend(header);
        let mut reader = Cursor::new(input);
        let result = super::serve_observable(&mut reader, vec![], &mut Peer(contract(), IrpbVersion::V8), super::ServerLimits::default());
        assert!(matches!(result, Err(RuntimeError::Protocol(ProtocolError::UnknownMessage(t))) if t == tag));
        assert_eq!(reader.position() as usize, handshake.len() + HEADER_BYTES);
    }

    let mut input = handshake;
    input.extend(encode(V9Message::CoverageBitmap(WINDOW)));
    input.extend(encode(V9Message::CodeSnapshotCapture(request())));
    input.extend(encode(V9Message::DrainMappings));
    let mut replies = vec![];
    super::serve_observable(input.as_slice(), &mut replies, &mut Peer(contract(), IrpbVersion::V9), super::ServerLimits::default())
        .expect("framed request errors");
    let mut client = TransportMachine::connect_negotiated(replies.as_slice(), vec![], &contract(), IrpbVersion::V9)
        .expect("connect");
    assert!(matches!(client.coverage_bitmap(WINDOW), Err(RuntimeError::Trace(_))));
    assert!(matches!(client.capture_code(&request()), Err(RuntimeError::Trace(_))));
    let batch = client.drain_mappings().expect("next exchange remains usable");
    assert_eq!(batch.coverage, CoverageKind::StopBoundaryOnly);
    assert!(batch.events.is_empty());
}

#[test]
fn coverage_accepts_full_width_mips_execution_pcs_in_both_fr_contexts() {
    let target = MachineTarget::MIPS_O32;
    let addr = 0x0000_0001_0000_0000;
    let mut bitmap = CoverageBitmap {
        window: WINDOW,
        hits: (0..=1).map(|context| CoverageHit { pc: Coord { context, addr }, count: 1 }).collect(),
    };
    let mut wire = vec![];
    write_versioned(&mut wire, target, IrpbVersion::V9, &Message::V9(V9Message::CoverageBitmapResponse(bitmap.clone())))
        .expect("aligned full-width PCs");
    let reply = read_versioned(&mut wire.as_slice(), target, IrpbVersion::V9).expect("decode");
    assert!(matches!(reply, Some(Message::V9(V9Message::CoverageBitmapResponse(decoded))) if decoded == bitmap));
    bitmap.hits[1].pc.addr += 2;
    assert_eq!(bitmap.validate(target), Err(ProtocolError::InvalidValue));
    bitmap.hits[1].pc = Coord { context: 2, addr };
    assert_eq!(bitmap.validate(target), Err(ProtocolError::InvalidValue));
}

fn batch() -> MappingBatch {
    let mapping = Mapping {
        span: TEXT, backing_incarnation_id: 1, backing_offset: 0,
        permissions: MappingPermissions::RW, sharing_evidence: SharingEvidence::SharedBacking { backing_id: 99 },
    };
    let changes = [
        MappingChange::MappingAdded(mapping),
        MappingChange::ProtectionChanged { span: TEXT, backing_incarnation_id: 1, old: MappingPermissions::RW, new: MappingPermissions::RX },
        MappingChange::MappingReplaced {
            prior: vec![PriorMapping { span: TEXT, backing_incarnation_id: 1 }],
            mapping: Mapping { backing_incarnation_id: 3, sharing_evidence: SharingEvidence::Unknown, ..mapping },
        },
        MappingChange::DirtyRegion(DirtyRegion { address_space: 3, span: TEXT, backing_incarnation_id: Some(3) }),
        MappingChange::MappingRemoved { span: TEXT, backing_incarnation_id: Some(3) },
        MappingChange::MappingRemoved { span: DATA, backing_incarnation_id: None },
    ];
    MappingBatch {
        first_sequence: 9, coverage: CoverageKind::JournalObserved,
        events: changes.into_iter().enumerate().map(|(i, change)| MappingEvent { epoch: Epoch(i as u64), change }).collect(),
    }
}

#[test]
fn every_v9_rpc_is_canonical_and_every_prefix_is_rejected() {
    let bitmap = CoverageBitmap { window: WINDOW, hits: vec![
        CoverageHit { pc: Coord { context: 0, addr: TEXT.start }, count: u64::MAX },
        CoverageHit { pc: Coord { context: 0, addr: TEXT.start + 1 }, count: 1 },
    ] };
    for (tag, message) in [
        (0x0f, V9Message::DrainMappings), (0x8f, V9Message::DrainMappingsResponse(batch())),
        (0x10, V9Message::CoverageBitmap(WINDOW)), (0x90, V9Message::CoverageBitmapResponse(bitmap)),
        (0x11, V9Message::CodeSnapshotCapture(request())),
        (0x91, V9Message::CodeSnapshotCaptureResponse(capture(CoverageKind::StopBoundaryOnly))),
        (0x91, V9Message::CodeSnapshotCaptureResponse(capture(CoverageKind::JournalObserved))),
    ] {
        let wire = encode(message.clone());
        assert_eq!(&wire[..8], &[b'I', b'R', b'P', b'B', 9, tag, 0, 0]);
        let Some(Message::V9(decoded)) = read_versioned(&mut wire.as_slice(), ARCH, IrpbVersion::V9).expect("decode") else { panic!("wrong variant") };
        assert_eq!(decoded, message);
        assert_eq!(encode(decoded), wire);
        for size in 1..wire.len() {
            assert!(matches!(read_versioned(&mut &wire[..size], ARCH, IrpbVersion::V9), Err(RuntimeError::Protocol(ProtocolError::Truncated))));
        }
        assert!(matches!(read_message(&mut wire.as_slice(), ARCH), Err(RuntimeError::Protocol(ProtocolError::WrongVersion(9)))));
    }
}

#[test]
fn malformed_v9_ranges_counts_and_tags_fail_before_dispatch() {
    let reject = |wire: &[u8]| {
        assert!(matches!(read_versioned(&mut &wire[..], ARCH, IrpbVersion::V9), Err(RuntimeError::Protocol(_))));
    };
    let wire = encode(V9Message::CodeSnapshotCaptureResponse(capture(CoverageKind::JournalObserved)));
    // Epoch, coverage, count, then mapping, role, and blob length.
    let mapping = HEADER_BYTES + 8 + 1 + 4;
    for (at, replacement) in [
        (HEADER_BYTES + 8, vec![2]), (HEADER_BYTES + 9, u32::MAX.to_le_bytes().to_vec()),
        (mapping, u64::MAX.to_le_bytes().to_vec()), (mapping + 8, vec![0; 8]),
        (mapping + 16, vec![0; 8]), (mapping + 24, vec![0xff; 8]),
        (mapping + 32, vec![8]), (mapping + 32, vec![3]), (mapping + 33, vec![4]),
        (mapping + 34, vec![9]), (mapping + 35, vec![1]), (mapping + 39, vec![0xff; 4]),
    ] {
        let mut bad = wire.clone();
        bad[at..at + replacement.len()].copy_from_slice(&replacement);
        reject(&bad);
    }
    let mut bad = encode(V9Message::CodeSnapshotCapture(request()));
    bad[HEADER_BYTES + 4 + 21..HEADER_BYTES + 4 + 29].copy_from_slice(&TEXT.start.to_le_bytes());
    reject(&bad);
    let mut bad = encode(V9Message::CoverageBitmap(WINDOW));
    bad[HEADER_BYTES..HEADER_BYTES + 8].fill(0xff);
    reject(&bad);
    let mut bad = encode(V9Message::DrainMappingsResponse(batch()));
    bad[HEADER_BYTES..HEADER_BYTES + 8].fill(0xff);
    reject(&bad);
    let mut bad = encode(V9Message::DrainMappings);
    bad[8..12].copy_from_slice(&1u32.to_le_bytes());
    bad.push(0);
    reject(&bad);
    bad[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
    reject(&bad);
}

#[test]
fn invalid_local_v9_messages_never_write_a_partial_frame() {
    let reject = |message| {
        let mut out = vec![];
        assert!(matches!(write_versioned(&mut out, ARCH, IrpbVersion::V9, &Message::V9(message)), Err(RuntimeError::Protocol(_))));
        assert!(out.is_empty());
    };
    let mut over = request();
    over.spans[0].span.len = crate::MAX_SNAPSHOT_BYTES + 1;
    reject(V9Message::CodeSnapshotCapture(over));
    let mut wrong = capture(CoverageKind::StopBoundaryOnly);
    wrong.spans[0].bytes.pop();
    reject(V9Message::CodeSnapshotCaptureResponse(wrong));
    let mut invalid = batch();
    if let MappingChange::MappingReplaced { prior, .. } = &mut invalid.events[2].change {
        prior.push(prior[0]);
    }
    reject(V9Message::DrainMappingsResponse(invalid));
    let mut decreasing = batch();
    decreasing.events[1].epoch = Epoch(5);
    reject(V9Message::DrainMappingsResponse(decreasing));
    let hit = CoverageHit { pc: Coord { context: 0, addr: TEXT.start }, count: 1 };
    for hits in [vec![hit, hit], vec![CoverageHit { count: 0, ..hit }], vec![CoverageHit { pc: Coord { context: 1, ..hit.pc }, ..hit }]] {
        reject(V9Message::CoverageBitmapResponse(CoverageBitmap { window: WINDOW, hits }));
    }
}
