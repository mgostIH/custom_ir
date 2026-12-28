//! # IRPB v8 wire format
//!
//! IRPB v9 is a separately negotiated superset; see [`IrpbVersion`] and
//! [`V9Message`]. The default codec and unversioned APIs are strictly v8.
//!
//! One ordered request/response at a time, with `Hello` first. All numbers are
//! fixed-width little-endian, signed numbers use two's complement, and there
//! is no alignment padding. Header offsets: `0..4` ASCII `IRPB`, `4` version
//! `8`, `5` message tag, `6..8` flags (`u16`, zero in v8), `8..12` body size
//! (`u32`, at most 16 MiB), then exactly that many body bytes. The message tag
//! is not repeated in the body. `Error` ends the exchange, not the session;
//! malformed framing closes the stream. Unknown tags/flags are rejected.
//!
//! ```text
//! tag  request body                      tag  response body
//! 01   Hello: target, sha1, static:u64    81   HelloResponse: image, capabilities:u16, vec<LoadedObject>, AttestationReport
//! 02   Snapshot: StateQuery              82   SnapshotResponse: PartialState
//! 03   Install: ProbeSpec                83   InstallResponse: ProbeId
//! 04   Remove: ProbeId                   84   RemoveResponse: empty
//! 05   Run: RunUntil                     85   RunResponse: StopReport
//! 06   DrainEvents: empty                86   DrainEventsResponse: more:bool, vec<RuntimeEvent>
//! 07   Apply: StateDelta                 87   ApplyResponse: empty
//! 08   Checkpoint: empty                 88   CheckpointResponse: CheckpointId
//! 09   Restore: CheckpointId             89   RestoreResponse: empty
//! 0a   ReleaseCheckpoint: CheckpointId   8a   ReleaseCheckpointResponse: empty
//! 0b   ListThreads: empty                8b   ListThreadsResponse: vec<ThreadInfo>
//! 0c   SelectThread: string              8c   SelectThreadResponse: empty
//! 0d   Interrupt: empty                  8d   InterruptResponse: StopReport
//! 0e   QueryAttestation: empty           8e   QueryAttestationResponse: AttestationReport
//!                                         ff   Error: RuntimeError
//! ```
//!
//! Capabilities: observe `1`, mutate `2`, reversible `4`, hardware watchpoints
//! `8`, async interrupt `16`, threads `32`; observing is required, the other
//! bits are independent. Hardware watchpoints advertise a mechanism, not
//! permission to install probes.
//! There is no implicit request retry. End the session by closing the stream.
//! A drain page commits only after its complete frame is written; `more` asks
//! the client for a further page (at most 1024 per drain). An unencodable head
//! observation is discarded and reported as a framed error so later events
//! can still be drained. This implementation bounds a buffered drain to 8 MiB
//! of retained observations and targets 4 MiB per page (one larger event can
//! occupy its own page). A backend batch over the buffered drain budget is
//! rejected with `EventQueueFull`. Snapshot errors do not close the session.
//! Independent collection limits are 32 projections per probe, 128 rows per
//! register map, 4096 segments per memory map, 16384 events per drain page,
//! and 4096 elements for other non-byte collections. Byte blobs/strings are
//! bounded by the frame size. Each probe slice is limited to 64 KiB; the sum
//! of requested snapshot data (including pointer chase cells) and snapshot
//! memory itself is limited to 4 MiB. Snapshot IDs and notes are limited to
//! 64 KiB each. Implementations additionally bound decoded heap
//! (48 MiB in this implementation). Events from the same causal occurrence
//! share an epoch; the order within it is preserved.
//!
//! Primitive encodings:
//! - Tags, booleans and option presence are `u8`. Booleans are `0`/`1`;
//!   `Option<T>` is `0` alone or `1,T`. A vector/blob/string starts with a
//!   `u32` element/byte count. Strings are UTF-8. Tuples concatenate fields.
//! - `MachineTarget` is three `u8` tags: ISA (1 x86-64, 2 GBA, 3 MIPS O32),
//!   format (1 ELF, 2 PE, 3 GBA ROM, 4 N64, 5 raw), ABI (1 SysV, 2 Win64,
//!   3 AAPCS, 4 O32). Only bound triples are valid. SHA-1 is 20 raw bytes.
//!   `Width` is a positive `u16` bit count. `Bits` is `Width` followed by
//!   `ceil(width/8)` bytes, least significant byte first, unused bits zero.
//! - `RegId` is `u16`. x86 wire indices `0..17` (inclusive) are `rax, rbx,
//!   rcx, rdx, rsi, rdi, rbp, rsp, r8, r9, r10, r11, r12, r13, r14, r15,
//!   rip, rflags`. Corresponding IR IDs: `0,3,1,2,6,7,5,4,8,9,10,11,12,
//!   13,14,15,16,65535`. Other valid x86 IDs are `0x8000 | IR_ID`: flags
//!   `17..22`, MXCSR `23`, DF `24`, FS/GS base `25..26`, XMM `32..47`.
//!   GBA and MIPS use their native `RegId` number without a tag bit. A
//!   register map is `u32 count` and `(RegId,value)` rows, strictly ascending
//!   by **wire** ID. `rflags` is an aggregate bit vector, not IR register 17.
//! - `Coord` = `context:u32,static_addr:u64`; `AddrSpan` = `start:u64,len:u64`.
//!   `ProbeId`, `CheckpointId`, `Epoch` are `u64`; probe zero denotes a stop
//!   that is not attributed to an installed probe. Endianness tags are `0`
//!   little, `1` big (describing target memory, not wire byte order).
//! - `ReturnGoal`: 0 ABI, 1 static Coord, 2 register + encoding, 3 stack
//!   (SP, offset:i64, width, endian, encoding). Encoding 0 is a live return
//!   token, 1 a stored code pointer.
//! - `ImageContract` = target, digest, placement. `Placement` = static base
//!   `u64`, runtime base `u64`, vector of mapped runtime `AddrSpan` values.
//!   Non-code addresses in queries, memory and watch spans are runtime values.
//!   `TargetAddr`: `0` followed by a module `Coord`, or `1` followed by external
//!   `context:u32,runtime_addr:u64`. Never reinterpret an external target as an RVA.
//! - `PartialState` = location (`TargetAddr`), register map of `Bits`, memory, epoch, vec<ChaseEnd>; memory
//!   is `u32 count` followed by `(addr:u64,writable:bool,blob)`, strictly
//!   ascending, nonoverlapping, nonempty, and coalesced by permission.
//!   `StateDelta` = register map of `Bits`, vector of `(addr:u64,blob)`, `u32 count` + `(port:u32,value:u64)` (ascending port IDs).
//!   `StateQuery` = vector of `RegId`, vector of `MemSpanQuery`.
//! - `ProbeSpec` = trigger, vector of projections, mode. `RuntimeEvent` =
//!   epoch, probe id, event payload. `StopReport` = location (`TargetAddr`), epoch, reason,
//!   steps `u64`, events_truncated `bool`. Memory access widths are **bytes**, not bits.
//!
//! - PointerChase = reg, vector of signed i64 displacements, ChaseMode, node_len:u32,
//!   width, endian, final offset:i64, final len:u32. Stop at null; each link
//!   captures max(node_len, pointer bytes) starting at the displaced cell.
//!   One ChaseEnd per query reports null, depth exhaustion, or the first
//!   unavailable runtime address (ReadablePrefix only). Required mode fails
//!   the snapshot on any missing non-null span.
//! - Stop, RegCapture and ProjectionOmitted carry a tagged location. MemAccess
//!   carries a canonical instruction, runtime address, width:u32, MemoryOp
//!   and optional WriteDelta (old blob, new blob). WatchHit instead carries
//!   the tagged post-trap location, watched span, filter and optional delta.
//!   Each delta blob covers exactly the indicated operation or watched span.
//! - A failed mutation that cannot guarantee rollback ends the session.
//!
//! All nested union discriminants and exact payload field order are specified
//! by the `union!` table below. `?`, `Vec`, `BTreeMap`, scalar sizes and tuples
//! in its referenced public types use the primitive encodings above. Three
//! details are worth noting: widths of pointer query fields declared as `Width`
//! are bit counts; diagnostic strings are never used as discriminants; module
//! vptrs are canonical static addresses, while external vptrs remain raw.
//! In `WireError`, register error payloads use raw IR IDs (`u16`) so the
//! error can identify a value that does not name a valid wire register.
//! Checkpoint budget error counts and byte sizes are `u64`.

use std::{collections::VecDeque, io::{self, Read, Write}};

use ir_core::ast::{Endian, TrapReason};

use arch_common::{AbiId, BinaryFormat, Isa, MachineTarget, TargetProfile};
use crate::TokenEncoding;
use crate::{AccessKind, AddrSpan, AttestationReport, Boundary, Capability, ChaseEnd, ChaseMode, CheckpointId, CodeGeneration, Coord, Epoch, EvidenceLevel, EventPayload, FaultKind, ImageContract, ImageDigest, LoadedObject, MAX_ATTESTATION_DETAIL_BYTES, MAX_THREADS, MAX_THREAD_ID_BYTES, MemSpanQuery, MemoryOp, ObjectId, ObjectOffset, ObservedVptr, PartialState, Placement, ProbeId, ProbeMode, ProbeSpec, Projection, ProjectionFailure, ProtocolError, ReturnGoal, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TargetAddr, ThreadInfo, TraceLoss, TransferKind, Trigger, WriteDelta, validate_thread_id};

mod codec;
use codec::{Decoder, Encoder, Result, Wire};
pub use crate::{MAX_MEM_SEGMENTS, MAX_PROJECTIONS_PER_PROBE};
use crate::event::MAX_SNAPSHOT_TEXT_BYTES;
pub use codec::{native_register, wire_register};

pub const MAGIC: [u8; 4] = *b"IRPB";
pub const VERSION: u8 = 8;
pub const PROTOCOL_VERSION: u8 = VERSION;
pub const PROTOCOL_VERSION_V9: u8 = 9;
/// Client offer for child-process transports. Absent or unknown means v8.
pub const IRPB_MAX_VERSION: &str = "IRPB_MAX_VERSION";

/// V8 Hello has no extension slot. Offer the maximum version when opening
/// the channel (for child adapters, via `IRPB_MAX_VERSION`), then send an
/// unchanged v8 Hello. The HelloResponse header selects the common version.
/// Both directions pin it for every subsequent frame. Never probe a legacy
/// peer with an unknown frame or retry an execution request.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[repr(u8)]
pub enum IrpbVersion {
    #[default]
    V8 = VERSION,
    V9 = PROTOCOL_VERSION_V9,
}

impl IrpbVersion {
    pub fn controller_offer() -> Self {
        match std::env::var(IRPB_MAX_VERSION).as_deref() {
            Ok("9") => Self::V9,
            _ => Self::V8,
        }
    }

    pub const fn negotiate(self, peer: Self) -> Self {
        match (self, peer) {
            (Self::V9, Self::V9) => Self::V9,
            (Self::V8, _) | (_, Self::V8) => Self::V8,
        }
    }
}
pub const HEADER_BYTES: usize = 12;
pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_REGS_PER_MAP: usize = 128;
pub const MAX_DRAIN_PAGES: usize = 1024;
pub const MAX_EVENTS_PER_DRAIN: usize = 16384;
pub const CAP_OBSERVE: u16 = 1;
pub const CAP_MUTATE: u16 = 2;
pub const CAP_REVERSIBLE: u16 = 4;
pub const CAP_HW_WATCHPOINT: u16 = 8;
pub const CAP_ASYNC_INTERRUPT: u16 = 16;
pub const CAP_THREADS: u16 = 32;
const CAP_MASK: u16 = CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE | CAP_HW_WATCHPOINT | CAP_ASYNC_INTERRUPT | CAP_THREADS;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Capabilities(u16);

impl Capabilities {
    pub const fn from_bits(bits: u16) -> Result<Self> {
        if bits & !CAP_MASK == 0 { Ok(Self(bits)) } else { Err(ProtocolError::InvalidValue) }
    }
    pub const fn bits(self) -> u16 { self.0 }
    pub const fn supports(self, c: Capability) -> bool {
        let bit = match c {
            Capability::Observe => CAP_OBSERVE,
            Capability::Mutate => CAP_MUTATE,
            Capability::Reversible => CAP_REVERSIBLE,
            Capability::HardwareWatchpoint => CAP_HW_WATCHPOINT,
            Capability::AsyncInterrupt => CAP_ASYNC_INTERRUPT,
            Capability::Threads => CAP_THREADS,
        };
        self.0 & bit != 0
    }
}

#[derive(Debug)]
pub enum Message {
    Hello { target: MachineTarget, sha1: ImageDigest, static_base: u64 },
    HelloResponse { contract: ImageContract, capabilities: Capabilities, objects: Vec<LoadedObject>, attestation: AttestationReport },
    Snapshot(StateQuery),
    SnapshotResponse(PartialState),
    Install(ProbeSpec),
    InstallResponse(ProbeId),
    Remove(ProbeId),
    RemoveResponse,
    Run(RunUntil),
    RunResponse(StopReport),
    DrainEvents,
    DrainEventsResponse { more: bool, events: Vec<RuntimeEvent> },
    Apply(StateDelta),
    ApplyResponse,
    Checkpoint,
    CheckpointResponse(CheckpointId),
    Restore(CheckpointId),
    RestoreResponse,
    ReleaseCheckpoint(CheckpointId),
    ReleaseCheckpointResponse,
    ListThreads,
    ListThreadsResponse(Vec<ThreadInfo>),
    SelectThread(String),
    SelectThreadResponse,
    Interrupt,
    InterruptResponse(StopReport),
    QueryAttestation,
    QueryAttestationResponse(AttestationReport),
    V9(V9Message),
    Error(RuntimeError),
}

macro_rules! structure {
    ($type:ty { $($f:ident),+ $(,)? }) => {
        impl Wire for $type {
            fn put(&self, out: &mut Encoder) -> Result<()> { $(self.$f.put(out)?;)+ Ok(()) }
            fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self { $($f: Wire::get(input)?,)+ }) }
        }
    };
    ($type:ty, $inner:ty) => {
        impl Wire for $type {
            fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out) }
            fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self(<$inner>::get(input)?)) }
        }
    };
}

macro_rules! union {
    ($type:ty, $bad:expr, {$($tag:literal => $variant:ident $(($($tuple:ident),+))? $({$($field:ident),+})?),+ $(,)?} $(, $limit:expr)?) => {
        impl Wire for $type {
            $(const MAX_ELEMENTS: usize = $limit;)?
            fn known_tag(tag: u8) -> bool { [$($tag),+].contains(&tag) }
            fn get_tag(tag: u8, input: &mut Decoder<'_>) -> Result<Self> {
                let _ = &input;
                match tag {
                    $($tag => Ok(Self::$variant $(( $({ let _ = stringify!($tuple); Wire::get(input)? }),+ ))? $({$($field: Wire::get(input)?,)+})?),)+
                    _ => Err($bad(tag)),
                }
            }
            fn put(&self, out: &mut Encoder) -> Result<()> {
                match self {
                    $(Self::$variant $(($($tuple),+))? $({$($field),+})? => {
                        ($tag as u8).put(out)?;
                        $($($tuple.put(out)?;)+)?
                        $($($field.put(out)?;)+)?
                    })+
                }
                Ok(())
            }
            fn get(input: &mut Decoder<'_>) -> Result<Self> { Self::get_tag(u8::get(input)?, input) }
        }
    };
}

const fn invalid(_: u8) -> ProtocolError { ProtocolError::InvalidValue }

mod v9;
pub use v9::V9Message;

structure!(Coord { context, addr });
structure!(Epoch, u64);
structure!(ProbeId, u64);
structure!(CheckpointId, u64);
structure!(ImageContract { target, sha1, placement });
structure!(Placement { static_base, runtime_base, mapping_spans });
structure!(StateDelta { regs, mem, inputs });
structure!(WriteDelta { old_bytes, new_bytes });
structure!(StopReport { location, epoch, reason, steps, events_truncated });

fn validate_location(arch: MachineTarget, location: TargetAddr, regs: &std::collections::BTreeMap<ir_core::ast::RegId, ir_core::ast::Bits>, placement: Option<&Placement>) -> Result<()> {
    match location {
        TargetAddr::Module(coord) => crate::contract::validate_position(arch, coord, regs, placement).map_err(|_| ProtocolError::InvalidValue),
        TargetAddr::External { context, addr } => {
            if regs.get(&arch.bank().pc).is_some_and(|pc| pc.low_u64() != addr) {
                return Err(ProtocolError::InvalidValue);
            }
            crate::contract::validate_position(arch, Coord { context, addr }, regs, None)
                .map_err(|_| ProtocolError::InvalidValue)
        }
    }
}

impl Wire for PartialState {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        validate_location(out.arch, self.location, &self.regs, None)?;
        self.location.put(out)?;
        self.regs.put(out)?;
        self.mem.put(out)?;
        self.epoch.put(out)?;
        self.chase_ends.put(out)
    }

    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let location = Wire::get(input)?;
        let regs = Wire::get(input)?;
        validate_location(input.arch, location, &regs, input.placement)?;
        Ok(Self { location, regs, mem: Wire::get(input)?, epoch: Wire::get(input)?, chase_ends: Wire::get(input)? })
    }
}

impl Wire for StateQuery {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        validate_query(self)?;
        self.regs.put(out)?;
        self.mem_spans.put(out)
    }

    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let query = Self { regs: Wire::get(input)?, mem_spans: Wire::get(input)? };
        validate_query(&query)?;
        Ok(query)
    }
}

fn validate_query(query: &StateQuery) -> Result<()> {
    query.validate().map_err(|error| {
        if let RuntimeError::FrameTooLarge(bytes) = error { ProtocolError::Oversized(bytes) } else { ProtocolError::InvalidValue }
    })
}

impl Wire for ProbeSpec {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.validate_for_arch(out.arch).map_err(|_| ProtocolError::InvalidValue)?;
        self.trigger.put(out)?;
        self.projections.put(out)?;
        self.mode.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let spec = Self { trigger: Wire::get(input)?, projections: Wire::get(input)?, mode: Wire::get(input)? };
        spec.validate_for_arch(input.arch).map_err(|_| ProtocolError::InvalidValue)?;
        Ok(spec)
    }
}

fn validate_payload(payload: &EventPayload) -> Result<()> {
    if let EventPayload::Snapshot { id, note, .. } = payload
        && let Some(len) = std::iter::once(id.len()).chain(note.as_ref().map(String::len)).find(|&n| n > MAX_SNAPSHOT_TEXT_BYTES)
    {
        return Err(ProtocolError::Oversized(len as u64));
    }
    let invalid_delta = |delta: &Option<WriteDelta>, len: u64, writes: bool| {
        delta.as_ref().is_some_and(|d| !writes || d.old_bytes.len() as u64 != len || d.new_bytes.len() as u64 != len)
    };
    if let EventPayload::MemAccess { addr, width, kind, delta, .. } = payload
        && (*width == 0 || *width > u32::from(u16::MAX.div_ceil(8)) || addr.checked_add(u64::from(*width)).is_none()
            || invalid_delta(delta, u64::from(*width), *kind == MemoryOp::Write)) {
        return Err(ProtocolError::InvalidValue);
    }
    if let EventPayload::WatchHit { watched, trigger, delta, .. } = payload
        && (watched.validate().is_err() || invalid_delta(delta, watched.len, trigger.writes())) {
        return Err(ProtocolError::InvalidValue);
    }
    Ok(())
}

impl Wire for RuntimeEvent {
    const MAX_ELEMENTS: usize = MAX_EVENTS_PER_DRAIN;
    fn put(&self, out: &mut Encoder) -> Result<()> {
        validate_payload(&self.payload)?;
        self.epoch.put(out)?;
        self.probe_id.put(out)?;
        self.payload.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let event = Self { epoch: Wire::get(input)?, probe_id: Wire::get(input)?, payload: Wire::get(input)? };
        validate_payload(&event.payload)?;
        Ok(event)
    }
}

impl Wire for Capabilities {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Self::from_bits(u16::get(input)?) }
}

impl Wire for ObjectId {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self(u32::get(input)?)) }
}

impl Wire for ObjectOffset {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self(u64::get(input)?)) }
}

structure!(CodeGeneration, u64);

union!(EvidenceLevel, invalid, {
    0 => Diverged,
    1 => Unverified,
    2 => Sampled,
    3 => VerifiedAtStop,
    4 => VerifiedInterval,
});

fn bounded_string(input: &mut Decoder<'_>, max: usize) -> Result<String> {
    let bytes = input.blob(max)?;
    String::from_utf8(bytes).map_err(|_| ProtocolError::InvalidUtf8)
}

fn validate_thread_list(threads: &[ThreadInfo]) -> Result<()> {
    let mut seen = std::collections::BTreeSet::new();
    let mut current_count = 0usize;
    for t in threads {
        t.validate().map_err(|_| ProtocolError::InvalidValue)?;
        if !seen.insert(t.id.as_str()) {
            return Err(ProtocolError::InvalidValue);
        }
        if t.current {
            current_count += 1;
            if current_count > 1 {
                return Err(ProtocolError::InvalidValue);
            }
        }
    }
    Ok(())
}

impl Wire for AttestationReport {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.validate().map_err(|_| ProtocolError::InvalidValue)?;
        self.evidence_level.put(out)?;
        self.code_generation.put(out)?;
        self.verified_bytes.put(out)?;
        self.total_exec_bytes.put(out)?;
        self.detail.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let evidence_level = Wire::get(input)?;
        let code_generation = Wire::get(input)?;
        let verified_bytes = Wire::get(input)?;
        let total_exec_bytes = Wire::get(input)?;
        let detail = match u8::get(input)? {
            0 => None,
            1 => Some(bounded_string(input, MAX_ATTESTATION_DETAIL_BYTES)?),
            _ => return Err(ProtocolError::InvalidValue),
        };
        let report = Self {
            evidence_level,
            code_generation,
            verified_bytes,
            total_exec_bytes,
            detail,
        };
        report.validate().map_err(|_| ProtocolError::InvalidValue)?;
        Ok(report)
    }
}

impl Wire for ThreadInfo {
    const MAX_ELEMENTS: usize = MAX_THREADS;
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.validate().map_err(|_| ProtocolError::InvalidValue)?;
        if let Some(loc) = self.location {
            validate_location(out.arch, loc, &std::collections::BTreeMap::new(), None)?;
        }
        self.id.put(out)?;
        self.current.put(out)?;
        self.location.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let id = bounded_string(input, MAX_THREAD_ID_BYTES)?;
        let current = Wire::get(input)?;
        let location: Option<TargetAddr> = Wire::get(input)?;
        if let Some(loc) = location {
            validate_location(input.arch, loc, &std::collections::BTreeMap::new(), input.placement)?;
        }
        let info = Self { id, current, location };
        info.validate().map_err(|_| ProtocolError::InvalidValue)?;
        Ok(info)
    }
}

impl Wire for LoadedObject {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.id.put(out)?;
        self.digest.put(out)?;
        self.runtime_base.put(out)?;
        self.spans.put(out)?;
        self.name.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let object = Self {
            id: Wire::get(input)?,
            digest: Wire::get(input)?,
            runtime_base: Wire::get(input)?,
            spans: Wire::get(input)?,
            name: Wire::get(input)?,
        };
        object.validate().map_err(|_| ProtocolError::InvalidValue)?;
        Ok(object)
    }
}

impl Wire for Message {
    fn known_tag(tag: u8) -> bool {
        matches!(tag, 0x01..=0x0e | 0x81..=0x8e | 0xff)
    }
    fn get_tag(tag: u8, input: &mut Decoder<'_>) -> Result<Self> {
        match tag {
            0x01 => Ok(Self::Hello { target: Wire::get(input)?, sha1: Wire::get(input)?, static_base: Wire::get(input)? }),
            0x81 => Ok(Self::HelloResponse { contract: Wire::get(input)?, capabilities: Wire::get(input)?, objects: Wire::get(input)?, attestation: Wire::get(input)? }),
            0x02 => Ok(Self::Snapshot(Wire::get(input)?)),
            0x82 => Ok(Self::SnapshotResponse(Wire::get(input)?)),
            0x03 => Ok(Self::Install(Wire::get(input)?)),
            0x83 => Ok(Self::InstallResponse(Wire::get(input)?)),
            0x04 => Ok(Self::Remove(Wire::get(input)?)),
            0x84 => Ok(Self::RemoveResponse),
            0x05 => Ok(Self::Run(Wire::get(input)?)),
            0x85 => Ok(Self::RunResponse(Wire::get(input)?)),
            0x06 => Ok(Self::DrainEvents),
            0x86 => Ok(Self::DrainEventsResponse { more: Wire::get(input)?, events: Wire::get(input)? }),
            0x07 => Ok(Self::Apply(Wire::get(input)?)),
            0x87 => Ok(Self::ApplyResponse),
            0x08 => Ok(Self::Checkpoint),
            0x88 => Ok(Self::CheckpointResponse(Wire::get(input)?)),
            0x09 => Ok(Self::Restore(Wire::get(input)?)),
            0x89 => Ok(Self::RestoreResponse),
            0x0a => Ok(Self::ReleaseCheckpoint(Wire::get(input)?)),
            0x8a => Ok(Self::ReleaseCheckpointResponse),
            0x0b => Ok(Self::ListThreads),
            0x8b => {
                let threads: Vec<ThreadInfo> = Wire::get(input)?;
                validate_thread_list(&threads)?;
                Ok(Self::ListThreadsResponse(threads))
            }
            0x0c => {
                let id = bounded_string(input, MAX_THREAD_ID_BYTES)?;
                validate_thread_id(&id).map_err(|_| ProtocolError::InvalidValue)?;
                Ok(Self::SelectThread(id))
            }
            0x8c => Ok(Self::SelectThreadResponse),
            0x0d => Ok(Self::Interrupt),
            0x8d => {
                let stop: StopReport = Wire::get(input)?;
                validate_location(input.arch, stop.location, &std::collections::BTreeMap::new(), input.placement)?;
                Ok(Self::InterruptResponse(stop))
            }
            0x0e => Ok(Self::QueryAttestation),
            0x8e => Ok(Self::QueryAttestationResponse(Wire::get(input)?)),
            0xff => Ok(Self::Error(Wire::get(input)?)),
            _ => {
                let message = V9Message::get_tag(tag, input)?;
                message.validate(input.arch)?;
                Ok(Self::V9(message))
            }
        }
    }
    fn put(&self, out: &mut Encoder) -> Result<()> {
        match self {
            Self::Hello { target, sha1, static_base } => { 0x01u8.put(out)?; target.put(out)?; sha1.put(out)?; static_base.put(out) }
            Self::HelloResponse { contract, capabilities, objects, attestation } => { 0x81u8.put(out)?; contract.put(out)?; capabilities.put(out)?; objects.put(out)?; attestation.put(out) }
            Self::Snapshot(query) => { 0x02u8.put(out)?; query.put(out) }
            Self::SnapshotResponse(state) => { 0x82u8.put(out)?; state.put(out) }
            Self::Install(spec) => { 0x03u8.put(out)?; spec.put(out) }
            Self::InstallResponse(id) => { 0x83u8.put(out)?; id.put(out) }
            Self::Remove(id) => { 0x04u8.put(out)?; id.put(out) }
            Self::RemoveResponse => 0x84u8.put(out),
            Self::Run(goal) => { 0x05u8.put(out)?; goal.put(out) }
            Self::RunResponse(stop) => { 0x85u8.put(out)?; stop.put(out) }
            Self::DrainEvents => 0x06u8.put(out),
            Self::DrainEventsResponse { more, events } => { 0x86u8.put(out)?; more.put(out)?; events.put(out) }
            Self::Apply(delta) => { 0x07u8.put(out)?; delta.put(out) }
            Self::ApplyResponse => 0x87u8.put(out),
            Self::Checkpoint => 0x08u8.put(out),
            Self::CheckpointResponse(id) => { 0x88u8.put(out)?; id.put(out) }
            Self::Restore(id) => { 0x09u8.put(out)?; id.put(out) }
            Self::RestoreResponse => 0x89u8.put(out),
            Self::ReleaseCheckpoint(id) => { 0x0au8.put(out)?; id.put(out) }
            Self::ReleaseCheckpointResponse => 0x8au8.put(out),
            Self::ListThreads => 0x0bu8.put(out),
            Self::ListThreadsResponse(threads) => {
                validate_thread_list(threads)?;
                0x8bu8.put(out)?;
                threads.put(out)
            }
            Self::SelectThread(id) => {
                validate_thread_id(id).map_err(|_| ProtocolError::InvalidValue)?;
                0x0cu8.put(out)?;
                id.put(out)
            }
            Self::SelectThreadResponse => 0x8cu8.put(out),
            Self::Interrupt => 0x0du8.put(out),
            Self::InterruptResponse(stop) => {
                validate_location(out.arch, stop.location, &std::collections::BTreeMap::new(), None)?;
                0x8du8.put(out)?;
                stop.put(out)
            }
            Self::QueryAttestation => 0x0eu8.put(out),
            Self::QueryAttestationResponse(attestation) => { 0x8eu8.put(out)?; attestation.put(out) }
            Self::V9(message) => { message.validate(out.arch)?; message.put(out) }
            Self::Error(error) => { 0xffu8.put(out)?; error.put(out) }
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Self::get_tag(u8::get(input)?, input) }
}
union!(Isa, invalid, { 1 => X86_64, 2 => Gba, 3 => MipsO32 });
union!(BinaryFormat, invalid, { 1 => Elf, 2 => Pe, 3 => GbaRom, 4 => N64, 5 => Raw });
union!(AbiId, invalid, { 1 => SysV, 2 => Win64, 3 => Aapcs, 4 => O32 });

impl Wire for MachineTarget {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.profile().isa().put(out)?;
        self.profile().format().put(out)?;
        self.abi_id().put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let profile = TargetProfile::for_format(Isa::get(input)?, BinaryFormat::get(input)?)
            .ok_or(ProtocolError::InvalidValue)?;
        Self::bind(profile, AbiId::get(input)?).map_err(|_| ProtocolError::InvalidValue)
    }
}
union!(Endian, invalid, { 0 => Little, 1 => Big });
union!(Capability, invalid, { 0 => Observe, 1 => Mutate, 2 => Reversible, 3 => HardwareWatchpoint, 4 => AsyncInterrupt, 5 => Threads });
union!(MemoryOp, invalid, { 0 => Read, 1 => Write });
union!(AccessKind, invalid, { 0 => Read, 1 => Write, 2 => ReadWrite });
union!(TransferKind, invalid, { 0 => IndirectCall, 1 => IndirectJump, 2 => DirectCall });
union!(ChaseMode, invalid, { 0 => Required, 1 => ReadablePrefix });
union!(ChaseEnd, invalid, { 0 => Null, 1 => DepthLimit, 2 => Unavailable(addr) });
union!(MemSpanQuery, invalid, {
    0 => Absolute(span), 1 => RegRelative { reg, offset, len },
    2 => PointerChase { reg, offsets, mode, node_len, width, endian, offset, len },
});
union!(Trigger, invalid, { 0 => Exec(coord), 1 => Transfer { at, kind }, 2 => MemAccess { span, access }, 3 => CallBoundary(coord) });
union!(Projection, invalid, {
    0 => Count, 1 => Regs(regs), 2 => TransferTarget,
    3 => ReceiverVptr { reg, offset, vptr_offset }, 4 => MemSlice { base, offset, len }, 5 => WriteDelta,
}, MAX_PROJECTIONS_PER_PROBE);
union!(ProbeMode, invalid, { 0 => Stream, 1 => Break });
union!(RunUntil, invalid, { 0 => Steps(steps), 1 => Trigger(id), 2 => Return(boundary), 3 => Exit });
union!(TokenEncoding, invalid, { 0 => ReturnToken, 1 => StoredCodePointer });
impl Wire for ReturnGoal {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.source(out.arch)?;
        match self {
            Self::Abi => 0u8.put(out),
            Self::Address(at) => { 1u8.put(out)?; at.put(out) }
            Self::Register { reg, encoding } => { 2u8.put(out)?; reg.put(out)?; encoding.put(out) }
            Self::StackSlot { sp, offset, width, endian, encoding } => {
                3u8.put(out)?;
                sp.put(out)?;
                offset.put(out)?;
                width.put(out)?;
                endian.put(out)?;
                encoding.put(out)
            }
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let goal = match u8::get(input)? {
            0 => Self::Abi,
            1 => Self::Address(Wire::get(input)?),
            2 => Self::Register { reg: Wire::get(input)?, encoding: Wire::get(input)? },
            3 => Self::StackSlot {
                sp: Wire::get(input)?, offset: Wire::get(input)?, width: Wire::get(input)?,
                endian: Wire::get(input)?, encoding: Wire::get(input)?,
            },
            _ => return Err(ProtocolError::InvalidValue),
        };
        goal.source(input.arch)?;
        Ok(goal)
    }
}
union!(TrapReason, invalid, { 0 => Unimplemented, 1 => FpSubnormal, 2 => FpRoundingMode, 3 => FpControlState, 4 => Arch(code) });
union!(FaultKind, invalid, {
    0 => Syscall, 1 => UnmodeledOp, 2 => Trap(reason), 3 => MissingRegister(reg), 4 => RegisterWidth(reg),
    5 => ReadOnlyMemory(span), 6 => MisalignedMemory(span), 7 => InvalidAddress, 8 => ReturnAddressMismatch,
    9 => Signal(number),
});
union!(TargetAddr, invalid, { 0 => Module(coord), 1 => External { context, addr } });
union!(Boundary, invalid, { 0 => ExternalCall(target), 1 => ExternalJump(target), 2 => UnmappedCode(target), 3 => HostOp(coord), 4 => Interrupt(target) });
union!(ProjectionFailure, invalid, { 0 => MissingRegister(reg), 1 => MissingMemorySpan(span), 2 => InvalidAddress(addr), 3 => CaptureTooLarge });
union!(TraceLoss, invalid, { 0 => ExternalVptrWithoutSample, 1 => MipsSnapshot });
union!(StopReason, invalid, {
    0 => StepLimit, 1 => ProbeHit(id), 2 => Returned(coord), 3 => Exited(code), 4 => Fault(kind), 5 => ExternalBoundary(coord), 6 => MissingMemorySpan(span), 7 => Interrupted, 8 => SignalStop(number),
});
union!(ObservedVptr, invalid, { 0 => Module(addr), 1 => External(addr) });
union!(EventPayload, invalid, {
    0 => Hit { coord, regs },
    1 => Transfer { src, dst, kind, vptr, vptr_offset, owner },
    2 => MemAccess { coord, addr, width, kind, delta },
    3 => CallSample { site, callee, regs, return_reg, owner },
    4 => VptrSample { site, receiver_addr, vptr, vptr_offset, vptr_at_load, owner },
    5 => Snapshot { id, state, note }, 6 => Stop { location, reason }, 7 => ProjectionOmitted { location, failure },
    8 => RegCapture { location, regs },
    9 => WatchHit { stop_location, watched, trigger, delta },
    10 => ObjectMapped { object },
});
union!(ProtocolError, invalid, {
    0 => WrongMagic, 1 => WrongVersion(version), 2 => UnknownMessage(tag), 3 => InvalidFlags(flags),
    4 => Oversized(len), 5 => Truncated, 6 => TrailingBytes, 7 => InvalidValue, 8 => InvalidUtf8,
    9 => UnexpectedResponse, 10 => Closed,
});

// Transport I/O errors have no portable OS error code; only the failure class crosses the wire.
#[derive(Debug)]
enum WireError {
    InvalidDigest,
    ArchitectureMismatch { expected: MachineTarget, actual: MachineTarget },
    DigestMismatch { expected: ImageDigest, actual: ImageDigest },
    StaticPlacementMismatch { expected: u64, actual: u64 },
    RuntimePlacementMismatch { expected: u64, actual: u64 },
    InvalidSpan(AddrSpan),
    InvalidAddress(u64),
    MissingMemorySpan(AddrSpan),
    ReadOnlyMemory(AddrSpan),
    MisalignedMemory(AddrSpan),
    ExternalBoundary(Boundary),
    MissingRegister(u16),
    RegisterWidth { reg: u16, expected: ir_core::ast::Width, actual: ir_core::ast::Width },
    UnknownRegister(u16),
    UnknownProbe(ProbeId),
    UnknownCheckpoint(CheckpointId),
    UnsupportedCapability(Capability),
    UnsupportedInputPort(u32),
    InvalidProbe,
    EpochExhausted,
    IdExhausted,
    InvalidProgram(Coord, String),
    Trace(String),
    Protocol(ProtocolError),
    RemoteIo,
    ContradictoryFlags(u16),
    UnexportableEvent { epoch: Epoch, reason: TraceLoss },
    FrameTooLarge(u64),
    StepBudgetExceeded { requested: u64, max_steps: u64 },
    InconsistentPosition(Coord),
    EventQueueFull,
    DrainPageLimit,
    CheckpointBudgetExceeded {
        limit_checkpoints: u64,
        limit_bytes: u64,
        active_checkpoints: u64,
        active_bytes: u64,
        requested_bytes: u64,
    },
    NonMonotonicEventEpoch { previous: Epoch, current: Epoch },
}

union!(WireError, invalid, {
    0 => InvalidDigest, 1 => ArchitectureMismatch { expected, actual }, 2 => DigestMismatch { expected, actual },
    3 => StaticPlacementMismatch { expected, actual }, 4 => RuntimePlacementMismatch { expected, actual },
    5 => InvalidSpan(span), 6 => InvalidAddress(addr), 7 => MissingMemorySpan(span), 8 => ReadOnlyMemory(span),
    9 => MisalignedMemory(span), 10 => ExternalBoundary(at), 11 => MissingRegister(reg),
    12 => RegisterWidth { reg, expected, actual }, 13 => UnknownRegister(reg), 14 => UnknownProbe(id),
    15 => UnknownCheckpoint(id), 16 => UnsupportedCapability(capability), 17 => InvalidProbe,
    18 => EpochExhausted, 19 => IdExhausted, 20 => InvalidProgram(at, diagnostic), 21 => Trace(diagnostic),
    22 => Protocol(error), 23 => RemoteIo, 24 => ContradictoryFlags(reg), 25 => UnexportableEvent { epoch, reason },
    26 => FrameTooLarge(len), 27 => StepBudgetExceeded { requested, max_steps },
    28 => InconsistentPosition(coord), 29 => EventQueueFull, 30 => DrainPageLimit,
    31 => CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes },
    32 => NonMonotonicEventEpoch { previous, current },
    33 => UnsupportedInputPort(port),
});

impl Wire for RuntimeError {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        let wire = match self {
            Self::InvalidDigest => WireError::InvalidDigest,
            &Self::ArchitectureMismatch { expected, actual } => WireError::ArchitectureMismatch { expected, actual },
            &Self::DigestMismatch { expected, actual } => WireError::DigestMismatch { expected, actual },
            &Self::StaticPlacementMismatch { expected, actual } => WireError::StaticPlacementMismatch { expected, actual },
            &Self::RuntimePlacementMismatch { expected, actual } => WireError::RuntimePlacementMismatch { expected, actual },
            &Self::InvalidSpan(span) => WireError::InvalidSpan(span),
            &Self::InvalidAddress(addr) => WireError::InvalidAddress(addr),
            &Self::MissingMemorySpan(span) => WireError::MissingMemorySpan(span),
            &Self::ReadOnlyMemory(span) => WireError::ReadOnlyMemory(span),
            &Self::MisalignedMemory(span) => WireError::MisalignedMemory(span),
            &Self::ExternalBoundary(at) => WireError::ExternalBoundary(at),
            Self::MissingRegister(reg) => WireError::MissingRegister(reg.0),
            &Self::RegisterWidth { reg, expected, actual } => WireError::RegisterWidth { reg: reg.0, expected, actual },
            Self::UnknownRegister(reg) => WireError::UnknownRegister(reg.0),
            Self::ContradictoryFlags(reg) => WireError::ContradictoryFlags(reg.0),
            &Self::UnexportableEvent { epoch, reason } => WireError::UnexportableEvent { epoch, reason },
            &Self::FrameTooLarge(len) => WireError::FrameTooLarge(len),
            &Self::StepBudgetExceeded { requested, max_steps } => WireError::StepBudgetExceeded { requested, max_steps },
            &Self::InconsistentPosition(coord) => WireError::InconsistentPosition(coord),
            Self::EventQueueFull => WireError::EventQueueFull,
            Self::DrainPageLimit => WireError::DrainPageLimit,
            &Self::CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes } =>
                WireError::CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes },
            &Self::NonMonotonicEventEpoch { previous, current } => WireError::NonMonotonicEventEpoch { previous, current },
            &Self::UnknownProbe(id) => WireError::UnknownProbe(id),
            &Self::UnknownCheckpoint(id) => WireError::UnknownCheckpoint(id),
            &Self::UnsupportedCapability(cap) => WireError::UnsupportedCapability(cap),
            &Self::UnsupportedInputPort(port) => WireError::UnsupportedInputPort(port),
            Self::InvalidProbe => WireError::InvalidProbe,
            Self::EpochExhausted => WireError::EpochExhausted,
            Self::IdExhausted => WireError::IdExhausted,
            &Self::Protocol(error) => WireError::Protocol(error),
            Self::Io(_) | Self::RemoteIo => WireError::RemoteIo,
            Self::InvalidProgram(at, text) => { 20u8.put(out)?; at.put(out)?; return text.put(out); }
            Self::Trace(text) => { 21u8.put(out)?; return text.put(out); }
        };
        wire.put(out)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(match WireError::get(input)? {
            WireError::InvalidDigest => Self::InvalidDigest,
            WireError::ArchitectureMismatch { expected, actual } => Self::ArchitectureMismatch { expected, actual },
            WireError::DigestMismatch { expected, actual } => Self::DigestMismatch { expected, actual },
            WireError::StaticPlacementMismatch { expected, actual } => Self::StaticPlacementMismatch { expected, actual },
            WireError::RuntimePlacementMismatch { expected, actual } => Self::RuntimePlacementMismatch { expected, actual },
            WireError::InvalidSpan(span) => Self::InvalidSpan(span),
            WireError::InvalidAddress(addr) => Self::InvalidAddress(addr),
            WireError::MissingMemorySpan(span) => Self::MissingMemorySpan(span),
            WireError::ReadOnlyMemory(span) => Self::ReadOnlyMemory(span),
            WireError::MisalignedMemory(span) => Self::MisalignedMemory(span),
            WireError::ExternalBoundary(at) => Self::ExternalBoundary(at),
            WireError::MissingRegister(reg) => Self::MissingRegister(ir_core::ast::RegId(reg)),
            WireError::RegisterWidth { reg, expected, actual } => Self::RegisterWidth { reg: ir_core::ast::RegId(reg), expected, actual },
            WireError::UnknownRegister(reg) => Self::UnknownRegister(ir_core::ast::RegId(reg)),
            WireError::ContradictoryFlags(reg) => Self::ContradictoryFlags(ir_core::ast::RegId(reg)),
            WireError::UnexportableEvent { epoch, reason } => Self::UnexportableEvent { epoch, reason },
            WireError::FrameTooLarge(len) => Self::FrameTooLarge(len),
            WireError::StepBudgetExceeded { requested, max_steps } => Self::StepBudgetExceeded { requested, max_steps },
            WireError::InconsistentPosition(coord) => Self::InconsistentPosition(coord),
            WireError::EventQueueFull => Self::EventQueueFull,
            WireError::DrainPageLimit => Self::DrainPageLimit,
            WireError::CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes } =>
                Self::CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes },
            WireError::NonMonotonicEventEpoch { previous, current } => Self::NonMonotonicEventEpoch { previous, current },
            WireError::UnknownProbe(id) => Self::UnknownProbe(id),
            WireError::UnknownCheckpoint(id) => Self::UnknownCheckpoint(id),
            WireError::UnsupportedCapability(cap) => Self::UnsupportedCapability(cap),
            WireError::UnsupportedInputPort(port) => Self::UnsupportedInputPort(port),
            WireError::InvalidProbe => Self::InvalidProbe,
            WireError::EpochExhausted => Self::EpochExhausted,
            WireError::IdExhausted => Self::IdExhausted,
            WireError::InvalidProgram(at, diagnostic) => Self::InvalidProgram(at, diagnostic),
            WireError::Trace(diagnostic) => Self::Trace(diagnostic),
            WireError::Protocol(error) => Self::Protocol(error),
            WireError::RemoteIo => Self::RemoteIo,
        })
    }
}

pub fn write_message(out: &mut impl Write, arch: MachineTarget, message: &Message) -> std::result::Result<(), RuntimeError> {
    write_versioned(out, arch, IrpbVersion::V8, message)
}

pub fn write_versioned(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, message: &Message) -> std::result::Result<(), RuntimeError> {
    if version == IrpbVersion::V8 && matches!(message, Message::V9(_)) {
        return Err(ProtocolError::WrongVersion(PROTOCOL_VERSION_V9).into());
    }
    write_encoded(out, arch, version, |encoder| message.put(encoder))
}

pub(super) fn write_capture(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, request: &crate::CodeSnapshotRequest) -> std::result::Result<(), RuntimeError> {
    if version != IrpbVersion::V9 { return Err(ProtocolError::WrongVersion(PROTOCOL_VERSION_V9).into()); }
    request.validate(arch)?;
    write_encoded(out, arch, version, |encoder| { 0x11u8.put(encoder)?; request.put(encoder) })
}

pub(super) fn write_snapshot(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, query: &StateQuery) -> std::result::Result<(), RuntimeError> {
    // Ask for the roots explicitly: peers may return only the named registers.
    // The client must be able to resolve every relative span from the response.
    let mut regs = std::borrow::Cow::Borrowed(&query.regs);
    for span in &query.mem_spans {
        if let MemSpanQuery::RegRelative { reg, .. } | MemSpanQuery::PointerChase { reg, .. } = span
            && !regs.contains(reg)
        {
            regs.to_mut().push(*reg);
        }
    }
    write_encoded(out, arch, version, |encoder| {
        0x02u8.put(encoder)?;
        regs.put(encoder)?;
        query.mem_spans.put(encoder)
    })
}

pub(super) fn write_apply(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, delta: &StateDelta) -> std::result::Result<(), RuntimeError> {
    write_encoded(out, arch, version, |encoder| { 0x07u8.put(encoder)?; delta.put(encoder) })
}

fn write_encoded(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, encode: impl FnOnce(&mut Encoder) -> Result<()>) -> std::result::Result<(), RuntimeError> {
    let mut encoder = Encoder::new(arch);
    encode(&mut encoder)?;
    write_frame(out, version, &encoder.bytes)
}

fn write_frame(out: &mut impl Write, version: IrpbVersion, bytes: &[u8]) -> std::result::Result<(), RuntimeError> {
    let (&tag, payload) = bytes.split_first().expect("message tag");
    let mut header = [0; HEADER_BYTES];
    header[..4].copy_from_slice(&MAGIC);
    header[4] = version as u8;
    header[5] = tag;
    header[8..].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    out.write_all(&header)?;
    out.write_all(payload)?;
    out.flush()?;
    Ok(())
}

/// Serialize directly from the server queue. No observation is removed until
/// the page has been encoded and completely written.
pub(super) fn write_event_page(out: &mut impl Write, arch: MachineTarget, version: IrpbVersion, events: &VecDeque<RuntimeEvent>) -> std::result::Result<usize, RuntimeError> {
    let mut encoder = Encoder::new(arch);
    encoder.raw(&[0x86, 0, 0, 0, 0, 0])?;
    let mut count = 0;
    for event in events.iter().take(MAX_EVENTS_PER_DRAIN) {
        let at = encoder.mark();
        if let Err(error) = encoder.charge(size_of::<RuntimeEvent>()).and_then(|()| event.put(&mut encoder)) {
            if count == 0 {
                return Err(if let ProtocolError::Oversized(len) = error { RuntimeError::FrameTooLarge(len) } else { error.into() });
            }
            encoder.rewind(at);
            break;
        }
        if count > 0 && encoder.bytes.len() > MAX_FRAME_BYTES / 4 {
            encoder.rewind(at);
            break;
        }
        count += 1;
    }
    encoder.bytes[1] = u8::from(count < events.len());
    encoder.bytes[2..6].copy_from_slice(&(count as u32).to_le_bytes());
    write_frame(out, version, &encoder.bytes)?;
    Ok(count)
}

/// Decode a frame without a session placement. Use `read_for_contract` to
/// additionally verify architectural PC values against canonical coordinates.
pub fn read_message(input: &mut impl Read, arch: MachineTarget) -> std::result::Result<Option<Message>, RuntimeError> {
    read_versioned(input, arch, IrpbVersion::V8)
}

pub fn read_versioned(input: &mut impl Read, arch: MachineTarget, version: IrpbVersion) -> std::result::Result<Option<Message>, RuntimeError> {
    read_expected(input, arch, version, None, |_| true)
}

/// Decode using the negotiated image placement. Returns `None` only at clean EOF.
pub fn read_for_contract(input: &mut impl Read, contract: &ImageContract) -> std::result::Result<Option<Message>, RuntimeError> {
    read_expected(input, contract.target, IrpbVersion::V8, Some(&contract.placement), |_| true)
}

pub(super) fn read_expected(input: &mut impl Read, arch: MachineTarget, version: IrpbVersion, placement: Option<&Placement>, allowed: impl FnOnce(u8) -> bool) -> std::result::Result<Option<Message>, RuntimeError> {
    Ok(read_frame(input, arch, placement, |v| v == version, allowed)?.map(|(_, message)| message))
}

pub(super) fn read_hello_response(input: &mut impl Read, arch: MachineTarget, offer: IrpbVersion) -> std::result::Result<(IrpbVersion, Message), RuntimeError> {
    read_frame(input, arch, None, |v| offer.negotiate(v) == v, |tag| matches!(tag, 0x81 | 0xff))?
        .ok_or(ProtocolError::Closed.into())
}

fn read_frame(input: &mut impl Read, arch: MachineTarget, placement: Option<&Placement>, accepts: impl FnOnce(IrpbVersion) -> bool, allowed: impl FnOnce(u8) -> bool) -> std::result::Result<Option<(IrpbVersion, Message)>, RuntimeError> {
    let mut header = [0; HEADER_BYTES];
    loop {
        match input.read(&mut header[..1]) {
            Ok(0) => return Ok(None),
            Ok(_) => break,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error.into()),
        }
    }
    fn exact(input: &mut impl Read, out: &mut [u8]) -> std::result::Result<(), RuntimeError> {
        input.read_exact(out).map_err(|error| if error.kind() == io::ErrorKind::UnexpectedEof { ProtocolError::Truncated.into() } else { error.into() })
    }
    exact(input, &mut header[1..])?;
    if header[..4] != MAGIC { return Err(ProtocolError::WrongMagic.into()); }
    let version = match header[4] {
        VERSION => IrpbVersion::V8,
        PROTOCOL_VERSION_V9 => IrpbVersion::V9,
        other => return Err(ProtocolError::WrongVersion(other).into()),
    };
    if !accepts(version) { return Err(ProtocolError::WrongVersion(header[4]).into()); }
    let flags = u16::from_le_bytes([header[6], header[7]]);
    if flags != 0 { return Err(ProtocolError::InvalidFlags(flags).into()); }
    if !Message::known_tag(header[5]) && !(version == IrpbVersion::V9 && V9Message::known_tag(header[5])) {
        return Err(ProtocolError::UnknownMessage(header[5]).into());
    }
    if !allowed(header[5]) { return Err(ProtocolError::UnexpectedResponse.into()); }
    let len = u32::from_le_bytes(header[8..].try_into().expect("fixed length"));
    if len as usize > MAX_FRAME_BYTES { return Err(ProtocolError::Oversized(u64::from(len)).into()); }
    let mut payload = vec![0; len as usize];
    exact(input, &mut payload)?;
    let mut decoder = Decoder::new(&payload, arch, placement);
    let message = Message::get_tag(header[5], &mut decoder)?;
    if !decoder.bytes.is_empty() { return Err(ProtocolError::TrailingBytes.into()); }
    Ok(Some((version, message)))
}
