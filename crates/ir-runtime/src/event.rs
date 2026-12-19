use std::collections::BTreeMap;

use ir_core::ast::{Bits, RegId};

use crate::{AccessKind, AddrSpan, Coord, Epoch, LoadedObject, PartialState, ProbeId, ProjectionFailure, StopReason, TargetAddr, TransferKind};

pub const MAX_QUEUED_EVENT_BYTES: usize = 8 * 1024 * 1024;
pub(crate) const MAX_SNAPSHOT_TEXT_BYTES: usize = 64 * 1024;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ObservedVptr {
    /// Canonical static address of a pointer into the contracted image.
    Module(u64),
    /// Raw runtime address, not a module coordinate.
    External(u64),
}

impl From<ObservedVptr> for ir_index::trace::Vptr {
    fn from(value: ObservedVptr) -> Self {
        match value { ObservedVptr::Module(n) => Self::Module(n), ObservedVptr::External(n) => Self::External(n) }
    }
}
impl From<ir_index::trace::Vptr> for ObservedVptr {
    fn from(value: ir_index::trace::Vptr) -> Self {
        match value { ir_index::trace::Vptr::Module(n) => Self::Module(n), ir_index::trace::Vptr::External(n) => Self::External(n) }
    }
}

/// Exact direction of a decoded operation, not a watch filter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryOp { Read, Write }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WriteDelta { pub old_bytes: Vec<u8>, pub new_bytes: Vec<u8> }

/// All observations of one causal occurrence share an epoch. Events within
/// that epoch are emitted in deterministic order; snapshots and stops delimit it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeEvent { pub epoch: Epoch, pub probe_id: ProbeId, pub payload: EventPayload }

impl RuntimeEvent {
    // Account for vector capacity, tree nodes and boxed wide register values
    // as well as payload bytes. Overcharging small rows bounds sparse captures.
    pub fn retained_bytes(&self) -> usize {
        let root = |count| if count == 0 { 0 } else { 512 };
        let regs_bytes = |regs: &BTreeMap<RegId, Bits>| {
            root(regs.len()) + regs.values().map(|value| 128 + usize::from(value.width().bits().div_ceil(8))).sum::<usize>()
        };
        size_of::<Self>() * 2 + match &self.payload {
            EventPayload::Hit { regs, .. } | EventPayload::RegCapture { regs, .. } => regs_bytes(regs),
            EventPayload::CallSample { regs, .. } => root(regs.len()) + regs.len() * 128,
            EventPayload::MemAccess { delta, .. } | EventPayload::WatchHit { delta, .. } =>
                delta.as_ref().map_or(0, |d| d.old_bytes.capacity() + d.new_bytes.capacity()),
            EventPayload::Snapshot { id, state, note } => {
                let segments = state.mem.segments();
                state.chase_ends.capacity() * size_of::<crate::ChaseEnd>() + id.capacity() + note.as_ref().map_or(0, String::capacity) + regs_bytes(&state.regs)
                    + root(segments.len()) + segments.map(|(_, seg)| 128 + seg.bytes.capacity()).sum::<usize>()
            }
            EventPayload::ObjectMapped { object } => object.name.as_ref().map_or(0, String::capacity) + object.spans.capacity() * size_of::<AddrSpan>(),
            EventPayload::Transfer { .. } | EventPayload::VptrSample { .. } | EventPayload::Stop { .. } | EventPayload::ProjectionOmitted { .. } => 0,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EventPayload {
    /// An executable instruction entry, not a side projection of another trigger.
    Hit { coord: Coord, regs: BTreeMap<RegId, Bits> },
    RegCapture { location: TargetAddr, regs: BTreeMap<RegId, Bits> },
    Transfer { src: Coord, dst: TargetAddr, kind: TransferKind, vptr: Option<ObservedVptr>, vptr_offset: Option<i64>, owner: Option<Coord> },
    MemAccess { coord: Coord, addr: u64, width: u32, kind: MemoryOp, delta: Option<WriteDelta> },
    /// A trap at the stopped PC. The trigger describes the configured filter,
    /// not a decoded direction, operand interval, or issuing instruction.
    WatchHit { stop_location: TargetAddr, watched: AddrSpan, trigger: AccessKind, delta: Option<WriteDelta> },
    CallSample { site: Coord, callee: TargetAddr, regs: BTreeMap<RegId, u64>, return_reg: Option<u64>, owner: Option<Coord> },
    VptrSample { site: Coord, receiver_addr: u64, vptr: ObservedVptr, vptr_offset: Option<i64>, vptr_at_load: bool, owner: Option<Coord> },
    Snapshot { id: String, state: PartialState, note: Option<String> },
    Stop { location: TargetAddr, reason: StopReason },
    ProjectionOmitted { location: TargetAddr, failure: ProjectionFailure },
    ObjectMapped { object: LoadedObject },
}

impl EventPayload {
    pub fn location(&self) -> TargetAddr {
        match self {
            Self::Hit { coord, .. } | Self::MemAccess { coord, .. } => (*coord).into(),
            Self::Stop { location, .. } | Self::RegCapture { location, .. } | Self::ProjectionOmitted { location, .. } => *location,
            Self::WatchHit { stop_location, .. } => *stop_location,
            Self::Transfer { src, .. } => (*src).into(),
            Self::CallSample { site, .. } | Self::VptrSample { site, .. } => (*site).into(),
            Self::Snapshot { state, .. } => state.location,
            Self::ObjectMapped { object } => TargetAddr::External { context: 0, addr: object.runtime_base },
        }
    }
}
