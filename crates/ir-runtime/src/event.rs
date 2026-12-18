use std::collections::BTreeMap;

use ir_core::ast::{Bits, RegId};

use crate::{AccessKind, Coord, Epoch, PartialState, ProbeId, ProjectionFailure, StopReason, TargetAddr, TransferKind};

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

/// All observations of one causal occurrence share an epoch. Events within
/// that epoch are emitted in deterministic order; snapshots and stops delimit it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RuntimeEvent { pub epoch: Epoch, pub probe_id: ProbeId, pub payload: EventPayload }

impl RuntimeEvent {
    // Account for vector capacity, tree nodes and boxed wide register values
    // as well as payload bytes. Overcharging small rows bounds sparse captures.
    pub(crate) fn retained_bytes(&self) -> usize {
        let root = |count| if count == 0 { 0 } else { 512 };
        let regs_bytes = |regs: &BTreeMap<RegId, Bits>| {
            root(regs.len()) + regs.values().map(|value| 128 + usize::from(value.width().bits().div_ceil(8))).sum::<usize>()
        };
        size_of::<Self>() * 2 + match &self.payload {
            EventPayload::Hit { regs, .. } | EventPayload::RegCapture { regs, .. } => regs_bytes(regs),
            EventPayload::CallSample { regs, .. } => root(regs.len()) + regs.len() * 128,
            EventPayload::MemAccess { old_bytes, new_bytes, .. } => old_bytes.iter().chain(new_bytes).map(Vec::capacity).sum(),
            EventPayload::Snapshot { id, state, note } => {
                let segments = state.mem.segments();
                id.capacity() + note.as_ref().map_or(0, String::capacity) + regs_bytes(&state.regs)
                    + root(segments.len()) + segments.map(|(_, seg)| 128 + seg.bytes.capacity()).sum::<usize>()
            }
            EventPayload::Transfer { .. } | EventPayload::VptrSample { .. } | EventPayload::Stop { .. } | EventPayload::ProjectionOmitted { .. } => 0,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EventPayload {
    /// An executable instruction entry, not a side projection of another trigger.
    Hit { coord: Coord, regs: BTreeMap<RegId, Bits> },
    RegCapture { coord: Coord, regs: BTreeMap<RegId, Bits> },
    Transfer { src: Coord, dst: TargetAddr, kind: TransferKind, vptr: Option<ObservedVptr>, vptr_offset: Option<i64>, owner: Option<Coord> },
    MemAccess { coord: Coord, addr: u64, width: u32, kind: AccessKind, old_bytes: Option<Vec<u8>>, new_bytes: Option<Vec<u8>> },
    CallSample { site: Coord, callee: TargetAddr, regs: BTreeMap<RegId, u64>, return_reg: Option<u64>, owner: Option<Coord> },
    VptrSample { site: Coord, receiver_addr: u64, vptr: ObservedVptr, vptr_offset: Option<i64>, vptr_at_load: bool, owner: Option<Coord> },
    Snapshot { id: String, state: PartialState, note: Option<String> },
    Stop { coord: Coord, reason: StopReason },
    ProjectionOmitted { coord: Coord, failure: ProjectionFailure },
}

impl EventPayload {
    pub fn coord(&self) -> Coord {
        match self {
            Self::Hit { coord, .. } | Self::RegCapture { coord, .. } | Self::MemAccess { coord, .. } | Self::Stop { coord, .. } | Self::ProjectionOmitted { coord, .. } => *coord,
            Self::Transfer { src, .. } => *src,
            Self::CallSample { site, .. } | Self::VptrSample { site, .. } => *site,
            Self::Snapshot { state, .. } => state.coord,
        }
    }
}
