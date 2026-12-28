//! IRPB v9 observations. Coordinates are runtime addresses, never image RVAs.
//! A physical lifetime is local to one machine session. Neither a permission
//! change nor a complete mapping trace attests to the contents of storage.

use crate::{AddrSpan, ContextId, Coord, Epoch, MachineTarget, ProtocolError, MAX_SNAPSHOT_BYTES};

pub const MAX_CODE_SPANS: usize = 4096;
pub const MAX_MAPPING_EVENTS: usize = 4096;
pub const MAX_COVERAGE_HITS: usize = 524_288;

type Result<T, E = ProtocolError> = std::result::Result<T, E>;

fn valid(condition: bool) -> Result<()> {
    condition.then_some(()).ok_or(ProtocolError::InvalidValue)
}

fn limit(count: usize, max: usize) -> Result<()> {
    if count > max { Err(ProtocolError::Oversized(count as u64)) } else { Ok(()) }
}

fn virtual_span(target: MachineTarget, span: AddrSpan) -> Result<()> {
    valid(span.validate().is_ok()
        && target.profile().canonicalize_data_span(span.start, span.len).ok() == Some(span.start))
}

/// The bits have the same meaning as `ir_runtime::dynamic::Permissions`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MappingPermissions(u8);

impl MappingPermissions {
    pub const NONE: Self = Self(0);
    pub const R: Self = Self(1);
    pub const W: Self = Self(2);
    pub const RW: Self = Self(3);
    pub const X: Self = Self(4);
    pub const RX: Self = Self(5);
    pub const WX: Self = Self(6);
    pub const RWX: Self = Self(7);

    pub fn from_bits(bits: u8) -> Result<Self> {
        valid(bits <= Self::RWX.0)?;
        Ok(Self(bits))
    }
    pub const fn bits(self) -> u8 { self.0 }
    pub const fn readable(self) -> bool { self.0 & 1 != 0 }
    pub const fn writable(self) -> bool { self.0 & 2 != 0 }
    pub const fn executable(self) -> bool { self.0 & 4 != 0 }
}

/// Opaque allocation/file identity, not proof of aliasing or immutability.
/// A private copy may stay in the same family but change incarnation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SharingEvidence {
    Unknown,
    Anonymous,
    PrivateFile { backing_id: u64 },
    SharedBacking { backing_id: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Mapping {
    pub span: AddrSpan,
    /// Nonzero physical lifetime: `physical_address(va).incarnation.0`.
    pub backing_incarnation_id: u64,
    /// Physical byte offset of `span.start` within that lifetime.
    pub backing_offset: u64,
    pub permissions: MappingPermissions,
    pub sharing_evidence: SharingEvidence,
}

impl Mapping {
    pub fn validate(self, target: MachineTarget) -> Result<()> {
        virtual_span(target, self.span)?;
        valid(self.backing_incarnation_id != 0 && self.backing_offset.checked_add(self.span.len).is_some())
    }

    /// Restrict a mapping to a contained subrange, retaining physical coordinates.
    pub fn slice(self, span: AddrSpan) -> Option<Self> {
        if span.len == 0 || span.end()? > self.span.end()? { return None; }
        let backing_offset = self.backing_offset.checked_add(span.start.checked_sub(self.span.start)?)?;
        Some(Self { span, backing_offset, ..self })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PriorMapping {
    pub span: AddrSpan,
    pub backing_incarnation_id: u64,
}

/// Zero is the runtime virtual address space. Other values name opaque
/// adapter regions (e.g. console memory banks) with region-relative offsets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DirtyRegion {
    pub address_space: u32,
    pub span: AddrSpan,
    pub backing_incarnation_id: Option<u64>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MappingChange {
    MappingAdded(Mapping),
    /// `prior` names every displaced extent clipped to the new mapping.
    /// Holes in this list were previously unmapped.
    MappingReplaced { prior: Vec<PriorMapping>, mapping: Mapping },
    MappingRemoved { span: AddrSpan, backing_incarnation_id: Option<u64> },
    ProtectionChanged { span: AddrSpan, backing_incarnation_id: u64, old: MappingPermissions, new: MappingPermissions },
    DirtyRegion(DirtyRegion),
}

impl MappingChange {
    pub fn span(&self) -> AddrSpan {
        match self {
            Self::MappingAdded(mapping) | Self::MappingReplaced { mapping, .. } => mapping.span,
            Self::MappingRemoved { span, .. } | Self::ProtectionChanged { span, .. } => *span,
            Self::DirtyRegion(dirty) => dirty.span,
        }
    }

    fn validate(&self, target: MachineTarget) -> Result<()> {
        match self {
            Self::MappingAdded(mapping) => mapping.validate(target),
            Self::MappingReplaced { prior, mapping } => {
                mapping.validate(target)?;
                limit(prior.len(), MAX_MAPPING_EVENTS)?;
                valid(!prior.is_empty())?;
                let mut end = mapping.span.start;
                for old in prior {
                    valid(old.span.start >= end && old.backing_incarnation_id != 0
                        && mapping.slice(old.span).is_some())?;
                    end = old.span.end().ok_or(ProtocolError::InvalidValue)?;
                }
                Ok(())
            }
            Self::MappingRemoved { span, backing_incarnation_id } => {
                virtual_span(target, *span)?;
                valid(*backing_incarnation_id != Some(0))
            }
            Self::ProtectionChanged { span, backing_incarnation_id, .. } => {
                virtual_span(target, *span)?;
                valid(*backing_incarnation_id != 0)
            }
            Self::DirtyRegion(dirty) => {
                if dirty.address_space == 0 { virtual_span(target, dirty.span)?; }
                valid(dirty.span.validate().is_ok() && dirty.backing_incarnation_id != Some(0))
            }
        }
    }
}

/// Describes topology transitions only. Even `JournalObserved` makes no
/// assertion about stores, cache publication, or writes through aliases.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoverageKind { StopBoundaryOnly, JournalObserved }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappingEvent {
    pub epoch: Epoch,
    pub change: MappingChange,
}

/// One ordered drain. Sequence numbers start at 1 per connection, never
/// rewind on restore, and advance even for lost events. A known loss must
/// never be hidden by renumbering. Empty drains report the next sequence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappingBatch {
    pub first_sequence: u64,
    pub coverage: CoverageKind,
    pub events: Vec<MappingEvent>,
}

impl MappingBatch {
    pub fn validate(&self, target: MachineTarget) -> Result<()> {
        limit(self.events.len(), MAX_MAPPING_EVENTS)?;
        valid(self.first_sequence != 0 && self.first_sequence.checked_add(self.events.len() as u64).is_some())?;
        let mut last = Epoch(0);
        for event in &self.events {
            valid(event.epoch >= last)?;
            last = event.epoch;
            event.change.validate(target)?;
        }
        Ok(())
    }
}

/// Half-open window of already recorded frames (or backend execution units).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoverageWindow {
    pub first_frame: u64,
    pub frame_count: u32,
}

impl CoverageWindow {
    pub fn validate(self) -> Result<()> {
        valid(self.frame_count != 0 && self.first_frame.checked_add(u64::from(self.frame_count)).is_some())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoverageHit { pub pc: Coord, pub count: u64 }

/// Sparse, positive counts sorted by `(context, runtime PC)`. Absent = zero.
/// A backend unable to return the complete requested window must fail.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoverageBitmap {
    pub window: CoverageWindow,
    pub hits: Vec<CoverageHit>,
}

impl CoverageBitmap {
    pub fn validate(&self, target: MachineTarget) -> Result<()> {
        self.window.validate()?;
        limit(self.hits.len(), MAX_COVERAGE_HITS)?;
        let mut last = None;
        for hit in &self.hits {
            let pc = hit.pc;
            valid(hit.count != 0 && last.is_none_or(|before| before < pc)
                && target.pc(ContextId(pc.context), pc.addr).is_ok())?;
            last = Some(pc);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CodeSpanKind { Executable { context: u32 }, ReadOnly }

impl CodeSpanKind {
    pub fn accepts(self, permissions: MappingPermissions) -> bool {
        match self {
            Self::Executable { .. } => permissions.executable(),
            Self::ReadOnly => permissions == MappingPermissions::R,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CodeRange { pub span: AddrSpan, pub kind: CodeSpanKind }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeSnapshotRequest { pub spans: Vec<CodeRange> }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CapturedSpan {
    pub mapping: Mapping,
    pub kind: CodeSpanKind,
    pub bytes: Vec<u8>,
}

/// Live virtual ranges may alias the same physical bytes. The SDK rejects
/// such aliases when detaching the observation into `FrozenCode`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodeSnapshotCapture {
    pub epoch: Epoch,
    pub coverage: CoverageKind,
    pub spans: Vec<CapturedSpan>,
}

fn validate_ranges(target: MachineTarget, ranges: impl ExactSizeIterator<Item = CodeRange>) -> Result<()> {
    limit(ranges.len(), MAX_CODE_SPANS)?;
    let mut end = 0;
    let mut executable = false;
    let mut total = 0u64;
    for CodeRange { span, kind } in ranges {
        virtual_span(target, span)?;
        valid(span.start >= end)?;
        end = span.end().ok_or(ProtocolError::InvalidValue)?;
        total = total.checked_add(span.len).ok_or(ProtocolError::InvalidValue)?;
        if total > MAX_SNAPSHOT_BYTES { return Err(ProtocolError::Oversized(total)); }
        if let CodeSpanKind::Executable { context } = kind {
            valid(target.pc(ContextId(context), span.start).is_ok())?;
            executable = true;
        }
    }
    valid(executable)
}

impl CodeSnapshotRequest {
    pub fn validate(&self, target: MachineTarget) -> Result<()> {
        validate_ranges(target, self.spans.iter().copied())
    }

    /// A response must cover exactly the requested ranges, order and contexts.
    pub fn matches(&self, capture: &CodeSnapshotCapture) -> bool {
        self.spans.iter().copied().eq(capture.ranges())
    }
}

impl CodeSnapshotCapture {
    fn ranges(&self) -> impl ExactSizeIterator<Item = CodeRange> + '_ {
        self.spans.iter().map(|s| CodeRange { span: s.mapping.span, kind: s.kind })
    }

    pub fn validate(&self, target: MachineTarget) -> Result<()> {
        validate_ranges(target, self.ranges())?;
        for span in &self.spans {
            span.mapping.validate(target)?;
            valid(span.mapping.span.len == span.bytes.len() as u64 && span.kind.accepts(span.mapping.permissions))?;
        }
        Ok(())
    }
}
