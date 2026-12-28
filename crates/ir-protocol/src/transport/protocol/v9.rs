//! V9 inherits the v8 header (version byte 9), primitive encodings and RPCs.
//! Dynamic events use a separate drain: no v8 recording can silently omit an
//! unknown event variant. The tables here specify tag and wire field order.

use super::{Decoder, Encoder, MachineTarget, ProtocolError, Result, Wire, invalid};
use crate::dynamic::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum V9Message {
    DrainMappings,
    DrainMappingsResponse(MappingBatch),
    CoverageBitmap(CoverageWindow),
    CoverageBitmapResponse(CoverageBitmap),
    CodeSnapshotCapture(CodeSnapshotRequest),
    CodeSnapshotCaptureResponse(CodeSnapshotCapture),
}

impl V9Message {
    pub(super) fn validate(&self, target: MachineTarget) -> Result<()> {
        match self {
            Self::DrainMappings => Ok(()),
            Self::DrainMappingsResponse(batch) => batch.validate(target),
            Self::CoverageBitmap(window) => window.validate(),
            Self::CoverageBitmapResponse(bitmap) => bitmap.validate(target),
            Self::CodeSnapshotCapture(request) => request.validate(target),
            Self::CodeSnapshotCaptureResponse(capture) => capture.validate(target),
        }
    }
}

union!(V9Message, ProtocolError::UnknownMessage, {
    0x0f => DrainMappings, 0x8f => DrainMappingsResponse(batch),
    0x10 => CoverageBitmap(window), 0x90 => CoverageBitmapResponse(bitmap),
    0x11 => CodeSnapshotCapture(request), 0x91 => CodeSnapshotCaptureResponse(capture),
});

impl Wire for MappingPermissions {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.bits().put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Self::from_bits(u8::get(input)?) }
}
union!(SharingEvidence, invalid, {
    0 => Unknown, 1 => Anonymous, 2 => PrivateFile { backing_id }, 3 => SharedBacking { backing_id },
});
structure!(Mapping { span, backing_incarnation_id, backing_offset, permissions, sharing_evidence });
structure!(PriorMapping { span, backing_incarnation_id });
structure!(DirtyRegion { address_space, span, backing_incarnation_id });
union!(MappingChange, invalid, {
    0 => MappingAdded(mapping), 1 => MappingReplaced { prior, mapping },
    2 => MappingRemoved { span, backing_incarnation_id },
    3 => ProtectionChanged { span, backing_incarnation_id, old, new },
    4 => DirtyRegion(region),
});
union!(CoverageKind, invalid, { 0 => StopBoundaryOnly, 1 => JournalObserved });
structure!(MappingEvent { epoch, change });
structure!(MappingBatch { first_sequence, coverage, events });
structure!(CoverageWindow { first_frame, frame_count });
impl Wire for CoverageHit {
    const MAX_ELEMENTS: usize = MAX_COVERAGE_HITS;
    fn put(&self, out: &mut Encoder) -> Result<()> { self.pc.put(out)?; self.count.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self { pc: Wire::get(input)?, count: Wire::get(input)? })
    }
}
structure!(CoverageBitmap { window, hits });
union!(CodeSpanKind, invalid, { 0 => Executable { context }, 1 => ReadOnly });
structure!(CodeRange { span, kind });
structure!(CodeSnapshotRequest { spans });
structure!(CapturedSpan { mapping, kind, bytes });
structure!(CodeSnapshotCapture { epoch, coverage, spans });
