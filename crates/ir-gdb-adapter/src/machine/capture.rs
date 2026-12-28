//! RSP has no mapping-transition stream. Keep identities local to one stop,
//! even when the stub reports identical addresses on the next stop.
use std::collections::BTreeMap;

use ir_protocol::{
    AddrSpan, CapturedSpan, CodeSnapshotCapture, CodeSnapshotRequest, CoverageKind, Mapping,
    MappingPermissions as Perm, Placement, RuntimeError, SharingEvidence,
};

use super::GdbMachine;
use crate::rsp::ReadMemError;

#[derive(Default)]
pub(super) struct StopMaps {
    declared: Vec<(AddrSpan, Perm)>,
    ids: BTreeMap<AddrSpan, u64>,
    last_id: u64,
}

impl StopMaps {
    pub fn resuming(&mut self) {
        self.ids.clear();
    }

    fn incarnation(&mut self, bank: AddrSpan) -> Result<u64, RuntimeError> {
        if let Some(id) = self.ids.get(&bank) {
            return Ok(*id);
        }
        self.last_id = self
            .last_id
            .checked_add(1)
            .ok_or(RuntimeError::IdExhausted)?;
        self.ids.insert(bank, self.last_id);
        Ok(self.last_id)
    }
}

fn contains(region: AddrSpan, span: AddrSpan) -> bool {
    region.start <= span.start && region.end() >= span.end()
}

// GNU gdbserver generally lacks qXfer:memory-map. For a bound little-endian
// ELF64 use the load declarations, not the unsafe assumption that every
// non-executable --map-span is read-only. This is not a live page-table check.
fn elf_loads(bytes: &[u8], placement: &Placement) -> Option<Vec<(AddrSpan, Perm)>> {
    if bytes.get(..6)? != b"\x7fELF\x02\x01" {
        return None;
    }
    let offset = usize::try_from(u64::from_le_bytes(bytes.get(32..40)?.try_into().ok()?)).ok()?;
    let stride = usize::from(u16::from_le_bytes(bytes.get(54..56)?.try_into().ok()?));
    let count = usize::from(u16::from_le_bytes(bytes.get(56..58)?.try_into().ok()?));
    if stride < 56 || count > ir_protocol::MAX_CODE_SPANS {
        return None;
    }
    let mut loads = Vec::new();
    for ph in bytes
        .get(offset..)?
        .get(..stride.checked_mul(count)?)?
        .chunks_exact(stride)
    {
        if ph[..4] != 1u32.to_le_bytes() {
            continue;
        }
        let len = u64::from_le_bytes(ph[40..48].try_into().ok()?);
        if len == 0 {
            continue;
        }
        let start = placement.static_to_runtime(u64::from_le_bytes(ph[16..24].try_into().ok()?))?;
        let flags = u32::from_le_bytes(ph[4..8].try_into().ok()?); // PF_R = 4, PF_W = 2, PF_X = 1
        let bits = (flags & 4) >> 2 | (flags & 2) | (flags & 1) << 2;
        let perm = Perm::from_bits(bits as u8).ok()?;
        loads.push((AddrSpan::new(start, len).ok()?, perm));
    }
    Some(loads)
}

impl GdbMachine {
    /// Retain the bound ELF's declared fallback permissions for stubs without
    /// memory-map support. Other formats use only the configured code spans.
    pub fn bind_elf_permissions(&mut self, image: &[u8]) {
        self.capture.declared = elf_loads(image, &self.contract.placement).unwrap_or_default();
    }

    pub(super) fn capture_at_stop(
        &mut self,
        request: &CodeSnapshotRequest,
    ) -> Result<CodeSnapshotCapture, RuntimeError> {
        if self.closed || self.exited.is_some() || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        request.validate(self.contract.target)?;
        let remote = if self.client.features.has_memory_map {
            let xml = self
                .client
                .qxfer_read("memory-map", "")
                .map_err(RuntimeError::Trace)?;
            Some(
                xml.as_deref()
                    .and_then(|b| std::str::from_utf8(b).ok())
                    .and_then(crate::xml::memory_map)
                    .ok_or_else(|| {
                        RuntimeError::Trace("missing or malformed GDB memory map".into())
                    })?,
            )
        } else {
            None
        };
        let mut spans = Vec::with_capacity(request.spans.len());
        for range in &request.spans {
            let span = range.span;
            let executable = self.exec_spans.iter().copied().find(|&s| contains(s, span));
            let (bank, permissions) = if let Some(regions) = &remote {
                let &(bank, mut perm, explicit) = regions
                    .iter()
                    .find(|r| contains(r.0, span))
                    .ok_or(RuntimeError::MissingMemorySpan(span))?;
                if !explicit && executable.is_some() {
                    perm = Perm::from_bits(perm.bits() | Perm::X.bits())?;
                }
                (bank, perm)
            } else if let Some(&(bank, perm)) =
                self.capture.declared.iter().find(|r| contains(r.0, span))
            {
                if self.contract.placement.missing_mapping(span).is_some()
                    || perm.executable() && executable.is_none()
                {
                    return Err(RuntimeError::MissingMemorySpan(span));
                }
                (bank, perm)
            } else {
                (
                    executable.ok_or(RuntimeError::MissingMemorySpan(span))?,
                    Perm::RX,
                )
            };
            if !range.kind.accepts(permissions) {
                return Err(RuntimeError::MissingMemorySpan(span));
            }
            let bytes = self
                .client
                .read_memory_classified(span.start, span.len as usize)
                .map_err(|error| match error {
                    ReadMemError::StubError(_) => RuntimeError::MissingMemorySpan(span),
                    ReadMemError::Transport(_) => RuntimeError::RemoteIo,
                })?;
            let mapping = Mapping {
                span,
                permissions,
                backing_incarnation_id: self.capture.incarnation(bank)?,
                backing_offset: span.start - bank.start,
                sharing_evidence: SharingEvidence::Unknown,
            };
            spans.push(CapturedSpan {
                mapping,
                kind: range.kind,
                bytes,
            });
        }
        Ok(CodeSnapshotCapture {
            epoch: self.epoch,
            coverage: CoverageKind::StopBoundaryOnly,
            spans,
        })
    }
}
