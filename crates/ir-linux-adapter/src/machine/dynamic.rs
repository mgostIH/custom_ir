//! V9 topology only. Syscall exits establish *which* lifetime changed, even
//! when Linux merges adjacent VMAs or replaces one with an identical maps row.
//! Procfs supplies actual permissions and file coordinates, never store history.
use std::{collections::BTreeMap, fs};

use ir_protocol::{
    AddrSpan, CapturedSpan, CodeSnapshotCapture, CodeSnapshotRequest, CoverageKind, Epoch,
    MAX_MAPPING_EVENTS, MachineTarget, Mapping, MappingBatch, MappingChange, MappingEvent,
    PriorMapping, RuntimeError, SharingEvidence,
};

use super::{
    Result, Tracee,
    image::{FileId, Mapping as Vma},
    memory::Memory,
};
use crate::sys::Syscall;

// Linux x86-64 UAPI. Shadow-stack mappings are not ordinary anonymous RAM.
const SYS_MAP_SHADOW_STACK: i64 = 453;

pub(super) struct Mappings {
    current: Vec<Mapping>,
    files: BTreeMap<FileId, u64>,
    next_id: u64,
    next_sequence: u64,
    brk: Option<u64>,
    coverage: CoverageKind,
    events: Vec<MappingEvent>,
    rows: usize,
}

fn pages(start: u64, len: u64) -> Result<AddrSpan> {
    let size = len
        .checked_next_multiple_of(4096)
        .ok_or(RuntimeError::InvalidAddress(start))?;
    AddrSpan::new(start, size)
}

fn vma_at(maps: &[Vma], address: u64) -> Option<&Vma> {
    maps.get(maps.partition_point(|v| v.end <= address))
        .filter(|v| v.start <= address)
}

fn agrees(files: &BTreeMap<FileId, u64>, m: &Mapping, vma: &Vma) -> bool {
    if m.permissions != vma.permissions() {
        return false;
    }
    match m.sharing_evidence {
        SharingEvidence::SharedBacking { backing_id }
        | SharingEvidence::PrivateFile { backing_id } => {
            vma.private == matches!(m.sharing_evidence, SharingEvidence::PrivateFile { .. })
                && vma.file_id().and_then(|id| files.get(&id)) == Some(&backing_id)
                && vma.file_offset().checked_add(m.span.start - vma.start) == Some(m.backing_offset)
        }
        SharingEvidence::Anonymous | SharingEvidence::Unknown => {
            vma.file_id().is_none()
                && vma.private == (m.sharing_evidence == SharingEvidence::Anonymous)
        }
    }
}

fn single_thread(child: &Tracee) -> Result<bool> {
    let mut tasks = fs::read_dir(child.proc("task"))?;
    Ok(tasks.next().transpose()?.is_some() && tasks.next().transpose()?.is_none())
}

impl Mappings {
    pub fn new(child: &Tracee) -> Result<Self> {
        let mut maps = Self {
            current: vec![],
            files: BTreeMap::new(),
            next_id: 1,
            next_sequence: 1,
            brk: None,
            coverage: CoverageKind::JournalObserved,
            events: vec![],
            rows: 0,
        };
        maps.seed(&Vma::all(child)?, Epoch(0))?;
        Ok(maps)
    }

    fn allocate(&mut self) -> Result<u64> {
        let id = self.next_id;
        self.next_id = id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
        Ok(id)
    }

    fn new_mapping_in(&mut self, known: &[Mapping], vma: &Vma, span: AddrSpan) -> Result<Mapping> {
        let mut incarnation = None;
        let (sharing_evidence, backing_offset) = if let Some(key) = vma.file_id() {
            // Names (including memfd names and the " (deleted)" suffix) are
            // not identities. Separate MAP_PRIVATE incarnations may COW.
            let id = if let Some(id) = self.files.get(&key) {
                *id
            } else {
                let id = self.allocate()?;
                self.files.insert(key, id);
                id
            };
            let evidence = if vma.private {
                SharingEvidence::PrivateFile { backing_id: id }
            } else {
                let shared = SharingEvidence::SharedBacking { backing_id: id };
                incarnation = known
                    .iter()
                    .find(|m| m.sharing_evidence == shared)
                    .map(|m| m.backing_incarnation_id);
                shared
            };
            let offset = vma
                .file_offset()
                .checked_add(span.start - vma.start)
                .ok_or(RuntimeError::InvalidSpan(span))?;
            (evidence, offset)
        } else {
            (
                if vma.private {
                    SharingEvidence::Anonymous
                } else {
                    SharingEvidence::Unknown
                },
                0,
            )
        };
        let mapping = Mapping {
            span,
            backing_incarnation_id: match incarnation {
                Some(id) => id,
                None => self.allocate()?,
            },
            backing_offset,
            permissions: vma.permissions(),
            sharing_evidence,
        };
        mapping.validate(MachineTarget::X86_SYSV)?;
        Ok(mapping)
    }

    fn new_mapping(&mut self, vma: &Vma, span: AddrSpan) -> Result<Mapping> {
        let current = std::mem::take(&mut self.current);
        let result = self.new_mapping_in(&current, vma, span);
        self.current = current;
        result
    }

    fn seed(&mut self, vmas: &[Vma], epoch: Epoch) -> Result<()> {
        // Keep exact surviving rows (and their file IDs) before adding any
        // new aliases, then resolve new `SharedBacking` rows solely against
        // surviving + newly built rows (never removed rows).
        let mut built = Vec::with_capacity(vmas.len());
        let mut missing = Vec::new();
        let mut old_idx = 0;
        for (i, vma) in vmas.iter().enumerate() {
            let mut matched = None;
            while old_idx < self.current.len() {
                let m = self.current[old_idx];
                if m.span.start < vma.start {
                    old_idx += 1;
                    continue;
                }
                if m.span.start == vma.start
                    && m.span.end() == Some(vma.end)
                    && agrees(&self.files, &m, vma)
                {
                    matched = Some(m);
                    old_idx += 1;
                }
                break;
            }
            if let Some(mapping) = matched {
                built.push(mapping);
            } else {
                missing.push(i);
            }
        }
        let had_retained = !built.is_empty();
        for i in missing {
            let vma = &vmas[i];
            let span = AddrSpan::new(vma.start, vma.end - vma.start)?;
            let mapping = self.new_mapping_in(&built, vma, span)?;
            built.push(mapping);
        }
        if had_retained && built.len() > 1 {
            built.sort_unstable_by_key(|m| m.span.start);
        }
        self.brk = vmas.iter().rev().find(|m| m.is_heap()).map(|m| m.end);
        self.current = built;
        self.begin_branch(epoch)
    }

    pub fn begin_branch(&mut self, epoch: Epoch) -> Result<()> {
        if self.current.len() > MAX_MAPPING_EVENTS {
            return self.gap();
        }
        for i in 0..self.current.len() {
            self.emit(epoch, MappingChange::MappingAdded(self.current[i]))?;
            if self.coverage == CoverageKind::StopBoundaryOnly && self.rows == 0 {
                break;
            }
        }
        Ok(())
    }

    fn emit(&mut self, epoch: Epoch, change: MappingChange) -> Result<()> {
        let prior = if let MappingChange::MappingReplaced { prior, .. } = &change {
            prior.len()
        } else {
            0
        };
        if self.rows + 1 + prior > MAX_MAPPING_EVENTS {
            return self.gap();
        }
        self.next_sequence = self
            .next_sequence
            .checked_add(1)
            .ok_or(RuntimeError::IdExhausted)?;
        self.events.push(MappingEvent { epoch, change });
        self.rows += 1 + prior;
        Ok(())
    }

    pub fn gap(&mut self) -> Result<()> {
        self.events.clear();
        self.rows = 0;
        self.coverage = CoverageKind::StopBoundaryOnly;
        self.next_sequence = self
            .next_sequence
            .checked_add(1)
            .ok_or(RuntimeError::IdExhausted)?;
        Ok(())
    }

    /// Drop cached lifetime ownership before recording a gap after an
    /// untraced or partially observed syscall that could replace mappings.
    pub fn untraced_gap(&mut self) -> Result<()> {
        self.current.clear();
        self.files.clear();
        self.brk = None;
        self.gap()
    }

    pub fn drain(&mut self) -> MappingBatch {
        self.rows = 0;
        MappingBatch {
            first_sequence: self.next_sequence - self.events.len() as u64,
            coverage: self.coverage,
            events: std::mem::take(&mut self.events),
        }
    }

    fn split_at(&mut self, at: u64) -> usize {
        let i = self.current.partition_point(|m| m.span.start < at);
        if i != 0 {
            let left = &mut self.current[i - 1];
            if left.span.contains(at) {
                let right = left
                    .slice(AddrSpan {
                        start: at,
                        len: left.span.start + left.span.len - at,
                    })
                    .expect("interior cut");
                left.span.len = at - left.span.start;
                self.current.insert(i, right);
            }
        }
        i
    }

    fn cut(&mut self, span: AddrSpan) -> std::ops::Range<usize> {
        self.split_at(span.start)..self.split_at(span.start + span.len)
    }

    fn remove(&mut self, span: AddrSpan, epoch: Epoch) -> Result<()> {
        let range = self.cut(span);
        for i in range.clone() {
            let old = self.current[i];
            self.emit(
                epoch,
                MappingChange::MappingRemoved {
                    span: old.span,
                    backing_incarnation_id: Some(old.backing_incarnation_id),
                },
            )?;
        }
        self.current.drain(range);
        Ok(())
    }

    fn add(&mut self, mapping: Mapping, epoch: Epoch) -> Result<()> {
        let range = self.cut(mapping.span);
        let change = if range.is_empty() {
            MappingChange::MappingAdded(mapping)
        } else {
            let prior = self.current[range.clone()]
                .iter()
                .map(|m| PriorMapping {
                    span: m.span,
                    backing_incarnation_id: m.backing_incarnation_id,
                })
                .collect();
            MappingChange::MappingReplaced { mapping, prior }
        };
        self.current.splice(range, [mapping]);
        self.emit(epoch, change)
    }

    fn protect(&mut self, span: AddrSpan, vmas: &[Vma], epoch: Epoch) -> Result<()> {
        for i in self.cut(span) {
            let m = self.current[i];
            let Some(vma) = vma_at(vmas, m.span.start) else {
                return self.gap();
            };
            let new = vma.permissions();
            if new != m.permissions {
                self.current[i].permissions = new;
                self.emit(
                    epoch,
                    MappingChange::ProtectionChanged {
                        span: m.span,
                        backing_incarnation_id: m.backing_incarnation_id,
                        old: m.permissions,
                        new,
                    },
                )?;
            }
        }
        Ok(())
    }

    fn add_observed(&mut self, span: AddrSpan, vmas: &[Vma], epoch: Epoch) -> Result<()> {
        let Some(vma) = vma_at(vmas, span.start) else {
            return self.gap();
        };
        let mapping = self.new_mapping(vma, span)?;
        self.add(mapping, epoch)
    }

    fn remap(&mut self, args: [u64; 6], result: u64, vmas: &[Vma], epoch: Epoch) -> Result<()> {
        let [start, old_len, new_len, ..] = args;
        let dest = pages(result, new_len)?;
        let old = pages(start, old_len)?;
        if start == result && dest.len <= old.len {
            if dest.len < old.len {
                self.remove(
                    AddrSpan {
                        start: start + dest.len,
                        len: old.len - dest.len,
                    },
                    epoch,
                )?;
            }
            return Ok(());
        }
        let Some(source) = self.cover(old) else {
            if start != result {
                self.add_observed(dest, vmas, epoch)?;
            }
            return self.gap();
        };
        // Check the exclusive end as well as the first byte of an extension.
        if source.backing_offset.checked_add(dest.len).is_none() {
            return Err(RuntimeError::InvalidSpan(dest));
        }
        if start != result {
            self.remove(old, epoch)?;
            self.add(
                Mapping {
                    span: dest,
                    ..source
                },
                epoch,
            )
        } else {
            self.add(
                Mapping {
                    span: AddrSpan {
                        start: start + old.len,
                        len: dest.len - old.len,
                    },
                    backing_offset: source
                        .backing_offset
                        .checked_add(old.len)
                        .ok_or(RuntimeError::InvalidSpan(old))?,
                    ..source
                },
                epoch,
            )
        }
    }

    pub fn completed(
        &mut self,
        child: &Tracee,
        epoch: Epoch,
        call: Syscall,
        result: u64,
        failed: bool,
    ) -> Result<()> {
        let [addr, len, ..] = call.args;
        if failed {
            // A failure at a hole can leave a protected prefix. Refresh only
            // that range before a later reversal can hide the transition.
            if matches!(call.number, libc::SYS_mprotect | libc::SYS_pkey_mprotect) {
                if addr.is_multiple_of(4096)
                    && let Ok(span) = pages(addr, len)
                {
                    self.protect(span, &Vma::all(child)?, epoch)?;
                }
                self.gap()?;
            }
            return Ok(());
        }
        match call.number {
            libc::SYS_mmap
            | libc::SYS_mprotect
            | libc::SYS_pkey_mprotect
            | libc::SYS_munmap
            | libc::SYS_mremap
            | SYS_MAP_SHADOW_STACK
            | libc::SYS_brk => {}
            libc::SYS_shmat
            | libc::SYS_shmdt
            | libc::SYS_clone
            | libc::SYS_clone3
            | libc::SYS_remap_file_pages => return self.untraced_gap(),
            _ => return Ok(()),
        }
        let vmas = Vma::all(child)?;
        match call.number {
            libc::SYS_mmap | SYS_MAP_SHADOW_STACK => {
                self.add_observed(pages(result, len)?, &vmas, epoch)?;
                if call.number == SYS_MAP_SHADOW_STACK {
                    self.gap()?;
                }
            }
            libc::SYS_mprotect | libc::SYS_pkey_mprotect if len != 0 => {
                self.protect(pages(addr, len)?, &vmas, epoch)?;
            }
            libc::SYS_munmap => self.remove(pages(addr, len)?, epoch)?,
            libc::SYS_mremap if len == 0 || call.args[3] & !3 != 0 => {
                // A duplicate or DONTUNMAP needs a gap, but reseeding the
                // entire address space would orphan unrelated live INT3s.
                if len != 0 {
                    self.add_observed(pages(addr, len)?, &vmas, epoch)?;
                }
                self.add_observed(pages(result, call.args[2])?, &vmas, epoch)?;
                self.gap()?;
            }
            libc::SYS_mremap => self.remap(call.args, result, &vmas, epoch)?,
            libc::SYS_brk => {
                // brk returns the current break even on failure. Only account
                // for whole pages between observed values, never the request.
                let next = result
                    .checked_next_multiple_of(4096)
                    .ok_or(RuntimeError::InvalidAddress(result))?;
                // Before the first allocation there may be no [heap] row and
                // the guest need not query brk(0). Account only for the new
                // suffix of the observed heap, excluding any merged BSS.
                let old = self.brk.replace(next).or_else(|| {
                    let heap = vma_at(&vmas, next.checked_sub(1)?)?;
                    if !heap.is_heap() || heap.end != next {
                        return None;
                    }
                    let n = self.current.partition_point(|m| m.span.start < next);
                    let end = self.current[..n]
                        .last()
                        .and_then(|m| m.span.end())
                        .unwrap_or(0);
                    Some(heap.start.max(end))
                });
                if let Some(old) = old {
                    if old > next {
                        self.remove(
                            AddrSpan {
                                start: next,
                                len: old - next,
                            },
                            epoch,
                        )?;
                    } else if old < next
                        && let Some(vma) = vma_at(&vmas, old)
                    {
                        let map = self.new_mapping(
                            vma,
                            AddrSpan {
                                start: old,
                                len: next - old,
                            },
                        )?;
                        self.add(map, epoch)?;
                    }
                }
            }
            _ => {}
        }
        self.reconcile(child, &vmas, epoch)
    }

    fn matches(&self, vmas: &[Vma]) -> bool {
        // Walk both partitions. The kernel may combine independent anonymous
        // allocations or split a VMA without exposing anonymous byte offsets.
        let mut current = self.current.iter();
        let mut row = current.next().copied();
        for vma in vmas {
            let mut start = vma.start;
            while start < vma.end {
                let Some(m) = row else { return false };
                if m.span.start != start || !agrees(&self.files, &m, vma) {
                    return false;
                }
                let end = m.span.start + m.span.len;
                start = end.min(vma.end);
                row = if start == end {
                    current.next().copied()
                } else {
                    m.slice(AddrSpan {
                        start,
                        len: end - start,
                    })
                };
            }
        }
        row.is_none()
    }

    fn reconcile(&mut self, child: &Tracee, vmas: &[Vma], epoch: Epoch) -> Result<()> {
        if !single_thread(child)? || !self.matches(vmas) {
            self.gap()?;
            self.seed(vmas, epoch)?;
        }
        Ok(())
    }

    pub fn verify(&mut self, child: &Tracee, epoch: Epoch) -> Result<()> {
        self.reconcile(child, &Vma::all(child)?, epoch)
    }

    pub fn complete(&self) -> bool {
        self.coverage == CoverageKind::JournalObserved
    }

    pub fn byte_identity(&self, pc: u64) -> Option<(u64, u64)> {
        let m = self.cover(AddrSpan { start: pc, len: 1 })?;
        Some((m.backing_incarnation_id, m.backing_offset))
    }

    fn cover(&self, span: AddrSpan) -> Option<Mapping> {
        let at = self
            .current
            .partition_point(|m| m.span.start <= span.start)
            .checked_sub(1)?;
        let row = self.current[at];
        let offset = row
            .backing_offset
            .checked_add(span.start - row.span.start)?;
        let mapping = Mapping {
            span,
            backing_offset: offset,
            ..row
        };
        let mut start = span.start;
        for m in &self.current[at..] {
            let end = span.end()?.min(m.span.end()?);
            let part = AddrSpan {
                start,
                len: end.checked_sub(start)?,
            };
            if m.slice(part)? != mapping.slice(part)? {
                return None;
            }
            if end == span.end()? {
                return Some(mapping);
            }
            start = end;
        }
        None
    }

    pub fn capture(
        &self,
        child: &Tracee,
        memory: &Memory,
        epoch: Epoch,
        request: &CodeSnapshotRequest,
    ) -> Result<CodeSnapshotCapture> {
        let mut spans = Vec::with_capacity(request.spans.len());
        for range in &request.spans {
            let mapping = self
                .cover(range.span)
                .filter(|m| range.kind.accepts(m.permissions))
                .ok_or(RuntimeError::MissingMemorySpan(range.span))?;
            let bytes = memory.code_bytes(child, range.span)?;
            spans.push(CapturedSpan {
                mapping,
                kind: range.kind,
                bytes,
            });
        }
        Ok(CodeSnapshotCapture {
            epoch,
            coverage: self.coverage,
            spans,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remap_growth_rejects_an_unrepresentable_physical_end() {
        let start = 0x1000;
        let original = Mapping {
            span: AddrSpan { start, len: 4096 },
            backing_incarnation_id: 1,
            backing_offset: u64::MAX - 8191,
            permissions: ir_protocol::MappingPermissions::RW,
            sharing_evidence: SharingEvidence::Anonymous,
        };
        original
            .validate(MachineTarget::X86_SYSV)
            .expect("valid original");
        let mut maps = Mappings {
            current: vec![original],
            files: BTreeMap::new(),
            next_id: 2,
            next_sequence: 1,
            brk: None,
            coverage: CoverageKind::JournalObserved,
            events: vec![],
            rows: 0,
        };
        let result = maps.remap([start, 4096, 8192, 0, 0, 0], start, &[], Epoch(1));
        assert!(matches!(
            result,
            Err(RuntimeError::InvalidSpan(AddrSpan { len: 8192, .. }))
        ));
        assert_eq!(maps.current, [original]);
        assert!(maps.drain().events.is_empty());
    }

    #[test]
    fn untraced_gap_and_uncovered_remap_drop_stale_incarnations() {
        let dest = AddrSpan { start: 0x3000, len: 4096 };
        let existing = Mapping {
            span: dest,
            backing_incarnation_id: 1,
            backing_offset: 0,
            permissions: ir_protocol::MappingPermissions::RX,
            sharing_evidence: SharingEvidence::Anonymous,
        };
        let mut maps = Mappings {
            current: vec![existing],
            files: BTreeMap::new(),
            next_id: 2,
            next_sequence: 1,
            brk: None,
            coverage: CoverageKind::JournalObserved,
            events: vec![],
            rows: 0,
        };
        let vma = Vma::parse(b"3000-4000 r-xp 00000000 00:00 0").expect("parse vma");
        maps.remap([0x1000, 8192, 4096, 3, dest.start, 0], dest.start, &[vma], Epoch(1))
            .expect("uncovered remap");
        assert_eq!(maps.coverage, CoverageKind::StopBoundaryOnly);
        let replaced = maps.byte_identity(dest.start).expect("fresh dest id");
        assert_ne!(replaced.0, existing.backing_incarnation_id);

        maps.untraced_gap().expect("untraced gap");
        assert_eq!(maps.byte_identity(dest.start), None);
        assert!(maps.current.is_empty());
        assert!(maps.files.is_empty());
        assert_eq!(maps.brk, None);

        // Two MAP_SHARED aliases seeded together share one fresh incarnation
        // and never match a removed row left in `current` before `seed`.
        let shared_a = Vma::parse(b"5000-6000 r--s 00000000 00:01 42").expect("shared a");
        let shared_b = Vma::parse(b"7000-8000 rw-s 00000000 00:01 42").expect("shared b");
        maps.seed(&[shared_a, shared_b], Epoch(2)).expect("seed shared");
        assert_eq!(maps.current.len(), 2);
        assert_eq!(
            maps.current[0].backing_incarnation_id,
            maps.current[1].backing_incarnation_id
        );
        assert_eq!(
            maps.current[0].sharing_evidence,
            maps.current[1].sharing_evidence
        );
        let prior_id = maps.current[0].backing_incarnation_id;
        let shared_c = Vma::parse(b"9000-a000 r--s 00000000 00:01 42").expect("shared c");
        maps.seed(&[shared_c], Epoch(3)).expect("replace shared");
        assert_eq!(maps.current.len(), 1);
        assert_ne!(maps.current[0].backing_incarnation_id, prior_id);
    }
}
