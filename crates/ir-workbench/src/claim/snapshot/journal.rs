//! A bounded mapping history for one observation scope. It describes topology,
//! not publication, immutability or the absence of writes through other aliases.

use std::collections::BTreeMap;

use ir_protocol::{
    AddrSpan, CodeSnapshotCapture, Coord, CoverageBitmap, CoverageKind, DirtyRegion, Epoch,
    MachineTarget, Mapping, MappingBatch, MappingChange, MappingEvent, ProtocolError,
};
use ir_runtime::journal::Cursor;

/// Count variable-size replacement rows as well as events. Each event adds at
/// most two extra map boundaries. Begin a new scope rather than evict history.
const MAX_HISTORY_ROWS: usize = 65_536;

#[derive(Debug)]
pub struct MappingJournal {
    target: MachineTarget,
    cursor: Cursor,
    next_sequence: u64,
    last_epoch: Epoch,
    gap: bool,
    observed: bool,
    mappings: BTreeMap<u64, Mapping>,
    history: Vec<MappingEvent>,
    rows: usize,
}

impl MappingJournal {
    pub fn new(target: MachineTarget, cursor: Cursor) -> Self {
        Self {
            target, cursor, next_sequence: 1, last_epoch: Epoch(0), gap: false, observed: false,
            mappings: BTreeMap::new(), history: Vec::new(), rows: 0,
        }
    }

    pub fn cursor(&self) -> Cursor { self.cursor }
    pub fn next_sequence(&self) -> u64 { self.next_sequence }
    pub fn has_gap(&self) -> bool { self.gap }
    pub fn coverage(&self) -> CoverageKind {
        if self.observed && !self.gap { CoverageKind::JournalObserved } else { CoverageKind::StopBoundaryOnly }
    }
    pub fn mappings(&self) -> impl ExactSizeIterator<Item = &Mapping> { self.mappings.values() }
    pub fn mapping_at(&self, va: u64) -> Option<&Mapping> {
        let (_, mapping) = self.mappings.range(..=va).next_back()?;
        mapping.span.contains(va).then_some(mapping)
    }
    pub fn events(&self) -> &[MappingEvent] { &self.history }
    pub fn events_overlapping(&self, span: AddrSpan) -> impl Iterator<Item = &MappingEvent> {
        self.history.iter().filter(move |event| {
            !matches!(&event.change, MappingChange::DirtyRegion(d) if d.address_space != 0)
                && event.change.span().overlaps(span)
        })
    }
    pub fn dirty_regions(&self) -> impl Iterator<Item = (Epoch, DirtyRegion)> + '_ {
        self.history.iter().filter_map(|event| {
            if let MappingChange::DirtyRegion(region) = &event.change { Some((event.epoch, *region)) } else { None }
        })
    }

    /// Invalidate cached topology as well as the coverage claim. Subsequent
    /// positive observations can establish local facts, never fill the gap.
    pub fn mark_gap(&mut self) {
        self.gap = true;
        self.mappings.clear();
    }

    /// Start a fresh topology after draining the preceding branch. The
    /// connection's event sequence, epoch and any known loss survive forks.
    pub fn begin_branch(&mut self, at: Cursor) -> Result<(), ProtocolError> {
        if at.session != self.cursor.session || at.branch <= self.cursor.branch || at.sequence <= self.cursor.sequence {
            return Err(ProtocolError::InvalidValue);
        }
        self.cursor = at;
        self.observed = false;
        self.mappings.clear();
        self.history.clear();
        self.rows = 0;
        Ok(())
    }

    pub fn append(&mut self, at: Cursor, batch: MappingBatch) -> Result<(), ProtocolError> {
        if at.session != self.cursor.session || at.branch != self.cursor.branch || at.sequence < self.cursor.sequence {
            return Err(ProtocolError::InvalidValue);
        }
        if let Err(error) = batch.validate(self.target) {
            self.mark_gap();
            return Err(error);
        }
        if batch.first_sequence < self.next_sequence || batch.events.first().is_some_and(|e| e.epoch < self.last_epoch) {
            self.mark_gap();
            return Err(ProtocolError::InvalidValue);
        }
        let rows = batch.events.iter().fold(self.rows, |count, event| {
            let extra = if let MappingChange::MappingReplaced { prior, .. } = &event.change { prior.len() } else { 0 };
            count.saturating_add(1).saturating_add(extra)
        });
        if rows > MAX_HISTORY_ROWS {
            self.mark_gap();
            return Err(ProtocolError::Oversized(rows as u64));
        }
        if batch.first_sequence != self.next_sequence || batch.coverage == CoverageKind::StopBoundaryOnly {
            self.mark_gap();
        }
        self.cursor = at;
        self.rows = rows;
        self.observed = true;
        self.next_sequence = batch.first_sequence + batch.events.len() as u64;
        for event in &batch.events {
            self.observe(&event.change);
            self.last_epoch = event.epoch;
        }
        self.history.extend(batch.events);
        Ok(())
    }

    /// Check the exact incarnation, offsets, sharing and permissions for every
    /// captured byte at this stop. A trace never outranks a missing observation.
    pub fn reconcile(&mut self, capture: &mut CodeSnapshotCapture) {
        if capture.epoch < self.last_epoch || capture.coverage == CoverageKind::StopBoundaryOnly
            || !self.observed || !capture.spans.iter().all(|span| {
                self.covers(span.mapping.span, |part| span.mapping.slice(part.span) == Some(part))
            })
        {
            self.mark_gap();
        }
        capture.coverage = self.coverage();
    }

    fn covers(&self, span: AddrSpan, matches: impl Fn(Mapping) -> bool) -> bool {
        let Some(end) = span.end() else { return false };
        let mut start = span.start;
        while start < end {
            let Some(mapping) = self.mapping_at(start) else { return false };
            let next = end.min(mapping.span.start + mapping.span.len);
            if !mapping.slice(AddrSpan { start, len: next - start }).is_some_and(&matches) { return false; }
            start = next;
        }
        true
    }

    fn split_at(&mut self, point: u64) {
        let Some(&mapping) = self.mapping_at(point) else { return };
        let start = mapping.span.start;
        if start == point { return; }
        let left_len = point - start;
        let right = mapping.slice(AddrSpan { start: point, len: mapping.span.len - left_len })
            .expect("interior cut of validated mapping");
        self.mappings.insert(start, Mapping { span: AddrSpan { start, len: left_len }, ..mapping });
        self.mappings.insert(point, right);
    }

    fn observe(&mut self, change: &MappingChange) {
        if let MappingChange::DirtyRegion(dirty) = change {
            if dirty.address_space == 0 && let Some(id) = dirty.backing_incarnation_id
                && !self.covers(dirty.span, |m| m.backing_incarnation_id == id)
            {
                self.mark_gap();
            }
            return;
        }
        let span = change.span();
        let range = span.start..span.start + span.len;
        self.split_at(range.start);
        self.split_at(range.end);
        let consistent = match change {
            MappingChange::MappingAdded(_) => self.mappings.range(range.clone()).next().is_none(),
            MappingChange::MappingReplaced { prior, .. } => {
                let displaced = self.mappings.range(range.clone()).map(|(_, m)| m.span.len).sum::<u64>();
                displaced == prior.iter().map(|m| m.span.len).sum::<u64>() && prior.iter().all(|old| {
                    self.covers(old.span, |m| m.backing_incarnation_id == old.backing_incarnation_id)
                })
            }
            MappingChange::MappingRemoved { backing_incarnation_id, .. } => self.covers(span, |m| {
                backing_incarnation_id.is_none_or(|id| m.backing_incarnation_id == id)
            }),
            MappingChange::ProtectionChanged { backing_incarnation_id, old, new, .. } => {
                if self.covers(span, |m| m.backing_incarnation_id == *backing_incarnation_id && m.permissions == *old) {
                    for (_, m) in self.mappings.range_mut(range) { m.permissions = *new; }
                } else {
                    self.mark_gap();
                }
                return;
            }
            MappingChange::DirtyRegion(_) => unreachable!("handled above"),
        };
        if !consistent { self.mark_gap(); }
        while let Some((&start, _)) = self.mappings.range(range.clone()).next() {
            self.mappings.remove(&start);
        }
        if let MappingChange::MappingAdded(mapping) | MappingChange::MappingReplaced { mapping, .. } = change {
            self.mappings.insert(span.start, *mapping);
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoverageDelta {
    pub pc: Coord,
    pub baseline: u64,
    pub active: u64,
}

impl CoverageDelta {
    pub fn newly_hit(self) -> bool { self.baseline == 0 }
    pub fn increase(self) -> u64 { self.active.saturating_sub(self.baseline) }
}

/// Rank positive differences in equal-duration windows. Newly hit entries
/// first, then descending count increase, then ascending (context, PC).
pub fn diff_coverage(target: MachineTarget, baseline: &CoverageBitmap, active: &CoverageBitmap) -> Result<Vec<CoverageDelta>, ProtocolError> {
    baseline.validate(target)?;
    active.validate(target)?;
    if baseline.window.frame_count != active.window.frame_count { return Err(ProtocolError::InvalidValue); }
    let mut before = baseline.hits.iter().peekable();
    let mut deltas = Vec::new();
    for hit in &active.hits {
        while before.next_if(|row| row.pc < hit.pc).is_some() {}
        let count = before.next_if(|row| row.pc == hit.pc).map_or(0, |row| row.count);
        if count < hit.count {
            deltas.push(CoverageDelta { pc: hit.pc, baseline: count, active: hit.count });
        }
    }
    deltas.sort_unstable_by_key(|row| (!row.newly_hit(), std::cmp::Reverse(row.increase()), row.pc));
    Ok(deltas)
}
