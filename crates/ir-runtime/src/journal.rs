//! Lossless occurrence history. The observer clock and sequence numbers never rewind.
//! ```compile_fail
//! use ir_runtime::journal::{BranchId, SnapshotId};
//! fn confuse(id: SnapshotId) -> BranchId { id }
//! ```
use std::{collections::BTreeMap, mem::size_of_val, num::NonZeroU64, sync::Arc};

use ir_protocol::{
    AttestationReport, CheckpointId, CodeGeneration, Completeness, Coord, Epoch, EventPayload,
    EvidenceLevel, ImageContract, LoadedObject, PartialState, Recording, RuntimeError,
    RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TargetAddr, TruncationReason,
    check_epoch, insert_loaded_object, validate_loaded_objects, validate_position, validate_regs,
};

macro_rules! id {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
        pub struct $name(NonZeroU64);
        impl $name {
            pub const FIRST: Self = Self(NonZeroU64::MIN);
            pub fn new(value: u64) -> Result<Self, RuntimeError> {
                NonZeroU64::new(value).map(Self).ok_or(RuntimeError::IdExhausted)
            }
            pub fn get(self) -> u64 { self.0.get() }
            pub fn next(self) -> Result<Self, RuntimeError> {
                self.0.checked_add(1).map(Self).ok_or(RuntimeError::IdExhausted)
            }
        }
    };
}
id!(SessionId);
id!(BranchId);
id!(Sequence);
id!(SnapshotId);
id!(MappingGeneration);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Cursor {
    pub session: SessionId,
    pub branch: BranchId,
    pub sequence: Sequence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedOccurrence {
    pub cursor: Cursor,
    pub epoch: Epoch,
    pub mapping: MappingGeneration,
    pub evidence: EvidenceLevel,
    pub code_generation: CodeGeneration,
    pub projections: Box<[RuntimeEvent]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CapturedSnapshot {
    pub id: SnapshotId,
    pub at: Cursor,
    pub image: Arc<ImageContract>,
    pub mapping: MappingGeneration,
    pub evidence: EvidenceLevel,
    pub code_generation: CodeGeneration,
    pub query: StateQuery,
    pub state: PartialState,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Branch {
    pub id: BranchId,
    pub parent: Option<Cursor>,
    pub cause: BranchCause,
    pub start: Cursor,
    pub head: Cursor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutationScope {
    DataOnly,
    Code { new_generation: CodeGeneration },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BranchCause {
    Root,
    Restore(CheckpointId),
    Mutation { delta: StateDelta, scope: MutationScope },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckpointBinding {
    pub at: Cursor,
    pub image: Arc<ImageContract>,
    pub mapping: MappingGeneration,
    pub evidence: EvidenceLevel,
    pub code_generation: CodeGeneration,
    pub revision: Option<[u8; 32]>,
    pub objects: Arc<[LoadedObject]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gap { RetentionLimit, Transport, InvalidDrain }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordingSegment {
    pub after: Cursor,
    pub through: Cursor,
    pub mapping: MappingGeneration,
    pub evidence: EvidenceLevel,
    pub code_generation: CodeGeneration,
    pub stop: Option<StopReport>,
    pub objects: Arc<[LoadedObject]>,
    pub completeness: Completeness,
    pub gap: Option<Gap>,
    pub omitted_projections: usize,
}

#[derive(Debug)]
pub struct EventJournal {
    image: Arc<ImageContract>,
    attestation: AttestationReport,
    initial_revision: Option<[u8; 32]>,
    revision: Option<[u8; 32]>,
    cursor: Cursor,
    mapping: MappingGeneration,
    last_mapping: MappingGeneration,
    last_epoch: Epoch,
    branches: BTreeMap<BranchId, Branch>,
    checkpoints: BTreeMap<u64, CheckpointBinding>,
    snapshots: BTreeMap<SnapshotId, CapturedSnapshot>,
    occurrences: Vec<ObservedOccurrence>,
    segments: Vec<RecordingSegment>,
    objects: Arc<[LoadedObject]>,
}

/// Payload retained when cloning a table into a new shared inventory.
pub fn inventory_bytes(objects: &[LoadedObject]) -> usize {
    size_of_val(objects) + objects.iter().map(|o| {
        size_of_val(o.spans.as_slice()) + o.name.as_ref().map_or(0, String::len)
    }).sum::<usize>()
}

impl EventJournal {
    /// Fail-closed constructor (`EvidenceLevel::Unverified`). Call
    /// [`Self::new_with_attestation`] when backend verification is available.
    pub fn new(session: SessionId, contract: ImageContract, objects: Vec<LoadedObject>) -> Result<Self, RuntimeError> {
        Self::new_with_attestation(session, contract, objects, AttestationReport::default())
    }

    pub fn new_with_attestation(
        session: SessionId,
        contract: ImageContract,
        objects: Vec<LoadedObject>,
        attestation: AttestationReport,
    ) -> Result<Self, RuntimeError> {
        contract.placement.validate()?;
        validate_loaded_objects(&objects)?;
        attestation.validate()?;
        let cursor = Cursor { session, branch: BranchId::FIRST, sequence: Sequence::FIRST };
        let root = Branch { id: cursor.branch, parent: None, cause: BranchCause::Root, start: cursor, head: cursor };
        Ok(Self {
            image: Arc::new(contract), attestation, initial_revision: None, revision: None, cursor, mapping: MappingGeneration::FIRST, last_mapping: MappingGeneration::FIRST, last_epoch: Epoch(0),
            branches: [(root.id, root)].into(), checkpoints: BTreeMap::new(), snapshots: BTreeMap::new(),
            occurrences: Vec::new(), segments: Vec::new(), objects: objects.into(),
        })
    }

    pub fn from_recording(recording: Recording) -> Result<Self, RuntimeError> {
        let mut journal = Self::new_with_attestation(SessionId::FIRST, recording.contract, recording.objects, recording.attestation)?;
        journal.append(recording.events, Some(recording.stop), recording.completeness, None)?;
        Ok(journal)
    }

    pub fn from_events(contract: ImageContract, events: Vec<RuntimeEvent>, completeness: Completeness) -> Result<Self, RuntimeError> {
        Self::from_events_with_attestation(contract, AttestationReport::default(), events, completeness)
    }

    pub fn from_events_with_attestation(
        contract: ImageContract,
        attestation: AttestationReport,
        events: Vec<RuntimeEvent>,
        completeness: Completeness,
    ) -> Result<Self, RuntimeError> {
        let mut journal = Self::new_with_attestation(SessionId::FIRST, contract, vec![], attestation)?;
        journal.append(events, None, completeness, None)?;
        Ok(journal)
    }

    pub fn contract(&self) -> &ImageContract { &self.image }
    pub fn attestation(&self) -> &AttestationReport { &self.attestation }
    pub fn initial_revision(&self) -> Option<[u8; 32]> { self.initial_revision }
    pub fn revision(&self) -> Option<[u8; 32]> { self.revision }
    pub fn set_initial_revision(&mut self, revision: Option<[u8; 32]>) -> Result<(), RuntimeError> {
        if !self.occurrences.is_empty()
            || !self.segments.is_empty()
            || !self.checkpoints.is_empty()
            || !self.snapshots.is_empty()
            || self.branches.len() != 1
        {
            return Err(RuntimeError::Trace("initial revision can only be set on an empty journal".into()));
        }
        self.initial_revision = revision;
        self.revision = revision;
        Ok(())
    }
    pub fn record_attestation(&mut self, report: &AttestationReport) -> Result<(), RuntimeError> {
        report.validate()?;
        self.attestation.merge_conservative(report);
        Ok(())
    }
    pub fn cursor(&self) -> Cursor { self.cursor }
    pub fn mapping(&self) -> MappingGeneration { self.mapping }
    pub fn inventory_charge(&self, objects: &[LoadedObject]) -> usize {
        if objects == &*self.objects { 0 } else { inventory_bytes(objects) }
    }
    pub fn branches(&self) -> &BTreeMap<BranchId, Branch> { &self.branches }
    pub fn snapshot(&self, id: SnapshotId) -> Option<&CapturedSnapshot> { self.snapshots.get(&id) }
    pub fn occurrences(&self) -> &[ObservedOccurrence] { &self.occurrences }
    pub fn segments(&self) -> &[RecordingSegment] { &self.segments }
    pub fn events(&self) -> impl Iterator<Item = &RuntimeEvent> {
        self.occurrences.iter().flat_map(|o| o.projections.iter())
    }
    pub fn completeness(&self) -> Completeness {
        self.segments.iter().map(|s| s.completeness).find(|c| *c != Completeness::Complete).unwrap_or(Completeness::Complete)
    }

    fn usable(&self) -> Result<(), RuntimeError> {
        if self.segments.last().is_some_and(|s| s.gap.is_some()) {
            return Err(RuntimeError::Trace("unusable journal after observation gap".into()));
        }
        Ok(())
    }

    /// Publish one complete drain, never a partial page. Even an eventless run
    /// advances the cursor, so a later inspection cannot seed that run.
    pub fn append(&mut self, events: Vec<RuntimeEvent>, stop: Option<StopReport>, completeness: Completeness,
        inventory: Option<&[LoadedObject]>) -> Result<(), RuntimeError> {
        self.usable()?;
        let mut epoch = self.last_epoch;
        let mut omitted = 0;
        let mut next_mapping = self.last_mapping;
        let mut staged = None;
        let mut through = self.cursor;
        let mut prior = None;
        for event in &events {
            check_epoch(epoch, event.epoch)?;
            if prior != Some(event.epoch) { through.sequence = through.sequence.next()?; }
            prior = Some(event.epoch);
            epoch = event.epoch;
            match &event.payload {
                EventPayload::ObjectMapped { object } => {
                    let table = staged.get_or_insert_with(|| self.objects.to_vec());
                    insert_loaded_object(table, object.clone())?;
                    next_mapping = next_mapping.next()?;
                }
                EventPayload::ProjectionOmitted { .. } => omitted += 1,
                EventPayload::Stop { reason, .. } => check_stop(*reason, completeness)?,
                EventPayload::Snapshot { state, .. } if state.epoch != epoch =>
                    return Err(RuntimeError::Trace("snapshot epoch differs from occurrence".into())),
                EventPayload::Hit { .. }
                | EventPayload::RegCapture { .. }
                | EventPayload::Transfer { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::WatchHit { .. }
                | EventPayload::CallSample { .. }
                | EventPayload::VptrSample { .. }
                | EventPayload::Snapshot { .. } => {}
            }
        }
        if let Some(report) = stop {
            check_epoch(epoch, report.epoch)?;
            check_stop(report.reason, completeness)?;
            epoch = report.epoch;
        }
        // A complete backend inventory may add descriptors, but must not
        // contradict or drop a mapping just observed in this drain.
        if let (Some(table), Some(objects)) = (&staged, inventory)
            && table.as_slice() != objects
            && table.iter().any(|o| !objects.contains(o))
        {
            return Err(RuntimeError::Trace("inconsistent mapped object inventory".into()));
        }
        let changed = inventory.or(staged.as_deref()).filter(|objects| *objects != &*self.objects);
        if events.is_empty() {
            if stop.is_none() && completeness == Completeness::Complete && changed.is_none() { return Ok(()); }
            through.sequence = through.sequence.next()?;
        }
        if let Some(objects) = changed {
            if staged.as_deref() != Some(objects) { validate_loaded_objects(objects)?; }
            if next_mapping == self.last_mapping {
                self.last_mapping = self.last_mapping.next()?;
                self.mapping = self.last_mapping;
            }
            self.objects = match staged {
                Some(table) if inventory.is_none_or(|objects| objects == table) => table.into(),
                _ => inventory.expect("changed inventory").into(),
            };
        }
        let after = self.cursor;
        let mut rows = events.into_iter().peekable();
        while let Some(first) = rows.next() {
            let epoch = first.epoch;
            let mut projections = vec![first];
            while let Some(row) = rows.next_if(|e| e.epoch == epoch) { projections.push(row); }
            self.cursor.sequence = self.cursor.sequence.next()?;
            for row in &projections {
                if matches!(row.payload, EventPayload::ObjectMapped { .. }) {
                    self.last_mapping = self.last_mapping.next()?;
                    self.mapping = self.last_mapping;
                }
            }
            self.occurrences.push(ObservedOccurrence {
                cursor: self.cursor,
                epoch,
                mapping: self.mapping,
                evidence: self.attestation.evidence_level,
                code_generation: self.attestation.code_generation,
                projections: projections.into_boxed_slice(),
            });
        }
        self.last_epoch = epoch;
        self.finish_segment(after, through, stop, completeness, None, omitted);
        Ok(())
    }

    fn finish_segment(&mut self, after: Cursor, through: Cursor, stop: Option<StopReport>, completeness: Completeness,
        gap: Option<Gap>, omitted_projections: usize) {
        self.cursor = through;
        self.branches.get_mut(&through.branch).expect("active branch").head = through;
        self.segments.push(RecordingSegment {
            after,
            through,
            mapping: self.mapping,
            evidence: self.attestation.evidence_level,
            code_generation: self.attestation.code_generation,
            stop,
            objects: self.objects.clone(),
            completeness,
            gap,
            omitted_projections,
        });
    }

    /// An uncertain drain or retention overrun permanently closes this history.
    pub fn close_gap(&mut self, gap: Gap, stop: Option<StopReport>) {
        if self.usable().is_err() { return; }
        let mut through = self.cursor;
        through.sequence = through.sequence.next().unwrap_or(through.sequence);
        self.finish_segment(self.cursor, through, stop, Completeness::Truncated(TruncationReason::EventLimit), Some(gap), 0);
        self.checkpoints.clear();
    }

    /// Record only successful backend acknowledgements, after draining the old branch.
    pub fn checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.usable()?;
        if self.checkpoints.contains_key(&id.0) { return Err(RuntimeError::Trace("duplicate checkpoint".into())); }
        self.checkpoints.insert(id.0, CheckpointBinding {
            at: self.cursor,
            image: self.image.clone(),
            mapping: self.mapping,
            evidence: self.attestation.evidence_level,
            code_generation: self.attestation.code_generation,
            revision: self.revision,
            objects: self.objects.clone(),
        });
        Ok(())
    }

    pub fn binding(&self, id: CheckpointId) -> Result<&CheckpointBinding, RuntimeError> {
        self.checkpoints.get(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))
    }

    pub fn release(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.checkpoints.remove(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))?;
        Ok(())
    }

    pub fn restore(&mut self, id: CheckpointId) -> Result<Cursor, RuntimeError> {
        let saved = self.binding(id)?;
        let objects = saved.objects.clone();
        let revision = saved.revision;
        let cursor = self.fork(saved.at, saved.mapping, BranchCause::Restore(id))?;
        self.objects = objects;
        // Restore executable revision identity while keeping code_generation
        // monotonic and evidence_level conservative (never rewound or upgraded).
        self.revision = revision;
        Ok(cursor)
    }

    pub fn apply_revision_scoped(
        &mut self,
        delta: StateDelta,
        new_generation: CodeGeneration,
        new_revision: Option<[u8; 32]>,
        attestation: &AttestationReport,
    ) -> Result<Cursor, RuntimeError> {
        if new_generation <= self.attestation.code_generation {
            return Err(RuntimeError::Trace("apply_revision must strictly advance code_generation".into()));
        }
        let cursor = self.apply_scoped(delta, MutationScope::Code { new_generation }, attestation)?;
        self.revision = new_revision;
        Ok(cursor)
    }

    pub fn apply(&mut self, delta: StateDelta) -> Result<Cursor, RuntimeError> {
        let current = self.attestation.clone();
        self.apply_scoped(delta, MutationScope::DataOnly, &current)
    }

    pub fn apply_scoped(
        &mut self,
        delta: StateDelta,
        scope: MutationScope,
        attestation: &AttestationReport,
    ) -> Result<Cursor, RuntimeError> {
        attestation.validate()?;
        let mut next = self.attestation.clone();
        next.merge_conservative(attestation);
        if let MutationScope::Code { new_generation } = scope
            && new_generation > next.code_generation
        {
            next.code_generation = new_generation;
        }
        let cursor = self.fork(self.cursor, self.mapping, BranchCause::Mutation { delta, scope })?;
        self.attestation = next;
        Ok(cursor)
    }

    fn fork(&mut self, parent: Cursor, mapping: MappingGeneration, cause: BranchCause) -> Result<Cursor, RuntimeError> {
        self.usable()?;
        let id = self.cursor.branch.next()?;
        let start = Cursor { session: self.cursor.session, branch: id, sequence: self.cursor.sequence.next()? };
        self.branches.insert(id, Branch { id, parent: Some(parent), cause, start, head: start });
        self.cursor = start;
        self.mapping = mapping;
        Ok(start)
    }

    pub fn capture(&mut self, query: StateQuery, state: PartialState) -> Result<SnapshotId, RuntimeError> {
        self.usable()?;
        query.validate_result(&state)?;
        check_epoch(self.last_epoch, state.epoch)?;
        validate_regs(self.image.target, &state.regs)?;
        if let TargetAddr::Module(at) = state.location {
            validate_position(self.image.target, at, &state.regs, Some(&self.image.placement))?;
        }
        let id = self.snapshots.last_key_value().map_or(Ok(SnapshotId::FIRST), |(id, _)| id.next())?;
        self.last_epoch = state.epoch;
        self.snapshots.insert(id, CapturedSnapshot {
            id,
            at: self.cursor,
            image: self.image.clone(),
            mapping: self.mapping,
            evidence: self.attestation.evidence_level,
            code_generation: self.attestation.code_generation,
            query,
            state,
        });
        Ok(id)
    }

    /// Root-to-tip inclusive limits. A restore clips each ancestor at the
    /// checkpoint, not at the last observation on that ancestor.
    pub fn ancestry(&self, branch: BranchId) -> Result<Vec<Cursor>, RuntimeError> {
        let mut at = self.branches.get(&branch).ok_or_else(|| RuntimeError::Trace("unknown branch".into()))?.head;
        let mut path = vec![at];
        while let Some(parent) = self.branches[&at.branch].parent {
            path.push(parent);
            at = parent;
        }
        path.reverse();
        Ok(path)
    }

    /// Interval is (after, through]. Nothing unobserved may stand between the
    /// captured entry and its first run; no intervening intervention is replayed.
    pub fn entry_seed(&self, id: SnapshotId, entry: Coord, after: Cursor, through: Cursor) -> Option<&CapturedSnapshot> {
        let seed = self.snapshot(id)?;
        let path = self.ancestry(through.branch).ok()?;
        let on_path = |at: Cursor| path.iter().any(|limit| at.session == limit.session && at.branch == limit.branch
            && self.branches[&at.branch].start.sequence <= at.sequence && at.sequence <= limit.sequence);
        let boundary = |at: Cursor| on_path(at) && (self.branches[&at.branch].start == at
            || self.segments.binary_search_by_key(&at.sequence, |s| s.through.sequence).is_ok_and(|i| self.segments[i].through == at));
        if !on_path(seed.at) || !boundary(after) || !boundary(through) || seed.at.sequence > after.sequence
            || after.sequence >= through.sequence || seed.image != self.image || seed.state.location != TargetAddr::Module(entry)
            || self.image.placement.module_rva(entry.addr).is_none()
            || !seed.evidence.allows_attribution()
            || !seed.code_generation.is_initial()
        {
            return None;
        }
        let intervenes = |at: Cursor| seed.at.sequence < at.sequence && at.sequence <= through.sequence && on_path(at);
        if path.iter().any(|at| {
            let b = &self.branches[&at.branch];
            intervenes(b.start) && matches!(b.cause, BranchCause::Mutation { .. })
        }) { return None; }
        let mut execution = false;
        for s in self.segments.iter().filter(|s| intervenes(s.through)) {
            if s.through.sequence <= after.sequence || s.mapping != seed.mapping || s.gap.is_some() || s.omitted_projections != 0
                || !s.evidence.allows_attribution()
                || !s.code_generation.is_initial()
                || matches!(s.completeness, Completeness::Truncated(TruncationReason::EventLimit)) { return None; }
            execution = true;
        }
        execution.then_some(seed)
    }
}

fn check_stop(reason: StopReason, completeness: Completeness) -> Result<(), RuntimeError> {
    if matches!(reason, StopReason::StepLimit | StopReason::Interrupted) && completeness == Completeness::Complete {
        return Err(RuntimeError::Trace("truncated or interrupted recording cannot be complete".into()));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
