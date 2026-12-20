//! Lossless runtime evidence, separate from trace-format projection.

use crate::{Completeness, Epoch, EventPayload, ImageContract, Recording, RuntimeError, RuntimeEvent, StopReason, trace_export};

/// Counts for a successful IR trace v2 projection. Several events can be
/// represented by a single count-bearing record; unsupported fields on a
/// represented event are not counted as dropped events.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TraceProjectionReport {
    pub input_events: usize,
    pub projected_records: usize,
    /// Events omitted entirely, including duplicate observations of one occurrence.
    pub dropped_events: usize,
}

/// Original image contract and events in causal order, including events or
/// fields that IR trace v2 cannot represent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EventJournal {
    contract: ImageContract,
    events: Vec<RuntimeEvent>,
    completeness: Completeness,
}

impl EventJournal {
    /// Start an empty, untruncated journal.
    pub fn new(contract: ImageContract) -> Result<Self, RuntimeError> {
        Self::from_events(contract, Vec::new(), Completeness::Complete)
    }

    pub fn from_recording(recording: Recording) -> Result<Self, RuntimeError> {
        if recording.stop.reason == StopReason::StepLimit && recording.completeness == Completeness::Complete {
            return Err(RuntimeError::Trace("step-limited recording cannot be complete".into()));
        }
        Self::from_events(recording.contract, recording.events, recording.completeness)
    }

    pub fn push(&mut self, event: RuntimeEvent) -> Result<(), RuntimeError> {
        check_event_completeness(&event, self.completeness)?;
        if let Some(last) = self.events.last() {
            check_epoch(last.epoch, event.epoch)?;
        }
        self.events.push(event);
        Ok(())
    }

    pub fn from_events(contract: ImageContract, events: Vec<RuntimeEvent>, completeness: Completeness) -> Result<Self, RuntimeError> {
        contract.placement.validate()?;
        for event in &events {
            check_event_completeness(event, completeness)?;
        }
        for pair in events.windows(2) {
            check_epoch(pair[0].epoch, pair[1].epoch)?;
        }
        Ok(Self { contract, events, completeness })
    }

    pub fn contract(&self) -> &ImageContract { &self.contract }
    pub fn events(&self) -> &[RuntimeEvent] { &self.events }
    pub fn completeness(&self) -> Completeness { self.completeness }

    /// Preserve recording truncation in IR trace v2 JSON and report projection omissions separately.
    pub fn to_ir_trace_v2_with_report(&self) -> Result<(String, TraceProjectionReport), RuntimeError> {
        trace_export::json_with_report(&self.contract, &self.events, self.completeness)
    }
}

fn check_event_completeness(event: &RuntimeEvent, completeness: Completeness) -> Result<(), RuntimeError> {
    if completeness == Completeness::Complete && matches!(event.payload, EventPayload::Stop { reason: StopReason::StepLimit, .. }) {
        return Err(RuntimeError::Trace("step-limited recording cannot be complete".into()));
    }
    Ok(())
}

pub(crate) fn check_epoch(previous: Epoch, current: Epoch) -> Result<(), RuntimeError> {
    if current < previous { Err(RuntimeError::NonMonotonicEventEpoch { previous, current }) } else { Ok(()) }
}

#[cfg(test)]
mod tests {
    use ir_core::ast::{Bits, RegId, Width};

    use super::*;
    use arch_common::MachineTarget;
    use crate::{AddrSpan, Coord, EventPayload, ImageDigest, MemoryOp, Placement, StopReport, TargetAddr, TransferKind, TruncationReason, WriteDelta, to_ir_trace_v2_json};

    const SITE: Coord = Coord { context: 0, addr: 0x1010 };
    const DESTINATION: Coord = Coord { context: 0, addr: 0x1020 };

    fn contract() -> ImageContract {
        ImageContract { arch: MachineTarget::X86_SYSV, sha1: ImageDigest([0x42; 20]), placement: Placement {
            static_base: 0x1000, runtime_base: 0x2000, mapping_spans: vec![AddrSpan { start: 0x2010, len: 0x20 }],
        } }
    }

    fn event(epoch: u64, probe: u64, payload: EventPayload) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: crate::ProbeId(probe), payload }
    }

    fn stop(epoch: u64) -> RuntimeEvent {
        event(epoch, 0, EventPayload::Stop { location: SITE.into(), reason: StopReason::Exited(0) })
    }

    #[test]
    fn journal_rejects_invalid_placement_and_decreasing_epochs() {
        let mut bad_contract = contract();
        bad_contract.placement.mapping_spans[0].len = 0;
        assert!(matches!(EventJournal::new(bad_contract), Err(RuntimeError::InvalidSpan(_))));
        let mut journal = EventJournal::new(contract()).expect("journal");
        journal.push(stop(2)).expect("first event");
        assert!(matches!(journal.push(stop(1)), Err(RuntimeError::NonMonotonicEventEpoch { previous: Epoch(2), current: Epoch(1) })));
        journal.push(stop(2)).expect("same occurrence");
        assert_eq!(journal.events(), [stop(2), stop(2)]);
        assert!(matches!(EventJournal::from_events(contract(), vec![stop(2), stop(1)], Completeness::Complete),
            Err(RuntimeError::NonMonotonicEventEpoch { previous: Epoch(2), current: Epoch(1) })));
        let step_limited = event(3, 0, EventPayload::Stop { location: SITE.into(), reason: StopReason::StepLimit });
        assert!(matches!(EventJournal::from_events(contract(), vec![step_limited.clone()], Completeness::Complete),
            Err(RuntimeError::Trace(_))));
        assert!(matches!(journal.push(step_limited), Err(RuntimeError::Trace(_))));
    }

    #[test]
    fn projection_reports_actual_records_and_drops_without_altering_evidence() {
        let contract = contract();
        let transfer = |dst| EventPayload::Transfer { src: SITE, dst, kind: TransferKind::DirectCall, vptr: None, vptr_offset: None, owner: Some(SITE) };
        let hit = |value| EventPayload::Hit { coord: SITE, regs: [(RegId(0), Bits::from_u64(Width::B64, value))].into() };
        let events = vec![
            event(1, 1, hit(10)),
            event(1, 2, hit(20)),
            event(2, 1, transfer(DESTINATION.into())),
            event(2, 2, transfer(DESTINATION.into())),
            event(3, 1, transfer(DESTINATION.into())),
            event(4, 1, transfer(TargetAddr::External { context: 0, addr: 0x7000 })),
            event(5, 3, EventPayload::MemAccess { coord: SITE, addr: 0x4000, width: 1, kind: MemoryOp::Write,
                delta: Some(WriteDelta { old_bytes: vec![0x42], new_bytes: vec![0x93] }) }),
            stop(6),
        ];
        let journal = EventJournal::from_events(contract.clone(), events.clone(), Completeness::Complete).expect("journal");
        let (text, report) = journal.to_ir_trace_v2_with_report().expect("projection");
        assert_eq!(report, TraceProjectionReport { input_events: 8, projected_records: 3, dropped_events: 4 });
        let json: serde_json::Value = serde_json::from_str(&text).expect("v2 document");
        let records = json["records"].as_array().expect("record list");
        assert_eq!(records.len(), report.projected_records);
        assert_eq!(records.last().expect("aggregated edge")["count"], 2);
        assert_eq!(journal.contract(), &contract);
        assert_eq!(journal.events(), events);
        let recording = Recording::new(contract, events, StopReport {
            location: SITE.into(), epoch: Epoch(6), reason: StopReason::Exited(0), steps: 6,
        }, TruncationReason::EventLimit);
        assert_eq!(text, to_ir_trace_v2_json(&recording).expect("existing exporter"));
    }

    #[test]
    fn journal_rejects_complete_step_limited_recordings() {
        let recording = Recording {
            contract: contract(), objects: vec![], events: vec![], completeness: Completeness::Complete,
            stop: StopReport { location: SITE.into(), epoch: Epoch(6), reason: StopReason::StepLimit, steps: 6 },
        };
        assert!(matches!(EventJournal::from_recording(recording), Err(RuntimeError::Trace(message))
            if message == "step-limited recording cannot be complete"));
    }

    #[test]
    fn projection_preserves_both_recording_truncation_reasons() {
        for reason in [TruncationReason::StepLimit, TruncationReason::EventLimit] {
            let recording = Recording::new(contract(), vec![], StopReport {
                location: SITE.into(), epoch: Epoch(6), reason: StopReason::StepLimit, steps: 6,
            }, reason);
            let expected = to_ir_trace_v2_json(&recording).expect("direct projection");
            let journal = EventJournal::from_recording(recording).expect("journal");
            assert_eq!(journal.completeness(), Completeness::Truncated(reason));
            let (text, _) = journal.to_ir_trace_v2_with_report().expect("projection");
            assert_eq!(text, expected);
            let json: serde_json::Value = serde_json::from_str(&text).expect("v2 document");
            assert_eq!(json["truncated"], true);
        }
    }
}
