//! Lossless runtime evidence, separate from trace-format projection.

use ir_protocol::{Completeness, EventPayload, ImageContract, Recording, RuntimeError, RuntimeEvent, StopReason, check_epoch};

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
}

fn check_event_completeness(event: &RuntimeEvent, completeness: Completeness) -> Result<(), RuntimeError> {
    if completeness == Completeness::Complete && matches!(event.payload, EventPayload::Stop { reason: StopReason::StepLimit, .. }) {
        return Err(RuntimeError::Trace("step-limited recording cannot be complete".into()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::MachineTarget;
    use ir_protocol::{AddrSpan, Coord, Epoch, ImageDigest, Placement, StopReport};

    const SITE: Coord = Coord { context: 0, addr: 0x1010 };

    fn contract() -> ImageContract {
        ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([0x42; 20]), placement: Placement {
            static_base: 0x1000, runtime_base: 0x2000, mapping_spans: vec![AddrSpan { start: 0x2010, len: 0x20 }],
        } }
    }

    fn event(epoch: u64, probe: u64, payload: EventPayload) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: ir_protocol::ProbeId(probe), payload }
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
    fn journal_rejects_complete_step_limited_recordings() {
        let recording = Recording {
            contract: contract(), objects: vec![], events: vec![], completeness: Completeness::Complete,
            stop: StopReport { location: SITE.into(), epoch: Epoch(6), reason: StopReason::StepLimit, steps: 6 },
        };
        assert!(matches!(EventJournal::from_recording(recording), Err(RuntimeError::Trace(message))
            if message == "step-limited recording cannot be complete"));
    }

}
