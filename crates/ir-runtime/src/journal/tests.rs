use super::*;
use ir_protocol::{AddrSpan, ImageDigest, MachineTarget, MemoryMap, ObjectId, Placement, ProbeId, ProjectionFailure};

const SITE: Coord = Coord { context: 0, addr: 0x1010 };
fn contract() -> ImageContract {
    ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([0x42; 20]), placement: Placement {
        static_base: 0x1000, runtime_base: 0x2000, mapping_spans: vec![AddrSpan { start: 0x2010, len: 0x20 }],
    } }
}
fn journal() -> EventJournal { EventJournal::new_with_attestation(SessionId::FIRST, contract(), vec![], ir_protocol::AttestationReport::verified_interval(0)).expect("journal") }
fn object() -> LoadedObject {
    LoadedObject { id: ObjectId(1), digest: ImageDigest([7; 20]), runtime_base: 0x4000,
        spans: vec![AddrSpan { start: 0x4000, len: 16 }], name: Some("fixture".into()) }
}
fn event(epoch: u64, probe: u64, payload: EventPayload) -> RuntimeEvent {
    RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(probe), payload }
}
fn stop(epoch: u64) -> RuntimeEvent {
    event(epoch, 0, EventPayload::Stop { location: SITE.into(), reason: StopReason::Exited(0) })
}
fn report(epoch: u64) -> StopReport {
    StopReport { location: SITE.into(), reason: StopReason::Exited(0), steps: 1, epoch: Epoch(epoch), events_truncated: false }
}
fn capture(j: &mut EventJournal) -> SnapshotId {
    let mut mem = MemoryMap::default();
    mem.insert(0x2010, vec![1, 2], false).expect("read-only");
    j.capture(StateQuery { regs: vec![], mem_spans: vec![ir_protocol::MemSpanQuery::Absolute(AddrSpan { start: 0x2010, len: 2 })] },
        PartialState { location: SITE.into(), epoch: j.last_epoch, regs: Default::default(), mem, chase_ends: vec![] }).expect("capture")
}

#[test]
fn missing_snapshot_bytes_cannot_receive_an_id_or_advance_the_clock() {
    let mut j = journal();
    let query = StateQuery { regs: vec![], mem_spans: vec![ir_protocol::MemSpanQuery::Absolute(AddrSpan { start: 0x2010, len: 2 })] };
    let state = PartialState { location: SITE.into(), epoch: Epoch(10), regs: Default::default(), mem: MemoryMap::default(), chase_ends: vec![] };
    assert!(matches!(j.capture(query, state), Err(RuntimeError::MissingMemorySpan(_))));
    assert_eq!(j.last_epoch, Epoch(0));
    assert_eq!(capture(&mut j), SnapshotId::FIRST);
}

#[test]
fn mapping_events_update_checkpoint_inventory_atomically_without_a_supplied_table() {
    let mapped = event(2, 1, EventPayload::ObjectMapped { object: object() });
    let mut j = journal();
    let before = j.cursor();
    assert!(j.append(vec![mapped.clone()], None, Completeness::Complete, Some(&[])).is_err());
    assert_eq!(j.cursor(), before);
    assert_eq!(j.mapping(), MappingGeneration::FIRST);
    j.append(vec![mapped.clone()], None, Completeness::Complete, None).expect("mapping");
    j.checkpoint(CheckpointId(1)).expect("checkpoint");
    let binding = j.binding(CheckpointId(1)).expect("binding");
    assert_eq!(&*binding.objects, &[object()]);
    assert!(Arc::ptr_eq(&binding.objects, &j.segments()[0].objects));
    let imported = EventJournal::from_events(contract(), vec![mapped], Completeness::Complete).expect("import");
    assert_eq!(&*imported.segments()[0].objects, &[object()]);
}

#[test]
fn every_new_inventory_charges_the_whole_table_and_unchanged_tables_share_storage() {
    let mut j = journal();
    let mut objects = Vec::new();
    let per_object = size_of::<LoadedObject>() + size_of::<AddrSpan>() + "fixture".len();
    for n in 1..=16 {
        let mut next = object();
        next.id = ObjectId(n);
        next.spans[0].start += u64::from(n) * 16;
        objects.push(next.clone());
        assert_eq!(j.inventory_charge(&objects), objects.len() * per_object);
        let epoch = u64::from(n);
        j.append(vec![event(epoch, 1, EventPayload::ObjectMapped { object: next })], None, Completeness::Complete, Some(&objects))
            .expect("publish growing inventory");
        assert_eq!(j.inventory_charge(&objects), 0);
        j.append(vec![], Some(report(epoch)), Completeness::Complete, Some(&objects)).expect("unchanged inventory");
        let pair = j.segments().last_chunk::<2>().expect("two segments");
        assert!(Arc::ptr_eq(&pair[0].objects, &pair[1].objects));
    }
}

#[test]
fn entry_seed_refuses_bounds_inside_a_segment_containing_a_mapping_change() {
    let mut j = journal();
    let start = j.cursor();
    let id = capture(&mut j);
    j.append(vec![stop(1)], None, Completeness::Complete, None).expect("first segment");
    let first = j.cursor();
    j.append(vec![event(2, 1, EventPayload::ObjectMapped { object: object() }), stop(3)],
        None, Completeness::Complete, None).expect("second segment");
    let middle = j.occurrences()[1].cursor;
    assert!(j.entry_seed(id, SITE, start, first).is_some());
    assert!(j.entry_seed(id, SITE, start, middle).is_none());
    assert!(j.entry_seed(id, SITE, middle, j.cursor()).is_none());
}

#[test]
fn invalid_drain_has_no_visible_prefix_or_clock_advance() {
    let mut invalid = contract();
    invalid.placement.mapping_spans[0].len = 0;
    assert!(matches!(EventJournal::new(SessionId::FIRST, invalid, vec![]), Err(RuntimeError::InvalidSpan(_))));
    let mut j = journal();
    let before = j.cursor();
    assert!(matches!(j.append(vec![stop(2), stop(1)], None, Completeness::Complete, None),
        Err(RuntimeError::NonMonotonicEventEpoch { previous: Epoch(2), current: Epoch(1) })));
    assert!(j.append(vec![stop(2)], Some(report(1)), Completeness::Complete, None).is_err());
    assert!(j.segments().is_empty() && j.occurrences().is_empty());
    assert_eq!(j.cursor(), before);
    j.append(vec![stop(1)], Some(report(2)), Completeness::Complete, None).expect("good batch");
    assert!(j.append(vec![stop(1)], None, Completeness::Complete, None).is_err());
    assert_eq!(j.events().count(), 1);
    assert!(SessionId::new(0).is_err());
    assert!(Sequence::new(u64::MAX).expect("max").next().is_err());
}

#[test]
fn recording_keeps_objects_stop_omissions_and_order() {
    let mut limit = report(5);
    limit.reason = StopReason::StepLimit;
    let rows = vec![event(4, 17, EventPayload::ProjectionOmitted { location: SITE.into(), failure: ProjectionFailure::CaptureTooLarge }),
        event(4, 2, EventPayload::ObjectMapped { object: object() }), stop(5)];
    let mut recording = Recording::with_objects(contract(), vec![object()], rows.clone(), limit, TruncationReason::EventLimit);
    let j = EventJournal::from_recording(recording.clone()).expect("journal");
    assert!(j.events().eq(&rows));
    assert_eq!(j.occurrences()[0].projections[..], rows[..2]);
    assert_eq!(j.segments()[0].objects.as_ref(), &[object()]);
    assert_eq!(j.segments()[0].stop, Some(limit));
    assert_eq!(j.segments()[0].omitted_projections, 1);
    assert_eq!(j.completeness(), Completeness::Truncated(TruncationReason::EventLimit));
    recording.completeness = Completeness::Complete;
    assert!(EventJournal::from_recording(recording).is_err());
    let stop = event(2, 0, EventPayload::Stop { location: SITE.into(), reason: StopReason::StepLimit });
    assert!(EventJournal::from_events(contract(), vec![stop], Completeness::Complete).is_err());
}

#[test]
fn restore_clips_history_without_resetting_observer_clock_or_reusing_occurrences() {
    let mut j = journal();
    let saved = j.cursor();
    let ck = CheckpointId(7);
    j.checkpoint(ck).expect("checkpoint");
    j.append(vec![stop(2)], Some(report(2)), Completeness::Complete, None).expect("first");
    let late = capture(&mut j);
    let restored = j.restore(ck).expect("restore");
    assert!(j.append(vec![stop(1)], None, Completeness::Complete, None).is_err());
    j.append(vec![stop(2)], Some(report(2)), Completeness::Complete, None).expect("second");
    j.append(vec![stop(2)], Some(report(2)), Completeness::Complete, None).expect("third");
    assert_eq!(j.occurrences().len(), 3);
    assert_ne!(j.occurrences()[0].cursor.branch, restored.branch);
    assert_eq!(j.ancestry(restored.branch).expect("ancestry"), [saved, j.cursor()]);
    assert!(j.entry_seed(late, SITE, restored, j.cursor()).is_none());
    j.release(ck).expect("release");
    let before = j.cursor();
    assert!(j.restore(ck).is_err());
    assert_eq!(j.cursor(), before);
    assert_eq!(j.branches()[&restored.branch].parent, Some(saved));
}

#[test]
fn entry_seed_rejects_late_even_after_eventless_run_and_rejects_interventions() {
    for case in 0..4 {
        let mut j = journal();
        let start = j.cursor();
        let seed = capture(&mut j);
        j.append(vec![], Some(report(1)), Completeness::Complete, None).expect("silent execution");
        let captured = j.entry_seed(seed, SITE, start, j.cursor()).expect("eligible");
        assert!(!captured.state.mem.segments().next().expect("memory").1.writable);
        assert!(j.entry_seed(seed, Coord { addr: SITE.addr + 1, ..SITE }, start, j.cursor()).is_none());
        let late = capture(&mut j);
        assert!(j.entry_seed(late, SITE, start, j.cursor()).is_none());
        match case {
            0 => {
                let mut delta = StateDelta::default();
                delta.inputs.insert(0, 0x201);
                let at = j.apply(delta.clone()).expect("apply");
                assert_eq!(j.branches()[&at.branch].cause, BranchCause::Mutation { delta, scope: MutationScope::DataOnly });
            }
            1 => j.close_gap(Gap::Transport, None),
            2 => j.append(vec![event(2, 0, EventPayload::ObjectMapped { object: object() })], None, Completeness::Complete, None).expect("mapping"),
            _ => j.close_gap(Gap::RetentionLimit, Some(report(2))),
        }
        assert!(j.entry_seed(seed, SITE, start, j.cursor()).is_none());
        if matches!(case, 1 | 3) {
            assert!(j.checkpoint(CheckpointId(1)).is_err());
            assert_ne!(j.completeness(), Completeness::Complete);
        }
    }
}

#[test]
fn restore_restores_revision_identity_without_rewinding_code_generation_or_evidence() {
    let mut j = journal();
    let base_ck = CheckpointId(11);
    assert_eq!(j.initial_revision(), None);
    assert_eq!(j.revision(), None);
    j.checkpoint(base_ck).expect("base checkpoint");
    assert_eq!(j.binding(base_ck).expect("binding").revision, None);

    let rev_a = [0xaa; 32];
    let rev_b = [0xbb; 32];
    let diverged = ir_protocol::AttestationReport {
        evidence_level: EvidenceLevel::Diverged,
        code_generation: CodeGeneration(1),
        verified_bytes: 0,
        total_exec_bytes: 0,
        detail: Some("live patch".into()),
    };
    assert!(j.apply_revision_scoped(StateDelta::default(), CodeGeneration::INITIAL, Some(rev_a), &diverged).is_err());
    j.apply_revision_scoped(StateDelta::default(), CodeGeneration(1), Some(rev_a), &diverged).expect("apply rev_a");
    assert_eq!(j.revision(), Some(rev_a));
    assert_eq!(j.attestation().code_generation, CodeGeneration(1));
    assert_eq!(j.attestation().evidence_level, EvidenceLevel::Diverged);

    let rev_ck = CheckpointId(12);
    j.checkpoint(rev_ck).expect("rev_a checkpoint");
    let mut gen2 = diverged.clone();
    gen2.code_generation = CodeGeneration(2);
    j.apply_revision_scoped(StateDelta::default(), CodeGeneration(2), Some(rev_b), &gen2).expect("apply rev_b");
    assert_eq!(j.revision(), Some(rev_b));

    j.restore(rev_ck).expect("restore rev_a");
    assert_eq!(j.revision(), Some(rev_a));
    assert_eq!(j.attestation().code_generation, CodeGeneration(2));
    assert_eq!(j.attestation().evidence_level, EvidenceLevel::Diverged);

    j.restore(base_ck).expect("restore base");
    assert_eq!(j.revision(), None);
    assert_eq!(j.attestation().code_generation, CodeGeneration(2));
    assert_eq!(j.attestation().evidence_level, EvidenceLevel::Diverged);

    assert!(j.set_initial_revision(Some(rev_a)).is_err());
}
