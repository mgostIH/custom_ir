use super::journal::{MappingJournal, diff_coverage};
use ir_protocol::{
    AddrSpan, CapturedSpan, CodeSnapshotCapture, CodeSpanKind, Coord, CoverageBitmap, CoverageHit,
    CoverageKind, CoverageWindow, DirtyRegion, Epoch, MachineTarget, Mapping, MappingBatch,
    MappingChange, MappingEvent, MappingPermissions as Perm, PriorMapping, SharingEvidence,
};
use ir_runtime::journal::{BranchId, Cursor, Sequence, SessionId};

const ARCH: MachineTarget = MachineTarget::X86_SYSV;
const AT: Cursor = Cursor { session: SessionId::FIRST, branch: BranchId::FIRST, sequence: Sequence::FIRST };
const FILE: SharingEvidence = SharingEvidence::SharedBacking { backing_id: 0x221 };

fn map(start: u64, len: u64, id: u64) -> Mapping {
    Mapping {
        span: AddrSpan { start, len }, backing_incarnation_id: id, backing_offset: 500,
        permissions: Perm::RX, sharing_evidence: FILE,
    }
}

fn batch(first_sequence: u64, changes: Vec<MappingChange>) -> MappingBatch {
    MappingBatch {
        first_sequence, coverage: CoverageKind::JournalObserved,
        events: changes.into_iter().map(|change| MappingEvent { epoch: Epoch(first_sequence), change }).collect(),
    }
}

#[test]
fn split_protect_remove_and_replace_keep_physical_offsets() {
    let mut journal = MappingJournal::new(ARCH, AT);
    let initial = map(100, 100, 7);
    journal.append(AT, batch(1, vec![
        MappingChange::MappingAdded(initial),
        MappingChange::ProtectionChanged {
            span: AddrSpan { start: 120, len: 40 }, backing_incarnation_id: 7, old: Perm::RX, new: Perm::RW,
        },
        MappingChange::MappingRemoved { span: AddrSpan { start: 130, len: 10 }, backing_incarnation_id: Some(7) },
    ])).expect("initial mappings");
    assert_eq!(journal.mappings().map(|m| (m.span.start, m.span.len, m.backing_offset, m.permissions)).collect::<Vec<_>>(), [
        (100, 20, 500, Perm::RX), (120, 10, 520, Perm::RW), (140, 20, 540, Perm::RW), (160, 40, 560, Perm::RX),
    ]);
    assert!(journal.mapping_at(135).is_none());
    assert!(journal.mappings().all(|m| m.sharing_evidence == FILE && m.backing_incarnation_id == 7));
    let replacement = Mapping { sharing_evidence: SharingEvidence::Anonymous, ..map(110, 70, 8) };
    journal.append(AT, batch(4, vec![MappingChange::MappingReplaced {
        prior: vec![
            PriorMapping { span: AddrSpan { start: 110, len: 20 }, backing_incarnation_id: 7 },
            PriorMapping { span: AddrSpan { start: 140, len: 40 }, backing_incarnation_id: 7 },
        ],
        mapping: replacement,
    }])).expect("partial replacement");
    assert_eq!(journal.mappings().copied().collect::<Vec<_>>(), [
        map(100, 10, 7), replacement, Mapping { backing_offset: 580, ..map(180, 20, 7) },
    ]);
    assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
}

#[test]
fn va_reuse_is_not_identity_and_dirty_queries_preserve_address_spaces() {
    let mut journal = MappingJournal::new(ARCH, AT);
    let a = map(100, 8, 41);
    let b = Mapping { sharing_evidence: SharingEvidence::Anonymous, ..map(100, 8, 42) };
    let a_again = map(100, 8, 43);
    let dirty = DirtyRegion { address_space: 0, span: a.span, backing_incarnation_id: Some(41) };
    let device = DirtyRegion { address_space: 4, backing_incarnation_id: None, ..dirty };
    journal.append(AT, batch(1, vec![
        MappingChange::MappingAdded(a), MappingChange::DirtyRegion(dirty), MappingChange::DirtyRegion(device),
        MappingChange::MappingReplaced {
            prior: vec![PriorMapping { span: a.span, backing_incarnation_id: 41 }], mapping: b,
        },
        MappingChange::MappingRemoved { span: b.span, backing_incarnation_id: None },
        MappingChange::MappingAdded(a_again),
    ])).expect("ABA");
    assert_eq!(journal.mapping_at(104), Some(&a_again));
    assert_eq!(journal.dirty_regions().collect::<Vec<_>>(), [(Epoch(1), dirty), (Epoch(1), device)]);
    assert_eq!(journal.events_overlapping(a.span).count(), 5);
    assert_eq!(journal.coverage(), CoverageKind::JournalObserved);
    let mut capture = CodeSnapshotCapture {
        epoch: Epoch(1), coverage: CoverageKind::JournalObserved,
        spans: vec![CapturedSpan { mapping: a, kind: CodeSpanKind::Executable { context: 0 }, bytes: vec![0xc3; 8] }],
    };
    journal.reconcile(&mut capture);
    assert_eq!(capture.coverage, CoverageKind::StopBoundaryOnly, "stale A masqueraded as fresh A");
    assert!(journal.mapping_at(100).is_none());
}

#[test]
fn missed_events_epoch_regression_and_scope_mismatch_cannot_claim_continuity() {
    let a = map(100, 8, 3);
    let mut journal = MappingJournal::new(ARCH, AT);
    assert_eq!(journal.coverage(), CoverageKind::StopBoundaryOnly);
    journal.append(AT, batch(1, vec![MappingChange::MappingAdded(a)])).expect("seed");
    let foreign = Cursor { session: AT.session.next().expect("second session"), ..AT };
    assert!(journal.append(foreign, batch(2, vec![])).is_err());
    let other_branch = Cursor { branch: AT.branch.next().expect("other branch"), ..AT };
    assert!(journal.append(other_branch, batch(2, vec![])).is_err());
    assert_eq!(journal.mapping_at(100), Some(&a));
    journal.append(AT, batch(3, vec![])).expect("lost second transition");
    assert!(journal.has_gap());
    assert!(journal.mapping_at(100).is_none());
    journal.append(AT, batch(3, vec![MappingChange::MappingAdded(map(100, 8, 4))])).expect("fresh positive observation");
    assert_eq!(journal.coverage(), CoverageKind::StopBoundaryOnly);
    let mut regression = batch(4, vec![MappingChange::MappingAdded(map(110, 8, 4))]);
    regression.events[0].epoch = Epoch(1);
    assert!(journal.append(AT, regression).is_err());
    assert!(journal.mapping_at(110).is_none());
    for missed in [
        MappingBatch { coverage: CoverageKind::StopBoundaryOnly, ..batch(2, vec![]) },
        batch(2, vec![MappingChange::ProtectionChanged { span: a.span, backing_incarnation_id: 1, old: Perm::RX, new: Perm::R }]),
        batch(2, vec![MappingChange::MappingAdded(map(100, 8, 4))]),
    ] {
        let mut j = MappingJournal::new(ARCH, AT);
        j.append(AT, batch(1, vec![MappingChange::MappingAdded(a)])).expect("seed");
        j.append(AT, missed).expect("conservative downgrade");
        assert_eq!(j.coverage(), CoverageKind::StopBoundaryOnly);
    }
}

#[test]
fn branch_cut_forgets_topology_but_not_stream_loss_or_epochs() {
    let mut journal = MappingJournal::new(ARCH, AT);
    let at = Cursor {
        branch: AT.branch.next().expect("new branch"),
        sequence: AT.sequence.next().expect("new cursor"),
        ..AT
    };
    journal.append(AT, batch(2, vec![MappingChange::MappingAdded(map(100, 8, 41))])).expect("gap");
    journal.begin_branch(at).expect("fork");
    assert!(journal.events().is_empty());
    assert!(journal.mapping_at(100).is_none());
    assert_eq!(journal.next_sequence(), 3);
    journal.append(at, batch(3, vec![])).expect("continued stream");
    assert_eq!(journal.coverage(), CoverageKind::StopBoundaryOnly);
    let mut stale = batch(3, vec![MappingChange::MappingAdded(map(100, 8, 42))]);
    stale.events[0].epoch = Epoch(1);
    assert!(journal.append(at, stale).is_err());
    assert!(journal.mapping_at(100).is_none());
}

#[test]
fn idle_vs_input_ranks_new_thumb_hits_then_increases_without_wrapping() {
    let bitmap = |first_frame, rows: &[(u64, u64)]| CoverageBitmap {
        window: CoverageWindow { first_frame, frame_count: 50 },
        hits: rows.iter().map(|&(addr, count)| CoverageHit { pc: Coord { context: 1, addr }, count }).collect(),
    };
    let idle = bitmap(0, &[(2, 1), (6, 50), (8, 1), (12, 8)]);
    let active = bitmap(50, &[(2, u64::MAX), (4, 3), (6, 23), (8, 4), (10, 3), (12, 8), (14, 5)]);
    let ranked = diff_coverage(MachineTarget::GBA, &idle, &active).expect("diff");
    assert_eq!(ranked.iter().map(|row| (row.pc.addr, row.newly_hit(), row.increase())).collect::<Vec<_>>(), [
        (14, true, 5), (4, true, 3), (10, true, 3), (2, false, u64::MAX - 1), (8, false, 3),
    ]);
    let mut wrong = active;
    wrong.window.frame_count = 1;
    assert!(diff_coverage(MachineTarget::GBA, &idle, &wrong).is_err());
}
