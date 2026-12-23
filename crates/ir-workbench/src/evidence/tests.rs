use super::*;
use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest, admit};
use ir_protocol::{AddrSpan, CheckpointId, Epoch, ObservedVptr, Placement, RuntimeEvent};
use ir_runtime::journal::SessionId;

const SITE: Coord = Coord { context: 0, addr: 0x1000 };
const DEST: Coord = Coord { context: 0, addr: 0x1010 };
fn fixture() -> (AdmittedImage, EventJournal) {
    let mut rom = vec![0; 0x1020];
    rom[..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
    rom[8..12].copy_from_slice(&(SITE.addr as u32).to_be_bytes());
    rom[0x1000..0x1004].copy_from_slice(&0x0320_f809_u32.to_be_bytes()); // jalr $ra, $t9; nop
    rom[0x1008..0x100c].copy_from_slice(&0x0320_f809_u32.to_be_bytes()); // same call, not the boot entry
    let image = admit(ImageSource::N64(rom), PlacementRequest::default(), AdmissionPolicy::default()).expect("admitted");
    let c = ImageContract { target: image.target(), sha1: image.digest().parse().expect("digest"), placement: Placement {
        static_base: SITE.addr, runtime_base: SITE.addr, mapping_spans: vec![AddrSpan { start: SITE.addr, len: 0x20 }],
    } };
    (image, EventJournal::new_with_attestation(SessionId::FIRST, c, vec![], ir_protocol::AttestationReport::verified_interval(0x20)).expect("journal"))
}
fn row(probe: u64, dst: TargetAddr, owner: Option<Coord>, kind: TransferKind) -> RuntimeEvent {
    RuntimeEvent { probe_id: ProbeId(probe), epoch: Epoch(5), payload: EventPayload::Transfer { src: SITE, dst, kind,
        vptr: Some(ObservedVptr::Module(0x1008)), vptr_offset: Some(-4), owner } }
}
fn call(probe: u64, target: Coord) -> RuntimeEvent { row(probe, target.into(), Some(SITE), TransferKind::IndirectCall) }
fn append(j: &mut EventJournal, rows: Vec<RuntimeEvent>) { j.append(rows, None, Completeness::Complete, None).expect("batch"); }
fn selected<'a>(j: &'a EventJournal, image: &AdmittedImage) -> UntrustedProposal<'a> {
    propose(select(j, SelectionRequest::default()).expect("selection"), image).expect("proposal")
}

#[test]
fn self_reported_owner_at_decodable_call_outside_any_scope_is_not_evidence() {
    let (image, mut j) = fixture();
    let mut unscoped = call(1, DEST);
    let at = Coord { addr: 0x1008, ..SITE };
    if let EventPayload::Transfer { src, owner, .. } = &mut unscoped.payload { *src = at; *owner = Some(at); }
    append(&mut j, vec![unscoped]);
    let p = selected(&j, &image);
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded()[0].reason, Exclusion::MissingOwner);
}

#[test]
fn repeated_probes_retain_one_occurrence_and_restoring_excludes_abandoned_future() {
    let (image, mut j) = fixture();
    j.checkpoint(CheckpointId(1)).expect("save");
    append(&mut j, vec![call(7, SITE)]);
    let old = j.cursor();
    j.restore(CheckpointId(1)).expect("restore");
    append(&mut j, vec![call(2, DEST), call(3, DEST)]);
    let first = j.cursor();
    append(&mut j, vec![call(4, DEST)]);
    let p = selected(&j, &image);
    assert_eq!(p.dispatches().len(), 1);
    assert_eq!(&*p.dispatches()[0].targets, &[DEST]);
    assert_eq!(&*p.dispatches()[0].occurrences, &[first, j.cursor()]);
    assert_eq!(j.occurrences()[1].projections.len(), 2);
    let old_selection = select(&j, SelectionRequest { branch: Some(old.branch), ..Default::default() }).expect("prior branch");
    let p = propose(old_selection, &image).expect("old proposal");
    assert_eq!(&*p.dispatches()[0].targets, &[SITE]);
    assert_eq!(&*p.dispatches()[0].occurrences, &[old]);
    assert!(select(&j, SelectionRequest { after: Some(old.sequence), ..Default::default() }).is_err());
}

#[test]
fn mixed_site_and_ambiguous_owners_never_form_module_only_domains() {
    let (image, mut j) = fixture();
    append(&mut j, vec![call(1, DEST)]);
    append(&mut j, vec![row(2, TargetAddr::External { context: 0, addr: DEST.addr }, None, TransferKind::IndirectCall)]);
    let p = selected(&j, &image);
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded().iter().map(|e| e.reason).collect::<Vec<_>>(), [Exclusion::MixedDomain, Exclusion::ExternalDestination]);
    let (image, mut j) = fixture();
    append(&mut j, vec![call(1, DEST), row(2, DEST.into(), Some(DEST), TransferKind::IndirectCall)]);
    let p = selected(&j, &image);
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded()[0].reason, Exclusion::AmbiguousOwner);
}

#[test]
fn excluded_kinds_missing_owner_and_non_call_instruction_stay_visible() {
    let (image, mut j) = fixture();
    let mut forged = call(5, DEST);
    if let EventPayload::Transfer { src, owner, .. } = &mut forged.payload { *src = DEST; *owner = Some(DEST); }
    append(&mut j, vec![row(1, DEST.into(), None, TransferKind::IndirectCall), row(2, DEST.into(), Some(SITE), TransferKind::DirectCall),
        row(3, DEST.into(), Some(SITE), TransferKind::IndirectJump), RuntimeEvent { epoch: Epoch(5), probe_id: ProbeId(4),
            payload: EventPayload::CallSample { site: SITE, callee: DEST.into(), owner: Some(SITE), regs: BTreeMap::new(), return_reg: None } }, forged]);
    let p = selected(&j, &image);
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded().iter().map(|e| e.reason).collect::<Vec<_>>(), [Exclusion::MissingOwner, Exclusion::DirectCall,
        Exclusion::IndirectJump, Exclusion::CallSample, Exclusion::UnauthenticatedSource]);
    let mut wrong = j.contract().clone();
    wrong.placement.mapping_spans[0].len -= 1;
    let wrong = EventJournal::from_events_with_attestation(wrong, ir_protocol::AttestationReport::verified_interval(0x20), vec![], Completeness::Complete).expect("valid other placement");
    assert!(matches!(propose(select(&wrong, Default::default()).expect("path"), &image), Err(EvidenceError::ImageMismatch)));
}

#[test]
fn static_owner_attribution_resolves_unique_owner_without_mutating_journal() {
    let (image, mut j) = fixture();
    append(&mut j, vec![row(1, DEST.into(), None, TransferKind::IndirectCall)]);
    // Strict propose keeps owner: None excluded.
    let strict = selected(&j, &image);
    assert!(strict.dispatches().is_empty());
    assert_eq!(strict.excluded()[0].reason, Exclusion::MissingOwner);
    // Attributed propose resolves unique N64 boot-entry owner and tags provenance.
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert_eq!(p.dispatches().len(), 1);
    assert_eq!(p.dispatches()[0].owner, SITE);
    assert_eq!(p.dispatches()[0].owner_source, OwnerSource::StaticallyAttributed);
    assert_eq!(&*p.dispatches()[0].targets, &[DEST]);
    // Raw EventJournal must remain untouched with owner: None.
    if let EventPayload::Transfer { owner, .. } = j.occurrences()[0].projections[0].payload {
        assert_eq!(owner, None);
    } else {
        panic!("expected transfer");
    }
    // Unowned site outside any scope stays MissingOwner even with attribution.
    let (image, mut j) = fixture();
    let mut unscoped = row(2, DEST.into(), None, TransferKind::IndirectCall);
    if let EventPayload::Transfer { src, .. } = &mut unscoped.payload { *src = Coord { addr: 0x1008, ..SITE }; }
    append(&mut j, vec![unscoped]);
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded()[0].reason, Exclusion::MissingOwner);
    // External destination stays ExternalDestination and is never attributed.
    let (image, mut j) = fixture();
    append(&mut j, vec![row(3, TargetAddr::External { context: 0, addr: DEST.addr }, None, TransferKind::IndirectCall)]);
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert!(p.dispatches().is_empty());
    assert_eq!(p.excluded()[0].reason, Exclusion::ExternalDestination);
    // Conflicting adapter-supplied vs statically-attributed owner at the same site fails closed.
    let (image, mut j) = fixture();
    append(&mut j, vec![row(4, DEST.into(), None, TransferKind::IndirectCall), row(5, DEST.into(), Some(DEST), TransferKind::IndirectCall)]);
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert!(p.dispatches().is_empty());
    assert!(p.excluded().iter().all(|e| e.reason == Exclusion::AmbiguousOwner));
    // Rejected internal row at a mixed external/internal site keeps raw owner=None (no derived leak).
    let (image, mut j) = fixture();
    append(&mut j, vec![
        row(6, DEST.into(), None, TransferKind::IndirectCall),
        row(7, TargetAddr::External { context: 0, addr: DEST.addr }, None, TransferKind::IndirectCall),
    ]);
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert!(p.dispatches().is_empty());
    assert!(p.excluded().iter().all(|e| e.owner.is_none()));
    // Contradictory CallSample appearing BEFORE an unowned IndirectCall at the same cursor/site poisons it.
    let (image, mut j) = fixture();
    let other_dest = Coord { addr: 0x1020, ..DEST };
    append(&mut j, vec![
        RuntimeEvent {
            epoch: Epoch(5),
            probe_id: ProbeId(8),
            payload: EventPayload::CallSample {
                site: SITE,
                callee: other_dest.into(),
                owner: None,
                regs: BTreeMap::new(),
                return_reg: None,
            },
        },
        row(9, DEST.into(), None, TransferKind::IndirectCall),
    ]);
    let p = propose_attributed(select(&j, SelectionRequest::default()).expect("selection"), &image).expect("proposal");
    assert!(p.dispatches().is_empty());
    assert!(p.excluded().iter().any(|e| e.reason == Exclusion::ConflictingProjection));
}
