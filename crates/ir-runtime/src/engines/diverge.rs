use ir_protocol::{AddrSpan, Completeness, Epoch, EventPayload, FaultKind, ImageDigest, LoadedObject, MemoryMap, MutableMachine, ObjectOffset, ObservedVptr, Placement, ProjectionFailure, Recording, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StopReason, TargetAddr, TruncationReason, insert_loaded_object, resolve_loaded_object};
use crate::rollback::CheckpointGuard;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivergenceKind { EventKind, CausalGrouping, Coord, ControlTarget, WriteDelta, RegDelta, MissingInA, MissingInB, TerminalOutcome, ImageIdentity }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Divergence {
    pub index: usize,
    pub raw_index_a: Option<usize>,
    pub raw_index_b: Option<usize>,
    pub epoch_a: Option<Epoch>,
    pub epoch_b: Option<Epoch>,
    pub location: TargetAddr,
    pub kind: DivergenceKind,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum GuestAddr { Image(u64), Absolute(u64) }

fn normalized(p: &Placement, addr: u64) -> GuestAddr {
    if p.contains_runtime_addr(addr) && let Some(rva) = p.runtime_to_rva(addr) { GuestAddr::Image(rva) }
    else { GuestAddr::Absolute(addr) }
}

fn same_ends(pa: &Placement, a: &[ir_protocol::ChaseEnd], pb: &Placement, b: &[ir_protocol::ChaseEnd]) -> bool {
    use ir_protocol::ChaseEnd;
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| match (a, b) {
        (ChaseEnd::Unavailable(a), ChaseEnd::Unavailable(b)) => normalized(pa, *a) == normalized(pb, *b),
        (ChaseEnd::Null | ChaseEnd::DepthLimit | ChaseEnd::Unavailable(_), _) => a == b,
    })
}

fn same_span(a: &Placement, span_a: AddrSpan, b: &Placement, span_b: AddrSpan) -> bool {
    span_a.len == span_b.len
        && normalized(a, span_a.start) == normalized(b, span_b.start)
        && a.fragments(span_a, false).map(|(s, module)| (normalized(a, s.start), s.len, module))
            .eq(b.fragments(span_b, false).map(|(s, module)| (normalized(b, s.start), s.len, module)))
}

fn ordered_bytes<'a>(p: &Placement, mem: &'a MemoryMap) -> impl Iterator<Item = (GuestAddr, bool, u8)> + use<'a> {
    let mut parts = Vec::new();
    for (start, segment) in mem.segments() {
        for (span, _) in p.fragments(AddrSpan { start, len: segment.bytes.len() as u64 }, false) {
            let from = (span.start - start) as usize;
            parts.push((normalized(p, span.start), segment.writable, &segment.bytes[from..from + span.len as usize]));
        }
    }
    parts.sort_unstable_by_key(|row| row.0);
    parts.into_iter().flat_map(|(base, writable, bytes)| bytes.iter().enumerate().map(move |(offset, &byte)| {
        let offset = offset as u64;
        let addr = match base { GuestAddr::Image(n) => GuestAddr::Image(n + offset), GuestAddr::Absolute(n) => GuestAddr::Absolute(n + offset) };
        (addr, writable, byte)
    }))
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum NormTarget {
    Module(ir_protocol::Coord),
    Object { context: u32, digest: ImageDigest, offset: ObjectOffset },
    Unmapped { context: u32, addr: u64 },
}

fn norm_target(objects: &[LoadedObject], target: TargetAddr) -> NormTarget {
    match target {
        TargetAddr::Module(coord) => NormTarget::Module(coord),
        TargetAddr::External { context, addr } => match resolve_loaded_object(objects, addr) {
            Some((obj, offset)) => NormTarget::Object { context, digest: obj.digest, offset },
            None => NormTarget::Unmapped { context, addr },
        },
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum NormVptr {
    Module(u64),
    Object { digest: ImageDigest, offset: ObjectOffset },
    Unmapped(u64),
}

fn norm_vptr(objects: &[LoadedObject], vptr: Option<ObservedVptr>) -> Option<NormVptr> {
    match vptr? {
        ObservedVptr::Module(addr) => Some(NormVptr::Module(addr)),
        ObservedVptr::External(addr) => Some(match resolve_loaded_object(objects, addr) {
            Some((obj, offset)) => NormVptr::Object { digest: obj.digest, offset },
            None => NormVptr::Unmapped(addr),
        }),
    }
}

fn compare_stop(pa: &Placement, oa: &[LoadedObject], a: StopReason, pb: &Placement, ob: &[LoadedObject], b: StopReason) -> Option<DivergenceKind> {
    use StopReason as S;
    match (a, b) {
        (S::ProbeHit(_), S::ProbeHit(_)) => None,
        (S::MissingMemorySpan(a), S::MissingMemorySpan(b))
        | (S::Fault(FaultKind::ReadOnlyMemory(a)), S::Fault(FaultKind::ReadOnlyMemory(b)))
        | (S::Fault(FaultKind::MisalignedMemory(a)), S::Fault(FaultKind::MisalignedMemory(b))) =>
            (!same_span(pa, a, pb, b)).then_some(DivergenceKind::EventKind),
        (S::Returned(a), S::Returned(b)) => (norm_target(oa, a) != norm_target(ob, b)).then_some(DivergenceKind::ControlTarget),
        (S::StepLimit | S::ProbeHit(_) | S::Returned(_) | S::Exited(_) | S::Fault(_) | S::ExternalBoundary(_) | S::MissingMemorySpan(_) | S::Interrupted | S::SignalStop(_), _) =>
            (a != b).then_some(DivergenceKind::EventKind),
    }
}

fn normalized_addr(p: &Placement, objects: &[LoadedObject], addr: u64) -> NormAddr {
    if p.contains_runtime_addr(addr) && let Some(rva) = p.runtime_to_rva(addr) {
        NormAddr::Image(rva)
    } else if let Some((obj, offset)) = resolve_loaded_object(objects, addr) {
        NormAddr::Object { digest: obj.digest, offset }
    } else {
        NormAddr::Unmapped(addr)
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum NormAddr {
    Image(u64),
    Object { digest: ImageDigest, offset: ObjectOffset },
    Unmapped(u64),
}

fn compare(pa: &Placement, oa: &[LoadedObject], a: &RuntimeEvent, pb: &Placement, ob: &[LoadedObject], b: &RuntimeEvent) -> Option<DivergenceKind> {
    use DivergenceKind as D;
    use EventPayload as E;
    if std::mem::discriminant(&a.payload) != std::mem::discriminant(&b.payload) { return Some(D::EventKind); }
    match (&a.payload, &b.payload) {
        (E::Stop { reason: ra, .. }, E::Stop { reason: rb, .. }) => {
            if let (StopReason::Returned(ta), StopReason::Returned(tb)) = (ra, rb) {
                return (norm_target(oa, *ta) != norm_target(ob, *tb)).then_some(D::ControlTarget);
            }
            if a.payload.location() != b.payload.location() { return Some(D::Coord); }
            compare_stop(pa, oa, *ra, pb, ob, *rb)
        }
        _ => {
            if a.payload.location() != b.payload.location() { return Some(D::Coord); }
            match (&a.payload, &b.payload) {
                (E::Hit { regs: a, .. }, E::Hit { regs: b, .. }) | (E::RegCapture { regs: a, .. }, E::RegCapture { regs: b, .. }) => (a != b).then_some(D::RegDelta),
                (E::Transfer { dst: a, kind: ka, vptr: va, vptr_offset: oa_off, owner: wa, .. }, E::Transfer { dst: b, kind: kb, vptr: vb, vptr_offset: ob_off, owner: wb, .. }) => {
                    if ka != kb { Some(D::EventKind) }
                    else { (norm_target(oa, *a) != norm_target(ob, *b) || norm_vptr(oa, *va) != norm_vptr(ob, *vb) || oa_off != ob_off || wa != wb).then_some(D::ControlTarget) }
                }
                (E::MemAccess { addr: a, width: wa, kind: ka, delta: da, .. }, E::MemAccess { addr: b, width: wb, kind: kb, delta: db, .. }) => {
                    let sa = AddrSpan { start: *a, len: u64::from(*wa) };
                    let sb = AddrSpan { start: *b, len: u64::from(*wb) };
                    if ka != kb { Some(D::EventKind) } else { (!same_span(pa, sa, pb, sb) || da != db).then_some(D::WriteDelta) }
                }
                (E::WatchHit { watched: sa, trigger: ka, delta: da, .. }, E::WatchHit { watched: sb, trigger: kb, delta: db, .. }) => {
                    if ka != kb { Some(D::EventKind) } else { (!same_span(pa, *sa, pb, *sb) || da != db).then_some(D::WriteDelta) }
                }
                (E::CallSample { callee: a, regs: ra, return_reg: va, owner: oa_own, .. }, E::CallSample { callee: b, regs: rb, return_reg: vb, owner: ob_own, .. }) => {
                    if norm_target(oa, *a) != norm_target(ob, *b) || oa_own != ob_own { Some(D::ControlTarget) } else { (ra != rb || va != vb).then_some(D::RegDelta) }
                }
                (E::VptrSample { receiver_addr: a, vptr: va, vptr_offset: oa_off, vptr_at_load: la, owner: wa, .. }, E::VptrSample { receiver_addr: b, vptr: vb, vptr_offset: ob_off, vptr_at_load: lb, owner: wb, .. }) => {
                    (normalized_addr(pa, oa, *a) != normalized_addr(pb, ob, *b) || norm_vptr(oa, Some(*va)) != norm_vptr(ob, Some(*vb)) || oa_off != ob_off || la != lb || wa != wb).then_some(D::ControlTarget)
                }
                (E::Snapshot { state: a, note: na, .. }, E::Snapshot { state: b, note: nb, .. }) => {
                    if a.regs != b.regs { Some(D::RegDelta) }
                    else if !same_ends(pa, &a.chase_ends, pb, &b.chase_ends)
                        || !ordered_bytes(pa, &a.mem).eq(ordered_bytes(pb, &b.mem)) { Some(D::WriteDelta) }
                    else { (na != nb).then_some(D::EventKind) }
                }
                (E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(b), .. }) => (!same_span(pa, *a, pb, *b)).then_some(D::EventKind),
                (E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(b), .. }) => (normalized(pa, *a) != normalized(pb, *b)).then_some(D::EventKind),
                (E::ProjectionOmitted { failure: a, .. }, E::ProjectionOmitted { failure: b, .. }) => (a != b).then_some(D::EventKind),
                (E::ObjectMapped { .. }, E::ObjectMapped { .. }) => None,
                (E::Hit { .. } | E::RegCapture { .. } | E::Transfer { .. } | E::MemAccess { .. } | E::WatchHit { .. } | E::CallSample { .. } | E::VptrSample { .. } | E::Snapshot { .. } | E::Stop { .. } | E::ProjectionOmitted { .. } | E::ObjectMapped { .. }, _) => Some(D::EventKind),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Comparison { Equal, Diverged(Divergence), Inconclusive(TruncationReason) }

/// Compare the observed prefix first. A missing event is conclusive only
/// when the side missing it is complete. A later cap on the other side
/// cannot undo an already witnessed difference.
pub fn find_divergence(a: &Recording, b: &Recording) -> Comparison {
    let causal_count = |events: &[RuntimeEvent]| {
        events.iter().filter(|e| !matches!(e.payload, EventPayload::ObjectMapped { .. })).count()
    };
    let terminal = |kind| Comparison::Diverged(Divergence {
        index: causal_count(&a.events).min(causal_count(&b.events)),
        raw_index_a: None,
        raw_index_b: None,
        epoch_a: Some(a.stop.epoch),
        epoch_b: Some(b.stop.epoch),
        location: a.stop.location,
        kind,
    });
    if a.contract.verify_identity(&b.contract).is_err() || a.contract.placement.static_base != b.contract.placement.static_base {
        return terminal(DivergenceKind::ImageIdentity);
    }
    // Never certify object-normalized external equality when either recording's
    // attribution was invalidated (for example after a `dlclose`/`dlopen`
    // replacement at the same VA).
    let has_objects_or_external = |rec: &Recording| {
        let mut live_objs: Vec<&LoadedObject> = rec.objects.iter().collect();
        let mut has_ext = matches!(rec.stop.reason, StopReason::Returned(TargetAddr::External { .. }));
        for e in &rec.events {
            match &e.payload {
                EventPayload::ObjectMapped { object } => {
                    live_objs.push(object);
                }
                EventPayload::Transfer { dst: TargetAddr::External { .. }, .. }
                | EventPayload::Transfer { vptr: Some(ObservedVptr::External(_)), .. }
                | EventPayload::CallSample { callee: TargetAddr::External { .. }, .. }
                | EventPayload::VptrSample { vptr: ObservedVptr::External(_), .. }
                | EventPayload::Stop { reason: StopReason::Returned(TargetAddr::External { .. }), .. } => {
                    has_ext = true;
                }
                EventPayload::VptrSample { receiver_addr, .. } => {
                    if !rec.contract.placement.contains_runtime_addr(*receiver_addr)
                        && live_objs.iter().any(|o| o.spans.iter().any(|sp| sp.contains(*receiver_addr)))
                    {
                        has_ext = true;
                    }
                }
                EventPayload::Hit { .. }
                | EventPayload::RegCapture { .. }
                | EventPayload::Transfer { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::WatchHit { .. }
                | EventPayload::CallSample { .. }
                | EventPayload::Snapshot { .. }
                | EventPayload::Stop { .. }
                | EventPayload::ProjectionOmitted { .. } => {}
            }
        }
        (!live_objs.is_empty(), has_ext)
    };
    let (objs_a, ext_a) = has_objects_or_external(a);
    let (objs_b, ext_b) = has_objects_or_external(b);
    if (objs_a || objs_b)
        && (ext_a || ext_b)
        && (!a.attestation.evidence_level.allows_attribution()
            || !b.attestation.evidence_level.allows_attribution())
    {
        return terminal(DivergenceKind::ImageIdentity);
    }
    let (pa, pb) = (&a.contract.placement, &b.contract.placement);
    if let Some(d) = compare_events_with_objects(pa, &a.objects, &a.events, pb, &b.objects, &b.events) {
        if d.kind == DivergenceKind::MissingInA && let Completeness::Truncated(reason) = a.completeness { return Comparison::Inconclusive(reason); }
        if d.kind == DivergenceKind::MissingInB && let Completeness::Truncated(reason) = b.completeness { return Comparison::Inconclusive(reason); }
        return Comparison::Diverged(d);
    }
    if let Completeness::Truncated(reason) = a.completeness { return Comparison::Inconclusive(reason); }
    if let Completeness::Truncated(reason) = b.completeness { return Comparison::Inconclusive(reason); }
    let oa = collect_objects(&a.objects, &a.events);
    let ob = collect_objects(&b.objects, &b.events);
    if compare_stop(pa, &oa, a.stop.reason, pb, &ob, b.stop.reason).is_some() { return terminal(DivergenceKind::TerminalOutcome); }
    Comparison::Equal
}

fn collect_objects(initial: &[LoadedObject], events: &[RuntimeEvent]) -> Vec<LoadedObject> {
    let mut out = initial.to_vec();
    for event in events {
        if let EventPayload::ObjectMapped { object } = &event.payload {
            let _ = insert_loaded_object(&mut out, object.clone());
        }
    }
    out
}

/// Relative grouping matters, not absolute epochs; register values are opaque.
/// Append-only `ObjectMapped` metadata events update each side's object table
/// without perturbing causal event comparison.
#[cfg(test)]
fn compare_events(pa: &Placement, a: &[RuntimeEvent], pb: &Placement, b: &[RuntimeEvent]) -> Option<Divergence> {
    compare_events_with_objects(pa, &[], a, pb, &[], b)
}

fn compare_events_with_objects(
    pa: &Placement, initial_a: &[LoadedObject], a: &[RuntimeEvent],
    pb: &Placement, initial_b: &[LoadedObject], b: &[RuntimeEvent],
) -> Option<Divergence> {
    let mut oa = initial_a.to_vec();
    let mut ob = initial_b.to_vec();
    let mut ia = 0usize;
    let mut ib = 0usize;
    let mut index = 0usize;
    let mut previous = (None, None);
    loop {
        while let Some(event) = a.get(ia) {
            if let EventPayload::ObjectMapped { object } = &event.payload {
                if insert_loaded_object(&mut oa, object.clone()).is_err() {
                    return Some(Divergence {
                        index,
                        raw_index_a: Some(ia),
                        raw_index_b: None,
                        epoch_a: Some(event.epoch),
                        epoch_b: None,
                        location: event.payload.location(),
                        kind: DivergenceKind::ImageIdentity,
                    });
                }
                ia += 1;
            } else {
                break;
            }
        }
        while let Some(event) = b.get(ib) {
            if let EventPayload::ObjectMapped { object } = &event.payload {
                if insert_loaded_object(&mut ob, object.clone()).is_err() {
                    return Some(Divergence {
                        index,
                        raw_index_a: None,
                        raw_index_b: Some(ib),
                        epoch_a: None,
                        epoch_b: Some(event.epoch),
                        location: event.payload.location(),
                        kind: DivergenceKind::ImageIdentity,
                    });
                }
                ib += 1;
            } else {
                break;
            }
        }
        match (a.get(ia), b.get(ib)) {
            (Some(ea), Some(eb)) => {
                let repeated = (previous.0 == Some(ea.epoch), previous.1 == Some(eb.epoch));
                let kind = if repeated.0 == repeated.1 { compare(pa, &oa, ea, pb, &ob, eb) } else { Some(DivergenceKind::CausalGrouping) };
                if let Some(kind) = kind {
                    return Some(Divergence {
                        index,
                        raw_index_a: Some(ia),
                        raw_index_b: Some(ib),
                        epoch_a: Some(ea.epoch),
                        epoch_b: Some(eb.epoch),
                        location: ea.payload.location(),
                        kind,
                    });
                }
                previous = (Some(ea.epoch), Some(eb.epoch));
                ia += 1;
                ib += 1;
                index += 1;
            }
            (Some(ea), None) => {
                return Some(Divergence {
                    index,
                    raw_index_a: Some(ia),
                    raw_index_b: None,
                    epoch_a: Some(ea.epoch),
                    epoch_b: None,
                    location: ea.payload.location(),
                    kind: DivergenceKind::MissingInB,
                });
            }
            (None, Some(eb)) => {
                return Some(Divergence {
                    index,
                    raw_index_a: None,
                    raw_index_b: Some(ib),
                    epoch_a: None,
                    epoch_b: Some(eb.epoch),
                    location: eb.payload.location(),
                    kind: DivergenceKind::MissingInA,
                });
            }
            (None, None) => return None,
        }
    }
}

/// Run two branches from one checkpoint and restore the caller's execution
/// state afterward. Consume pending events before branching and drain both runs.
pub fn find_branch_divergence<M: MutableMachine + ReversibleMachine>(machine: &mut M, a: &StateDelta, b: &StateDelta, until: RunUntil) -> Result<Comparison, RuntimeError> {
    let mut guard = CheckpointGuard::new(machine)?.with_event_drain();
    let result = (|| {
        let machine = guard.machine();
        machine.drain_events()?;
        let initial_objects = machine.loaded_objects().to_vec();
        machine.apply(a)?;
        let stop = machine.run(until)?;
        let att_a = machine.attestation();
        let a = Recording::with_attestation(machine.contract().clone(), att_a, initial_objects, machine.drain_events()?, stop, TruncationReason::StepLimit);
        guard.rewind()?;
        let machine = guard.machine();
        machine.drain_events()?;
        let objects_b = machine.loaded_objects().to_vec();
        machine.apply(b)?;
        let stop = machine.run(until)?;
        let att_b = machine.attestation();
        let b = Recording::with_attestation(machine.contract().clone(), att_b, objects_b, machine.drain_events()?, stop, TruncationReason::StepLimit);
        Ok(find_divergence(&a, &b))
    })();
    guard.finish_with(result)?
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::MachineTarget;
    use ir_protocol::{Coord, ImageContract, ImageDigest, MemoryOp, ProbeId, StopReport, WriteDelta};

    fn recorded(events: Vec<RuntimeEvent>, reason: StopReason) -> Recording {
        let contract = ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([5; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let stop = StopReport { location: Coord { context: 0, addr: 9 }.into(), epoch: Epoch(8), reason, steps: 4, events_truncated: false };
        Recording::new(contract, events, stop, TruncationReason::EventLimit)
    }

    #[test]
    fn process_signal_is_not_the_same_numbered_guest_exception() {
        let gp = recorded(vec![], StopReason::Fault(FaultKind::Trap(ir_protocol::TrapReason::Arch(2))));
        for signal in [2, 11] {
            let killed = recorded(vec![], StopReason::Fault(FaultKind::Signal(signal)));
            assert!(matches!(find_divergence(&killed, &gp),
                Comparison::Diverged(Divergence { kind: DivergenceKind::TerminalOutcome, .. })));
        }
    }

    #[test]
    fn terminal_outcomes_and_asymmetric_limits() {
        let exited = recorded(vec![], StopReason::Exited(0));
        for reason in [StopReason::Exited(1), StopReason::Fault(FaultKind::InvalidAddress)] {
            assert!(matches!(find_divergence(&exited, &recorded(vec![], reason)), Comparison::Diverged(Divergence { kind: DivergenceKind::TerminalOutcome, .. })));
        }
        let longer = recorded(vec![write(2, 4)], StopReason::StepLimit);
        let short = recorded(vec![], StopReason::StepLimit);
        assert!(matches!(find_divergence(&exited, &longer), Comparison::Diverged(Divergence { kind: DivergenceKind::MissingInA, .. })));
        assert!(matches!(find_divergence(&longer, &exited), Comparison::Diverged(Divergence { kind: DivergenceKind::MissingInB, .. })));
        assert_eq!(find_divergence(&short, &longer), Comparison::Inconclusive(TruncationReason::EventLimit));
        assert_eq!(find_divergence(&short, &exited), Comparison::Inconclusive(TruncationReason::EventLimit));
    }

    fn compare_prefix(a: &[RuntimeEvent], b: &[RuntimeEvent]) -> Option<Divergence> {
        let p = Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] };
        compare_events(&p, a, &p, b)
    }

    fn write(epoch: u64, value: u8) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload: EventPayload::MemAccess { coord: Coord { context: 0, addr: 9 }, addr: 16, width: 1, kind: MemoryOp::Write, delta: Some(WriteDelta { old_bytes: vec![0], new_bytes: vec![value] }) } }
    }

    #[test]
    fn grouping_is_relative_but_external_execution_context_is_not() {
        let mut a = [write(3, 5), write(3, 6)];
        let mut b = [write(40, 5), write(40, 6)];
        assert!(compare_prefix(&a, &b).is_none());
        b[1].epoch = Epoch(41);
        assert!(matches!(compare_prefix(&a, &b), Some(Divergence { index: 1, kind: DivergenceKind::CausalGrouping, .. })));
        for (events, context) in [(&mut a, 0), (&mut b, 1)] {
            events[0].payload = EventPayload::Stop { location: Coord { context: 0, addr: 9 }.into(), reason: StopReason::Returned(ir_protocol::TargetAddr::External { context, addr: 16 }) };
        }
        assert!(matches!(compare_prefix(&a, &b), Some(Divergence { index: 0, kind: DivergenceKind::ControlTarget, .. })));
    }

    #[test]
    fn comparison_reports_first_write_and_exact_epoch_pair() {
        let a = [write(1, 3), write(5, 6), write(6, 8)];
        let b = [write(10, 3), write(13, 7)];
        assert_eq!(compare_prefix(&a, &b), Some(Divergence { index: 1, raw_index_a: Some(1), raw_index_b: Some(1), epoch_a: Some(Epoch(5)), epoch_b: Some(Epoch(13)), location: Coord { context: 0, addr: 9 }.into(), kind: DivergenceKind::WriteDelta }));
        assert_eq!(compare_prefix(&b[..1], &a).expect("missing in A").kind, DivergenceKind::MissingInA);
        assert_eq!(compare_prefix(&a, &b[..1]).expect("missing in B").kind, DivergenceKind::MissingInB);
    }

    #[test]
    fn slide_and_probe_number_do_not_change_data_evidence() {
        let pa = Placement { static_base: 0x1000, runtime_base: 0x5000, mapping_spans: vec![AddrSpan { start: 0x5010, len: 8 }] };
        let pb = Placement { static_base: 0x1000, runtime_base: 0x7000, mapping_spans: vec![AddrSpan { start: 0x7010, len: 1 }, AddrSpan { start: 0x7011, len: 7 }] };
        let events = |base: u64, id| {
            let at = Coord { context: 0, addr: 0x1010 };
            let mut mem = MemoryMap::default();
            mem.insert(base + 0x10, vec![1, 2], true).expect("module capture");
            mem.insert(0x6000, vec![3], false).expect("absolute capture");
            let payloads = [EventPayload::MemAccess { coord: at, addr: base + 0x10, width: 2, kind: MemoryOp::Write, delta: Some(WriteDelta { old_bytes: vec![1, 2], new_bytes: vec![2, 3] }) },
                EventPayload::VptrSample { site: at, receiver_addr: base + 0x14, vptr: ir_protocol::ObservedVptr::Module(0x1010), vptr_offset: None, vptr_at_load: false, owner: None },
                EventPayload::Snapshot { id: format!("snapshot-{id}"), state: ir_protocol::PartialState { chase_ends: vec![], location: at.into(), regs: Default::default(), mem, epoch: Epoch(9) }, note: None },
                EventPayload::Stop { location: at.into(), reason: StopReason::ProbeHit(ProbeId(id)) }];
            payloads.map(|payload| RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(id), payload })
        };
        let a = events(0x5000, 3);
        let mut b = events(0x7000, 12);
        assert!(compare_events(&pa, &a, &pb, &b).is_none());
        let EventPayload::MemAccess { addr, .. } = &mut b[0].payload else { panic!("write"); };
        *addr = 0x10; // An absolute address must not alias an equal RVA.
        assert_eq!(compare_events(&pa, &a, &pb, &b).expect("different domain").kind, DivergenceKind::WriteDelta);
    }

    #[test]
    fn aslr_shared_objects_compare_by_digest_and_offset() {
        let obj = |id, digest: u8, base: u64| LoadedObject {
            id: ir_protocol::ObjectId(id),
            digest: ImageDigest([digest; 20]),
            runtime_base: base,
            spans: vec![AddrSpan { start: base, len: 0x2000 }],
            name: Some("libc.so.6".into()),
        };
        let p = Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] };
        let at = Coord { context: 0, addr: 0x100 };
        let transfer = |epoch, dst| RuntimeEvent {
            epoch: Epoch(epoch),
            probe_id: ProbeId(1),
            payload: EventPayload::Transfer {
                src: at,
                dst: TargetAddr::External { context: 0, addr: dst },
                kind: ir_protocol::TransferKind::IndirectJump,
                vptr: None,
                vptr_offset: None,
                owner: None,
            },
        };
        let mapped = |epoch, object| RuntimeEvent {
            epoch: Epoch(epoch),
            probe_id: ProbeId(1),
            payload: EventPayload::ObjectMapped { object },
        };
        // Same digest and offset under two different ASLR bases (one initial, one via ObjectMapped) => equal.
        let a = [transfer(1, 0x7f00_0000_0120)];
        let b = [mapped(1, obj(2, 0xab, 0x7f44_0000_0000)), transfer(2, 0x7f44_0000_0120)];
        assert!(compare_events_with_objects(&p, &[obj(1, 0xab, 0x7f00_0000_0000)], &a, &p, &[], &b).is_none());

        // Different offset inside same digest => ControlTarget divergence.
        let b_off = [transfer(2, 0x7f44_0000_0128)];
        assert_eq!(
            compare_events_with_objects(&p, &[obj(1, 0xab, 0x7f00_0000_0000)], &a, &p, &[obj(2, 0xab, 0x7f44_0000_0000)], &b_off)
                .expect("offset mismatch")
                .kind,
            DivergenceKind::ControlTarget
        );

        // Different digest at same offset => ControlTarget divergence.
        let b_dig = [transfer(2, 0x7f44_0000_0120)];
        assert_eq!(
            compare_events_with_objects(&p, &[obj(1, 0xab, 0x7f00_0000_0000)], &a, &p, &[obj(2, 0xcd, 0x7f44_0000_0000)], &b_dig)
                .expect("digest mismatch")
                .kind,
            DivergenceKind::ControlTarget
        );
    }
}
