use crate::{AddrSpan, Completeness, Epoch, EventPayload, FaultKind, MemoryMap, MutableMachine, Placement, ProjectionFailure, Recording, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StopReason, TargetAddr, TruncationReason};
use crate::checkpoint::CheckpointGuard;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivergenceKind { EventKind, CausalGrouping, Coord, ControlTarget, WriteDelta, RegDelta, MissingInA, MissingInB, TerminalOutcome, ImageIdentity }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Divergence {
    pub index: usize,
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

fn same_ends(pa: &Placement, a: &[crate::ChaseEnd], pb: &Placement, b: &[crate::ChaseEnd]) -> bool {
    use crate::ChaseEnd;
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

fn compare_stop(pa: &Placement, a: StopReason, pb: &Placement, b: StopReason) -> Option<DivergenceKind> {
    use StopReason as S;
    match (a, b) {
        (S::ProbeHit(_), S::ProbeHit(_)) => None,
        (S::MissingMemorySpan(a), S::MissingMemorySpan(b))
        | (S::Fault(FaultKind::ReadOnlyMemory(a)), S::Fault(FaultKind::ReadOnlyMemory(b)))
        | (S::Fault(FaultKind::MisalignedMemory(a)), S::Fault(FaultKind::MisalignedMemory(b))) =>
            (!same_span(pa, a, pb, b)).then_some(DivergenceKind::EventKind),
        (S::Returned(a), S::Returned(b)) => (a != b).then_some(DivergenceKind::ControlTarget),
        (S::StepLimit | S::ProbeHit(_) | S::Returned(_) | S::Exited(_) | S::Fault(_) | S::ExternalBoundary(_) | S::MissingMemorySpan(_), _) =>
            (a != b).then_some(DivergenceKind::EventKind),
    }
}

fn compare(pa: &Placement, a: &RuntimeEvent, pb: &Placement, b: &RuntimeEvent) -> Option<DivergenceKind> {
    use DivergenceKind as D;
    use EventPayload as E;
    if std::mem::discriminant(&a.payload) != std::mem::discriminant(&b.payload) { return Some(D::EventKind); }
    if a.payload.location() != b.payload.location() { return Some(D::Coord); }
    match (&a.payload, &b.payload) {
        (E::Hit { regs: a, .. }, E::Hit { regs: b, .. }) | (E::RegCapture { regs: a, .. }, E::RegCapture { regs: b, .. }) => (a != b).then_some(D::RegDelta),
        (E::Transfer { dst: a, kind: ka, vptr: va, vptr_offset: oa, owner: wa, .. }, E::Transfer { dst: b, kind: kb, vptr: vb, vptr_offset: ob, owner: wb, .. }) => {
            if ka != kb { Some(D::EventKind) } else { (a != b || va != vb || oa != ob || wa != wb).then_some(D::ControlTarget) }
        }
        (E::MemAccess { addr: a, width: wa, kind: ka, delta: da, .. }, E::MemAccess { addr: b, width: wb, kind: kb, delta: db, .. }) => {
            let sa = AddrSpan { start: *a, len: u64::from(*wa) };
            let sb = AddrSpan { start: *b, len: u64::from(*wb) };
            if ka != kb { Some(D::EventKind) } else { (!same_span(pa, sa, pb, sb) || da != db).then_some(D::WriteDelta) }
        }
        (E::WatchHit { watched: sa, trigger: ka, delta: da, .. }, E::WatchHit { watched: sb, trigger: kb, delta: db, .. }) => {
            if ka != kb { Some(D::EventKind) } else { (!same_span(pa, *sa, pb, *sb) || da != db).then_some(D::WriteDelta) }
        }
        (E::CallSample { callee: a, regs: ra, return_reg: va, owner: oa, .. }, E::CallSample { callee: b, regs: rb, return_reg: vb, owner: ob, .. }) => {
            if a != b || oa != ob { Some(D::ControlTarget) } else { (ra != rb || va != vb).then_some(D::RegDelta) }
        }
        (E::VptrSample { receiver_addr: a, vptr: va, vptr_offset: oa, vptr_at_load: la, owner: wa, .. }, E::VptrSample { receiver_addr: b, vptr: vb, vptr_offset: ob, vptr_at_load: lb, owner: wb, .. }) => {
            (normalized(pa, *a) != normalized(pb, *b) || va != vb || oa != ob || la != lb || wa != wb).then_some(D::ControlTarget)
        }
        (E::Snapshot { state: a, note: na, .. }, E::Snapshot { state: b, note: nb, .. }) => {
            if a.regs != b.regs { Some(D::RegDelta) }
            else if !same_ends(pa, &a.chase_ends, pb, &b.chase_ends)
                || !ordered_bytes(pa, &a.mem).eq(ordered_bytes(pb, &b.mem)) { Some(D::WriteDelta) }
            else { (na != nb).then_some(D::EventKind) }
        }
        (E::Stop { reason: a, .. }, E::Stop { reason: b, .. }) => compare_stop(pa, *a, pb, *b),
        (E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(b), .. }) => (!same_span(pa, *a, pb, *b)).then_some(D::EventKind),
        (E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(b), .. }) => (normalized(pa, *a) != normalized(pb, *b)).then_some(D::EventKind),
        (E::ProjectionOmitted { failure: a, .. }, E::ProjectionOmitted { failure: b, .. }) => (a != b).then_some(D::EventKind),
        (E::Hit { .. } | E::RegCapture { .. } | E::Transfer { .. } | E::MemAccess { .. } | E::WatchHit { .. } | E::CallSample { .. } | E::VptrSample { .. } | E::Snapshot { .. } | E::Stop { .. } | E::ProjectionOmitted { .. }, _) => Some(D::EventKind),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Comparison { Equal, Diverged(Divergence), Inconclusive(TruncationReason) }

/// Compare the observed prefix first. A missing event is conclusive only
/// when the side missing it is complete. A later cap on the other side
/// cannot undo an already witnessed difference.
pub fn find_divergence(a: &Recording, b: &Recording) -> Comparison {
    let terminal = |kind| Comparison::Diverged(Divergence { index: a.events.len().min(b.events.len()),
        epoch_a: Some(a.stop.epoch), epoch_b: Some(b.stop.epoch), location: a.stop.location, kind });
    if a.contract.verify_identity(&b.contract).is_err() || a.contract.placement.static_base != b.contract.placement.static_base {
        return terminal(DivergenceKind::ImageIdentity);
    }
    let (pa, pb) = (&a.contract.placement, &b.contract.placement);
    if let Some(d) = compare_events(pa, &a.events, pb, &b.events) {
        if d.kind == DivergenceKind::MissingInA && let Completeness::Truncated(reason) = a.completeness { return Comparison::Inconclusive(reason); }
        if d.kind == DivergenceKind::MissingInB && let Completeness::Truncated(reason) = b.completeness { return Comparison::Inconclusive(reason); }
        return Comparison::Diverged(d);
    }
    if let Completeness::Truncated(reason) = a.completeness { return Comparison::Inconclusive(reason); }
    if let Completeness::Truncated(reason) = b.completeness { return Comparison::Inconclusive(reason); }
    if compare_stop(pa, a.stop.reason, pb, b.stop.reason).is_some() { return terminal(DivergenceKind::TerminalOutcome); }
    Comparison::Equal
}

/// Relative grouping matters, not absolute epochs; register values are opaque.
fn compare_events(pa: &Placement, a: &[RuntimeEvent], pb: &Placement, b: &[RuntimeEvent]) -> Option<Divergence> {
    let mut previous = (None, None);
    for (index, (a, b)) in a.iter().zip(b).enumerate() {
        let repeated = (previous.0 == Some(a.epoch), previous.1 == Some(b.epoch));
        let kind = if repeated.0 == repeated.1 { compare(pa, a, pb, b) } else { Some(DivergenceKind::CausalGrouping) };
        if let Some(kind) = kind { return Some(Divergence { index, epoch_a: Some(a.epoch), epoch_b: Some(b.epoch), location: a.payload.location(), kind }); }
        previous = (Some(a.epoch), Some(b.epoch));
    }
    let index = a.len().min(b.len());
    if let Some(event) = a.get(index) {
        Some(Divergence { index, epoch_a: Some(event.epoch), epoch_b: None, location: event.payload.location(), kind: DivergenceKind::MissingInB })
    } else {
        b.get(index).map(|event| Divergence { index, epoch_a: None, epoch_b: Some(event.epoch), location: event.payload.location(), kind: DivergenceKind::MissingInA })
    }
}

/// Run two branches from one checkpoint and restore the caller's execution
/// state afterward. Consume pending events before branching and drain both runs.
pub fn find_branch_divergence<M: MutableMachine + ReversibleMachine>(machine: &mut M, a: &StateDelta, b: &StateDelta, until: RunUntil) -> Result<Comparison, RuntimeError> {
    let mut guard = CheckpointGuard::new(machine)?.with_event_drain();
    let result = (|| {
        let machine = guard.machine();
        machine.drain_events()?;
        machine.apply(a)?;
        let stop = machine.run(until)?;
        let a = Recording::new(machine.contract().clone(), machine.drain_events()?, stop, TruncationReason::StepLimit);
        guard.rewind()?;
        let machine = guard.machine();
        machine.drain_events()?;
        machine.apply(b)?;
        let stop = machine.run(until)?;
        let b = Recording::new(machine.contract().clone(), machine.drain_events()?, stop, TruncationReason::StepLimit);
        Ok(find_divergence(&a, &b))
    })();
    guard.finish_with(result)?
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Arch, Coord, ImageContract, ImageDigest, MemoryOp, ProbeId, StopReport, WriteDelta};

    fn recorded(events: Vec<RuntimeEvent>, reason: StopReason) -> Recording {
        let contract = ImageContract { arch: Arch::X86_64, sha1: ImageDigest([5; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let stop = StopReport { location: Coord { context: 0, addr: 9 }.into(), epoch: Epoch(8), reason, steps: 4 };
        Recording::new(contract, events, stop, TruncationReason::EventLimit)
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
            events[0].payload = EventPayload::Stop { location: Coord { context: 0, addr: 9 }.into(), reason: StopReason::Returned(crate::TargetAddr::External { context, addr: 16 }) };
        }
        assert!(matches!(compare_prefix(&a, &b), Some(Divergence { index: 0, kind: DivergenceKind::ControlTarget, .. })));
    }

    #[test]
    fn comparison_reports_first_write_and_exact_epoch_pair() {
        let a = [write(1, 3), write(5, 6), write(6, 8)];
        let b = [write(10, 3), write(13, 7)];
        assert_eq!(compare_prefix(&a, &b), Some(Divergence { index: 1, epoch_a: Some(Epoch(5)), epoch_b: Some(Epoch(13)), location: Coord { context: 0, addr: 9 }.into(), kind: DivergenceKind::WriteDelta }));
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
                EventPayload::VptrSample { site: at, receiver_addr: base + 0x14, vptr: crate::ObservedVptr::Module(0x1010), vptr_offset: None, vptr_at_load: false, owner: None },
                EventPayload::Snapshot { id: format!("snapshot-{id}"), state: crate::PartialState { chase_ends: vec![], location: at.into(), regs: Default::default(), mem, epoch: Epoch(9) }, note: None },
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
}
