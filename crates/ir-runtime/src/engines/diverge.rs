use crate::{AddrSpan, Coord, Epoch, EventPayload, FaultKind, MemoryMap, MutableMachine, Placement, ProjectionFailure, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StopReason};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivergenceKind { EventKind, CausalGrouping, Coord, ControlTarget, WriteDelta, RegDelta, MissingInA, MissingInB }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Divergence {
    pub index: usize,
    pub epoch_a: Option<Epoch>,
    pub epoch_b: Option<Epoch>,
    pub coord: Coord,
    pub kind: DivergenceKind,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum GuestAddr { Image(u64), Absolute(u64) }

fn normalized(p: &Placement, addr: u64) -> GuestAddr {
    if p.contains_runtime_addr(addr) && let Some(rva) = p.runtime_to_rva(addr) { GuestAddr::Image(rva) }
    else { GuestAddr::Absolute(addr) }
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

fn compare(pa: &Placement, a: &RuntimeEvent, pb: &Placement, b: &RuntimeEvent) -> Option<DivergenceKind> {
    use DivergenceKind as D;
    use EventPayload as E;
    if std::mem::discriminant(&a.payload) != std::mem::discriminant(&b.payload) { return Some(D::EventKind); }
    if a.payload.coord() != b.payload.coord() { return Some(D::Coord); }
    match (&a.payload, &b.payload) {
        (E::Hit { regs: a, .. }, E::Hit { regs: b, .. }) | (E::RegCapture { regs: a, .. }, E::RegCapture { regs: b, .. }) => (a != b).then_some(D::RegDelta),
        (E::Transfer { dst: a, kind: ka, vptr: va, vptr_offset: oa, owner: wa, .. }, E::Transfer { dst: b, kind: kb, vptr: vb, vptr_offset: ob, owner: wb, .. }) => {
            if ka != kb { Some(D::EventKind) } else { (a != b || va != vb || oa != ob || wa != wb).then_some(D::ControlTarget) }
        }
        (E::MemAccess { addr: a, width: wa, kind: ka, old_bytes: oa, new_bytes: na, .. }, E::MemAccess { addr: b, width: wb, kind: kb, old_bytes: ob, new_bytes: nb, .. }) => {
            let sa = AddrSpan { start: *a, len: u64::from(*wa) };
            let sb = AddrSpan { start: *b, len: u64::from(*wb) };
            if ka != kb { Some(D::EventKind) } else { (!same_span(pa, sa, pb, sb) || oa != ob || na != nb).then_some(D::WriteDelta) }
        }
        (E::CallSample { callee: a, regs: ra, return_reg: va, owner: oa, .. }, E::CallSample { callee: b, regs: rb, return_reg: vb, owner: ob, .. }) => {
            if a != b || oa != ob { Some(D::ControlTarget) } else { (ra != rb || va != vb).then_some(D::RegDelta) }
        }
        (E::VptrSample { receiver_addr: a, vptr: va, vptr_offset: oa, vptr_at_load: la, owner: wa, .. }, E::VptrSample { receiver_addr: b, vptr: vb, vptr_offset: ob, vptr_at_load: lb, owner: wb, .. }) => {
            (normalized(pa, *a) != normalized(pb, *b) || va != vb || oa != ob || la != lb || wa != wb).then_some(D::ControlTarget)
        }
        (E::Snapshot { state: a, note: na, .. }, E::Snapshot { state: b, note: nb, .. }) => {
            if a.regs != b.regs { Some(D::RegDelta) }
            else if !ordered_bytes(pa, &a.mem).eq(ordered_bytes(pb, &b.mem)) { Some(D::WriteDelta) }
            else { (na != nb).then_some(D::EventKind) }
        }
        (E::Stop { reason: StopReason::ProbeHit(_), .. }, E::Stop { reason: StopReason::ProbeHit(_), .. }) => None,
        (E::Stop { reason: StopReason::MissingMemorySpan(a), .. }, E::Stop { reason: StopReason::MissingMemorySpan(b), .. })
        | (E::Stop { reason: StopReason::Fault(FaultKind::ReadOnlyMemory(a)), .. }, E::Stop { reason: StopReason::Fault(FaultKind::ReadOnlyMemory(b)), .. })
        | (E::Stop { reason: StopReason::Fault(FaultKind::MisalignedMemory(a)), .. }, E::Stop { reason: StopReason::Fault(FaultKind::MisalignedMemory(b)), .. }) => {
            (!same_span(pa, *a, pb, *b)).then_some(D::EventKind)
        }
        (E::Stop { reason: StopReason::Returned(a), .. }, E::Stop { reason: StopReason::Returned(b), .. }) => (a != b).then_some(D::ControlTarget),
        (E::Stop { reason: a, .. }, E::Stop { reason: b, .. }) => (a != b).then_some(D::EventKind),
        (E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::MissingMemorySpan(b), .. }) => (!same_span(pa, *a, pb, *b)).then_some(D::EventKind),
        (E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(a), .. }, E::ProjectionOmitted { failure: ProjectionFailure::InvalidAddress(b), .. }) => (normalized(pa, *a) != normalized(pb, *b)).then_some(D::EventKind),
        (E::ProjectionOmitted { failure: a, .. }, E::ProjectionOmitted { failure: b, .. }) => (a != b).then_some(D::EventKind),
        (E::Hit { .. } | E::RegCapture { .. } | E::Transfer { .. } | E::MemAccess { .. } | E::CallSample { .. } | E::VptrSample { .. } | E::Snapshot { .. } | E::Stop { .. } | E::ProjectionOmitted { .. }, _) => Some(D::EventKind),
    }
}

/// Compare relative causal grouping, not absolute epoch values: a restore
/// intentionally does not rewind the clock.
pub fn find_divergence(a: &[RuntimeEvent], b: &[RuntimeEvent]) -> Option<Divergence> {
    let identity = Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] };
    find_divergence_with_placements(&identity, a, &identity, b)
}

/// Normalize only confirmed module data addresses. Register values are opaque
/// bit patterns, not necessarily pointers; unrelated absolute addresses stay raw.
pub fn find_divergence_with_placements(pa: &Placement, a: &[RuntimeEvent], pb: &Placement, b: &[RuntimeEvent]) -> Option<Divergence> {
    let mut previous = (None, None);
    for (index, (a, b)) in a.iter().zip(b).enumerate() {
        let repeated = (previous.0 == Some(a.epoch), previous.1 == Some(b.epoch));
        let kind = if repeated.0 == repeated.1 { compare(pa, a, pb, b) } else { Some(DivergenceKind::CausalGrouping) };
        if let Some(kind) = kind { return Some(Divergence { index, epoch_a: Some(a.epoch), epoch_b: Some(b.epoch), coord: a.payload.coord(), kind }); }
        previous = (Some(a.epoch), Some(b.epoch));
    }
    let index = a.len().min(b.len());
    if let Some(event) = a.get(index) {
        Some(Divergence { index, epoch_a: Some(event.epoch), epoch_b: None, coord: event.payload.coord(), kind: DivergenceKind::MissingInB })
    } else {
        b.get(index).map(|event| Divergence { index, epoch_a: None, epoch_b: Some(event.epoch), coord: event.payload.coord(), kind: DivergenceKind::MissingInA })
    }
}

/// Run two branches from one checkpoint and restore the caller's execution
/// state afterward. Consume pending events before branching and drain both runs.
pub fn find_branch_divergence<M: MutableMachine + ReversibleMachine>(machine: &mut M, a: &StateDelta, b: &StateDelta, until: RunUntil) -> Result<Option<Divergence>, RuntimeError> {
    let checkpoint = machine.checkpoint()?;
    let result = (|| {
        machine.drain_events()?;
        machine.apply(a)?;
        machine.run(until)?;
        let a = machine.drain_events()?;
        machine.restore(checkpoint)?;
        machine.apply(b)?;
        machine.run(until)?;
        let b = machine.drain_events()?;
        Ok(find_divergence(&a, &b))
    })();
    let recovered = machine.restore(checkpoint).and_then(|()| machine.release_checkpoint(checkpoint));
    let cleared = machine.drain_events();
    recovered?;
    cleared?;
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccessKind, ProbeId};

    fn write(epoch: u64, value: u8) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload: EventPayload::MemAccess { coord: Coord { context: 0, addr: 9 }, addr: 16, width: 1, kind: AccessKind::Write, old_bytes: Some(vec![0]), new_bytes: Some(vec![value]) } }
    }

    #[test]
    fn grouping_is_relative_but_external_execution_context_is_not() {
        let mut a = [write(3, 5), write(3, 6)];
        let mut b = [write(40, 5), write(40, 6)];
        assert!(find_divergence(&a, &b).is_none());
        b[1].epoch = Epoch(41);
        assert!(matches!(find_divergence(&a, &b), Some(Divergence { index: 1, kind: DivergenceKind::CausalGrouping, .. })));
        for (events, context) in [(&mut a, 0), (&mut b, 1)] {
            events[0].payload = EventPayload::Stop { coord: Coord { context: 0, addr: 9 }, reason: StopReason::Returned(crate::TargetAddr::External { context, addr: 16 }) };
        }
        assert!(matches!(find_divergence(&a, &b), Some(Divergence { index: 0, kind: DivergenceKind::ControlTarget, .. })));
    }

    #[test]
    fn comparison_reports_first_write_and_exact_epoch_pair() {
        let a = [write(1, 3), write(5, 6), write(6, 8)];
        let b = [write(10, 3), write(13, 7)];
        assert_eq!(find_divergence(&a, &b), Some(Divergence { index: 1, epoch_a: Some(Epoch(5)), epoch_b: Some(Epoch(13)), coord: Coord { context: 0, addr: 9 }, kind: DivergenceKind::WriteDelta }));
        assert_eq!(find_divergence(&b[..1], &a).expect("missing in A").kind, DivergenceKind::MissingInA);
        assert_eq!(find_divergence(&a, &b[..1]).expect("missing in B").kind, DivergenceKind::MissingInB);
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
            let payloads = [EventPayload::MemAccess { coord: at, addr: base + 0x10, width: 2, kind: AccessKind::Write, old_bytes: Some(vec![1, 2]), new_bytes: Some(vec![2, 3]) },
                EventPayload::VptrSample { site: at, receiver_addr: base + 0x14, vptr: crate::ObservedVptr::Module(0x1010), vptr_offset: None, vptr_at_load: false, owner: None },
                EventPayload::Snapshot { id: format!("snapshot-{id}"), state: crate::PartialState { coord: at, regs: Default::default(), mem, epoch: Epoch(9) }, note: None },
                EventPayload::Stop { coord: at, reason: StopReason::ProbeHit(ProbeId(id)) }];
            payloads.map(|payload| RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(id), payload })
        };
        let a = events(0x5000, 3);
        let mut b = events(0x7000, 12);
        assert!(find_divergence_with_placements(&pa, &a, &pb, &b).is_none());
        let EventPayload::MemAccess { addr, .. } = &mut b[0].payload else { panic!("write"); };
        *addr = 0x10; // An absolute address must not alias an equal RVA.
        assert_eq!(find_divergence_with_placements(&pa, &a, &pb, &b).expect("different domain").kind, DivergenceKind::WriteDelta);
    }
}
