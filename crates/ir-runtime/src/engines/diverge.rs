use crate::{Coord, Epoch, EventPayload, MutableMachine, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DivergenceKind { EventKind, Coord, ControlTarget, WriteDelta, RegDelta, MissingInA, MissingInB }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Divergence {
    pub index: usize,
    pub epoch_a: Option<Epoch>,
    pub epoch_b: Option<Epoch>,
    pub coord: Coord,
    pub kind: DivergenceKind,
}

fn compare(a: &RuntimeEvent, b: &RuntimeEvent) -> Option<DivergenceKind> {
    use DivergenceKind as D;
    use EventPayload as E;
    if a.probe_id != b.probe_id || std::mem::discriminant(&a.payload) != std::mem::discriminant(&b.payload) { return Some(D::EventKind); }
    if a.payload.coord() != b.payload.coord() { return Some(D::Coord); }
    match (&a.payload, &b.payload) {
        (E::Hit { regs: a, .. }, E::Hit { regs: b, .. }) => (a != b).then_some(D::RegDelta),
        (E::Transfer { dst: a, kind: ka, vptr: va, vptr_offset: oa, owner: wa, .. }, E::Transfer { dst: b, kind: kb, vptr: vb, vptr_offset: ob, owner: wb, .. }) => {
            if ka != kb { Some(D::EventKind) } else { (a != b || va != vb || oa != ob || wa != wb).then_some(D::ControlTarget) }
        }
        (E::MemAccess { addr: a, width: wa, kind: ka, old_bytes: oa, new_bytes: na, .. }, E::MemAccess { addr: b, width: wb, kind: kb, old_bytes: ob, new_bytes: nb, .. }) => {
            if ka != kb { Some(D::EventKind) } else { (a != b || wa != wb || oa != ob || na != nb).then_some(D::WriteDelta) }
        }
        (E::CallSample { callee: a, regs: ra, return_reg: va, owner: oa, .. }, E::CallSample { callee: b, regs: rb, return_reg: vb, owner: ob, .. }) => {
            if a != b || oa != ob { Some(D::ControlTarget) } else { (ra != rb || va != vb).then_some(D::RegDelta) }
        }
        (E::VptrSample { receiver_addr: a, vptr: pa, vptr_offset: oa, vptr_at_load: la, owner: wa, .. }, E::VptrSample { receiver_addr: b, vptr: pb, vptr_offset: ob, vptr_at_load: lb, owner: wb, .. }) => {
            (a != b || pa != pb || oa != ob || la != lb || wa != wb).then_some(D::ControlTarget)
        }
        (E::Snapshot { state: a, note: na, .. }, E::Snapshot { state: b, note: nb, .. }) => {
            if a.regs != b.regs { Some(D::RegDelta) } else if a.mem != b.mem { Some(D::WriteDelta) } else { (na != nb).then_some(D::EventKind) }
        }
        (E::Stop { reason: a, .. }, E::Stop { reason: b, .. }) => (a != b).then_some(D::EventKind),
        (E::Hit { .. } | E::Transfer { .. } | E::MemAccess { .. } | E::CallSample { .. } | E::VptrSample { .. } | E::Snapshot { .. } | E::Stop { .. }, _) => Some(D::EventKind),
    }
}

/// The supplied order defines causality. Epochs identify differing rows but are
/// not compared as values: a restore intentionally does not rewind the clock.
pub fn find_divergence(a: &[RuntimeEvent], b: &[RuntimeEvent]) -> Option<Divergence> {
    for (index, (a, b)) in a.iter().zip(b).enumerate() {
        if let Some(kind) = compare(a, b) { return Some(Divergence { index, epoch_a: Some(a.epoch), epoch_b: Some(b.epoch), coord: a.payload.coord(), kind }); }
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
    machine.drain_events()?;
    let result = (|| {
        machine.apply(a)?;
        machine.run(until)?;
        let a = machine.drain_events()?;
        machine.restore(checkpoint)?;
        machine.apply(b)?;
        machine.run(until)?;
        let b = machine.drain_events()?;
        Ok(find_divergence(&a, &b))
    })();
    let restored = machine.restore(checkpoint);
    result.and_then(|divergence| { restored?; Ok(divergence) })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccessKind, ProbeId};

    fn write(epoch: u64, value: u8) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload: EventPayload::MemAccess { coord: Coord { context: 0, addr: 9 }, addr: 16, width: 1, kind: AccessKind::Write, old_bytes: Some(vec![0]), new_bytes: Some(vec![value]) } }
    }

    #[test]
    fn comparison_reports_first_write_and_exact_epoch_pair() {
        let a = [write(1, 3), write(5, 6), write(6, 8)];
        let b = [write(10, 3), write(13, 7)];
        assert_eq!(find_divergence(&a, &b), Some(Divergence { index: 1, epoch_a: Some(Epoch(5)), epoch_b: Some(Epoch(13)), coord: Coord { context: 0, addr: 9 }, kind: DivergenceKind::WriteDelta }));
        assert_eq!(find_divergence(&b[..1], &a).expect("missing in A").kind, DivergenceKind::MissingInA);
        assert_eq!(find_divergence(&a, &b[..1]).expect("missing in B").kind, DivergenceKind::MissingInB);
    }
}
