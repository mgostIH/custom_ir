//! A child publication can precede a shared success/failure epilogue.
//! Keep the stamp and publication on one chain. Follow only a clean suffix
//! to an exit; start the payload demand at publication, never at the join.
use super::*;

impl World<'_, '_, '_> {
    pub(super) fn publishes(&self, demand: &Demand, installed: At, put: Writer, payload: Base,
        displacement: i64, work: &mut Work) -> Option<bool> {
        let owner = put.owner;
        let body = self.bodies[&owner].0;
        let parent = demand.value.base;
        let field = demand.fields[0];
        let Base::Result(def, _) = payload else { return Some(false) };
        // The publication is itself a write, not part of either open
        // interval checked by the prefix and suffix walks.
        if self.overlap(field, 0, self.width.bits())
            || (payload == parent && self.overlap(field, displacement, self.width.bits())) {
            return Some(false);
        }
        if !self.ordered(demand, At::end(def), put.at, work)? { return Some(false); }
        let mut at = put.at;
        loop {
            let block = &body.blocks[at.block.0 as usize];
            work.charge(1 + block.stores.len(), demand, at)?;
            if block.clobber.is_some() { return Some(false); }
            for write in block.stores.iter().rev().filter(|w| w.index < at.index) {
                work.examine(write);
                if body.disjoint_local(write, parent) { continue; }
                let Some(addr) = write.address else { return Some(false) };
                if addr.base != parent { continue; }
                if addr.index.stride != 0 { return Some(false); }
                if self.overlap(0, addr.offset, write.access.width.bits()) {
                    if (At { index: write.index, ..at }) != installed { return Some(false); }
                    return self.clean_suffix(demand, put, [(parent, 0), (parent, field), (payload, displacement)], work);
                }
            }
            let [prev] = block.predecessors.as_slice() else { return Some(false) };
            let prev_block = &body.blocks[prev.0 as usize];
            if !matches!(self.coordinate(prev_block, parent, 0, work)
                .or_else(|| work.out_of_fuel(demand, At::end(*prev)))?, Probe::Clear) {
                return Some(false);
            }
            at = At::end(*prev);
        }
    }

    fn clean_suffix(&self, demand: &Demand, put: Writer, cells: [(Base, i64); 3], work: &mut Work) -> Option<bool> {
        let body = self.bodies[&put.owner].0;
        let mut pending = body.exits.clone();
        let mut seen = BTreeSet::new();
        let [(parent, _), _, (payload, _)] = cells;
        'path: while let Some(id) = pending.pop() {
            if !seen.insert(id) { continue; }
            let block = &body.blocks[id.0 as usize];
            work.charge(1 + block.stores.len() + block.predecessors.len(), demand, At::end(id))?;
            if block.clobber.is_some() { continue; }
            for (root, offset) in cells {
                if !matches!(self.coordinate(block, root, offset, work)
                    .or_else(|| work.out_of_fuel(demand, At::end(id)))?, Probe::Clear) { continue 'path; }
            }
            for store in block.stores.iter().rev() {
                work.examine(store);
                if id == put.at.block && store.index == put.at.index { return Some(true); }
                if body.disjoint_local(store, parent) && body.disjoint_local(store, payload) { continue; }
                let Some(addr) = store.address else { continue 'path };
                if cells.iter().any(|&(root, offset)| addr.base == root && (addr.index.stride != 0
                    || self.overlap(offset, addr.offset, store.access.width.bits()))) { continue 'path; }
            }
            pending.extend(block.predecessors.iter().copied());
        }
        Some(false)
    }
}
