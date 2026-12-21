//! Weak heap witnesses. A parent table or an exact static cell qualifies
//! every publication. Equal byte displacements alone never link two methods.
use super::*;
use ir_analysis::codeptr::flow::{Block, Subscript};

// Only non-static heap witnesses may rely on the emitted unchanged-field
// premise. Neither mode may ignore an overlap on a modeled coordinate.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum ProbeMode { Strict, Conditional }

impl ProbeMode {
    pub(super) fn for_base(base: Base) -> Self {
        if matches!(base, Base::Static(_)) { Self::Strict } else { Self::Conditional }
    }

    fn opaque(self, work: &mut Work) -> Probe {
        if self == Self::Strict { return Probe::Conflict; }
        work.conditions.open_call_preservation = true;
        Probe::Clear
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Element {
    offset: i64,
    index: Subscript,
    cursor: bool,
}

impl Element {
    pub(super) fn requires_match(self) -> bool { self.index.stride != 0 || self.cursor }

    fn contains(self, offset: i64, width: Width) -> bool {
        let delta = native(i128::from(offset) - i128::from(self.offset), width);
        let stride = i64::from(self.index.stride);
        delta == 0 || (stride != 0 && delta > 0 && delta % stride == 0 && delta / stride <= i64::from(self.index.last))
    }

    fn intersects(self, other: Self, width: Width) -> bool {
        if self.cursor || other.cursor {
            // Store at the old end followed by end += sizeof(pointer),
            // paired only with a pop from end - sizeof(pointer).
            return self.cursor && other.cursor && self.offset < 0 && other.offset == 0;
        }
        if self.index.stride == 0 { return other.contains(self.offset, width); }
        if other.index.stride == 0 { return self.contains(other.offset, width); }
        // Don't widen incompatible element layouts into a byte-wise array.
        self.index.stride == other.index.stride && (self.contains(other.offset, width) || other.contains(self.offset, width))
    }
}

#[derive(Clone, Copy)]
struct Put {
    writer: Writer,
    payload: Path,
    element: Option<Element>,
    conditions: CodePtrConditions,
}

#[derive(Default)]
pub(super) struct Heap(BTreeMap<Object, Vec<Put>>);

impl Heap {
    // All heap coordinates are summary names. Never overwrite an earlier
    // publication. Keep the overflow entry to force a demand budget failure.
    fn publish(&mut self, root: Root, field: i64, put: Put) {
        let object = if put.element.is_some() { Object::Elements(root, field) } else { Object::Field(root, field) };
        let postings = self.0.entry(object).or_default();
        if postings.len() <= MAX_SITE_WORK { postings.push(put); }
    }
}

fn same_cell(a: Path, b: Path) -> bool {
    a.base == b.base && a.offset == b.offset && a.index.stride == 0 && b.index.stride == 0
}

// Writeback must use the captured end, not a second load of the same
// address: aliases or even an exact store can change it between reads.
fn cursor(block: &Block, at: At, capture: At, cell: Path, step: i64, width: Width) -> Option<CodePtrConditions> {
    let store = block.stores.iter().find(|s| s.index > at.index)?;
    let address = store.address?;
    if !same_cell(cell, address) || store.access.width != width || store.access.endian != Endian::Little { return None; }
    let updated = store.value?;
    if updated.offset != step || updated.base != Base::Load(capture) { return None; }
    let mut conditions = address.conditions.into();
    join_conditions(&mut conditions, updated.conditions.into());
    Some(conditions)
}

impl World<'_, '_, '_> {
    pub(super) fn index_heap(&mut self) {
        for (&owner, &(body, row)) in &self.bodies {
            if row.local().unmodeled_here { continue; }
            let members = self.members.get(&owner);
            let step = i64::from(self.width.bits()/8);
            for (n, block) in body.blocks.iter().enumerate() {
                if block.clobber.is_some() { continue; }
                let id = BlockId(n as u32);
                for store in &block.stores {
                    let (Some(addr), Some(payload), Some(writer)) = (store.address, store.value, Writer::new(owner, id, store)) else { continue };
                    if store.access.width != self.width || store.access.endian != Endian::Little { continue; }
                    let mut conditions = (self.premises)(owner);
                    join_conditions(&mut conditions, body.frame_conditions.into());
                    join_conditions(&mut conditions, addr.conditions.into());
                    let (cell, element) = if let Base::Load(at) = addr.base {
                        let Some(&(parent, _)) = body.reads.get(&at) else { continue };
                        if parent.index.stride != 0 { continue; }
                        join_conditions(&mut conditions, parent.conditions.into());
                        let advance = if addr.offset == 0 && addr.index.stride == 0 {
                            cursor(block, writer.at, at, parent, step, self.width)
                        } else { None };
                        if let Some(extra) = advance { join_conditions(&mut conditions, extra); }
                        (parent, Some(Element { offset: addr.offset, index: addr.index, cursor: advance.is_some() }))
                    } else if addr.index.stride == 0 && addr.offset != 0 {
                        (addr, None)
                    } else { continue };
                    let put = Put { writer, payload, element, conditions };
                    match cell.base {
                        Base::Static(base) => self.heap.publish(Root::Static(base), cell.offset, put),
                        Base::Result(block, reg) if element.is_none() && matches!(payload.base, Base::Result(..))
                            && payload.offset == 0 && payload.index.stride == 0 => {
                            self.heap.publish(Root::Result(owner, block, reg), cell.offset, put);
                        }
                        Base::Entry(reg) if reg == self.this && let Some(Some(anchors)) = members => {
                            // A method replacing its incoming vptr cannot
                            // publish on behalf of its old receiver family.
                            if self.rebound.contains(&owner) { continue; }
                            let mut put = put;
                            join_conditions(&mut put.conditions, self.writes[&owner].conditions);
                            for anchor in anchors {
                                let mut put = put;
                                join_conditions(&mut put.conditions, anchor.conditions);
                                self.heap.publish(Root::Stamped(anchor.table), cell.offset, put);
                            }
                        }
                        Base::Entry(_) | Base::Result(..) | Base::Load(_) => {}
                    }
                }
            }
        }
    }

    pub(super) fn initial_children(&self, d: Demand, stamp: Anchor, parent: &Demand, work: &mut Work) -> Option<()> {
        let Base::Result(block, reg) = stamp.object.base else { return Some(()) };
        // A deeper chain would require a distinct observation for every
        // intermediate object. Only defer a single scalar child read.
        if d.count != 2 || d.element.is_some_and(Element::requires_match) { return Some(()); }
        let owner = stamp.writer.owner;
        let key = Object::Field(Root::Result(owner, block, reg), parent.fields[0]);
        let Some(puts) = self.heap.0.get(&key) else { return Some(()) };
        work.charge(puts.len(), parent, stamp.writer.at)?;
        for put in puts {
            if !self.publishes(parent, stamp.writer.at, put.writer, put.payload.base, d.fields[1], work)? { continue; }
            let mut next = d.loaded(put.payload, Some(put.writer));
            next.owner = owner;
            next.at = put.writer.at;
            next.observations.fill(None);
            next.proof.include(stamp.conditions);
            next.proof.include(put.conditions);
            work.publications += 1;
            work.push(next)?;
        }
        Some(())
    }

    // The getter establishes a descriptor, not the contents of its slot.
    // Check both the callback observation and any independent publisher
    // prefix. The consumer may have a second, SSA name for the descriptor.
    pub(super) fn initial_callback(&self, mut d: Demand, table: u64, offset: i64, work: &mut Work) -> Option<bool> {
        let body = self.bodies[&d.owner].0;
        join_conditions(&mut work.conditions, body.frame_conditions.into());
        d.fields[0] = offset;
        d.count = 1;
        let Some(slot) = Span::scalar(offset, self.width.bits()).at(table, self.width) else {
            work.stop(d, d.at, Blocker::UnknownAddressStore)?;
            return Some(false);
        };
        let mut pending = vec![d.at];
        let mut seen = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if !seen.insert(at) { continue; }
            let block = work.slice(body, &d, at, Walk::Branches)?;
            if let Some(index) = block.clobber.filter(|&index| index < at.index) {
                work.stop(d, At { index, ..at }, Blocker::InterveningCallClobber)?;
                return Some(false);
            }
            for store in block.stores_before(at.index).iter().rev() {
                work.examine(store);
                if body.disjoint_local(store, Base::Static(table)) { continue; }
                let point = At { index: store.index, ..at };
                let Some(addr) = store.address else {
                    work.stop_store(d, point.block, store)?;
                    return Some(false);
                };
                if matches!(addr.base, Base::Static(_)) {
                    let Some((_, Some(span))) = bind_span(Span::scalar(0, store.access.width.bits()), addr, self.width) else {
                        work.stop(d, point, Blocker::UnknownAddressStore)?;
                        return Some(false);
                    };
                    if !span.overlaps(slot, self.width) { continue; }
                } else if addr.base == d.value.base && addr.index.stride == 0 {
                    if !self.overlap(offset, addr.offset, store.access.width.bits()) { continue; }
                } else {
                    work.stop(d, point, Blocker::UnknownAddressStore)?;
                    return Some(false);
                }
                work.stop(d, point, Blocker::CallbackSlotOverwrite)?;
                return Some(false);
            }
            for &prev in &block.predecessors {
                let call = &body.blocks[prev.0 as usize];
                let mut clear = |base| self.coordinate(call, base, offset, work)
                    .or_else(|| work.out_of_fuel(&d, At::end(prev))).map(|probe| matches!(probe, Probe::Clear));
                if !clear(Base::Static(table))? || (d.value.base != Base::Static(table) && !clear(d.value.base)?) {
                    work.stop(d, At::end(prev), Blocker::InterveningCallClobber)?;
                    return Some(false);
                }
                pending.push(At::end(prev));
            }
        }
        Some(true)
    }

    /// Identify the element read immediately outside the container field.
    /// A signed adjustment of the *payload* (intrusive link) stays in the
    /// next demand segment, where it must cancel the actual put displacement.
    pub(super) fn element(&self, d: &mut Demand, cell: Path, offset: i64) -> Option<Element> {
        let index = d.value.index;
        let mut pop = false;
        if offset < 0 && index.stride == 0 {
            if offset != -i64::from(self.width.bits()/8) { return None; }
            let body = self.bodies[&d.owner].0;
            let block = &body.blocks[d.at.block.0 as usize];
            let Base::Load(capture) = d.value.base else { return None };
            let extra = cursor(block, d.at, capture, cell, offset, self.width)?;
            d.proof.include(extra);
            pop = true;
        }
        Some(Element { offset, index, cursor: pop })
    }

    pub(super) fn mutations(&self, d: Demand, table: Option<u64>, field: i64, work: &mut Work) -> Option<()> {
        if d.count < 2 { return Some(()); }
        let (root, offset) = table.map_or((Root::Static(field as u64), 0), |t| (Root::Stamped(t), field));
        let scalar = self.heap.0.get(&Object::Field(root, offset));
        let elements = self.heap.0.get(&Object::Elements(root, offset));
        if elements.is_none() && d.requires_element() { work.stop(d, d.at, Blocker::UnmatchedContainerPublication)?; }
        work.charge(scalar.map_or(0, Vec::len) + elements.map_or(0, Vec::len), &d, d.at)?;
        for put in scalar.into_iter().chain(elements).flatten() {
            if put.writer.owner == d.owner { continue; } // point-sensitive local walk owns this case
            let mut next = d;
            if let Some(element) = put.element {
                let Some(get) = d.element else { continue };
                if d.count != 3 || !get.intersects(element, self.width) { continue; }
                next.pop();
                next.proof.container = Some((field, get.offset));
            } else if d.requires_element() {
                continue;
            } else if table.is_some() {
                next.proof.parent = table.map(|t| (t, field));
            }
            work.publications += 1;
            next = next.loaded(put.payload, Some(put.writer));
            next.owner = put.writer.owner;
            next.at = put.writer.at;
            next.observations.fill(None);
            next.proof.include(put.conditions);
            next.depth = 0;
            next.bindings.fill(None);
            work.push(next)?;
        }
        Some(())
    }

    // Constructor publication and initialized callbacks require actual
    // preservation, even when checking a second, non-static name.
    pub(super) fn coordinate(&self, call: &Block, base: Base, offset: i64, work: &mut Work) -> Option<Probe> {
        self.probe(call, base, offset, None, ProbeMode::Strict, work)
    }

    // A returned alias observes its own root in the body. Project all
    // competing writes on this edge, even if it also has opaque effects.
    fn probe(&self, call: &Block, base: Base, offset: i64, own: Option<WriteRoot>,
        mode: ProbeMode, work: &mut Work) -> Option<Probe> {
        if call.indirect_call { return Some(mode.opaque(work)); }
        let Some(callee) = call.callee else { return Some(Probe::Clear) };
        // Probe each demanded element, not just the first offset in an
        // indexed family. A link can overwrite a later element alone.
        if !matches!(base,Base::Static(_)) && self.linked_replacement(callee,base,offset,|reg| call.argument(reg)) {
            return Some(Probe::Conflict);
        }
        let Some(summary) = self.writes.get(&callee) else { return Some(mode.opaque(work)); };
        #[cfg(feature = "checked-frames")]
        let checked = own.is_none() && self.certified(call,base,offset,work);
        #[cfg(not(feature = "checked-frames"))]
        let checked = false;
        join_conditions(&mut work.conditions, summary.conditions);
        let mut demand = Span::scalar(offset, self.width.bits());
        if let Base::Static(address) = base {
            let Some(slot) = demand.at(address, self.width) else { return Some(Probe::Conflict) };
            demand = slot;
        }
        let mut probe = Probe::Clear;
        for (&root, writes) in &summary.roots {
            if Some(root) == own { continue; }
            let (coordinate, field, conditions, bound) = match root {
                // A missing local body or lost write coordinate is never
                // exportable. Ordinary heap witnesses may still rely on
                // explicit call preservation; static probes remain strict.
                WriteRoot::Unknown if checked => continue,
                WriteRoot::Unknown if work.exporting => return Some(Probe::Conflict),
                WriteRoot::Unknown | WriteRoot::OpaqueCall => {
                    // This premise covers only the unknown part of the call.
                    // Keep checking every modeled write on the same edge.
                    let opaque = mode.opaque(work);
                    if matches!(opaque, Probe::Conflict) { return Some(opaque); }
                    continue;
                }
                WriteRoot::Static => {
                    if work.exporting && !matches!(base, Base::Static(_)) { return Some(Probe::Conflict); }
                    if !matches!(base, Base::Static(_)) { continue; }
                    (Base::Static(demand.start() as u64), 0, Default::default(), None)
                }
                WriteRoot::Entry(reg) => {
                    let Some(arg) = call.argument(reg) else {
                        if work.exporting || matches!(mode.opaque(work), Probe::Conflict) { return Some(Probe::Conflict); }
                        continue;
                    };
                    join_conditions(&mut work.conditions, arg.conditions.into());
                    let (origin, bound) = match (base, arg.base) {
                        (Base::Static(_), Base::Static(other)) => (i128::from(other), Some(other)),
                        (a, b) if a == b => (i128::from(arg.offset), None),
                        _ if work.exporting => return Some(Probe::Conflict),
                        (_, Base::Load(_) | Base::Result(..)) if mode == ProbeMode::Strict => return Some(Probe::Conflict),
                        _ => continue,
                    };
                    if arg.index.stride != 0 { return Some(Probe::Conflict); }
                    (Base::Entry(reg), native(demand.start() - origin, self.width), arg.conditions.into(), bound)
                }
            };
            let Some(writes) = writes else { return Some(Probe::Conflict) };
            work.spend(writes.len())?;
            let relative = if root == WriteRoot::Static { demand } else { Span::scalar(field, self.width.bits()) };
            let mut matched = false;
            for span in writes {
                if bound.is_some_and(|address| span.at(address, self.width).is_none()) { return Some(Probe::Conflict); }
                if !span.overlaps(relative, self.width) { continue; }
                if span.indexed() || !matches!(probe, Probe::Clear) { return Some(Probe::Conflict); }
                matched = true;
            }
            if matched { probe = Probe::One(coordinate, field, conditions); }
        }
        // Never skip an opaque constructor and recover an older field.
        // A returned alias replays the excluded root in the body instead;
        // entry() stops that walk if no new installation answered it.
        if own.is_none() && matches!(probe,Probe::Clear) && matches!(base,Base::Result(..))
            && summary.opaque_constructor(|r| call.argument(r).is_some_and(|arg| arg.base == base)) {
            return Some(Probe::Conflict);
        }
        Some(probe)
    }

    pub(super) fn alias_conflict(&self, call: &Block, base: Base, field: i64, work: &mut Work) -> Option<bool> {
        // The returned root itself is replayed by the caller of this probe.
        let (own, actual, offset) = match base {
            Base::Entry(reg) => {
                let Some(arg) = call.argument(reg) else { return Some(false) };
                join_conditions(&mut work.conditions, arg.conditions.into());
                if arg.index.stride != 0 { return Some(true); }
                let offset = native(i128::from(arg.offset) + i128::from(field), self.width);
                (WriteRoot::Entry(reg), arg.base, offset)
            }
            Base::Static(_) => (WriteRoot::Static, base, field),
            Base::Load(_) | Base::Result(..) => return Some(false),
        };
        Some(!matches!(self.probe(call, actual, offset, Some(own), ProbeMode::for_base(actual), work)?, Probe::Clear))
    }

    pub(super) fn call_write(&self, mut d: Demand, block: BlockId, offset: i64, mode: ProbeMode, work: &mut Work) -> Option<bool> {
        let call = &self.bodies[&d.owner].0.blocks[block.0 as usize];
        if call.callee.is_none() && !call.indirect_call { return Some(false); }
        // A cursor names several possible observations; a setter affecting
        // even one cannot be replayed as a scalar update to the family.
        let index = d.value.index;
        if mode == ProbeMode::Conditional && call.callee.is_some_and(|a| self.links.stamps.contains_key(&a))
            && block != d.at.block && self.ordered(&d, At::end(block), d.at, work)?
            && self.linked_stamp(call, None, d, work)? { return Some(true); }
        if index.stride != 0 {
            for i in 0..=index.last {
                work.charge(1, &d, At::end(block))?;
                let field = native(i128::from(offset) + i128::from(i) * i128::from(index.stride), self.width);
                if !matches!(self.probe(call, d.value.base, field, None, mode, work)
                    .or_else(|| work.out_of_fuel(&d, At::end(block)))?, Probe::Clear) {
                    work.stop(d, At::end(block), Blocker::InterveningCallClobber)?;
                    return Some(true);
                }
            }
            return Some(false);
        }
        let (base, field, conditions) = match self.probe(call, d.value.base, offset, None, mode, work)
            .or_else(|| work.out_of_fuel(&d, At::end(block)))? {
            Probe::Clear => return Some(false),
            Probe::Conflict => {
                work.stop(d, At::end(block), Blocker::InterveningCallClobber)?;
                return Some(true);
            }
            Probe::One(base, field, conditions) => (base, field, conditions),
        };
        d.proof.include(conditions);
        let callee = call.callee?;
        let row = self.bodies[&callee].1;
        // A setter before a backedge may have received another dynamic
        // instance of the captured argument. Check before rebinding it.
        if block == d.at.block || !self.ordered(&d, At::end(block), d.at, work)? { return Some(true); }
        if let Base::Entry(reg) = base && self.postcondition(row, reg, field, false, d, work)? { return Some(true); }
        self.probe_write(d, block, base, field, work)?;
        Some(true)
    }

    pub(super) fn probe_write(&self, mut d: Demand, block: BlockId, base: Base, field: i64,
        work: &mut Work) -> Option<()> {
        let callee = self.bodies[&d.owner].0.blocks[block.0 as usize].callee?;
        let (body, row) = self.bodies[&callee];
        if row.local().unmodeled_here || row.local().effects_mode.is_some() { return Some(()); }
        if d.depth >= MAX_CALLS { return work.limit(BudgetKind::CallDepth, &d, At::end(block)); }
        d.bindings[d.depth] = Some((d.owner, block));
        d.depth += 1;
        d.owner = callee;
        d.value = Path { index: d.value.index, ..Path::new(base) };
        d.fields[0] = field;
        for &exit in &body.exits {
            work.push(Demand { at: At::end(exit), ..d })?;
        }
        Some(())
    }
}
