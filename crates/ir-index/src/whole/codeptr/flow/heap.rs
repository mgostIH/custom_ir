//! Weak heap witnesses. A parent table or an exact static cell qualifies
//! every publication. Equal byte displacements alone never link two methods.
use super::*;
use ir_analysis::codeptr::flow::{Block, Subscript};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Element {
    offset: i64,
    index: Subscript,
    cursor: bool,
}

impl Element {
    pub(super) fn requires_match(self) -> bool { self.index.stride != 0 || self.cursor }

    fn contains(self, offset: i64) -> bool {
        let Some(delta) = offset.checked_sub(self.offset) else { return false };
        let stride = i64::from(self.index.stride);
        delta == 0 || (stride != 0 && delta > 0 && delta % stride == 0 && delta / stride <= i64::from(self.index.last))
    }

    fn intersects(self, other: Self) -> bool {
        if self.cursor || other.cursor {
            // Store at the old end followed by end += sizeof(pointer),
            // paired only with a pop from end - sizeof(pointer).
            return self.cursor && other.cursor && self.offset < 0 && other.offset == 0;
        }
        if self.index.stride == 0 { return other.contains(self.offset); }
        if other.index.stride == 0 { return self.contains(other.offset); }
        // Don't widen incompatible element layouts into a byte-wise array.
        self.index.stride == other.index.stride && (self.contains(other.offset) || other.contains(self.offset))
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Owner {
    Member(u64),
    Static(u64),
}

#[derive(Clone, Copy)]
struct Put {
    writer: Writer,
    payload: Path,
    element: Option<Element>,
    conditions: CodePtrConditions,
}

#[derive(Default)]
pub(super) struct Heap(BTreeMap<(Owner, i64), Vec<Put>>);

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
            if row.unmodeled_here { continue; }
            let members = self.members.get(&owner);
            let step = i64::from(self.width.bits()/8);
            for (n, block) in body.blocks.iter().enumerate() {
                if block.clobber.is_some() { continue; }
                let id = BlockId(n as u32);
                for store in &block.stores {
                    let (Some(addr), Some(payload), Some(writer)) = (store.address, store.value, Writer::new(owner, id, store)) else { continue };
                    if store.access.width != self.width || store.access.endian != Endian::Little { continue; }
                    let mut conditions = (self.premises)(owner);
                    conditions.stack_frame |= body.assumes_private_frame;
                    join_conditions(&mut conditions, addr.conditions.into());
                    let (cell, element) = if let Base::Load(at) = addr.base {
                        let Some(&(parent, _)) = body.reads.get(&at) else { continue };
                        if parent.index.stride != 0 || addr.offset < 0 { continue; }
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
                    let mut publish = |parent, put| {
                        let postings = self.heap.0.entry((parent, cell.offset)).or_default();
                        if postings.len() <= MAX_SITE_WORK { postings.push(put); }
                    };
                    match cell.base {
                        Base::Static(base) => publish(Owner::Static(base), put),
                        Base::Entry(reg) if reg == self.this && let Some(anchors) = members => {
                            // A method replacing its incoming vptr cannot
                            // publish on behalf of its old receiver family.
                            if self.rebound.contains(&owner) || anchors.len() > MAX_ALTERNATIVES { continue; }
                            for anchor in anchors {
                                let mut put = put;
                                join_conditions(&mut put.conditions, anchor.conditions);
                                publish(Owner::Member(anchor.table), put);
                            }
                        }
                        Base::Entry(_) | Base::Result(..) | Base::Load(_) => {}
                    }
                }
            }
        }
    }

    /// Identify the element read immediately outside the container field.
    /// A signed adjustment of the *payload* (intrusive link) stays in the
    /// next demand segment, where it must cancel the actual put displacement.
    pub(super) fn element(&self, d: &mut Demand, cell: Path, offset: i64) -> Option<Element> {
        let index = d.value.index;
        let mut pop = false;
        if offset < 0 {
            if offset != -i64::from(self.width.bits()/8) || index.stride != 0 { return None; }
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
        let key = if let Some(table) = table { (Owner::Member(table), field) }
            else { (Owner::Static(field as u64), 0) };
        let Some(puts) = self.heap.0.get(&key) else { return Some(()) };
        work.charge(puts.len())?;
        for put in puts {
            if put.writer.owner == d.owner { continue; } // point-sensitive local walk owns this case
            let mut next = d;
            if let Some(element) = put.element {
                let Some(get) = d.element else { continue };
                if d.count != 3 || !get.intersects(element) { continue; }
                next.pop();
                next.proof.container = Some((field, get.offset));
            } else if d.requires_element() {
                continue;
            } else if table.is_some() {
                next.proof.parent = table.map(|t| (t, field));
            }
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

    pub(super) fn touches(&self, callee: Address, reg: RegId, field: i64, work: &mut Work) -> Option<bool> {
        let Some(&(_, row)) = self.bodies.get(&callee) else { return Some(false) };
        let writes = self.writes.get(&(callee, reg)).map_or(&[][..], Vec::as_slice);
        work.charge(writes.len() + row.out_writes.len())?;
        Some(writes.iter().any(|&(offset, bits)| overlap(field, self.width.bits(), offset, bits))
            || row.out_writes.iter().any(|out| out.return_min_bytes.is_none() && out.register == reg.0
                && overlap(field, self.width.bits(), out.offset, out.bits)))
    }

    // A concrete write reached both as a static cell and through an
    // argument cannot be ordered by a probe in just one coordinate.
    pub(super) fn call_write(&self, mut d: Demand, block: BlockId, offset: i64, work: &mut Work) -> Option<bool> {
        let call = &self.bodies[&d.owner].0.blocks[block.0 as usize];
        let Some(callee) = call.callee else { return Some(false) };
        let Some(&(_, row)) = self.bodies.get(&callee) else {
            return Some(matches!(d.value.base, Base::Static(_)));
        };
        let mut probe = None;
        if let Base::Static(base) = d.value.base && let Some(writes) = self.static_writes.get(&callee) {
            let Some(writes) = writes else { return Some(true) };
            let Some(cell) = base.checked_add_signed(offset) else { return Some(true) };
            work.charge(writes.len())?;
            if writes.iter().any(|&(address, bits)| i64::try_from(i128::from(address) - i128::from(cell))
                .is_ok_and(|delta| overlap(0, self.width.bits(), delta, bits))) {
                probe = Some((Base::Static(cell), 0));
            }
        }
        for &(reg, arg) in &call.arguments {
            let field = match (d.value.base, arg.base) {
                (Base::Static(base), Base::Static(other)) =>
                    i64::try_from(i128::from(base) + i128::from(offset) - i128::from(other)).ok(),
                (base, other) if base == other => offset.checked_sub(arg.offset),
                _ => None,
            };
            let Some(field) = field else { continue };
            if !self.touches(callee, reg, field, work)? { continue; }
            if probe.is_some() { return Some(true); }
            d.proof.include(arg.conditions.into());
            probe = Some((Base::Entry(reg), field));
        }
        let Some((base, field)) = probe else { return Some(false) };
        // A setter before a backedge may have received another dynamic
        // instance of the captured argument. Check before rebinding it.
        if block == d.at.block || !self.ordered(d.owner, At::end(block), d.at, work)? { return Some(true); }
        if let Base::Entry(reg) = base && self.postcondition(row, reg, field, false, d, work)? { return Some(true); }
        self.probe_write(d, block, base, field, work)?;
        Some(true)
    }

    pub(super) fn probe_write(&self, mut d: Demand, block: BlockId, base: Base, field: i64,
        work: &mut Work) -> Option<()> {
        let callee = self.bodies[&d.owner].0.blocks[block.0 as usize].callee?;
        let (body, row) = self.bodies[&callee];
        if row.unmodeled_here || row.effects_mode.is_some() { return Some(()); }
        if d.depth >= MAX_CALLS { work.limit("call depth")?; }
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

/// Indexed accesses are weak even if their base is the same SSA value.
/// No implicit next/previous-element alias for scalar or bounded callbacks.
pub(super) fn matches_index(read: Path, offset: i64, write: Path, displacement: i64) -> bool {
    let read = Element { offset, index: read.index, cursor: false };
    let write = Element { offset: displacement, index: write.index, cursor: false };
    read.intersects(write)
}
