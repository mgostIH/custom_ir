//! L3 only. Keep this pass out of the ordinary alias solver, the constructor
//! catalog, the export path and the semantic direct-call graph.
use super::*;
use crate::{DispatchSlot, VptrPreservation};

struct Installation {
    proof: VptrPreservation,
    writer: Writer,
    slot: DispatchSlot,
    conditions: CodePtrConditions,
}

fn evidence(catalog: &[CatalogEntry], indices: &BTreeMap<Address, usize>, tables: &[u64],
    owner: Address, site: &IndirectSite, abi: &Abi<'_>) -> Option<Installation> {
    let body = catalog[*indices.get(&owner)?].flow.as_ref()?;
    let this = *abi.args.first()?;
    let query = Query::from_site(owner, body, site, abi.pointer_width, |_| false)?;
    let Base::Load(at) = query.start.value.base else { return None };
    let &(receiver, read) = body.reads.get(&at)?;
    if !query.dispatch || query.start.value.conditions.open_call_preservation
        || receiver.conditions.open_call_preservation || receiver.index.stride != 0
        || !matches!(receiver.base, Base::Entry(_) | Base::Result(..))
        || read.width != abi.pointer_width || read.endian != Endian::Little { return None; }
    let after = &body.blocks[at.block.0 as usize];
    let &[prev] = after.predecessors.as_slice() else { return None };
    let call = &body.blocks[prev.0 as usize];
    let across = call.callee?;
    let callee = &catalog[*indices.get(&across)?];
    // Never use the premise to override a visible rebinding, retirement,
    // opaque transfer or potential virtual destructor. Only ordinary internal
    // leaves; the residual L3 assumption covers writes via unrelated aliases.
    let row = &callee.wire;
    if !row.immutable_barrier() || !callee.direct.is_empty() { return None; }
    let width = abi.pointer_width;
    let overlap = |off, bits| Span::scalar(off, bits).overlaps(Span::scalar(receiver.offset, width.bits()), width);
    let mut conditions = query.start.proof.conditions;
    join_conditions(&mut conditions, query.start.value.conditions.into());
    join_conditions(&mut conditions, receiver.conditions.into());
    let barrier = callee.flow.as_ref()?;
    conditions.stack_frame |= barrier.assumes_private_frame;
    for b in &barrier.blocks {
        if b.indirect_call || b.unresolved_tail || b.clobber.is_some() { return None; }
        for s in &b.stores {
            // A missing binding (including a non-ABI entry register) is
            // not a distinct object. Require a common coordinate system.
            let addr = s.address?;
            let Base::Entry(r) = addr.base else { return None };
            let arg = call.argument(r)?;
            if arg.conditions.open_call_preservation || addr.conditions.open_call_preservation
                || arg.base != receiver.base || arg.index.stride != 0 || addr.index.stride != 0
                || overlap(arg.offset.checked_add(addr.offset)?, s.access.width.bits()) { return None; }
            join_conditions(&mut conditions, arg.conditions.into());
            join_conditions(&mut conditions, addr.conditions.into());
        }
    }
    if after.clobber.is_some_and(|i| i < at.index) || call.clobber.is_some()
        || after.stores.iter().take_while(|s| s.index < at.index).chain(&call.stores).any(|s| !body.disjoint_local(s, receiver.base)) { return None; }
    let &[ctor_block] = call.predecessors.as_slice() else { return None };
    let ctor = &body.blocks[ctor_block.0 as usize];
    let actual = ctor.argument(this)?;
    if actual.conditions.open_call_preservation || actual.base != receiver.base || actual.index.stride != 0
        || actual.offset != 0 { return None; }
    let constructor = ctor.callee?;
    let item = &catalog[*indices.get(&constructor)?];
    let ctor_body = item.flow.as_ref()?;
    let [block] = ctor_body.blocks.as_slice() else { return None };
    if ctor_body.exits != [BlockId(0)] || block.callee.is_some() || block.indirect_call || block.unresolved_tail
        || block.clobber.is_some() || !item.direct.is_empty() || !item.wire.eligible_fresh_writer()
        || item.wire.method_slots_truncated { return None; }
    let stamp = *item.wire.receiver_stamps.iter().find(|s| s.offset == receiver.offset && s.register == this.0)?;
    if tables.binary_search(&stamp.table).is_err() || stamp.open_call_preservation { return None; }
    let store = block.stores.iter().rev().find(|s| s.address.is_none_or(|a| a.base != Base::Entry(this)
        || a.index.stride != 0 || overlap(a.offset, s.access.width.bits())))?;
    if store.source != Some(stamp.store.into()) || store.value?.base != Base::Static(stamp.table)
        || store.address?.base != Base::Entry(this) || store.address?.offset != stamp.offset || store.address?.index.stride != 0
        || store.access.width != width || store.access.endian != Endian::Little { return None; }
    let writer = Writer::new(constructor, BlockId(0), store)?;
    let slot = DispatchSlot { offset: query.offset, vptr: Some(stamp.offset) };
    join_conditions(&mut conditions, actual.conditions.into());
    conditions.stack_frame |= stamp.stack_frame || body.assumes_private_frame;
    // Method slots, not a byte scan, supply the final target.
    let proof = VptrPreservation { installation: stamp, across: across.into(),
        constructor_call: (ctor_block.0, ctor.call_source?.into()), barrier_call: (prev.0, call.call_source?.into()) };
    Some(Installation { proof, writer, slot, conditions })
}

pub(in crate::whole) fn apply(catalog: &[CatalogEntry], indices: &BTreeMap<Address, usize>, tables: &[u64],
    joined: &mut Joined, collected: &BTreeMap<Address, Collected>, abi: &Abi<'_>) {
    if tables.is_empty() { return; }
    let mut methods = BTreeMap::new();
    for item in catalog {
        for &slot in &item.wire.method_slots { methods.insert(slot, Address::from(item.wire.entry)); }
    }
    for (&owner, rows) in &mut joined.records {
        let Some(item) = collected.get(&owner) else { continue };
        let mut edges = rows.iter().map(|r| r.targets.len()).sum::<usize>();
        let mut writers = rows.iter().map(|r| r.evidence.writers.len()).sum::<usize>();
        for row in rows {
            if !admitted(row) || row.evidence.fresh.is_some()
                || row.evidence.writer_accounting.is_some() || !row.evidence.linked_exports.is_empty() || row.evidence.linked_table.is_some()
                || row.evidence.fat_pointer.is_some() || row.targets.len() > 1 || writers >= MAX_WRITERS_PER_FUNCTION
                || edges >= MAX_FUNCTION_EDGES { continue; }
            let (Some(site), Some(source)) = (site_for(item, row), row.source) else { continue };
            let Some(Installation { proof, writer, slot, mut conditions }) = evidence(catalog, indices, tables, owner, site, abi) else { continue };
            let table = proof.installation.table;
            let Some(index) = crate::dispatch::slot_index(slot.offset, abi.pointer_width.bits()) else { continue };
            let Some(&target) = methods.get(&(table, index as u16)) else { continue };
            if target.context != owner.context || !row.targets.is_empty() && row.targets != [target.into()] { continue; }
            let Some(base) = table.checked_add_signed(slot.offset) else { continue };
            join_conditions(&mut conditions, row.evidence.conditions);
            let witness = writer.record(base, target, conditions);
            if !row.evidence.writers.is_empty() && row.evidence.writers != [witness] { continue; }
            if row.completeness == Completeness::Open {
                if !row.targets.is_empty() { continue; }
                row.targets.push(target.into());
                row.completeness = Completeness::Corroborated;
                joined.targets.insert(target);
                joined.edges.entry(owner).or_default().push(CallEdge { target: target.into(), source,
                    kind: if conditions.abi() { EdgeKind::IndirectAbi } else { EdgeKind::IndirectTableRun }, reads: None,
                    location: Some(base), args: Vec::new() });
                edges += 1;
                joined.profile.edges += 1;
                joined.profile.flow_sites += 1;
                joined.profile.open -= 1;
                joined.profile.partial += 1;
                joined.uncorroborated.remove(&(owner, site.block));
                joined.profile.uncorroborated = joined.uncorroborated.len();
            }
            if row.evidence.writers.is_empty() {
                row.evidence.writers.push(witness);
                writers += 1;
                joined.profile.writer_witnesses += 1;
            }
            row.reason = Some("vptr_immutable_post_ctor".into());
            row.evidence.derivation = Some(crate::TargetDerivation::All);
            row.evidence.conditions = conditions;
            row.evidence.slot = Some(slot);
            row.evidence.vptr_immutable_post_ctor = Some(proof);
        }
    }
}
