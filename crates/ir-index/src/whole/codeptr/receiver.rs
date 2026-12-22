//! Receiver scopes for image-local C++ dispatch. Observed method membership
//! only anchors an entry receiver; a complete-object RTTI hierarchy decides
//! whether another table is demonstrably outside that scope.
//!
//! A field-loaded receiver does not inherit the enclosing object's family.
//! Only a proved reaching table store (or the separate linked out-write
//! proof) identifies its table. Likewise, a metadata-headed Rust table has
//! no method-count field; a recognizable prefix is corroboration, not a
//! trait identity or a bound on the object behind a dynamic table pointer.
use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::{
    codeptr::{Conditions, DispatchReceiver}, effects::{Effects, Place, RegionBase}, frame::Frame, stride::AddressArithmetic,
};
use ir_core::{ast::{BlockId, RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;

use super::{Collected, MAX_DISPATCH_WORDS, leaf::LeafVtables};
use super::super::rtti::{integer, locator};

const MAX_FAMILY_BASES: usize = crate::whole::rtti::MAX_HIERARCHY as usize;
const MAX_MEMBERSHIP_READS: usize = 1 << 20;
const MAX_CALL_WRITES: usize = 64;

/// Exact writes through call arguments within the caller's incoming ABI home
/// cannot overwrite the vptr of its incoming object. All other write roots
/// stay open here, even if they look like a nearby field or a global.
pub(in crate::whole) fn call_preserves_entry_vptr(
    callee: &Effects, modeled: bool, arguments: &[(RegId, Place)], frame: &Frame, abi: &arch_common::Abi<'_>,
) -> bool {
    modeled && !callee.unknown_call && !callee.unknown_memory_write && !callee.unresolved_indirect
        && !callee.guarded && !callee.may_retire && !callee.trap_resumes && !callee.device_read && !callee.device_write
        && !callee.barrier && callee.memory_writes.len() <= MAX_CALL_WRITES
        && callee.memory_writes.iter().all(|write| {
            let RegionBase::Register(reg) = write.base else { return false };
            if write.address_width != abi.pointer_width || write.arithmetic != AddressArithmetic::Native
                || write.stride.is_some()
            {
                return false;
            }
            let Ok(i) = arguments.binary_search_by_key(&reg, |&(reg, _)| reg) else { return false };
            let place = arguments[i].1;
            place.base == RegionBase::Stack && place.width == abi.pointer_width
                && place.arithmetic == AddressArithmetic::Native && place.stride.is_none()
                && place.offset.checked_add(write.offset).is_some_and(|offset| {
                    frame.entry_receiver_disjoint_home(abi, offset, write.width)
                })
        })
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Scope {
    Store(u64),
    Family(u64),
}

pub(super) fn at(item: &Collected, block: BlockId) -> Option<(DispatchReceiver, Conditions)> {
    let index = item.facts.dispatch_receivers.binary_search_by_key(&block, |&(at, ..)| at).ok()?;
    let (_, receiver, conditions) = item.facts.dispatch_receivers[index];
    Some((receiver, conditions))
}

/// Freeze canonical receiver flow separately from the downstream join. A
/// candidate lacking store provenance or a rereadable word stays positive
/// evidence but cannot exclude a later trace observation.
pub(in crate::whole) fn record_scopes(catalog: &mut [crate::whole::JoinedEntry], indices: &BTreeMap<Address,usize>,
    collected: &BTreeMap<Address,Collected>, joined: &mut super::Joined, abi: &arch_common::Abi<'_>, image: &ReadOnlyImage<'_>) {
    use ir_core::provenance::Site;
    let (bits,big) = crate::dispatch::word_format(abi);
    let step = u64::from(bits/8);
    let mut needed = BTreeSet::new();
    for (&owner,sites) in &joined.records {
        for site in sites.iter().filter(|s| s.evidence.receiver_scan.is_some()) {
            if let Some((DispatchReceiver::Store(store),_)) = site.block.and_then(|b| at(collected.get(&owner)?,BlockId(b))) {
                needed.insert((owner,store));
            }
            needed.extend(site.evidence.writers.iter().map(|w| (Address::from(w.function),Site::Inst(BlockId(w.block),w.instruction))));
        }
    }
    for (owner,store) in needed {
        let (Some(item),Some(&i)) = (collected.get(&owner),indices.get(&owner)) else { continue };
        let row = &mut catalog[i].analysis;
        if row.failure().is_some() { continue; }
        let facts = &item.facts;
        let Site::Inst(block,instruction) = store else { continue };
        let Some(&source) = item.writer_sources.get(&store) else { continue };
        let Ok(k) = facts.table_stores.binary_search_by_key(&store, |s| s.0) else { continue };
        let Ok(j) = facts.table_store_offsets.binary_search_by_key(&store, |s| s.0) else { continue };
        let table = facts.table_stores[k].1;
        let receiver_offset = facts.table_store_offsets[j].1;
        if block.0 < row.blocks && instruction < row.ops as usize && source.0 == row.entry.0
            && table != 0 && table.is_multiple_of(step) && receiver_offset % step as i64 == 0 {
            row.joined_mut().receiver_stores.push(crate::FreshStore { block:block.0,instruction,source,table,receiver_offset });
        }
    }
    let access = ir_core::ast::Access { width:abi.pointer_displacement.word_width(abi.pointer_width),
        endian:if big { ir_core::ast::Endian::Big } else { ir_core::ast::Endian::Little }, align:1 };
    for (&owner,sites) in &mut joined.records {
        for site in sites.iter_mut().filter(|s| s.evidence.receiver_scan.is_some()) {
            let i = indices[&owner];
            let scope = (|| {
                let row = &catalog[i].analysis;
                let block = site.block?;
                let item = collected.get(&owner)?;
                let source = *item.sources.get(&BlockId(block))?;
                let transfers = match site.kind {
                    crate::SiteKind::ComputedCall => &item.facts.sites,
                    crate::SiteKind::IndirectJump => &item.facts.tail_sites,
                    crate::SiteKind::TrampolineCall => return None,
                };
                let k = transfers.binary_search_by_key(&BlockId(block),|s| s.block).ok()?;
                let Some(ir_analysis::codeptr::Origin::Slot { offset,vptr,access:load,linked_table:None }) =
                    transfers[k].origin.as_ref() else { return None };
                if load.width != access.width || load.endian != access.endian { return None; }
                let slot = crate::DispatchSlot { offset:*offset,vptr:*vptr };
                let installation = match at(item,BlockId(block))?.0 {
                    DispatchReceiver::EntryShape => return None,
                    DispatchReceiver::Entry => None,
                    DispatchReceiver::Store(Site::Inst(b,k)) => {
                        let j = row.joined().receiver_stores.binary_search_by_key(&(b.0,k),|s| (s.block,s.instruction)).ok()?;
                        Some(row.joined().receiver_stores[j])
                    }
                    DispatchReceiver::Store(_) => return None,
                };
                if !site.receiver_stores_bound(|pc| Some(&catalog[*indices.get(&pc.into())?].analysis)) { return None; }
                let words = site.evidence.writers.iter().map(|w| {
                    let raw = image.read(w.base,access)?.low_u64();
                    Some((w.base, abi.code_pointer.decode(raw)?.into()))
                }).collect::<Option<Vec<_>>>()?;
                let proof = crate::ReceiverScope { block,source,kind:site.kind,scan:site.evidence.receiver_scan?,
                    slot,installation,words };
                proof.matches(row,site,bits).then_some(proof)
            })();
            if let Some(scope) = scope { catalog[i].analysis.joined_mut().receiver_scopes.push(scope); }
            else { site.clear_receiver_scan(); }
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct SecondaryRelation {
    pub primary_table: u64,
    pub secondary_table: u64,
    pub type_desc: u64,
    /// Exact nonvirtual displacement (`> 0`, matching `COL.offset == PMD.mdisp`).
    pub displacement: i64,
    pub constructor: Address,
    pub block: BlockId,
    /// Combined open-call/stack-frame conditions of the primary and secondary stores.
    pub open_call_preservation: bool,
}

#[derive(Default)]
pub(super) struct Scopes {
    tables: BTreeMap<u64, Hierarchy>,
    families: Vec<BTreeSet<u64>>,
    entry: BTreeMap<Address, u64>,
    members: Option<BTreeMap<Address, Vec<u64>>>,
    /// Strictly non-excluding secondary-to-primary table relations backed by
    /// matching RTTI PMDs (`pdisp == -1`, `cdOffset == 0`) AND same-block,
    /// same-incoming-receiver constructor co-installations.
    secondary_relations: BTreeMap<u64, Vec<SecondaryRelation>>,
}

struct Hierarchy {
    primary: bool,
    offset: u32,
    class: u64,
    hierarchy: u64,
    bases: BTreeSet<u64>,
    nv_bases: BTreeSet<crate::whole::rtti::NonvirtualBase>,
}

fn hierarchy(image: &ReadOnlyImage<'_>, table: u64) -> Option<Hierarchy> {
    let locator = locator(image, table)?;
    // Reject nonzero construction displacement (`cdOffset != 0`).
    if locator.constructor_offset != 0 { return None; }
    let mut bases = BTreeSet::new();
    let mut nv_bases = BTreeSet::new();
    crate::whole::rtti::visit_bases_pmd(
        image,
        &locator,
        16,
        |base| { bases.insert(base); },
        |nv| { nv_bases.insert(nv); },
    )?;
    Some(Hierarchy {
        primary: locator.primary,
        offset: locator.offset,
        class: locator.class,
        hierarchy: locator.hierarchy,
        bases,
        nv_bases,
    })
}

/// Recover strictly non-excluding secondary-to-primary table relations where:
///   1. Both primary (`offset == 0`) and secondary (`offset > 0`) vtables share
///      exact `type_desc`, `hierarchy`, and `constructor_offset == 0`.
///   2. The hierarchy lists a nonvirtual base (`pdisp == -1`) at exact
///      `mdisp == i64::from(secondary.offset)`.
///   3. An actual constructor emits same-block, same-SSA-base stores of both
///      the primary table (at offset `0`) and secondary table (at exact
///      `displacement`).
fn recover_secondary_relations(
    tables: &BTreeMap<u64, Hierarchy>,
    collected: &BTreeMap<Address, Collected>,
) -> BTreeMap<u64, Vec<SecondaryRelation>> {
    use ir_core::provenance::Site;
    let mut relations: BTreeMap<u64, BTreeSet<SecondaryRelation>> = BTreeMap::new();
    for (&ctor, item) in collected {
        let mut by_block: BTreeMap<BlockId, Vec<(u64, i64, ir_analysis::codeptr::Conditions)>> = BTreeMap::new();
        for &(site, table) in &item.facts.table_stores {
            let Site::Inst(block, _) = site else { continue };
            if let Ok(idx) = item.facts.receiver_table_stores.binary_search_by_key(&site, |&(s, _)| s) {
                let cond = item.facts.receiver_table_stores[idx].1;
                by_block.entry(block).or_default().push((table, 0, cond));
            } else if let Ok(idx) = item.facts.secondary_receiver_stores.binary_search_by_key(&site, |&(s, _, _)| s) {
                let (_, disp, cond) = item.facts.secondary_receiver_stores[idx];
                if disp > 0 {
                    by_block.entry(block).or_default().push((table, disp, cond));
                }
            }
        }
        for (block, stores) in by_block {
            if stores.len() < 2 { continue; }
            for &(prim_table, prim_off, prim_cond) in &stores {
                if prim_off != 0 { continue; }
                let Some(prim) = tables.get(&prim_table) else { continue };
                if !prim.primary { continue; }
                for &(sec_table, sec_off, sec_cond) in &stores {
                    if sec_table == prim_table || sec_off <= 0 { continue; }
                    let Some(sec) = tables.get(&sec_table) else { continue };
                    if sec.primary || sec.offset == 0 { continue; }
                    if sec.class != prim.class || sec.hierarchy != prim.hierarchy { continue; }
                    let want_disp = i64::from(sec.offset);
                    if sec_off != want_disp { continue; }
                    let has_matching_nv_base = prim
                        .nv_bases
                        .iter()
                        .any(|b| i64::from(b.mdisp) == want_disp && sec.bases.contains(&b.type_desc));
                    if !has_matching_nv_base { continue; }
                    relations.entry(sec_table).or_default().insert(SecondaryRelation {
                        primary_table: prim_table,
                        secondary_table: sec_table,
                        type_desc: prim.class,
                        displacement: want_disp,
                        constructor: ctor,
                        block,
                        open_call_preservation: prim_cond.open_call_preservation || sec_cond.open_call_preservation,
                    });
                }
            }
        }
    }
    relations
        .into_iter()
        .map(|(sec, set)| (sec, set.into_iter().collect()))
        .collect()
}

#[derive(Default)]
pub(super) struct TableIndex {
    by_base: BTreeMap<u64, Vec<u64>>,
    unknown: Vec<u64>,
}

impl TableIndex {
    pub(super) fn candidates(
        &self, common: &BTreeSet<u64>, spent: &mut usize, limit: usize, out: &mut BTreeSet<u64>,
    ) -> Option<()> {
        for &table in self.unknown.iter().chain(common.iter().flat_map(|base| {
            self.by_base.get(base).into_iter().flatten()
        })) {
            if *spent >= limit { return None; }
            *spent += 1;
            out.insert(table);
        }
        Some(())
    }
}

fn charge(budget: &mut usize, work: usize) -> Option<()> {
    *budget = budget.checked_sub(work)?;
    Some(())
}

fn visit_owners(
    by_pc: &BTreeMap<u64, Vec<Address>>, pc: u64, budget: &mut usize, mut visit: impl FnMut(Address),
) -> Option<()> {
    for &owner in by_pc.get(&pc).into_iter().flatten() {
        charge(budget, 1)?;
        visit(owner);
    }
    Some(())
}

impl Scopes {
    pub(super) fn recover(
        loader: Option<LeafVtables<'_>>, image: Option<&ReadOnlyImage<'_>>,
        collected: &BTreeMap<Address, Collected>, tables: impl Iterator<Item = u64> + Clone,
        is_start: &dyn Fn(u64) -> bool, entry_pc: &dyn Fn(u64) -> bool,
    ) -> Self {
        let (Some(loader), Some(image)) = (loader, image) else { return Self::default() };
        let mut out = Self {
            tables: tables.clone().filter_map(|base| Some((base, hierarchy(image, base)?))).collect(),
            ..Self::default()
        };
        let dispatchers: BTreeSet<_> = collected.iter().filter(|(_, item)| {
            item.facts.dispatch_receivers.iter().any(|&(_, receiver, _)| receiver == DispatchReceiver::Entry)
        }).map(|(&owner, _)| owner).collect();
        let mut owners: BTreeMap<_, Vec<_>> = collected.iter().filter(|&(owner, item)| {
            dispatchers.contains(owner) || item.facts.receiver_arguments.iter().any(|(callee, block, _)| {
                dispatchers.contains(callee) && item.sources.contains_key(block)
            })
        }).map(|(&owner, _)| (owner, Vec::new())).collect();
        if owners.is_empty() {
            out.members = Some(owners);
            return out;
        }
        let mut by_pc = BTreeMap::<u64, Vec<Address>>::new();
        for &owner in owners.keys() {
            by_pc.entry(owner.pc).or_default().push(owner);
        }
        let mut budget = MAX_MEMBERSHIP_READS;
        // Scan unknown tables too: a competing membership without valid RTTI
        // makes the receiver ambiguous, not evidence for the known hierarchy.
        for table in tables {
            let mut prefix = true;
            let mut fat = false;
            let mut initial = [0; 3];
            for i in 0..MAX_DISPATCH_WORDS {
                let Some(slot) = table.checked_add(i * 8) else { break };
                if i != 0 && is_start(slot) { break; }
                if charge(&mut budget, 1).is_none() { return Self::default(); }
                let Some(raw) = integer(image, slot, Width::B64) else { break };
                let member = if raw == 0 { None } else { (loader.word)(slot) };
                let code = member.is_some() || raw != 0 && entry_pc(raw);
                prefix &= raw == 0 || code;
                if i < 3 {
                    initial[i as usize] = raw;
                } else if i == 3 {
                    // Also admit the metadata-headed prefix accepted by the
                    // slot join. Extra observations only widen the scope.
                    let [drop, size, align] = initial;
                    if size < 1 << 63 && align <= 1 << 63 && align.is_power_of_two() && size.is_multiple_of(align) {
                        fat = drop == 0 || (loader.word)(table).is_some() || entry_pc(drop);
                    }
                }
                fat &= code;
                if !prefix && !fat && (i == 0 || i >= 3) { break; }
                let direct = if let Some(member) = member {
                    if charge(&mut budget, 1).is_none() { return Self::default(); }
                    owners.get_mut(&member)
                } else {
                    None
                };
                let record = |matches: &mut Vec<u64>| {
                    if matches.last() != Some(&table) { matches.push(table); }
                };
                if let Some(matches) = direct {
                    record(matches);
                } else if raw != 0 && visit_owners(&by_pc, raw, &mut budget, |owner| {
                    if let Some(matches) = owners.get_mut(&owner) { record(matches); }
                }).is_none() {
                    return Self::default();
                }
                if i + 1 == MAX_DISPATCH_WORDS { return Self::default(); }
            }
        }
        out.secondary_relations = recover_secondary_relations(&out.tables, collected);
        let mut families = BTreeMap::new();
        for (&owner, matches) in &owners {
            let facts = &collected[&owner].facts;
            if !facts.dispatch_receivers.iter().any(|&(block, receiver, conditions)| {
                receiver == DispatchReceiver::Entry && (!conditions.open_call_preservation
                    || facts.register_only_receivers.binary_search(&block).is_ok())
            }) { continue; }
            if let Some(bases) = out.family_bases(matches, &mut budget) {
                let next = families.len() as u64;
                let family = *families.entry(bases).or_insert(next);
                out.entry.insert(owner, family);
            }
        }
        out.families.resize_with(families.len(), BTreeSet::new);
        for (bases, id) in families {
            out.families[id as usize] = bases;
        }
        out.members = Some(owners);
        out
    }

    /// Catalog membership may extend past a null slot, an unrelocated code
    /// pointer, or recognized metadata. None means the scan could not finish.
    pub(super) fn memberships(&self, member: Address) -> Option<&[u64]> {
        Some(self.members.as_ref()?.get(&member).map_or(&[], Vec::as_slice))
    }

    fn family_bases(&self, tables: &[u64], budget: &mut usize) -> Option<BTreeSet<u64>> {
        if tables.is_empty() { return None; }
        let mut bases = BTreeSet::new();
        let mut seen: BTreeSet<&BTreeSet<u64>> = BTreeSet::new();
        for table in tables {
            let next = self.tables.get(table)?;
            let candidate_bases: Vec<&BTreeSet<u64>> = if next.primary {
                vec![&next.bases]
            } else {
                let rels = self.secondary_relations_for(*table);
                if rels.is_empty() {
                    return None;
                }
                let mut primary_bases = Vec::with_capacity(rels.len());
                for rel in rels {
                    // Match dispatch_receivers gating: never allow a relation
                    // resting on open_call_preservation into excluding Scope::Family.
                    if rel.open_call_preservation {
                        return None;
                    }
                    let prim = self.tables.get(&rel.primary_table)?;
                    if !prim.primary {
                        return None;
                    }
                    primary_bases.push(&prim.bases);
                }
                primary_bases
            };
            for table_bases in candidate_bases {
                charge(budget, table_bases.len())?;
                if seen.contains(table_bases) { continue; }
                // A common base can link neighboring observations without linking
                // all of them. Check each pair before using the union to scope.
                for other in &seen {
                    charge(budget, other.len().min(table_bases.len()))?;
                    if other.is_disjoint(table_bases) { return None; }
                }
                bases.extend(table_bases.iter().copied());
                if bases.len() > MAX_FAMILY_BASES { return None; }
                seen.insert(table_bases);
            }
        }
        Some(bases)
    }

    pub(super) fn index(&self, tables: impl Iterator<Item = u64>) -> TableIndex {
        let mut index = TableIndex::default();
        for table in tables {
            if let Some(hierarchy) = self.tables.get(&table) {
                for &base in &hierarchy.bases {
                    index.by_base.entry(base).or_default().push(table);
                }
            } else {
                index.unknown.push(table);
            }
        }
        index
    }

    pub(super) fn secondary_relations_for(&self, secondary_table: u64) -> &[SecondaryRelation] {
        self.secondary_relations.get(&secondary_table).map_or(&[], Vec::as_slice)
    }

    pub(super) fn family(&self, id: u64) -> &BTreeSet<u64> {
        &self.families[id as usize]
    }

    pub(super) fn scope(&self, owner: Address, item: &Collected, receiver: DispatchReceiver) -> Option<Scope> {
        match receiver {
            DispatchReceiver::Entry => self.entry.get(&owner).copied().map(Scope::Family),
            DispatchReceiver::EntryShape => None,
            DispatchReceiver::Store(site) => item.facts.table_stores.iter().find_map(|&(at, table)| (at == site).then_some(Scope::Store(table))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Access, Endian};

    #[test]
    fn receiver_scope_preserves_sibling_overrides_and_unknown_tables() {
        // Base has no stored vtable. Derived1 inherits Base::M, and Derived2
        // overrides M and calls Base::M with its own receiver.
        let tags = |bases| Hierarchy { primary: true, offset: 0, class: 0, hierarchy: 0, bases, nv_bases: BTreeSet::new() };
        let scopes = Scopes { tables: BTreeMap::from([
            (100, tags(BTreeSet::from([1, 2, 5]))),
            (200, tags(BTreeSet::from([1, 3]))),
            (300, tags(BTreeSet::from([4]))),
        ]), ..Scopes::default() };
        let index = scopes.index([100, 200, 300, 400].into_iter());
        let bases = scopes.family_bases(&[100], &mut 20).expect("inherited member");
        let mut candidates = BTreeSet::new();
        assert_eq!(index.candidates(&bases, &mut 0, 20, &mut candidates), Some(()));
        assert_eq!(candidates, BTreeSet::from([100, 200, 400]));
        assert_eq!(scopes.family_bases(&[100, 200], &mut 20), Some(BTreeSet::from([1, 2, 3, 5])));
        for tables in [&[][..], &[100, 300], &[100, 400]] {
            assert_eq!(scopes.family_bases(tables, &mut 20), None);
        }
    }

    #[test]
    fn receiver_postings_bound_work_across_distinct_families() {
        let scopes = Scopes { tables: (1..=4096).map(|id| (id, Hierarchy {
            primary: true, offset: 0, class: 0, hierarchy: 0, bases: BTreeSet::from([id]), nv_bases: BTreeSet::new(),
        })).collect(), ..Scopes::default() };
        let index = scopes.index((1..=4096).chain([5000]));
        let mut spent = 0;
        for id in 1..=32 {
            let mut candidates = BTreeSet::new();
            assert_eq!(index.candidates(&BTreeSet::from([id]), &mut spent, 64, &mut candidates), Some(()));
            assert_eq!(candidates, BTreeSet::from([id, 5000]));
        }
        let mut candidates = BTreeSet::new();
        assert_eq!(index.candidates(&BTreeSet::from([33]), &mut spent, 64, &mut candidates), None);
        assert!(candidates.is_empty());
        assert_eq!(spent, 64);
    }

    #[test]
    fn receiver_membership_checks_only_matching_pc_and_stops_at_budget() {
        use ir_core::ast::ContextId;
        let at = |context, pc| Address { context: ContextId(context), pc };
        let by_pc = BTreeMap::from([
            (100, vec![at(0, 100), at(1, 100), at(2, 100)]),
            (200, (0..256).map(|id| at(id, 200)).collect()),
        ]);
        let mut seen = Vec::new();
        let mut budget = 2;
        assert_eq!(visit_owners(&by_pc, 300, &mut budget, |owner| seen.push(owner)), Some(()));
        assert_eq!(visit_owners(&by_pc, 100, &mut budget, |owner| seen.push(owner)), None);
        assert_eq!(seen, [at(0, 100), at(1, 100)]);
        assert_eq!(budget, 0);
    }

    #[test]
    fn receiver_membership_scans_past_null_prefix_words() -> Result<(), String> {
        use ir_core::ast::{BlockId, ContextId};
        let owner = Address { context: ContextId(0), pc: 0x4000 };
        let block = BlockId(0);
        let facts = ir_analysis::codeptr::Facts {
            dispatch_receivers: vec![(block, DispatchReceiver::Entry, Default::default())],
            ..Default::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        })]);
        let table = 0x1080;
        let mut bytes = [0; 0x100];
        let mut put = |off: usize, value: u32| bytes[off..off + 4].copy_from_slice(&value.to_le_bytes());
        // Revision-1 locator at RVA 0x10, single base descriptor at RVA 0x50.
        for (off, value) in [(0x10, 1), (0x1c, 0xa0), (0x20, 0x30), (0x24, 0x10),
            (0x38, 1), (0x3c, 0x40), (0x40, 0x50), (0x50, 0xa0), (0x78, 0x1010), (0x88, 0x4000)] {
            put(off, value);
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let loader = LeafVtables { word: &|slot| (slot == table + 8).then_some(owner), leaf_end: &|_| None };
        let scopes = Scopes::recover(Some(loader), Some(&image), &collected, [table].into_iter(),
            &|slot| slot == table, &|pc| pc == owner.pc);
        assert_eq!(scopes.scope(owner, &collected[&owner], DispatchReceiver::Entry), Some(Scope::Family(0)));
        assert_eq!(scopes.family(0), &BTreeSet::from([0x10a0]));
        Ok(())
    }

    #[test]
    fn icf_dispatch_retains_overrides_from_all_observed_receiver_families() -> Result<(), String> {
        use ir_analysis::codeptr::{Evaluations, IndirectSite, Origin, Transfer};
        use ir_core::{ast::{BlockId, ContextId}, provenance::Site};
        let at = |pc| Address { context: ContextId(0), pc };
        let block = BlockId(0);
        let owner = at(0x4000);
        // ICF folds A::f and B::f to owner. D1 : A, X and D2 : B, X
        // list owner; D3 : A overrides f and calls A::f directly.
        let table = |rva| 0x1000 + rva + 0xc0;
        let layouts: [(u64, &[u32], u64, u64); 4] = [
            (0, &[0x600, 0x640, 0x660], 0x4010, owner.pc),
            (0x100, &[0x610, 0x650, 0x660], 0x4020, owner.pc),
            (0x200, &[0x620, 0x640], 0x4030, 0x4040),
            (0x300, &[0x630], 0x4050, 0x4060),
        ];
        let mut bytes = [0; 0x400];
        for (rva, bases, method, slot) in layouts {
            let mut put = |off: usize, value: u32| {
                let i = rva as usize + off;
                bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
            };
            let r = rva as u32;
            let count = bases.len() as u32;
            for (off, value) in [(0x10, 1), (0x1c, bases[0]), (0x20, r + 0x30), (0x24, r + 0x10),
                (0x38, count), (0x3c, r + 0x40), (0x54, count - 1), (0xb8, 0x1010 + r),
                (0xc0, method as u32), (0xc8, slot as u32)] {
                put(off, value);
            }
            for (i, &base) in bases.iter().enumerate() {
                put(0x40 + i * 4, r + 0x50 + i as u32 * 0x20);
                put(0x50 + i * 0x20, base);
            }
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let site = IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)), extension: None,
            conditions: Default::default(), origin: Some(Origin::Slot {
                offset: 8, access, vptr: None, linked_table: None,
            }) };
        let facts = ir_analysis::codeptr::Facts {
            sites: vec![site], dispatch_receivers: vec![(block, DispatchReceiver::Entry,
                Conditions { open_call_preservation: true, ..Default::default() })],
            register_only_receivers: vec![block],
            table_stores: layouts.into_iter().enumerate().map(|(i, (rva, ..))| {
                (Site::Inst(block, i), table(rva))
            }).collect(), ..Default::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, sources: BTreeMap::from([(block, owner.into())]), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        })]);
        let entry = |address: Address| (0x4000..=0x4060).contains(&address.pc);
        let word = |slot| integer(&image, slot, Width::B64).map(at).filter(|&address| entry(address));
        let loader = LeafVtables { word: &word, leaf_end: &|_| None };
        let joined = super::super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
            &entry, &|pc| entry(at(pc)), Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        let row = &joined.records[&owner][0];
        assert_eq!(row.reason, Some(crate::IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding));
        assert_eq!(row.targets, [owner.into(), at(0x4040).into()]);
        assert!(row.evidence.conditions.open_call_preservation);
        assert!(row.evidence.receiver_scan.is_none());
        Ok(())
    }

    #[test]
    fn possibly_aliasing_frame_write_keeps_the_installed_table_in_the_join() -> Result<(), String> {
        use ir_analysis::{
            codeptr::{Context, DispatchContext, Evaluations, collect_dispatch},
            frame::{FrameContract::{AbiPrivateLocals, StrictFlatMemory}, recover_with_contract},
            value::analyze,
        };
        use ir_core::{ast::ContextId, provenance::Site, text::parse};

        let at = |pc| Address { context: ContextId(0), pc };
        let owner = at(0x4000);
        let installed = at(0x4010);
        let table = 0x1080u64;
        let other_table = 0x1180u64;
        let mut bytes = [0; 0x200];
        for (rva, ty, method) in [(0, 0x600, owner), (0x100, 0x620, installed)] {
            // Disjoint primary MSVC hierarchies. Only the first lists `owner`.
            for (off, value) in [(0x10, 1), (0x1c, ty), (0x20, rva + 0x30), (0x24, rva + 0x10),
                (0x38, 1), (0x3c, rva + 0x40), (0x40, rva + 0x50), (0x50, ty),
                (0x78, 0x1010 + rva), (0x80, method.pc as u32)] {
                let i = (rva + off) as usize;
                bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
            }
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let entry = |address| address == owner || address == installed;
        let entry_pc = |pc| entry(at(pc));
        let word = |slot| integer(&image, slot, Width::B64).map(at).filter(|&address| entry(address));
        let loader = LeafVtables { word: &word, leaf_end: &|_| None };
        let veneers = BTreeMap::new();
        let trampolines = Evaluations::new(&veneers, 0);
        let abi = &arch_common::abi::WIN64;
        let block = BlockId(0);
        for (contract, save, scoped) in [
            (AbiPrivateLocals, "add %sp, 40:bv64", false), // Just beyond the incoming home.
            (AbiPrivateLocals, "add %sp, 16:bv64", true), // Within the incoming home.
            (StrictFlatMemory, "sub %sp, 8:bv64", false),
            (AbiPrivateLocals, "sub %sp, 8:bv64", true),
        ] {
            let body = parse(&format!("fn @dispatch() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %local: bv64 = sub %sp, 64:bv64
                write_reg[4, bv64] %local
                %save: bv64 = {save}
                write_mem[bv64, le, align=8] %save, {other_table}:bv64
                %this: bv64 = read_reg[1, bv64]
                %table: bv64 = read_mem[bv64, le, align=8] %this
                %target: bv64 = read_mem[bv64, le, align=8] %table
                call 0:bv32, %target, done
              done:
                ret
            }}"))?;
            let frame = recover_with_contract(&body, abi, contract)?;
            let ranges = analyze(&body)?;
            let cx = Context {
                abi, image: Some(&image), entry: &entry, entry_pc: &entry_pc, frame: Some(&frame),
                trampolines: &trampolines, closed_writes: &BTreeMap::new(), returns: &|_| None,
                indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let mut facts = collect_dispatch(&body, &ranges, &cx, DispatchContext {
                source: &Default::default(), preserves_entry_vptr: &|_| false,
            });
            // The first table has a separate, ordinary constructor store. The
            // frame store is the only evidence for the unrelated table.
            let constructor = Site::Inst(BlockId(1), 0);
            facts.table_stores.push((constructor, table));
            facts.table_store_offsets.push((constructor, 0));
            let collected = BTreeMap::from([(owner, Collected {
                facts, sources: BTreeMap::from([(block, owner.into())]), writer_sources: BTreeMap::from([(constructor, owner.into())]),
                discovery: Default::default(), callbacks: Default::default(),
            })]);
            let mut joined = super::super::join(None, &collected, &trampolines, &entry, &entry_pc, Some(&image),
                &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
            let row = &joined.records[&owner][0];
            let reason = if scoped { crate::IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan } else { crate::IndirectReason::SlotOfStoredReadonlyTables };
            assert_eq!(row.reason, Some(reason), "{contract:?}: {save}");
            assert_eq!(row.evidence.conditions.stack_frame, scoped);
            assert_eq!(row.evidence.receiver_scan, scoped.then_some(crate::ReceiverScan::Scoped));
            let expected = [owner, installed].map(ir_analysis::Pc::from);
            assert_eq!(row.targets, expected[..if scoped { 1 } else { 2 }]);
            if !scoped {
                assert!(row.evidence.writers.iter().any(|writer| {
                    writer.base == other_table && writer.target == installed.into() && writer.instruction == 4
                }));
            }
            let mut dispatcher = crate::whole::JoinedEntry::fixture(owner,"dispatch".into());
            dispatcher.analysis.edit_identity().blocks = 2;
            dispatcher.analysis.edit_identity().ops = 10;
            dispatcher.analysis.edit_joined().method_slots.push((table,0));
            let mut catalog = [dispatcher];
            record_scopes(&mut catalog,&BTreeMap::from([(owner,0)]),&collected,&mut joined,abi,&image);
            let row = &joined.records[&owner][0];
            assert_eq!(row.evidence.receiver_scan,scoped.then_some(crate::ReceiverScan::Scoped),"{row:?}");
            if scoped {
                assert_eq!(catalog[0].analysis.joined().receiver_scopes[0].words,[(table,owner.into())]);
                assert_eq!(catalog[0].analysis.joined().receiver_stores[0].table,table);
            }
        }
        Ok(())
    }

    #[test]
    fn receiver_walk_requires_closed_disjoint_writes_and_a_preserved_receiver() -> Result<(), String> {
        use ir_analysis::{
            analyze_with_options, codeptr::{Context, DispatchContext, Evaluations, collect_dispatch},
            effects::{DelegationLimits, Transfers, summarize_region},
            extract::destination, frame::FrameContract::{AbiPrivateLocals, StrictFlatMemory},
        };
        use ir_core::{ast::ContextId, provenance::{Site, SourceInst}, text::parse};

        let abi = &arch_common::abi::WIN64;
        let at = |pc| Address { context: ContextId(0), pc };
        let (owner, helper) = (at(0x4000), at(0x5000));
        let call_block = BlockId(0);
        let event = [SourceInst { address: owner, bytes: Box::new([0xe8, 0xfb, 0x0f, 0, 0]) }].into();
        let source = BTreeMap::from([(owner, ir_core::provenance::Provenance::from([
            (Site::Inst(call_block, 7), event),
            (Site::Term(call_block), [SourceInst { address: owner, bytes: Box::new([0xe8, 0xfb, 0x0f, 0, 0]) }].into()),
        ]))]);
        let trampolines = BTreeMap::new();
        let evaluations = Evaluations::new(&trampolines, 0);
        let write = "write_mem[bv64, le, align=1] %where, 1:bv64";
        for (contract, arg, offset, extra_effect, target, loaded_field, expected) in [
            (AbiPrivateLocals, "%home", 8, "", "0x5000:bv64", false, true),
            (AbiPrivateLocals, "%home", 36, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%this", 8, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%this", 0, "", "0x5000:bv64", false, false),
            (StrictFlatMemory, "%home", 8, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "write_reg[3, bv64] 0:bv64", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "0x6000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "%indirect", false, false),
            (AbiPrivateLocals, "%home", 8, "write_mem[bv64, le, align=1] %unknown, 1:bv64", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "0x5000:bv64", true, false),
        ] {
            let recv = if loaded_field { "%field: bv64 = read_mem[bv64, le, align=1] %saved" }
                else { "%field: bv64 = add %saved, 0:bv64" };
            let body = parse(&format!("fn @dispatch() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %home: bv64 = add %sp, {offset}:bv64
                %this: bv64 = read_reg[1, bv64]
                write_reg[3, bv64] %this
                write_mem[bv32, le, align=1] %home, 1:bv32
                write_reg[1, bv64] {arg}
                %push: bv64 = sub %sp, 48:bv64
                write_mem[bv64, le, align=1] %push, 0x4005:bv64
                write_reg[4, bv64] %push
                %indirect: bv64 = read_reg[2, bv64]
                call 0:bv32, {target}, resume
              resume:
                %saved: bv64 = read_reg[3, bv64]
                {recv}
                write_reg[1, bv64] %field
                %table: bv64 = read_mem[bv64, le, align=1] %field
                %method: bv64 = read_mem[bv64, le, align=1] %table
                call 0:bv32, %method, done
              done:
                ret
            }}"))?;
            let callee = parse(&format!("fn @helper() -> () {{
              entry:
                %where: bv64 = read_reg[1, bv64]
                %unknown: bv64 = read_input[1, bv64]
                {write}
                {extra_effect}
                ret
            }}"))?;
            let fs = BTreeMap::from([(owner, body), (helper, callee)]);
            let analysis = analyze_with_options(&fs, abi, 1000, &source, contract)?;
            let region = summarize_region(&fs, &analysis, abi, &BTreeMap::new(), &Transfers::default(),
                &source, DelegationLimits::default())?;
            let frame = &analysis.frames[&owner];
            let preserves = |block: BlockId| {
                let Some(callee) = destination(&fs[&owner].blocks[block.0 as usize].term)
                    .and_then(|callee| Some((callee, region.effects.get(&callee)?))) else { return false };
                let args = region.arguments.get(&(owner, block)).map_or(&[][..], Vec::as_slice);
                call_preserves_entry_vptr(callee.1, !analysis.unmodeled.contains(&callee.0), args, frame, abi)
            };
            let cx = Context {
                abi, image: None, entry: &|a| a == helper, entry_pc: &|pc| pc == helper.pc,
                frame: Some(frame), trampolines: &evaluations, closed_writes: &analysis.closed_writes,
                returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let facts = collect_dispatch(&fs[&owner], &analysis.ranges[&owner], &cx, DispatchContext {
                source: &source[&owner], preserves_entry_vptr: &preserves,
            });
            let expected_receivers = [(BlockId(1), DispatchReceiver::Entry, Conditions {
                stack_frame: true, ..Default::default()
            })];
            assert_eq!(facts.dispatch_receivers, &expected_receivers[..usize::from(expected)],
                "{contract:?} {arg} {offset} {target} {extra_effect}; field-loaded: {loaded_field}");
        }
        // An unimplemented terminator can leave the memory footprint empty
        // and its unknown flags clear. That is not a modeled call.
        let trap = parse("fn @helper() -> () { entry: trap_exit[unimplemented] }")?;
        let wrapper = parse("fn @wrapper() -> () { entry: call 0:bv32, 0x5000:bv64, done\n done: ret }")?;
        let fs = BTreeMap::from([(helper, trap), (owner, wrapper)]);
        let analysis = analyze_with_options(&fs, abi, 1000, &BTreeMap::new(), AbiPrivateLocals)?;
        let region = summarize_region(&fs, &analysis, abi, &BTreeMap::new(), &Transfers::default(),
            &BTreeMap::new(), DelegationLimits::default())?;
        assert!(analysis.unmodeled_calls.contains(&(owner, call_block)));
        let footprint = &region.effects[&helper];
        assert!(!footprint.unknown_memory_write && footprint.memory_writes.is_empty());
        assert!(!call_preserves_entry_vptr(footprint, !analysis.unmodeled_calls.contains(&(owner, call_block)),
            &[], &analysis.frames[&owner], abi));
        Ok(())
    }

    #[test]
    fn secondary_relations_require_nonvirtual_pmd_and_receiver_co_stores() {
        use ir_core::provenance::Site;
        let prim_table = 0x1400_1000u64;
        let sec_table = 0x1400_2000u64;
        let td = 0x1400_9000u64;
        let chd = 0x1400_a000u64;
        let base_td = 0x1400_b000u64;
        let mut tables = BTreeMap::new();
        tables.insert(prim_table, Hierarchy {
            primary: true,
            offset: 0,
            class: td,
            hierarchy: chd,
            bases: BTreeSet::from([td, base_td]),
            nv_bases: BTreeSet::from([crate::whole::rtti::NonvirtualBase { type_desc: base_td, mdisp: 0x18 }]),
        });
        tables.insert(sec_table, Hierarchy {
            primary: false,
            offset: 0x18,
            class: td,
            hierarchy: chd,
            bases: BTreeSet::from([base_td]),
            nv_bases: BTreeSet::new(),
        });
        let ctor = Address { context: ir_core::ast::ContextId(0), pc: 0x1400_3000 };
        let s0 = Site::Inst(BlockId(0), 0);
        let s1 = Site::Inst(BlockId(0), 1);
        let mk = |facts| Collected {
            facts,
            sources: BTreeMap::new(),
            writer_sources: BTreeMap::new(),
            discovery: Default::default(),
            callbacks: Default::default(),
        };
        let f_ok = ir_analysis::codeptr::Facts {
            table_stores: vec![(s0, prim_table), (s1, sec_table)],
            table_store_offsets: vec![(s0, 0), (s1, 0x18)],
            receiver_table_stores: vec![(s0, Default::default())],
            secondary_receiver_stores: vec![(s1, 0x18, Default::default())],
            ..Default::default()
        };
        let collected = BTreeMap::from([(ctor, mk(f_ok))]);
        let rels = recover_secondary_relations(&tables, &collected);
        assert_eq!(rels[&sec_table].len(), 1);
        assert_eq!(rels[&sec_table][0].primary_table, prim_table);
        assert_eq!(rels[&sec_table][0].displacement, 0x18);
        let scopes = Scopes { secondary_relations: rels, ..Scopes::default() };
        assert_eq!(scopes.secondary_relations_for(sec_table).len(), 1);

        // Missing receiver_table_stores witness must reject (no unrelated co-stores).
        let f_no_recv = ir_analysis::codeptr::Facts {
            table_stores: vec![(s0, prim_table), (s1, sec_table)],
            table_store_offsets: vec![(s0, 0), (s1, 0x18)],
            ..Default::default()
        };
        let rels_none = recover_secondary_relations(&tables, &BTreeMap::from([(ctor, mk(f_no_recv))]));
        assert!(rels_none.is_empty());

        // Mismatched displacement must reject.
        let f_bad_disp = ir_analysis::codeptr::Facts {
            table_stores: vec![(s0, prim_table), (s1, sec_table)],
            table_store_offsets: vec![(s0, 0), (s1, 0x20)],
            receiver_table_stores: vec![(s0, Default::default())],
            secondary_receiver_stores: vec![(s1, 0x20, Default::default())],
            ..Default::default()
        };
        assert!(recover_secondary_relations(&tables, &BTreeMap::from([(ctor, mk(f_bad_disp))])).is_empty());

        // Virtual-base (absent from nv_bases) must reject.
        tables.get_mut(&prim_table).expect("prim").nv_bases.clear();
        assert!(recover_secondary_relations(&tables, &collected).is_empty());
    }
}
