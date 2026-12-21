//! Receiver-scoped pointer runs. These are not entries in the executable catalog.
use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::codeptr::{DispatchReceiver, IndirectSite};
use ir_core::{ast::{Endian, Width}, provenance::{Address, Site}};

use super::{Collected, Transfer};
use crate::{CodePtrConditions, FieldWriter, Pc};

/// The loader admits only immutable, relocation-backed code pointers and independently
/// bounds unknown leaf bodies. These callbacks never admit semantic callees.
#[derive(Clone, Copy)]
pub struct LeafVtables<'a> {
    pub word: &'a (dyn Fn(u64) -> Option<Address> + Sync),
    pub leaf_end: &'a (dyn Fn(Address) -> Option<u64> + Sync),
}

impl std::fmt::Debug for LeafVtables<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("LeafVtables") }
}

/// One structural entry and its first constructor/subobject-store witness.
#[derive(Debug)]
pub struct LeafVtableEntry {
    pub end: u64,
    pub table: u64,
    pub writer: FieldWriter,
    pub method_slots: Vec<(u64, u16)>,
    pub method_slots_truncated: bool,
}

const MAX_WORDS: usize = 1 << 18;
pub(super) const MAX_LEAVES: usize = 4096;
const MAX_RELAYS: usize = 32;

#[derive(Default)]
pub(super) struct Runs {
    pub(super) tables: BTreeMap<u64, Run>,
    members: BTreeMap<Address, Vec<u64>>,
    pub(super) omitted_members: BTreeSet<Address>,
    // None means membership alternatives exceeded the relay cap.
    relays: BTreeMap<Address, Option<Vec<Relay>>>,
    pub entries: BTreeMap<Address, LeafVtableEntry>,
    pub(super) exhausted: bool,
    pub(super) membership_incomplete: bool,
}

pub(super) struct Run {
    pub(super) words: Vec<Address>,
    first_leaf: usize,
    writer: Option<FieldWriter>,
}

impl Run {
    pub(super) fn admitted(&self) -> bool { self.writer.is_some() }

    pub(super) fn immutable(words: Vec<Address>) -> Self {
        Self { words, first_leaf:usize::MAX, writer:None }
    }
}

#[derive(Default)]
struct Anchors {
    local: Option<FieldWriter>,
    bound: Option<FieldWriter>,
}

#[derive(Clone, Copy)]
pub(super) struct Relay {
    pub member: Address,
    pub call: Pc,
    conditions: CodePtrConditions,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Receiver {
    Installed,
    External,
    Conditional,
}

pub(super) struct Answer {
    pub target: Address,
    pub writers: Vec<(FieldWriter, Option<Relay>)>,
    pub writerless: bool,
    pub conditions: CodePtrConditions,
    pub receiver: Receiver,
    pub unchecked_membership: bool,
}

impl Runs {
    pub(super) fn recover(
        loader: LeafVtables<'_>, collected: &BTreeMap<Address, Collected>, known: &dyn Fn(Address) -> bool,
        premises: &dyn Fn(Address) -> CodePtrConditions,
        scopes: Option<&super::receiver::Scopes>,
    ) -> Self {
        let mut anchors = BTreeMap::<u64, Anchors>::new();
        let mut stops = BTreeSet::new();
        let mut dispatches = BTreeMap::new();
        for (&owner, item) in collected {
            let mut local = BTreeMap::new();
            for &(block, receiver, conditions) in &item.facts.dispatch_receivers {
                if !item.sources.contains_key(&block) { continue; }
                let mut marked = premises(owner);
                super::join_conditions(&mut marked, conditions.into());
                match receiver {
                    DispatchReceiver::Store(site) => { local.entry(site).or_insert(marked); }
                    DispatchReceiver::Entry if !conditions.open_call_preservation
                        || item.facts.register_only_receivers.binary_search(&block).is_ok() =>
                    { dispatches.entry(owner).or_insert(marked); }
                    DispatchReceiver::EntryShape | DispatchReceiver::Entry => {}
                }
            }
            for &(site, table) in &item.facts.table_stores {
                stops.insert(table);
                if item.facts.table_store_offsets.binary_search_by_key(&site, |&(site, _)| site).is_err() { continue; }
                let anchor = anchors.entry(table).or_default();
                if let Some(&marked) = local.get(&site) {
                    anchor.local = anchor.local.or_else(|| writer(owner, item, site, table, marked));
                }
                if let Ok(index) = item.facts.receiver_table_stores.binary_search_by_key(&site, |&(site, _)| site) {
                    let mut marked = premises(owner);
                    super::join_conditions(&mut marked, item.facts.receiver_table_stores[index].1.into());
                    anchor.bound = anchor.bound.or_else(|| writer(owner, item, site, table, marked));
                }
            }
        }
        let member_dispatch = |target| {
            dispatches.get(&target).copied().or_else(|| {
                let member = collected.get(&target)?;
                member.facts.receiver_arguments.iter().find_map(|&(callee, block, receiver)| {
                    member.sources.get(&block)?;
                    let mut marked = *dispatches.get(&callee)?;
                    super::join_conditions(&mut marked, premises(target));
                    super::join_conditions(&mut marked, receiver.into());
                    Some(marked)
                })
            })
        };
        let mut runs = Self::default();
        let mut ends = BTreeMap::new();
        let mut budget = MAX_WORDS;
        let mut complete_membership = true;
        for (table, anchor) in anchors {
            let mut words = Vec::new();
            let mut first_leaf = usize::MAX;
            let mut truncated = false;
            for index in 0..=super::MAX_DISPATCH_WORDS {
                if budget == 0 { return Self { exhausted: true, ..Default::default() }; }
                budget -= 1;
                let Some(slot) = table.checked_add(index * 8) else { break };
                if index != 0 && stops.contains(&slot) { break; }
                let Some(target) = (loader.word)(slot) else { break };
                // An unseen tail prevents a unique-member inference, but
                // doesn't invalidate any positively checked prefix or store.
                if index == super::MAX_DISPATCH_WORDS {
                    complete_membership = false;
                    words.truncate(crate::dispatch::MAX_WORDS);
                    break;
                }
                if known(target) {
                    // Still record competing members beyond an unsupported body.
                    let bases = runs.members.entry(target).or_default();
                    if bases.last() != Some(&table) { bases.push(table); }
                    if truncated { runs.omitted_members.insert(target); }
                } else if !truncated {
                    if ends.entry(target).or_insert_with(|| (loader.leaf_end)(target)).is_some() {
                        first_leaf = first_leaf.min(words.len());
                    } else {
                        truncated = true;
                    }
                }
                if !truncated { words.push(target); }
            }
            // A mere store of a callback array yields no leaf evidence. Require
            // a dispatch from that exact store, or both a receiver-based store
            // and a catalog member that dispatches (possibly via one forward)
            // using the incoming receiver's vptr.
            let writer = if words.len() < 2 { None } else {
                anchor.local.or_else(|| {
                    let mut writer = anchor.bound?;
                    let marked = words.iter().find_map(|&target| member_dispatch(target))?;
                    super::join_conditions(&mut writer.conditions, marked);
                    Some(writer)
                })
            };
            if let Some(writer) = writer {
                for (index, &target) in words.iter().enumerate().skip(first_leaf) {
                    if let Some(&Some(end)) = ends.get(&target) {
                        runs.entries.entry(target).or_insert_with(|| LeafVtableEntry {
                            end, table, writer: witness(writer, table + index as u64 * 8, target),
                            method_slots: Vec::new(), method_slots_truncated: false,
                        });
                        if runs.entries.len() > MAX_LEAVES { return Self { exhausted: true, ..Default::default() }; }
                    }
                }
            }
            if words.len() < 2 {
                runs.omitted_members.extend(words.iter().copied().filter(|&target| known(target)));
            }
            runs.tables.insert(table, Run { words, first_leaf, writer });
        }
        if !complete_membership {
            runs.membership_incomplete = true;
            runs.members.clear();
            return runs;
        }
        if !runs.entries.is_empty() {
            for (&member, item) in collected {
                if !runs.members.contains_key(&member)
                    && scopes.and_then(|scope| scope.memberships(member)).is_none_or(<[u64]>::is_empty)
                { continue; }
                for &(callee, block, receiver) in &item.facts.receiver_arguments {
                    if callee == member || !collected.contains_key(&callee) { continue; }
                    let Some(&call) = item.sources.get(&block) else { continue };
                    let set = runs.relays.entry(callee).or_insert_with(|| Some(Vec::new()));
                    let Some(relays) = set else { continue };
                    if relays.last().is_some_and(|r| r.member == member) { continue; }
                    if relays.len() == MAX_RELAYS {
                        *set = None;
                        continue;
                    }
                    let mut conditions = premises(member);
                    super::join_conditions(&mut conditions, receiver.into());
                    relays.push(Relay { member, call, conditions });
                }
            }
        }
        runs
    }

    pub(super) fn answer(
        &self, (owner, item): (Address, &Collected), site: &IndirectSite, index: u64,
        conditions: CodePtrConditions, scopes: Option<&super::receiver::Scopes>, incomplete: &mut bool,
    ) -> Option<Answer> {
        let Some(ir_analysis::codeptr::Origin::Slot { access, .. }) = &site.origin else { return None };
        if access.width != Width::B64 || access.endian != Endian::Little
            || site.extension.is_some() || site.transfer != Some(Transfer::Context(owner.context))
            || item.discovery.calls.contains_key(&site.block)
        {
            return None;
        }
        let facts = &item.facts;
        let (receiver, receiver_conditions) = super::receiver::at(item, site.block)?;
        let index = usize::try_from(index).ok()?;
        if receiver == DispatchReceiver::EntryShape { return None; }
        if self.exhausted || receiver == DispatchReceiver::Entry && self.membership_incomplete {
            *incomplete = true;
            return None;
        }
        if self.entries.is_empty() { return None; }
        let mut unchecked_membership = false;
        let mut writers = Vec::new();
        let mut writerless = false;
        let mut premises = receiver_conditions.into();
        let target = match receiver {
            DispatchReceiver::EntryShape => return None,
            DispatchReceiver::Store(site) => {
                let &(_, table) = facts.table_stores.iter().find(|&&(store, _)| store == site)?;
                let run = self.tables.get(&table)?;
                if index < run.first_leaf || run.writer.is_none() { return None; }
                let target = *run.words.get(index)?;
                let slot = table + index as u64 * 8;
                if !slot.is_multiple_of(u64::from(access.align)) { return None; }
                writers.push((witness(writer(owner, item, site, table, conditions)?, slot, target), None));
                target
            }
            DispatchReceiver::Entry => {
                // The caller itself occupies a slot of the table and passes its
                // incoming first argument unchanged as the dispatch receiver.
                // Or a known member makes one direct call forwarding that same
                // argument to the dispatching function. Do not iterate this join.
                // ICF/inheritance can share that caller. Do not mix hierarchies:
                // strict leaf runs must agree. Membership beyond those runs
                // can corroborate an alternative but cannot exclude one.
                let relays = match self.relays.get(&owner) {
                    Some(Some(relays)) => relays.as_slice(),
                    Some(None) => { *incomplete = true; return None; }
                    None => &[],
                };
                let own = self.members.get(&owner).into_iter().flatten().map(|&table| (table, None));
                let forwarded = relays.iter().flat_map(|&relay| {
                    self.members.get(&relay.member).into_iter().flatten().map(move |&table| (table, Some(relay)))
                });
                unchecked_membership = scopes.is_some_and(|scope| {
                    std::iter::once(owner).chain(relays.iter().map(|relay| relay.member)).any(|member| {
                        scope.memberships(member).is_none_or(|tables| tables.iter().any(|table| {
                            !self.members.get(&member).is_some_and(|known| known.binary_search(table).is_ok())
                        }))
                    })
                });
                let mut prior = None;
                let mut visited = BTreeSet::new();
                for (table, relay) in own.chain(forwarded) {
                    // A relay can revisit a table already witnessed by the
                    // owner. It is not a second installer for that table.
                    if !relays.is_empty() && !visited.insert(table) { continue; }
                    let run = &self.tables[&table];
                    let &target = run.words.get(index)?;
                    if prior.replace(target).is_some_and(|prior| prior != target) { return None; }
                    if index >= run.first_leaf && let Some(writer) = run.writer {
                        let slot = table + index as u64 * 8;
                        if !slot.is_multiple_of(u64::from(access.align)) { return None; }
                        if let Some(relay) = relay { super::join_conditions(&mut premises, relay.conditions); }
                        writers.push((witness(writer, slot, target), relay));
                    } else {
                        // Agreement on a target is not agreement on its placement.
                        writerless = true;
                    }
                }
                if writers.is_empty() { return None; }
                prior?
            }
        };
        let receiver = if receiver == DispatchReceiver::Entry && receiver_conditions.open_call_preservation
            && facts.register_only_receivers.binary_search(&site.block).is_err()
        {
            Receiver::Conditional
        } else if receiver == DispatchReceiver::Entry {
            // Observed stores do not pin the vptr passed by an external caller.
            Receiver::External
        } else { Receiver::Installed };
        Some(Answer { target, writers, writerless, conditions: premises, receiver, unchecked_membership })
    }
}

fn writer(owner: Address, item: &Collected, site: Site, table: u64, conditions: CodePtrConditions) -> Option<FieldWriter> {
    let Site::Inst(block, instruction) = site else { return None };
    Some(FieldWriter {
        function: owner.into(), source: Some(*item.writer_sources.get(&site)?), block: block.0,
        instruction, target: Pc::from(owner), base: table, stride: 0, count: Some(1), parameter: None, conditions,
    })
}

fn witness(mut writer: FieldWriter, slot: u64, target: Address) -> FieldWriter {
    writer.base = slot;
    writer.target = target.into();
    writer
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::codeptr::{Facts, Origin};
    use ir_core::ast::{Access, BlockId, ContextId};

    fn at(pc: u64) -> Address { Address { context: ContextId(0), pc } }

    fn collected(owner: Address, facts: Facts) -> Collected {
        let sources = facts.dispatch_receivers.iter().map(|&(block, ..)| (block, owner.into()))
            .chain(facts.receiver_arguments.iter().map(|&(_, block, _)| (block, owner.into()))).collect();
        let writer_sources = facts.table_stores.iter().map(|&(site, _)| (site, owner.into())).collect();
        Collected { facts, sources, writer_sources, discovery: Default::default(), callbacks: Default::default() }
    }

    fn installer(tables: &[u64]) -> Collected {
        let mut facts = Facts::default();
        for (index, &table) in tables.iter().enumerate() {
            let site = Site::Inst(BlockId(0), index);
            facts.table_stores.push((site, table));
            facts.table_store_offsets.push((site, 0));
            facts.dispatch_receivers.push((BlockId(0), DispatchReceiver::Store(site), Default::default()));
        }
        collected(at(0x100), facts)
    }

    fn dispatcher(owner: Address) -> Collected {
        collected(owner, Facts {
            dispatch_receivers: vec![(BlockId(0), DispatchReceiver::Entry, Default::default())],
            ..Default::default()
        })
    }

    fn answer(runs: Runs, owner: Address, item: &Collected, index: u64) -> Option<Address> {
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            extension: None, conditions: Default::default(),
            origin: Some(Origin::Slot { offset: (index * 8) as i64, vptr: Some(0), access, linked_table: None }), };
        runs.answer((owner, item), &site, index, Default::default(), None, &mut false).map(|answer| answer.target)
    }

    #[test]
    fn agreeing_member_tables_retain_each_non_catalog_leaf_placement() {
        let (owner, leaf) = (at(0x110), at(0x120));
        let mut reader = dispatcher(owner);
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0),
            transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(), extension: None,
            origin: Some(Origin::Slot { offset: 8, access: Access { width: Width::B64, endian: Endian::Little, align: 8 },
                vptr: Some(0), linked_table: None }) });
        let mut items = BTreeMap::from([(at(0x100), installer(&[0x1000, 0x2000])), (owner, reader)]);
        let loader = LeafVtables {
            word: &|slot| match slot { 0x1000 | 0x2000 => Some(owner), 0x1008 | 0x2008 => Some(leaf), _ => None },
            leaf_end: &|entry| (entry == leaf).then_some(entry.pc + 1),
        };
        let join = |items: &BTreeMap<_, _>| super::super::join(None, items, &ir_analysis::codeptr::Evaluations::new(&BTreeMap::new(), 0),
            &|entry| items.contains_key(&entry), &|pc| items.contains_key(&at(pc)), None,
            &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        let joined = join(&items);
        let row = &joined.records[&owner][0];
        assert_eq!(row.targets, [leaf.into()]);
        assert_eq!(row.evidence.writers.iter().map(|w| w.base).collect::<Vec<_>>(), [0x1008, 0x2008]);
        assert!(row.evidence.full_writer_inventory());
        assert_eq!(row.virtual_word(), None);

        items.get_mut(&at(0x100)).expect("installer").writer_sources.remove(&Site::Inst(BlockId(0), 1));
        let mixed = join(&items);
        let row = &mixed.records[&owner][0];
        assert_eq!(row.targets, [leaf.into()]);
        assert_eq!(row.evidence.writers.iter().map(|w| w.base).collect::<Vec<_>>(), [0x1008]);
        assert!(row.evidence.installation_witnesses_coalesced);
        assert_eq!(row.evidence.placement_witnesses_omitted, 0);
        assert_eq!(row.virtual_word(), None);
    }

    #[test]
    fn virtual_forwarder_extends_only_a_corroborated_prefix() {
        use crate::Completeness;
        use ir_analysis::codeptr::Evaluations;

        let (installer_pc, owner, thunk, later, invalid) = (at(0x100), at(0x110), at(0x120), at(0x130), at(0x140));
        let table = 0x1000;
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let mut reader = Facts::default();
        for (i, offset) in [8, 16, 32].into_iter().enumerate() {
            let block = BlockId(i as u32);
            reader.dispatch_receivers.push((block, DispatchReceiver::Entry, Default::default()));
            reader.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(),
            extension: None, origin: Some(Origin::Slot { offset, vptr: Some(0), access, linked_table: None }), });
        }
        let reader = collected(owner, reader);
        let words = [owner, thunk, later, invalid, later];
        for (anchored, opcode) in [(true, 0x01), (false, 0x01), (true, 0x02)] {
            let thunk_code = [0x48, 0x8b, opcode, 0xff, 0x60, 0x08]; // [rcx] or [rdx]
            let loader = LeafVtables {
                word: &|slot| words.get(((slot - table) / 8) as usize).copied(),
                leaf_end: &|entry| {
                    let code = if entry == thunk { &thunk_code[..] } else if entry == later { &[0xc3] } else { return None };
                    arch_x86::win64_leaf(code, entry.pc, entry.pc).map(|(end, _)| end)
                },
            };
            let mut items = BTreeMap::from([(owner, reader.clone())]);
            if anchored { items.insert(installer_pc, installer(&[table])); }
            let known = |entry| entry == owner;
            let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0), &known,
                &|pc| pc == owner.pc, None, &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
            let admitted = anchored && opcode == 0x01;
            let sites = &joined.records[&owner];
            assert_eq!(sites.len(), 3);
            for (i, (site, target)) in sites.iter().zip([thunk, later, later]).enumerate() {
                if admitted && i < 2 {
                    assert_eq!(site.completeness, Completeness::Corroborated);
                    assert_eq!(site.reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding));
                    assert_eq!(site.targets, [target.into()]);
                } else {
                    assert_eq!(site.completeness, Completeness::Open);
                    assert!(site.targets.is_empty());
                }
            }
            assert_eq!(joined.leaf_vtables.len(), if admitted { 2 } else { 0 });
            if admitted {
                let entry = &joined.leaf_vtables[&thunk];
                assert_eq!((entry.end, entry.writer.base), (thunk.pc + thunk_code.len() as u64, table + 8));
                let words = &mut joined.prefixes.get_mut(&table).expect("admitted run").words;
                words.resize(crate::dispatch::MAX_WORDS, owner);
                words.push(later);
                super::super::flow::record_layouts(&mut [], &mut joined, &arch_common::abi::WIN64,
                    &ir_passes::ReadOnlyImage::new(&[]).expect("empty image"),
                    &crate::whole::BuildOptions { leaf_vtables: Some(loader), ..Default::default() }, &BTreeMap::new());
                assert_eq!(joined.leaf_vtables[&thunk].method_slots, [(table, 1)]);
                assert_eq!(joined.leaf_vtables[&later].method_slots, [(table, 2)]);
                assert!(joined.leaf_vtables[&later].method_slots_truncated);
                assert!(!joined.leaf_vtables[&thunk].method_slots_truncated);
            }
        }
    }

    #[test]
    fn long_run_retains_positive_prefixes_but_not_unique_membership() {
        let (short,long) = (0x1000,0x2000);
        let method = at(0x8000);
        let items = BTreeMap::from([(at(0x100),installer(&[short,long]))]);
        let loader = LeafVtables {
            word: &|slot| (slot == short || slot == short+8 || slot >= long).then_some(method),
            leaf_end: &|_| None,
        };
        let runs = Runs::recover(loader,&items,&|a| a == method,&|_| Default::default(),None);
        assert_eq!(runs.tables[&short].words,[method,method]);
        assert_eq!(runs.tables[&long].words,[method;crate::dispatch::MAX_WORDS]);
        assert!(runs.members.is_empty());
    }

    #[test]
    fn virtual_leaf_does_not_exclude_a_catalog_slot_after_a_null_word() -> Result<(), String> {
        use crate::Completeness;
        use ir_analysis::codeptr::Evaluations;

        let (owner, thunk, catalog) = (at(0x110), at(0x120), at(0x130));
        let (a, b) = (0x1000, 0x2000);
        let thunk_code = [0x48, 0x8b, 0x01, 0xff, 0x60, 0x08];
        let mut reader = dispatcher(owner);
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(),
        extension: None, origin: Some(Origin::Slot { offset: 8, vptr: Some(0), linked_table: None,
            access: Access { width: Width::B64, endian: Endian::Little, align: 8 } }), });
        let known = |entry| entry == owner || entry == catalog;
        let known_pc = |pc| known(at(pc));
        let base_table = [owner.pc, thunk.pc].map(u64::to_le_bytes).concat();
        // The middle word can produce a catalog alternative even without a
        // membership in B; conversely a null slot supplies no catalog target.
        for (second_slot, third_slot) in [(Some(catalog), owner), (None, owner), (Some(catalog), catalog)] {
            let other_table = [0, second_slot.map_or(0, |entry| entry.pc), third_slot.pc].map(u64::to_le_bytes).concat();
            let spans = [(a, base_table.as_slice()), (b, other_table.as_slice())];
            let image = ir_passes::ReadOnlyImage::new(&spans)?;
            let loader = LeafVtables {
                word: &|slot| match slot {
                    x if x == a => Some(owner),
                    x if x == a + 8 => Some(thunk),
                    x if x == b + 8 => second_slot,
                    x if x == b + 16 => Some(third_slot),
                    _ => None,
                },
                leaf_end: &|entry| if entry == thunk {
                    arch_x86::win64_leaf(&thunk_code, entry.pc, entry.pc).map(|(end, _)| end)
                } else { None },
            };
            for tables in [&[a][..], &[a, b]] {
                let items = BTreeMap::from([(at(0x100), installer(tables)), (owner, reader.clone())]);
                let joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0), &known,
                    &known_pc, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
                let [site] = joined.records[&owner].as_slice() else { return Err("expected one dispatch".into()); };
                assert_eq!(site.completeness, Completeness::Corroborated);
                assert_eq!(site.reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding));
                let mut expected = vec![thunk.into()];
                if tables.len() == 2 && let Some(catalog) = second_slot { expected.push(catalog.into()); }
                assert_eq!(site.targets, expected);
            }
        }
        let other_table = [owner.pc, catalog.pc].map(u64::to_le_bytes).concat();
        let spans = [(a, base_table.as_slice()), (b, other_table.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let mut pinned = installer(&[a, b]);
        pinned.facts.sites.clone_from(&reader.facts.sites);
        pinned.facts.dispatch_receivers.truncate(1);
        let installer_pc = at(0x100);
        let loader = LeafVtables {
            word: &|slot| [(a, owner), (a + 8, thunk), (b, owner), (b + 8, catalog)]
                .into_iter().find_map(|(at, target)| (slot == at).then_some(target)),
            leaf_end: &|entry| (entry == thunk).then_some(entry.pc + thunk_code.len() as u64),
        };
        let joined = super::super::join(None, &BTreeMap::from([(installer_pc, pinned)]),
            &Evaluations::new(&BTreeMap::new(), 0), &known, &known_pc, Some(&image),
            &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        let [site] = joined.records[&installer_pc].as_slice() else { return Err("expected pinned dispatch".into()); };
        assert_eq!(site.reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtable));
        assert_eq!(site.targets, [thunk.into()]);

        let relay_reader = collected(installer_pc, reader.facts);
        let relay = collected(owner, Facts {
            receiver_arguments: vec![(installer_pc, BlockId(0), Default::default())],
            ..Default::default()
        });
        let items = BTreeMap::from([(at(0x90), installer(&[a])), (owner, relay), (installer_pc, relay_reader)]);
        let joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0), &known, &known_pc,
            Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        assert_eq!(joined.records[&installer_pc][0].reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding));
        assert_eq!(joined.records[&installer_pc][0].targets, [thunk.into()]);
        assert_eq!(joined.leaf_relays[&installer_pc], ["pe-vtable-receiver-forward: block=0 member=0x110 call=0x110"]);
        assert_eq!(joined.profile.leaf_vtable_sites, 1);
        Ok(())
    }

    #[test]
    fn capped_leaf_does_not_make_retained_catalog_target_excluding() -> Result<(), String> {
        use super::super::MAX_FUNCTION_EDGES;
        use crate::Completeness;
        use ir_analysis::codeptr::{Evaluations, Location};

        let (owner, leaf, catalog) = (at(0x100), at(0x120), at(0x130));
        let table = 0x1000;
        let mut reader = installer(&[table]);
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(),
        extension: None, origin: Some(Origin::Slot { offset: 8, access, vptr: Some(0), linked_table: None }), });
        // Supply distinct answers to the catalog scan and structural leaf scan.
        let bytes = [owner.pc, catalog.pc].map(u64::to_le_bytes).concat();
        let spans = [(table, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let loader = LeafVtables {
            word: &|slot| match slot {
                x if x == table => Some(owner),
                x if x == table + 8 => Some(leaf),
                _ => None,
            },
            leaf_end: &|entry| (entry == leaf).then_some(entry.pc + 1),
        };
        let known = |entry| entry == owner || entry == catalog;
        let joined = |reader| super::super::join(None, &BTreeMap::from([(owner, reader)]),
            &Evaluations::new(&BTreeMap::new(), 0), &known, &|pc| known(at(pc)), Some(&image),
            &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        assert_eq!(joined(reader.clone()).records[&owner][0].targets, [leaf.into(), catalog.into()]);

        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(1), transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(),
        extension: None, origin: Some(Origin::Table {
            location: Location::cell(0x8000, 8, false), exhaustive: true,
            targets: (0..MAX_FUNCTION_EDGES as u64 - 1).map(|i| at(0x10000 + i)).collect(),
        }), });
        let capped = joined(reader);
        let row = &capped.records[&owner][0];
        assert_eq!(row.targets, [catalog.into()]);
        assert_eq!(row.completeness, Completeness::Corroborated);
        assert_eq!(row.reason, Some(crate::IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan));
        Ok(())
    }

    #[test]
    fn truncated_competing_table_withholds_leaf_target() {
        let (owner, leaf, unsupported, alternate) = (at(0x110), at(0x120), at(0x130), at(0x140));
        let (good, competing) = (0x1000, 0x2000);
        for competing_words in [[owner, owner, unsupported, alternate], [unsupported, owner, owner, alternate]] {
            let word = |slot: u64| {
                let base = slot & !0xfff;
                let words = match base {
                    0x1000 => [owner, leaf, leaf, leaf],
                    0x2000 => competing_words,
                    _ => return None,
                };
                words.get(((slot - base) / 8) as usize).copied()
            };
            let loader = LeafVtables { word: &word, leaf_end: &|a| (a != unsupported).then_some(a.pc + 1) };
            let run = |tables: &[u64]| {
                let items = BTreeMap::from([(at(0x100), installer(tables)), (owner, dispatcher(owner))]);
                let runs = Runs::recover(loader, &items, &|a| a == owner, &|_| Default::default(), None);
                answer(runs, owner, &items[&owner], 3)
            };
            assert_eq!(run(&[good]), Some(leaf));
            assert_eq!(run(&[good, competing]), None);
        }
    }

    #[test]
    fn captured_entry_pointer_can_anchor_a_leaf_run_with_register_only_preservation() {
        let (owner, leaf) = (at(0x110), at(0x120));
        let mut writer = installer(&[0x1000]);
        writer.facts.dispatch_receivers.clear();
        writer.facts.receiver_table_stores.push((Site::Inst(BlockId(0), 0), Default::default()));
        for register_only in [false, true] {
            let mut reader = dispatcher(owner);
            reader.facts.dispatch_receivers[0].2.open_call_preservation = true;
            if register_only { reader.facts.register_only_receivers.push(BlockId(0)); }
            let items = BTreeMap::from([(at(0x100), writer.clone()), (owner, reader)]);
            let loader = LeafVtables {
                word: &|slot| match slot { 0x1000 => Some(owner), 0x1008 => Some(leaf), _ => None },
                leaf_end: &|a| (a == leaf).then_some(a.pc + 1),
            };
            let runs = Runs::recover(loader, &items, &|a| a == owner, &|_| Default::default(), None);
            assert_eq!(answer(runs, owner, &items[&owner], 1), register_only.then_some(leaf));
        }
    }

    #[test]
    fn cross_call_leaf_candidates_require_a_preserved_receiver_and_disclose_vptr_assumption() -> Result<(), String> {
        use crate::{Completeness, EdgeKind};
        use ir_analysis::{codeptr::{Context, DispatchContext, Evaluations, collect_dispatch}, frame, value};
        use ir_core::text::parse;

        let (owner, leaf, unsupported) = (at(0x110), at(0x120), at(0x130));
        let table = 0x1000;
        let abi = &arch_common::abi::WIN64;
        let empty = BTreeMap::new();
        let evaluations = Evaluations::new(&empty, 0);
        let other_table = 0x2000;
        let other = at(0x140);
        for (reg, before, write, truncated, align, competing, expected) in [
            (3, "", "", false, 1, false, true),
            (2, "", "", false, 1, false, false),
            (3, "", "write_mem[bv64, le, align=1] %saved, 0:bv64", false, 1, false, false),
            (3, "", "", true, 1, false, false),
            (3, "", "", false, 16, false, false),
            (3, "", "", false, 1, true, true),
            (3, "%sp: bv64 = read_reg[4, bv64]\n%slot_home: bv64 = add %sp, 40:bv64\nwrite_mem[bv64, le, align=1] %slot_home, %this",
                "", false, 1, false, false),
        ] {
            let f = parse(&format!("fn @dispatch() -> () {{
                entry:
                    %this: bv64 = read_reg[1, bv64]
                    {before}
                    write_reg[{reg}, bv64] %this
                    %vptr: bv64 = read_mem[bv64, le, align=1] %this
                    %slot: bv64 = add %vptr, 8:bv64
                    %first: bv64 = read_mem[bv64, le, align=1] %slot
                    call 0:bv32, %first, next
                next:
                    %saved: bv64 = read_reg[{reg}, bv64]
                    {write}
                    %again: bv64 = read_mem[bv64, le, align=1] %saved
                    %later: bv64 = add %again, 24:bv64
                    %second: bv64 = read_mem[bv64, le, align={align}] %later
                    write_reg[1, bv64] %saved
                    call 0:bv32, %second, done
                done:
                    ret
            }}"))?;
            let frame = frame::recover(&f, abi)?;
            let ranges = value::analyze(&f)?;
            let cx = Context {
                abi, image: None, entry: &|a| a == owner, entry_pc: &|pc| pc == owner.pc,
                trampolines: &evaluations, frame: Some(&frame), closed_writes: &BTreeMap::new(),
                returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let facts = collect_dispatch(&f, &ranges, &cx,
                DispatchContext { source: &Default::default(), preserves_entry_vptr: &|_| false });
            let expected_receiver = (reg == 3 && before.is_empty() && write.is_empty()).then_some((DispatchReceiver::Entry, true));
            let receiver = facts.dispatch_receivers.iter().find(|&&(block, ..)| block == BlockId(1));
            assert_eq!(receiver.map(|&(_, receiver, conditions)| (receiver, conditions.open_call_preservation)), expected_receiver);
            if let Some(receiver) = receiver {
                let wire = serde_json::to_value(receiver).map_err(|e| e.to_string())?;
                assert_eq!(wire[1], "Entry");
                assert_eq!(wire[2]["open_call_preservation"], true);
            }
            let reader = collected(owner, facts);
            let tables = [table, other_table];
            let items = BTreeMap::from([(at(0x100), installer(&tables[..if competing { 2 } else { 1 }])), (owner, reader)]);
            let words = [owner, leaf, if truncated { unsupported } else { owner }, leaf];
            let loader = LeafVtables {
                word: &|slot| words.get(((slot - table) / 8) as usize).copied(),
                leaf_end: &|a| (a == leaf).then_some(a.pc + 1),
            };
            let bytes = [other.pc; 4].map(u64::to_le_bytes).concat();
            let spans = [(other_table, bytes.as_slice())];
            let image = ir_passes::ReadOnlyImage::new(&spans)?;
            let joined = super::super::join(None, &items, &evaluations, &|a| a == owner || a == other,
                &|pc| pc == owner.pc || pc == other.pc, competing.then_some(&image),
                &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
            let [first, second] = joined.records[&owner].as_slice() else { return Err("expected two calls".into()) };
            if before.is_empty() {
                let targets = [leaf.into(), other.into()];
                assert_eq!(first.targets, &targets[..if competing { 2 } else { 1 }]);
                assert_eq!(first.reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding));
            } else {
                assert_eq!(first.completeness, Completeness::Open);
            }
            if expected {
                let targets = [leaf.into(), other.into()];
                assert_eq!(second.targets, &targets[..if competing { 2 } else { 1 }]);
                if competing {
                    use ir_analysis::codeptr::Location;
                    use super::super::MAX_FUNCTION_EDGES;
                    let edges = &joined.edges[&owner];
                    assert!(edges.iter().any(|e| e.target == other.into() && e.kind == EdgeKind::IndirectTableRun));
                    assert!(edges.iter().any(|e| e.target == leaf.into() && e.kind == EdgeKind::IndirectAbi));
                    let mut crowded = items.clone();
                    crowded.get_mut(&owner).ok_or("missing reader")?.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(3), transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(),
                    extension: None, origin: Some(Origin::Table {
                        location: Location::cell(0x8000, 8, false), exhaustive: true,
                        targets: (0..MAX_FUNCTION_EDGES as u64 - 3).map(|i| at(0x10000 + i)).collect(),
                    }), });
                    let capped = super::super::join(None, &crowded, &evaluations, &|a| a == owner || a == other,
                        &|pc| pc == owner.pc || pc == other.pc, Some(&image),
                        &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
                    assert_eq!(capped.records[&owner][1].targets, [other.into()]);
                    assert!(!capped.records[&owner][1].evidence.conditions.open_call_preservation);
                }
                assert_eq!(second.completeness, Completeness::Corroborated);
                assert_eq!(second.reason, Some(crate::IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged));
                assert!(second.evidence.conditions.open_call_preservation && second.evidence.conditions.stack_frame);
                assert!(joined.edges[&owner].iter().any(|edge| edge.kind == EdgeKind::IndirectAbi));
            } else {
                assert_eq!(second.completeness, Completeness::Open);
                assert!(second.targets.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn capped_relay_alternatives_withhold_even_the_owner_table_target() {
        let (owner, leaf) = (at(0x110), at(0x120));
        let run = |count: usize| {
            let table = 0x1000;
            let members = (0..count).map(|n| at(0x200 + n as u64));
            let mut items = BTreeMap::from([(at(0x100), installer(&[table])), (owner, dispatcher(owner))]);
            for member in members.clone() {
                items.insert(member, collected(member, Facts {
                    receiver_arguments: vec![(owner, BlockId(0), Default::default())],
                    ..Default::default()
                }));
            }
            let words = [owner, leaf].into_iter().chain(members).collect::<Vec<_>>();
            let loader = LeafVtables { word: &|slot| words.get(((slot - table) / 8) as usize).copied(),
                leaf_end: &|a| (a == leaf).then_some(a.pc + 1) };
            let runs = Runs::recover(loader, &items, &|a| items.contains_key(&a), &|_| Default::default(), None);
            let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
                extension: None, conditions: Default::default(), origin: Some(Origin::Slot { offset: 8, vptr: Some(0),
                    access: Access { width: Width::B64, endian: Endian::Little, align: 8 }, linked_table: None }) };
            let mut incomplete = false;
            let result = runs.answer((owner, &items[&owner]), &site, 1, Default::default(), None, &mut incomplete);
            (result.map(|answer| answer.target), incomplete)
        };
        assert_eq!(run(MAX_RELAYS), (Some(leaf), false));
        assert_eq!(run(MAX_RELAYS + 1), (None, true));
    }
}
