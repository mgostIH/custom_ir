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
}

pub(super) const REASON: &str = "receiver_corroborated_leaf_vtable";
const MAX_WORDS: usize = 1 << 18;
const MAX_LEAVES: usize = 4096;
const MAX_RELAYS: usize = 32;

#[derive(Default)]
pub(super) struct Runs {
    tables: BTreeMap<u64, Run>,
    members: BTreeMap<Address, Vec<u64>>,
    // None means membership alternatives exceeded the relay cap.
    relays: BTreeMap<Address, Option<Vec<Relay>>>,
    pub entries: BTreeMap<Address, LeafVtableEntry>,
}

struct Run {
    words: Vec<Address>,
    first_leaf: usize,
    writer: Option<FieldWriter>,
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

pub(super) struct Answer {
    pub target: Address,
    pub writer: FieldWriter,
    pub conditions: CodePtrConditions,
    pub relay: Option<Relay>,
}

impl Runs {
    pub(super) fn recover(
        loader: LeafVtables<'_>, collected: &BTreeMap<Address, Collected>, known: &dyn Fn(Address) -> bool,
        premises: &dyn Fn(Address) -> CodePtrConditions,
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
                    DispatchReceiver::Entry => { dispatches.entry(owner).or_insert(marked); }
                    DispatchReceiver::EntryShape => {}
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
        for (table, anchor) in anchors {
            let mut words = Vec::new();
            let mut first_leaf = usize::MAX;
            let mut truncated = false;
            for index in 0..=super::MAX_DISPATCH_WORDS {
                if budget == 0 { return Self::default(); }
                budget -= 1;
                let Some(slot) = table.checked_add(index * 8) else { break };
                if index != 0 && stops.contains(&slot) { break; }
                let Some(target) = (loader.word)(slot) else { break };
                // We cannot identify all competing memberships beyond the cap.
                if index == super::MAX_DISPATCH_WORDS { return Self::default(); }
                if known(target) {
                    // Still record competing members beyond an unsupported body.
                    let bases = runs.members.entry(target).or_default();
                    if bases.last() != Some(&table) { bases.push(table); }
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
                        });
                        if runs.entries.len() > MAX_LEAVES { return Self::default(); }
                    }
                }
            }
            runs.tables.insert(table, Run { words, first_leaf, writer });
        }
        if !runs.entries.is_empty() {
            for (&member, item) in collected {
                if !runs.members.contains_key(&member) { continue; }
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
        &self, owner: Address, item: &Collected, site: &IndirectSite, index: u64,
        access: ir_core::ast::Access, conditions: CodePtrConditions,
    ) -> Option<Answer> {
        if self.entries.is_empty() || access.width != Width::B64 || access.endian != Endian::Little
            || site.extension.is_some() || site.transfer != Some(Transfer::Context(owner.context))
            || item.discovery.calls.contains_key(&site.block)
        {
            return None;
        }
        let facts = &item.facts;
        let found = facts.dispatch_receivers.binary_search_by_key(&site.block, |&(block, ..)| block).ok()?;
        let (_, receiver, receiver_conditions) = facts.dispatch_receivers[found];
        let index = usize::try_from(index).ok()?;
        let (table, target, writer, from) = match receiver {
            DispatchReceiver::EntryShape => return None,
            DispatchReceiver::Store(site) => {
                let &(_, table) = facts.table_stores.iter().find(|&&(store, _)| store == site)?;
                let run = self.tables.get(&table)?;
                if index < run.first_leaf || run.writer.is_none() { return None; }
                (table, *run.words.get(index)?, writer(owner, item, site, table, conditions)?, None)
            }
            DispatchReceiver::Entry => {
                // The caller itself occupies a slot of the table and passes its
                // incoming first argument unchanged as the dispatch receiver.
                // Or a known member makes one direct call forwarding that same
                // argument to the dispatching function. Do not iterate this join.
                // ICF/inheritance can share that caller. Do not mix hierarchies:
                // every applicable table must cover this slot and agree, even
                // if that table is not itself corroborated for leaf recovery.
                let own = self.members.get(&owner).into_iter().flatten().map(|&table| (table, None));
                let relays = match self.relays.get(&owner) {
                    Some(relays) => relays.as_ref()?.as_slice(),
                    None => &[],
                };
                let forwarded = relays.iter()
                    .flat_map(|&relay| self.members[&relay.member].iter().map(move |&table| (table, Some(relay))));
                let mut prior = None;
                let mut pick = None;
                for (table, relay) in own.chain(forwarded) {
                    let run = &self.tables[&table];
                    let &target = run.words.get(index)?;
                    if prior.replace(target).is_some_and(|prior| prior != target) { return None; }
                    if pick.is_none() && index >= run.first_leaf && let Some(writer) = run.writer {
                        pick = Some((table, target, writer, relay));
                    }
                }
                pick?
            }
        };
        let slot = table + index as u64 * 8;
        let mut conditions = receiver_conditions.into();
        if let Some(relay) = from { super::join_conditions(&mut conditions, relay.conditions); }
        Some(Answer { target, writer: witness(writer, slot, target), conditions, relay: from })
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
        let site = IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            extension: None, conditions: Default::default(),
            origin: Some(Origin::Slot { offset: (index * 8) as i64, vptr: Some(0), access, linked_table: None }),
        };
        runs.answer(owner, item, &site, index, access, Default::default()).map(|answer| answer.target)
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
                let runs = Runs::recover(loader, &items, &|a| a == owner, &|_| Default::default());
                answer(runs, owner, &items[&owner], 3)
            };
            assert_eq!(run(&[good]), Some(leaf));
            assert_eq!(run(&[good, competing]), None);
        }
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
            let runs = Runs::recover(loader, &items, &|a| items.contains_key(&a), &|_| Default::default());
            answer(runs, owner, &items[&owner], 1)
        };
        assert_eq!(run(MAX_RELAYS), Some(leaf));
        assert_eq!(run(MAX_RELAYS + 1), None);
    }
}
