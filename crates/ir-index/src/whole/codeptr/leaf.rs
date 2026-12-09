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
    relays: BTreeMap<Address, Vec<Relay>>,
    pub entries: BTreeMap<Address, LeafVtableEntry>,
}

struct Run {
    words: Vec<Address>,
    first_leaf: usize,
    writer: FieldWriter,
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
        let mut anchors = BTreeMap::new();
        let mut stops = BTreeSet::new();
        for (&owner, item) in collected {
            for &(site, table) in &item.facts.table_stores {
                stops.insert(table);
                if item.facts.table_store_offsets.binary_search_by_key(&site, |&(site, _)| site).is_ok()
                    && let Some(writer) = writer(owner, item, site, table, premises(owner))
                {
                    anchors.entry(table).or_insert(writer);
                }
            }
        }
        let mut runs = Self::default();
        let mut ends = BTreeMap::new();
        let mut budget = MAX_WORDS;
        for (table, writer) in anchors {
            let mut words = Vec::new();
            let mut first_leaf = usize::MAX;
            for index in 0..super::MAX_DISPATCH_WORDS {
                if budget == 0 { return Self::default(); }
                budget -= 1;
                let Some(slot) = table.checked_add(index * 8) else { break };
                if index != 0 && stops.contains(&slot) { break; }
                let Some(target) = (loader.word)(slot) else { break };
                if !known(target) {
                    if ends.entry(target).or_insert_with(|| (loader.leaf_end)(target)).is_none() { break; }
                    first_leaf = first_leaf.min(words.len());
                }
                words.push(target);
            }
            // A lone relocated pointer is not a pointer run, even if stored.
            if words.len() < 2 { continue; }
            for (index, &target) in words.iter().enumerate() {
                if let Some(&Some(end)) = ends.get(&target) {
                    runs.entries.entry(target).or_insert_with(|| LeafVtableEntry {
                        end, table, writer: witness(writer, table + index as u64 * 8, target),
                    });
                    if runs.entries.len() > MAX_LEAVES { return Self::default(); }
                } else {
                    let bases = runs.members.entry(target).or_default();
                    if bases.last() != Some(&table) { bases.push(table); }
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
                    let relays = runs.relays.entry(callee).or_default();
                    if relays.len() > MAX_RELAYS || relays.last().is_some_and(|r| r.member == member) { continue; }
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
        let mut pick = None;
        let mut extended = false;
        let mut from = None;
        match receiver {
            DispatchReceiver::Store(site) => {
                let &(_, table) = facts.table_stores.iter().find(|&&(store, _)| store == site)?;
                let run = self.tables.get(&table)?;
                extended = index >= run.first_leaf;
                pick = Some((table, *run.words.get(index)?, writer(owner, item, site, table, conditions)?));
            }
            DispatchReceiver::Entry => {
                // The caller itself occupies a slot of the table and passes its
                // incoming first argument unchanged as the dispatch receiver.
                // Or a known member makes one direct call forwarding that same
                // argument to the dispatching function. Do not iterate this join.
                // ICF/inheritance can share that caller. Do not mix hierarchies:
                // every known word at this slot must agree. Short or rejected
                // suffixes provide no evidence; they do not prove absence.
                let own = self.members.get(&owner).into_iter().flatten().map(|&table| (table, None));
                let forwarded = self.relays.get(&owner).filter(|r| r.len() <= MAX_RELAYS).into_iter().flatten()
                    .flat_map(|&relay| self.members[&relay.member].iter().map(move |&table| (table, Some(relay))));
                for (table, relay) in own.chain(forwarded) {
                    let run = &self.tables[&table];
                    let Some(&target) = run.words.get(index) else { continue };
                    if let Some((_, prior, _)) = pick && prior != target { return None; }
                    if !extended && index >= run.first_leaf {
                        extended = true;
                        pick = Some((table, target, run.writer));
                        from = relay;
                    } else {
                        pick.get_or_insert((table, target, run.writer));
                    }
                }
            }
        }
        let (table, target, writer) = pick.filter(|_| extended)?;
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
