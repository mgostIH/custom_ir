//! Receiver scopes for image-local C++ dispatch. Observed method membership
//! only anchors an entry receiver; a complete-object RTTI hierarchy decides
//! whether another table is demonstrably outside that scope.
use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::codeptr::{Conditions, DispatchReceiver};
use ir_core::{ast::{Access, Endian, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;

use super::{Collected, MAX_DISPATCH_WORDS, leaf::LeafVtables};

const MAX_HIERARCHY: u32 = 256;
const MAX_MEMBERSHIP_READS: usize = 1 << 20;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Scope {
    Store(u64),
    Family(u64),
}

#[derive(Default)]
pub(super) struct Scopes {
    tables: BTreeMap<u64, Hierarchy>,
    entry: BTreeMap<Address, u64>,
}

struct Hierarchy {
    class: u64,
    primary: bool,
    bases: BTreeSet<u64>,
}

fn integer(image: &ReadOnlyImage<'_>, at: u64, width: Width) -> Option<u64> {
    image.read(at, Access { width, endian: Endian::Little, align: width.bits() / 8 }).map(|bits| bits.low_u64())
}

// MSVC x64 revision-1 complete-object locator. Its self RVA provides the
// image base even after relocation; no type names or symbol exports are needed.
fn hierarchy(image: &ReadOnlyImage<'_>, table: u64) -> Option<Hierarchy> {
    let locator = integer(image, table.checked_sub(8)?, Width::B64)?;
    let word = |at: u64, off: u64| u32::try_from(integer(image, at.checked_add(off)?, Width::B32)?).ok();
    if word(locator, 0)? != 1 || word(locator, 8)? != 0 { return None; }
    let primary = word(locator, 4)? == 0;
    let base = locator.checked_sub(u64::from(word(locator, 20)?))?;
    if !base.is_multiple_of(4096) { return None; }
    let rva = |at, off| base.checked_add(u64::from(word(at, off)?));
    let class = rva(locator, 12)?;
    let desc = rva(locator, 16)?;
    if word(desc, 0)? != 0 { return None; }
    let count = word(desc, 8)?;
    if !(1..=MAX_HIERARCHY).contains(&count) { return None; }
    let array = rva(desc, 12)?;
    let mut bases = BTreeSet::new();
    for i in 0..count {
        let entry = rva(array, u64::from(i) * 4)?;
        let member = rva(entry, 0)?;
        let descendants = word(entry, 4)?;
        if descendants >= count - i || i == 0 && (member != class || descendants != count - 1) {
            return None;
        }
        bases.insert(member);
    }
    Some(Hierarchy { class, primary, bases })
}

impl Scopes {
    pub(super) fn recover(
        loader: Option<LeafVtables<'_>>, image: Option<&ReadOnlyImage<'_>>,
        collected: &BTreeMap<Address, Collected>, tables: impl Iterator<Item = u64> + Clone,
    ) -> Self {
        let (Some(loader), Some(image)) = (loader, image) else { return Self::default() };
        let mut out = Self {
            tables: tables.clone().filter_map(|base| Some((base, hierarchy(image, base)?))).collect(),
            ..Self::default()
        };
        let mut owners: BTreeMap<_, Vec<_>> = collected.iter().filter(|(_, item)| {
            item.facts.dispatch_receivers.iter().any(|&(_, receiver, _)| matches!(receiver, DispatchReceiver::Entry | DispatchReceiver::EntryShape))
        }).map(|(&owner, _)| (owner, Vec::new())).collect();
        let mut budget = MAX_MEMBERSHIP_READS;
        // Scan unknown tables too: a competing membership without valid RTTI
        // makes the receiver ambiguous, not evidence for the known hierarchy.
        for table in tables {
            for i in 0..=MAX_DISPATCH_WORDS {
                let Some(slot) = table.checked_add(i * 8) else { break };
                if i != 0 && out.tables.contains_key(&slot) { break; }
                let Some(left) = budget.checked_sub(1) else { return Self::default() };
                budget = left;
                let Some(member) = (loader.word)(slot) else { break };
                if i == MAX_DISPATCH_WORDS { return Self::default(); }
                if let Some(matches) = owners.get_mut(&member) {
                    matches.push(table);
                }
            }
        }
        for (owner, matches) in owners {
            if let Some(class) = out.anchor(&matches) {
                out.entry.insert(owner, class);
            }
        }
        out
    }

    fn anchor(&self, tables: &[u64]) -> Option<u64> {
        let mut scope = self.tables.get(tables.first()?)?;
        if !scope.primary { return None; }
        for table in &tables[1..] {
            let next = self.tables.get(table)?;
            if !next.primary { return None; }
            if !next.bases.contains(&scope.class) {
                if !scope.bases.contains(&next.class) { return None; }
                scope = next;
            }
        }
        tables.iter().all(|table| self.tables[table].bases.contains(&scope.class)).then_some(scope.class)
    }

    pub(super) fn at(&self, owner: Address, item: &Collected, block: ir_core::ast::BlockId) -> Option<(Scope, Conditions)> {
        let index = item.facts.dispatch_receivers.binary_search_by_key(&block, |&(at, ..)| at).ok()?;
        let (_, receiver, conditions) = item.facts.dispatch_receivers[index];
        let scope = match receiver {
            DispatchReceiver::Entry | DispatchReceiver::EntryShape => self.entry.get(&owner).copied().map(Scope::Family),
            DispatchReceiver::Store(site) => item.facts.table_stores.iter().find_map(|&(at, table)| (at == site).then_some(Scope::Store(table))),
        }?;
        Some((scope, conditions))
    }

    pub(super) fn allows(&self, scope: Scope, table: u64) -> bool {
        match scope {
            Scope::Store(base) => table == base,
            Scope::Family(class) => self.tables.get(&table).is_none_or(|types| types.bases.contains(&class)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receiver_scope_preserves_derived_and_unknown_tables() {
        let tags = |class, bases| Hierarchy { class, primary: true, bases };
        let scopes = Scopes { tables: BTreeMap::from([
            (100, tags(1, BTreeSet::from([1]))),
            (200, tags(2, BTreeSet::from([1, 2]))),
            (300, tags(3, BTreeSet::from([3]))),
        ]), ..Scopes::default() };
        for tables in [&[100, 200][..], &[200, 100]] {
            assert_eq!(scopes.anchor(tables), Some(1));
            let candidates: Vec<_> = [100, 200, 300, 400].into_iter()
                .filter(|&t| scopes.allows(Scope::Family(1), t)).collect();
            assert_eq!(candidates, [100, 200, 400]);
        }
        for tables in [&[][..], &[100, 300], &[100, 400]] {
            assert_eq!(scopes.anchor(tables), None);
        }
        assert!(scopes.allows(Scope::Store(300), 300));
        assert!(!scopes.allows(Scope::Store(300), 200));
    }
}
