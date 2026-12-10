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
    families: Vec<BTreeSet<u64>>,
    entry: BTreeMap<Address, u64>,
}

struct Hierarchy {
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
    Some(Hierarchy { primary, bases })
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

impl Scopes {
    pub(super) fn recover(
        loader: Option<LeafVtables<'_>>, image: Option<&ReadOnlyImage<'_>>,
        collected: &BTreeMap<Address, Collected>, tables: impl Iterator<Item = u64> + Clone,
        is_start: &dyn Fn(u64) -> bool, entry: &dyn Fn(Address) -> bool,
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
        let contexts: BTreeSet<_> = owners.keys().map(|owner| owner.context).collect();
        for table in tables {
            let mut prefix = true;
            let mut fat = false;
            let mut initial = [0; 3];
            for i in 0..MAX_DISPATCH_WORDS {
                let Some(slot) = table.checked_add(i * 8) else { break };
                if i != 0 && is_start(slot) { break; }
                let Some(left) = budget.checked_sub(1) else { return Self::default() };
                budget = left;
                let Some(raw) = integer(image, slot, Width::B64) else { break };
                let member = if raw == 0 { None } else { (loader.word)(slot) };
                let code = member.is_some() || raw != 0 && contexts.iter().any(|&context| entry(Address { context, pc: raw }));
                prefix &= raw == 0 || code;
                if i < 3 {
                    initial[i as usize] = raw;
                } else if i == 3 {
                    // Also admit the metadata-headed prefix accepted by the
                    // slot join. Extra observations only widen the scope.
                    let [drop, size, align] = initial;
                    fat = (drop == 0 || (loader.word)(table).is_some()
                        || contexts.iter().any(|&context| entry(Address { context, pc: drop })))
                        && size < 1 << 63 && align <= 1 << 63
                        && align.is_power_of_two() && size.is_multiple_of(align);
                }
                fat &= code;
                if !prefix && !fat && (i == 0 || i >= 3) { break; }
                if let Some(matches) = member.and_then(|m| owners.get_mut(&m)) {
                    if matches.last() != Some(&table) { matches.push(table); }
                } else if raw != 0 {
                    for &context in &contexts {
                        if let Some(matches) = owners.get_mut(&Address { context, pc: raw })
                            && matches.last() != Some(&table)
                        {
                            matches.push(table);
                        }
                    }
                }
                if i + 1 == MAX_DISPATCH_WORDS { return Self::default(); }
            }
        }
        let mut families = BTreeMap::new();
        for (owner, matches) in owners {
            if let Some(common) = out.common_bases(&matches) {
                let next = families.len() as u64;
                let family = *families.entry(common).or_insert(next);
                out.entry.insert(owner, family);
            }
        }
        out.families.resize_with(families.len(), BTreeSet::new);
        for (bases, id) in families {
            out.families[id as usize] = bases;
        }
        out
    }

    fn common_bases(&self, tables: &[u64]) -> Option<BTreeSet<u64>> {
        let first = self.tables.get(tables.first()?)?;
        if !first.primary { return None; }
        let mut common = first.bases.clone();
        for table in &tables[1..] {
            let next = self.tables.get(table)?;
            if !next.primary { return None; }
            common.retain(|base| next.bases.contains(base));
            if common.is_empty() { return None; }
        }
        Some(common)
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

    pub(super) fn family(&self, id: u64) -> &BTreeSet<u64> {
        &self.families[id as usize]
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
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receiver_scope_preserves_sibling_overrides_and_unknown_tables() {
        // Base has no stored vtable. Derived1 inherits Base::M, and Derived2
        // overrides M and calls Base::M with its own receiver.
        let tags = |bases| Hierarchy { primary: true, bases };
        let scopes = Scopes { tables: BTreeMap::from([
            (100, tags(BTreeSet::from([1, 2, 5]))),
            (200, tags(BTreeSet::from([1, 3]))),
            (300, tags(BTreeSet::from([4]))),
        ]), ..Scopes::default() };
        let index = scopes.index([100, 200, 300, 400].into_iter());
        let common = scopes.common_bases(&[100]).expect("inherited member");
        let mut candidates = BTreeSet::new();
        assert_eq!(index.candidates(&common, &mut 0, 20, &mut candidates), Some(()));
        assert_eq!(candidates, BTreeSet::from([100, 200, 400]));
        assert_eq!(scopes.common_bases(&[100, 200]), Some(BTreeSet::from([1])));
        for tables in [&[][..], &[100, 300], &[100, 400]] {
            assert_eq!(scopes.common_bases(tables), None);
        }
    }

    #[test]
    fn receiver_postings_bound_work_across_distinct_families() {
        let scopes = Scopes { tables: (1..=4096).map(|id| (id, Hierarchy {
            primary: true, bases: BTreeSet::from([id]),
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
        for (off, value) in [(0x10, 1), (0x1c, 0x60), (0x20, 0x30), (0x24, 0x10),
            (0x38, 1), (0x3c, 0x40), (0x40, 0x50), (0x50, 0x60), (0x78, 0x1010), (0x88, 0x4000)] {
            put(off, value);
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let loader = LeafVtables { word: &|slot| (slot == table + 8).then_some(owner), leaf_end: &|_| None };
        let scopes = Scopes::recover(Some(loader), Some(&image), &collected, [table].into_iter(),
            &|slot| slot == table, &|address| address == owner);
        assert_eq!(scopes.at(owner, &collected[&owner], block).map(|(scope, _)| scope), Some(Scope::Family(0)));
        assert_eq!(scopes.family(0), &BTreeSet::from([0x1060]));
        Ok(())
    }

    #[test]
    fn abstract_base_dispatch_retains_sibling_override() -> Result<(), String> {
        use ir_analysis::codeptr::{Evaluations, IndirectSite, Origin, Transfer};
        use ir_core::{ast::{BlockId, ContextId}, provenance::Site};
        let at = |pc| Address { context: ContextId(0), pc };
        let block = BlockId(0);
        let owner = at(0x4000);
        // Only Derived1, Derived2, and Other have stored vtables. Derived2
        // invokes Base::M directly, so its slot for M names its own override.
        let table = |rva| 0x1000 + rva + 0x80;
        let layouts = [(0u64, 0x500, 0x520, owner.pc, 0x4010),
            (0x100, 0x510, 0x520, 0x4020, 0x4030), (0x200, 0x530, 0x530, 0x4040, 0x4050)];
        let mut bytes = [0; 0x300];
        for (rva, class, base, method, slot) in layouts {
            let mut put = |off: usize, value: u32| {
                let i = rva as usize + off;
                bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
            };
            let r = rva as u32;
            let has_base = u32::from(class != base);
            for (off, value) in [(0x10, 1), (0x1c, class), (0x20, r + 0x30), (0x24, r + 0x10),
                (0x38, 1 + has_base), (0x3c, r + 0x40), (0x40, r + 0x50), (0x44, r + 0x58),
                (0x50, class), (0x54, has_base), (0x58, base), (0x78, 0x1010 + r),
                (0x80, method as u32), (0x88, slot as u32)] {
                put(off, value);
            }
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let site = IndirectSite { block, transfer: Some(Transfer::Context(owner.context)), extension: None,
            conditions: Default::default(), origin: Some(Origin::Slot {
                offset: 8, access, vptr: None, linked_table: None,
            }) };
        let facts = ir_analysis::codeptr::Facts {
            sites: vec![site], dispatch_receivers: vec![(block, DispatchReceiver::Entry, Default::default())],
            table_stores: layouts.into_iter().enumerate().map(|(i, (rva, ..))| {
                (Site::Inst(block, i), table(rva))
            }).collect(), ..Default::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, sources: BTreeMap::from([(block, owner.into())]), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        })]);
        let entry = |address: Address| (0x4000..=0x4050).contains(&address.pc);
        let word = |slot| integer(&image, slot, Width::B64).map(at).filter(|&address| entry(address));
        let loader = LeafVtables { word: &word, leaf_end: &|_| None };
        let joined = super::super::join(&collected, &Evaluations::new(&BTreeMap::new(), 0),
            &entry, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader));
        let row = &joined.records[&owner][0];
        assert_eq!(row.reason.as_deref(), Some("receiver_scoped_readonly_dispatch_slot"));
        assert_eq!(row.targets, [at(0x4010).into(), at(0x4030).into()]);
        Ok(())
    }
}
