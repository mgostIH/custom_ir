//! Indirect-call evidence in the index: each function's code-pointer facts
//! ([`ir_analysis::codeptr`]), joined across the image into call edges.
//!
//! Edge kinds, never counted as proved direct calls:
//! - `indirect:constant`: the value analysis proves the target constant.
//! - `indirect:table`: a read-only table whose every word the proved address bounds
//!   select decodes to a known entry; the edges are the complete target set of the site.
//! - `indirect:table_run`: known entries among read-only table words the access may
//!   read, without such a proof: corroborated targets, not a complete set.
//! - `indirect:field`: code pointers stored (as constants, or by a callee storing a
//!   parameter its callers pass code pointers in) to a writable cell the target may be
//!   loaded from, at the same access size: corroborated, not complete.
//! - `indirect:param`: code pointers the function's known callers pass in the register
//!   the target comes from: corroborated, not complete (callers may be unknown).
//!
//! Stored and passed values are decoded by the consuming site's own transfer. A
//! function keeps at most [`MAX_FUNCTION_EDGES`] indirect edges: a site whose edges
//! would exceed it gets none (an exhaustive set is published whole or not at all).
use std::{collections::{BTreeMap, BTreeSet}, rc::Rc};

use ir_analysis::{
    Analysis, Pc,
    codeptr::{self, Context, Evaluations, Extension, Facts, IndirectSite, Indexed, Location, Origin, Transfer},
    stride::AddressArithmetic,
};
use ir_core::{
    ast::{BlockId, Function, RegId},
    provenance::{Address, Provenance, Site},
};

use crate::CallEdge;

/// Indirect edges one function record carries at most.
pub const MAX_FUNCTION_EDGES: usize = 4096;

/// Distinct trampoline exit evaluations of one run, at most (see [`Evaluations`]).
pub const MAX_TRAMPOLINE_EVALUATIONS: usize = 1 << 17;

/// Store-location comparisons of one run's field join, at most: past them, field sites
/// get no corroboration (counted as `join_limited`).
pub const MAX_FIELD_COMPARISONS: usize = 1 << 22;

/// One function's facts and the source PC of each indirect site.
pub(super) struct Collected {
    pub facts: Facts,
    pub sources: BTreeMap<BlockId, Pc>,
}

/// The image-wide inputs of every function's collection.
pub(super) struct Shared<'a, 'i> {
    pub abi: &'a arch_common::Abi<'a>,
    pub image: Option<&'a ir_passes::ReadOnlyImage<'i>>,
    pub entry: &'a dyn Fn(Address) -> bool,
    /// Whether a known entry starts at a PC in any execution context.
    pub entry_pc: &'a dyn Fn(u64) -> bool,
    pub trampolines: &'a Evaluations<'a>,
}

pub(super) fn collect(
    entry: Address,
    f: &Function,
    analysis: &Analysis,
    sources: &BTreeMap<Address, Provenance>,
    shared: &Shared<'_, '_>,
) -> Collected {
    let indexed = |site: Site| {
        let access = analysis.strided.get(&(entry, site))?;
        let constant = access.constant_base?;
        // Descending tables are not enumerated (their cells run below the base).
        (matches!(access.arithmetic, AddressArithmetic::Native) && access.stride > 0).then(|| Indexed {
            base: constant.wrapping_add(access.offset as u64),
            stride: access.stride.unsigned_abs(),
            bounds: access.count_bound,
        })
    };
    let constant = |site: Site| analysis.constant_accesses.get(&(entry, site)).map(|a| a.address);
    let cx = Context {
        abi: shared.abi,
        image: shared.image,
        entry: shared.entry,
        entry_pc: shared.entry_pc,
        trampolines: shared.trampolines,
        indexed: &indexed,
        constant: &constant,
    };
    let facts = codeptr::collect(f, &analysis.ranges[&entry], &cx);
    // The transfer's first machine address: a Thumb `bl` is a bundle of two halfwords,
    // which `record`'s single-instruction witness rule would reject.
    let first = |block: BlockId| -> Option<Pc> {
        let bundle = sources.get(&entry)?.get(&Site::Term(block))?;
        bundle.first().map(|inst| inst.address.into())
    };
    let sources = facts.sites.iter().filter_map(|site| Some((site.block, first(site.block)?))).collect();
    Collected { facts, sources }
}

/// Indirect-site counts for the run profile.
#[derive(Clone, Debug, Default, serde::Serialize)]
pub struct IndirectProfile {
    /// Indirect call sites (computed `call` targets and register-trampoline calls).
    pub sites: usize,
    /// Sites by origin: exhaustive (constant, bounded table), corroborated (table
    /// run, field, parameter), and unclassified.
    pub constant: usize,
    pub table: usize,
    pub table_run: usize,
    pub field: usize,
    pub parameter: usize,
    pub unclassified: usize,
    /// Corroborated sites that found no code pointer to corroborate.
    pub uncorroborated: usize,
    /// Distinct read-only tables and writable locations the sites load from.
    pub tables: usize,
    pub fields: usize,
    /// Indirect edges written, sites without a single source PC (no edge), and sites
    /// left without edges by the per-function edge limit.
    pub edges: usize,
    pub unsourced: usize,
    pub truncated: usize,
    /// Field sites left uncorroborated by the join's comparison budget.
    pub join_limited: usize,
    /// Distinct trampoline exit evaluations, and decodings refused past their budget.
    pub evaluations: usize,
    pub evaluations_refused: usize,
}

/// The `indirect:*` edges of every function, and the profile counts.
pub(super) fn join(
    collected: &BTreeMap<Address, Collected>,
    trampolines: &Evaluations<'_>,
    entry: &dyn Fn(Address) -> bool,
) -> Joined {
    // Raw code-pointer values stored to each location, and passed per (callee, register).
    let mut direct: BTreeMap<Location, BTreeSet<u64>> = BTreeMap::new();
    let mut params: BTreeMap<(Address, RegId), BTreeSet<u64>> = BTreeMap::new();
    for item in collected.values() {
        for &(location, value) in &item.facts.stores {
            direct.entry(location).or_default().insert(value);
        }
        for &(callee, reg, value) in &item.facts.arguments {
            params.entry((callee, reg)).or_default().insert(value);
        }
    }
    // The value sets stored to each location: its direct stores, and what callers pass
    // in a register the callee stores there (shared, not copied).
    let mut stores: BTreeMap<Location, Vec<&BTreeSet<u64>>> = BTreeMap::new();
    for (location, values) in &direct {
        stores.entry(*location).or_default().push(values);
    }
    for (&callee, item) in collected {
        for &(location, reg) in &item.facts.parameter_stores {
            if let Some(values) = params.get(&(callee, reg)) {
                stores.entry(location).or_default().push(values);
            }
        }
    }
    // Stores by access size and byte order: single cells by address, patterns by stride.
    type Stored<'s> = &'s [&'s BTreeSet<u64>];
    type Patterns<'s> = Vec<(&'s Location, Stored<'s>)>;
    let mut cells: BTreeMap<(u8, bool), BTreeMap<u64, Stored<'_>>> = BTreeMap::new();
    let mut patterns: BTreeMap<(u8, bool, u64), Patterns<'_>> = BTreeMap::new();
    for (location, values) in &stores {
        let values = values.as_slice();
        let key = (location.bytes, location.big_endian);
        if location.stride == 0 {
            cells.entry(key).or_default().insert(location.base, values);
        } else {
            patterns.entry((key.0, key.1, location.stride)).or_default().push((location, values));
        }
    }
    let mut comparisons = 0usize;
    // Raw values stored to cells a load from `location` may read; `None` past the budget.
    let mut stored = |location: &Location| -> Option<BTreeSet<u64>> {
        let (bytes, order) = (location.bytes, location.big_endian);
        let empty = BTreeMap::new();
        let near = cells.get(&(bytes, order)).unwrap_or(&empty).range(location.base..=location.last())
            .map(|(&base, &values)| (Location::cell(base, bytes, order), values));
        let strides = if location.stride == 0 { (0, u64::MAX) } else { (location.stride, location.stride) };
        let indexed = patterns.range((bytes, order, strides.0)..=(bytes, order, strides.1))
            .flat_map(|(_, list)| list.iter().map(|&(l, values)| (*l, values)));
        let mut values = BTreeSet::new();
        for (candidate, found) in near.chain(indexed) {
            comparisons += 1;
            if comparisons > MAX_FIELD_COMPARISONS {
                return None;
            }
            if location.may_load(&candidate) {
                // Copying (and later decoding) each value is work too.
                for set in found {
                    comparisons = comparisons.saturating_add(set.len());
                    if comparisons > MAX_FIELD_COMPARISONS {
                        return None;
                    }
                    values.extend(set.iter().copied());
                }
            }
        }
        Some(values)
    };
    let decode = |site: &IndirectSite, value: u64| -> Option<Address> {
        let value = match site.extension {
            Some(extension) => extension.apply(value)?,
            None => value,
        };
        let target = match site.transfer? {
            Transfer::Trampoline(at) => trampolines.target(at, value)?,
            Transfer::Context(context) => Address { context, pc: value },
        };
        entry(target).then_some(target)
    };
    let mut profile = IndirectProfile::default();
    let (mut tables, mut locations) = (BTreeSet::new(), BTreeSet::new());
    let (mut edges, mut targets_seen): (BTreeMap<Address, Vec<CallEdge>>, BTreeSet<Address>) = Default::default();
    // Decoded parameter targets per (callee, register, transfer, extension): sites
    // sharing them decode once, and the decoded values count against one join-wide budget.
    type Decoding = (Address, RegId, Option<Transfer>, Option<Extension>);
    let mut decoded: BTreeMap<Decoding, Rc<BTreeSet<Address>>> = BTreeMap::new();
    let mut parameter_values = 0usize;
    for (&function, item) in collected {
        let mut written = 0;
        for site in &item.facts.sites {
            profile.sites += 1;
            let (kind, location, targets): (&str, Option<Location>, Rc<BTreeSet<Address>>) = match &site.origin {
                Some(Origin::Constant(target)) => {
                    profile.constant += 1;
                    targets_seen.insert(*target);
                    ("indirect:constant", None, Rc::new(BTreeSet::from([*target])))
                }
                Some(Origin::Table { location, targets, exhaustive }) => {
                    tables.insert(*location);
                    if *exhaustive { profile.table += 1 } else { profile.table_run += 1 }
                    targets_seen.extend(targets.iter().copied());
                    (if *exhaustive { "indirect:table" } else { "indirect:table_run" }, Some(*location), Rc::new(targets.iter().copied().collect()))
                }
                Some(Origin::Field(location)) => {
                    profile.field += 1;
                    locations.insert(*location);
                    let Some(values) = stored(location) else {
                        profile.join_limited += 1;
                        continue;
                    };
                    let targets: BTreeSet<_> = values.into_iter().filter_map(|value| decode(site, value)).collect();
                    profile.uncorroborated += usize::from(targets.is_empty());
                    targets_seen.extend(targets.iter().copied());
                    ("indirect:field", Some(*location), Rc::new(targets))
                }
                Some(Origin::Parameter(reg)) => {
                    profile.parameter += 1;
                    let key = (function, *reg, site.transfer, site.extension);
                    let targets = if let Some(targets) = decoded.get(&key) {
                        Rc::clone(targets)
                    } else {
                        let values = params.get(&(function, *reg));
                        parameter_values = parameter_values.saturating_add(values.map_or(0, BTreeSet::len));
                        if parameter_values > MAX_FIELD_COMPARISONS {
                            profile.join_limited += 1;
                            continue;
                        }
                        let targets: BTreeSet<_> = values.into_iter().flatten().filter_map(|&value| decode(site, value)).collect();
                        targets_seen.extend(targets.iter().copied());
                        Rc::clone(decoded.entry(key).or_insert(Rc::new(targets)))
                    };
                    profile.uncorroborated += usize::from(targets.is_empty());
                    ("indirect:param", None, targets)
                }
                None => {
                    profile.unclassified += 1;
                    continue;
                }
            };
            // Every evidenced target (in `targets_seen`) has an indirect caller, also when
            // its edge is not written (no source provenance, or past the edge allowance).
            let Some(&source) = item.sources.get(&site.block) else {
                profile.unsourced += 1;
                continue;
            };
            if written + targets.len() > MAX_FUNCTION_EDGES {
                profile.truncated += 1;
                continue;
            }
            written += targets.len();
            profile.edges += targets.len();
            edges.entry(function).or_default().extend(targets.iter().map(|&target| CallEdge {
                target: target.into(),
                kind: kind.into(),
                source,
                reads: None,
                location: location.map(|l| l.base),
            }));
        }
    }
    profile.tables = tables.len();
    profile.fields = locations.len();
    (profile.evaluations, profile.evaluations_refused) = trampolines.counts();
    Joined { edges, targets: targets_seen, profile }
}

/// The joined indirect-call evidence.
pub(super) struct Joined {
    /// Written edges by caller, at most `MAX_FUNCTION_EDGES` each.
    pub edges: BTreeMap<Address, Vec<CallEdge>>,
    /// Every evidenced target, including those of unwritten edges.
    pub targets: BTreeSet<Address>,
    pub profile: IndirectProfile,
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::ContextId;

    /// Review regression: a function's indirect edges are bounded, and a complete
    /// table set is published whole or not at all; every evidenced target is still
    /// reported (it has an indirect caller), also past the allowance.
    #[test]
    fn indirect_edges_per_function_are_bounded_by_whole_sites() {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let targets: Vec<Address> = (0..1024).map(|k| at(0x1_0000 + 4 * k)).collect();
        let location = Location { base: 0x0800_0000, stride: 4, count: Some(1024), bytes: 4, big_endian: false };
        let mut sites: Vec<IndirectSite> = (0..5).map(|n| IndirectSite {
            block: BlockId(n),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Table { location, targets: targets.clone(), exhaustive: true }),
            extension: None,
        }).collect();
        let late = at(0x9000);
        sites.push(IndirectSite { block: BlockId(5), transfer: Some(Transfer::Context(ContextId(0))), origin: Some(Origin::Constant(late)), extension: None });
        let sources = (0..6).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, ..Facts::default() }, sources })]);
        let Joined { edges, targets: seen, profile } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert_eq!((profile.edges, profile.truncated), (4 * 1024, 2));
        let sources: BTreeSet<Pc> = edges[&at(0x100)].iter().map(|e| e.source).collect();
        assert_eq!(sources.len(), 4, "the fifth site gets no edge rather than a subset");
        assert!(seen.contains(&late) && !edges[&at(0x100)].iter().any(|e| Address::from(e.target) == late));
    }

    /// Review regression: the field join's store comparisons are bounded independently
    /// of edges and veneer evaluations.
    #[test]
    fn field_join_comparisons_are_bounded() {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let pattern = |n: u64| Location { base: 0x0200_0000 + 0x1_0000 * n, stride: 8, count: Some(4), bytes: 4, big_endian: false };
        let stores = (0..2048).map(|n| (pattern(n), 0x100)).collect();
        let sites = (0..3000).map(|n| IndirectSite {
            block: BlockId(n),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Field(Location::cell(0x0300_0000 + 4 * u64::from(n), 4, false))),
            extension: None,
        }).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new() })]);
        let Joined { profile, .. } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert!(profile.join_limited > 0 && profile.join_limited < 3000, "{profile:?}");
    }

    /// ADD4: a stored O32 word (`0x80001000`) loaded by `lw` decodes sign-extended to
    /// the entry at `0xffffffff80001000`, and the edge names the cell it was loaded
    /// from; through `lwu` (zero extension) the same word names no entry.
    #[test]
    fn field_values_decode_through_the_sites_extension() {
        use ir_core::ast::Width;
        let mips = |pc: u64| Address { context: ContextId(0), pc };
        let entry = mips(0xffff_ffff_8000_1000);
        let cell = Location::cell(0xffff_ffff_8030_0010, 4, true);
        let site = |signed| IndirectSite {
            block: BlockId(0),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Field(cell)),
            extension: Some(Extension { signed, from: Width::B32, to: Width::B64 }),
        };
        let caller = mips(0xffff_ffff_8000_0400);
        let join_with = |signed| {
            let facts = Facts { sites: vec![site(signed)], stores: vec![(cell, 0x8000_1000)], ..Facts::default() };
            let sources = BTreeMap::from([(BlockId(0), Pc::from(mips(0xffff_ffff_8000_0414)))]);
            let collected = BTreeMap::from([(caller, Collected { facts, sources })]);
            join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == entry)
        };
        let signed = join_with(true);
        let [edge] = signed.edges[&caller].as_slice() else { panic!("one edge: {:?}", signed.edges) };
        assert_eq!((Address::from(edge.target), edge.kind.as_str(), edge.location), (entry, "indirect:field", Some(cell.base)));
        let unsigned = join_with(false);
        assert!(unsigned.edges.get(&caller).is_none_or(Vec::is_empty) && unsigned.profile.uncorroborated == 1);
    }
}
