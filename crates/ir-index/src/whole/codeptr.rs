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
use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::{
    Analysis, Pc,
    codeptr::{self, Context, Evaluations, Facts, Indexed, Location, Origin, Transfer},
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
) -> (BTreeMap<Address, Vec<CallEdge>>, IndirectProfile) {
    // Raw code-pointer values stored to each location, and passed per (callee, register).
    let mut stores: BTreeMap<Location, BTreeSet<u64>> = BTreeMap::new();
    let mut params: BTreeMap<(Address, RegId), BTreeSet<u64>> = BTreeMap::new();
    for item in collected.values() {
        for &(location, value) in &item.facts.stores {
            stores.entry(location).or_default().insert(value);
        }
        for &(callee, reg, value) in &item.facts.arguments {
            params.entry((callee, reg)).or_default().insert(value);
        }
    }
    // A callee storing a parameter stores what its callers pass in that register.
    for (&callee, item) in collected {
        for &(location, reg) in &item.facts.parameter_stores {
            if let Some(values) = params.get(&(callee, reg)) {
                stores.entry(location).or_default().extend(values);
            }
        }
    }
    // Stores by access size and byte order: single cells by address, patterns by stride.
    type Stored<'s> = &'s BTreeSet<u64>;
    type Patterns<'s> = Vec<(&'s Location, Stored<'s>)>;
    let mut cells: BTreeMap<(u8, bool), BTreeMap<u64, Stored<'_>>> = BTreeMap::new();
    let mut patterns: BTreeMap<(u8, bool, u64), Patterns<'_>> = BTreeMap::new();
    for (location, values) in &stores {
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
                values.extend(found);
            }
        }
        Some(values)
    };
    let decode = |transfer: Option<Transfer>, value: u64| -> Option<Address> {
        let target = match transfer? {
            Transfer::Trampoline(at) => trampolines.target(at, value)?,
            Transfer::Context(context) => Address { context, pc: value },
        };
        entry(target).then_some(target)
    };
    let mut profile = IndirectProfile::default();
    let (mut tables, mut locations) = (BTreeSet::new(), BTreeSet::new());
    let mut edges: BTreeMap<Address, Vec<CallEdge>> = BTreeMap::new();
    for (&function, item) in collected {
        let mut written = 0;
        for site in &item.facts.sites {
            profile.sites += 1;
            let (kind, location, targets): (&str, Option<Location>, BTreeSet<Address>) = match &site.origin {
                Some(Origin::Constant(target)) => {
                    profile.constant += 1;
                    ("indirect:constant", None, BTreeSet::from([*target]))
                }
                Some(Origin::Table { location, targets, exhaustive }) => {
                    tables.insert(*location);
                    if *exhaustive { profile.table += 1 } else { profile.table_run += 1 }
                    (if *exhaustive { "indirect:table" } else { "indirect:table_run" }, Some(*location), targets.iter().copied().collect())
                }
                Some(Origin::Field(location)) => {
                    profile.field += 1;
                    locations.insert(*location);
                    let Some(values) = stored(location) else {
                        profile.join_limited += 1;
                        continue;
                    };
                    let targets: BTreeSet<_> = values.into_iter().filter_map(|value| decode(site.transfer, value)).collect();
                    profile.uncorroborated += usize::from(targets.is_empty());
                    ("indirect:field", Some(*location), targets)
                }
                Some(Origin::Parameter(reg)) => {
                    profile.parameter += 1;
                    let targets: BTreeSet<_> = params.get(&(function, *reg)).into_iter().flatten()
                        .filter_map(|&value| decode(site.transfer, value)).collect();
                    profile.uncorroborated += usize::from(targets.is_empty());
                    ("indirect:param", None, targets)
                }
                None => {
                    profile.unclassified += 1;
                    continue;
                }
            };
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
            edges.entry(function).or_default().extend(targets.into_iter().map(|target| CallEdge {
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
    (edges, profile)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::codeptr::IndirectSite;
    use ir_core::ast::ContextId;

    /// Review regression: a function's indirect edges are bounded, and a complete
    /// table set is published whole or not at all.
    #[test]
    fn indirect_edges_per_function_are_bounded_by_whole_sites() {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let targets: Vec<Address> = (0..1024).map(|k| at(0x1_0000 + 4 * k)).collect();
        let location = Location { base: 0x0800_0000, stride: 4, count: Some(1024), bytes: 4, big_endian: false };
        let sites = (0..5).map(|n| IndirectSite {
            block: BlockId(n),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Table { location, targets: targets.clone(), exhaustive: true }),
        }).collect();
        let sources = (0..5).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, ..Facts::default() }, sources })]);
        let (edges, profile) = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert_eq!((profile.edges, profile.truncated), (4 * 1024, 1));
        let sources: BTreeSet<Pc> = edges[&at(0x100)].iter().map(|e| e.source).collect();
        assert_eq!(sources.len(), 4, "the fifth site gets no edge rather than a subset");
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
        }).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new() })]);
        let (_, profile) = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert!(profile.join_limited > 0 && profile.join_limited < 3000, "{profile:?}");
    }
}
