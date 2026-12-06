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
//! Stored and passed values are decoded by the consuming site's own transfer.
//! Each function has a shared site-target allowance; a set is retained whole
//! or not at all. Legacy `indirect:*` edges also require source provenance.
use std::{collections::{BTreeMap, BTreeSet}, rc::Rc};

use ir_analysis::{
    Analysis, Pc,
    codeptr::{self, Context, Evaluations, Extension, Facts, IndirectSite, Indexed, Location, Origin, Transfer},
    discover::{Discovery, EdgeEvidence, ObservedTargetKind},
    stride::AddressArithmetic,
};
use ir_core::{
    ast::{BlockId, Function, RegId, Term},
    provenance::{Address, Provenance, Site},
};

use crate::{CallEdge, Completeness, EdgeKind, IndirectRecord, SiteKind, SiteOrigin};

/// Total retained site targets in one function, including targets with no source PC.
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
    pub discovery: Discovered,
}

struct DiscoveredJump {
    block: Option<BlockId>,
    residual: Option<BlockId>,
    source: Option<Pc>,
    constant: bool,
    closed: bool,
    targets: BTreeSet<Address>,
}

#[derive(Default)]
pub(super) struct Discovered {
    jumps: Vec<DiscoveredJump>,
    folded_calls: Vec<(BlockId, Address)>,
    // The value records whether the target belongs to discovery's exhaustive projection.
    calls: BTreeMap<BlockId, BTreeMap<Address, bool>>,
}

impl Discovered {
    pub(super) fn new(owner: Address, found: &Discovery, function: &Function) -> Self {
        let mut jumps: Vec<_> = found.indirect_jumps(owner).iter().map(|jump| DiscoveredJump {
            block: jump.block,
            residual: jump.residual,
            source: jump.source.map(Pc::from),
            constant: jump.constant,
            closed: jump.exhaustive_targets.is_some(),
            targets: jump.exhaustive_targets.clone().unwrap_or_default(),
        }).collect();
        let jump_origins: BTreeMap<_, _> = found.indirect_jumps(owner).iter().enumerate()
            .map(|(index, jump)| ((jump.window, jump.site), index)).collect();
        let folded_calls = found.folded_computed_calls(owner).to_vec();
        let mut calls = BTreeMap::<_, BTreeMap<Address, bool>>::new();
        for edge in found.edges().iter().filter(|edge| edge.function == owner) {
            let proved = match edge.evidence {
                EdgeEvidence::RomStatic { exhaustive } => exhaustive,
                EdgeEvidence::ExternallyResolved { exhaustive } => exhaustive,
                EdgeEvidence::SatExhaustive => true,
                EdgeEvidence::Dynamic(_) => false,
                // Project hints alone are not resolution evidence. The immediate
                // callee of a direct BL also says nothing about its trampoline exit.
                EdgeEvidence::Direct | EdgeEvidence::ProjectHint { .. } | EdgeEvidence::ObservedReturn => continue,
            };
            if let Some(&index) = jump_origins.get(&(edge.window, edge.site)) {
                let jump = &mut jumps[index];
                if jump.targets.insert(edge.target) {
                    // A distinct candidate outside the closed set disagrees with that
                    // projection. Do not label their union as exhaustive.
                    jump.closed = false;
                }
            } else if let Some(Site::Term(block)) = edge.analysis_site
                && matches!(edge.evidence, EdgeEvidence::RomStatic { .. } | EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry))
                && matches!(function.blocks.get(block.0 as usize).map(|b| &b.term), Some(Term::Call { .. }))
            {
                let exhaustive = calls.entry(block).or_default().entry(edge.target).or_default();
                *exhaustive |= proved;
            }
        }
        Self { jumps, folded_calls, calls }
    }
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
    mut discovery: Discovered,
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
    discovery.folded_calls.retain(|(block, _)| analysis.ranges[&entry].reachable(*block));
    let sources = facts.sites.iter().map(|site| site.block).chain(discovery.folded_calls.iter().map(|&(block, _)| block))
        .filter_map(|block| Some((block, first(block)?))).collect();
    discovery.jumps.retain(|jump| jump.residual.is_none_or(|block| {
        analysis.ranges[&entry].reachable(block)
            && !analysis.frames[&entry].machine_returns.contains_key(&block)
    }));
    Collected { facts, sources, discovery }
}

/// Indirect-site counts for the run profile.
#[derive(Clone, Debug, Default, serde::Serialize)]
pub struct IndirectProfile {
    /// Indirect call sites (computed `call` targets and register-trampoline calls).
    pub sites: usize,
    /// Published inventory, including non-return computed jumps.
    pub closed: usize,
    pub partial: usize,
    pub open: usize,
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
    /// Legacy indirect edges written, call sites without source provenance, and
    /// sites whose targets did not fit the per-function allowance.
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
    let mut decoded: BTreeMap<Decoding, Option<Rc<BTreeSet<Address>>>> = BTreeMap::new();
    let mut parameter_values = 0usize;
    let mut records = BTreeMap::new();
    let no_targets = BTreeSet::new();
    let no_discovery = BTreeMap::new();
    for (&function, item) in collected {
        let mut written = 0;
        let rows = records.entry(function).or_insert_with(Vec::new);
        for jump in &item.discovery.jumps {
            let mut row = IndirectRecord {
                block: jump.block.map(|b| b.0), source: jump.source, kind: SiteKind::IndirectJump,
                origin: if jump.constant { SiteOrigin::Constant } else { SiteOrigin::Unclassified },
                completeness: Completeness::Open, reason: Some("residual_indirect_jump".into()),
                location: None, targets: Vec::new(),
            };
            if reserve_targets(&mut written, jump.targets.len(), &mut profile, &mut row) {
                row.targets.extend(jump.targets.iter().copied().map(Pc::from));
                if jump.closed {
                    row.completeness = Completeness::Exhaustive;
                    row.reason = None;
                } else if !row.targets.is_empty() {
                    row.completeness = Completeness::Corroborated;
                    if jump.residual.is_none() { row.reason = Some("conflicting_resolution_evidence".into()); }
                }
            }
            rows.push(row);
        }
        for &(block, target) in &item.discovery.folded_calls {
            let source = item.sources.get(&block).copied();
            profile.sites += 1;
            profile.constant += 1;
            profile.unsourced += usize::from(source.is_none());
            let mut row = IndirectRecord { block: Some(block.0), source, kind: SiteKind::ComputedCall,
                origin: SiteOrigin::Constant, completeness: Completeness::Open, location: None, targets: Vec::new(), reason: None };
            if reserve_targets(&mut written, 1, &mut profile, &mut row) {
                row.targets.push(Pc::from(target));
                row.completeness = Completeness::Exhaustive;
            }
            rows.push(row);
        }
        for site in &item.facts.sites {
            profile.sites += 1;
            let origin = match &site.origin {
                Some(Origin::Constant(_)) => SiteOrigin::Constant,
                Some(Origin::Table { exhaustive: true, .. }) => SiteOrigin::Table,
                Some(Origin::Table { exhaustive: false, .. }) => SiteOrigin::TableRun,
                Some(Origin::Field(_)) => SiteOrigin::Field, Some(Origin::Parameter(_)) => SiteOrigin::Param, None => SiteOrigin::Unclassified,
            };
            let location = match &site.origin {
                Some(Origin::Field(location) | Origin::Table { location, .. }) => Some(location.base),
                Some(Origin::Constant(_) | Origin::Parameter(_)) | None => None,
            };
            let row = rows.push_mut(IndirectRecord { block: Some(site.block.0), source: item.sources.get(&site.block).copied(),
                kind: if matches!(site.transfer, Some(Transfer::Trampoline(_))) {SiteKind::TrampolineCall} else {SiteKind::ComputedCall},
                origin, completeness: Completeness::Open, location, targets: Vec::new(), reason: None });
            let (kind, targets) = match &site.origin {
                Some(Origin::Constant(target)) => {
                    profile.constant += 1;
                    targets_seen.insert(*target);
                    (Some(EdgeKind::IndirectConstant), Some(Rc::new(BTreeSet::from([*target]))))
                }
                Some(Origin::Table { location, targets, exhaustive }) => {
                    tables.insert(*location);
                    if *exhaustive { profile.table += 1 } else { profile.table_run += 1 }
                    targets_seen.extend(targets.iter().copied());
                    (Some(if *exhaustive { EdgeKind::IndirectTable } else { EdgeKind::IndirectTableRun }),
                        Some(Rc::new(targets.iter().copied().collect())))
                }
                Some(Origin::Field(location)) => {
                    profile.field += 1;
                    locations.insert(*location);
                    if let Some(values) = stored(location) {
                        let targets: BTreeSet<_> = values.into_iter().filter_map(|value| decode(site, value)).collect();
                        profile.uncorroborated += usize::from(targets.is_empty());
                        targets_seen.extend(targets.iter().copied());
                        (Some(EdgeKind::IndirectField), Some(Rc::new(targets)))
                    } else {
                        profile.join_limited += 1;
                        row.reason = Some("join_budget_capped".into());
                        (None, None)
                    }
                }
                Some(Origin::Parameter(reg)) => {
                    profile.parameter += 1;
                    let key = (function, *reg, site.transfer, site.extension);
                    let targets = if let Some(targets) = decoded.get(&key) {
                        targets.clone()
                    } else {
                        let values = params.get(&(function, *reg));
                        parameter_values = parameter_values.saturating_add(values.map_or(0, BTreeSet::len));
                        let targets = if parameter_values > MAX_FIELD_COMPARISONS {
                            None
                        } else {
                            let targets: BTreeSet<_> = values.into_iter().flatten().filter_map(|&value| decode(site, value)).collect();
                            targets_seen.extend(targets.iter().copied());
                            Some(Rc::new(targets))
                        };
                        decoded.insert(key, targets.clone());
                        targets
                    };
                    if let Some(targets) = targets {
                        profile.uncorroborated += usize::from(targets.is_empty());
                        (Some(EdgeKind::IndirectParam), Some(targets))
                    } else {
                        profile.join_limited += 1;
                        row.reason = Some("join_budget_capped".into());
                        (None, None)
                    }
                }
                None => {
                    profile.unclassified += 1;
                    (None, None)
                }
            };
            let local = targets.as_deref().unwrap_or(&no_targets);
            let discovered = if row.kind == SiteKind::ComputedCall {
                item.discovery.calls.get(&site.block).unwrap_or(&no_discovery)
            } else {
                &no_discovery
            };
            let count = local.len() + discovered.keys().filter(|&t| !local.contains(t)).count();
            profile.unsourced += usize::from(row.source.is_none());
            if !reserve_targets(&mut written, count, &mut profile, row) { continue; }
            if count == 0 {
                row.reason.get_or_insert_with(|| match origin {
                    SiteOrigin::Field => "no_admitted_stored_code_pointers", SiteOrigin::Param => "no_admitted_argument_targets",
                    SiteOrigin::TableRun | SiteOrigin::Table => "no_admitted_table_targets",
                    SiteOrigin::Constant => "no_admitted_target",
                    SiteOrigin::Unclassified => "unclassified_origin",
                }.into());
                continue;
            }
            let local_complete = matches!(origin, SiteOrigin::Constant | SiteOrigin::Table)
                && count == local.len();
            let discovery_complete = count == discovered.len() && discovered.values().all(|&proved| proved);
            if local_complete || discovery_complete {
                row.completeness = Completeness::Exhaustive;
                row.reason = None;
            } else {
                row.completeness = Completeness::Corroborated;
                row.reason.get_or_insert_with(|| "candidates_not_exhaustive".into());
            }
            row.targets.reserve_exact(count);
            row.targets.extend(local.iter().chain(discovered.keys().filter(|&t| !local.contains(t))).copied().map(Pc::from));
            row.targets.sort_unstable();
            // Discovery edges already exist in the legacy call graph. Only add the
            // code-pointer inference's edges, and only with a real machine source.
            if let (Some(kind), Some(source)) = (kind, row.source)
                && !local.is_empty()
            {
                profile.edges += local.len();
                edges.entry(function).or_default().extend(local.iter().map(|&target| CallEdge {
                    target: target.into(), kind, source, reads: None, location,
                }));
            }
        }
        rows.sort_unstable_by_key(|r| r.block);
        for row in rows.iter() { match row.completeness {
            Completeness::Exhaustive => profile.closed += 1, Completeness::Corroborated => profile.partial += 1, Completeness::Open => profile.open += 1,
        } }
    }
    profile.tables = tables.len();
    profile.fields = locations.len();
    (profile.evaluations, profile.evaluations_refused) = trampolines.counts();
    Joined { edges, targets: targets_seen, profile, records }
}

fn reserve_targets(written: &mut usize, count: usize, profile: &mut IndirectProfile, row: &mut IndirectRecord) -> bool {
    if count > MAX_FUNCTION_EDGES - *written {
        profile.truncated += 1;
        row.reason = Some("target_budget_capped".into());
        return false;
    }
    *written += count;
    true
}

/// The joined indirect-call evidence.
pub(super) struct Joined {
    /// Written edges by caller, at most `MAX_FUNCTION_EDGES` each.
    pub edges: BTreeMap<Address, Vec<CallEdge>>,
    /// Every evidenced target, including those of unwritten edges.
    pub targets: BTreeSet<Address>,
    pub records: BTreeMap<Address, Vec<IndirectRecord>>,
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
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, ..Facts::default() }, sources, discovery: Discovered::default() })]);
        let Joined { edges, targets: seen, profile, records } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert_eq!(records[&at(0x100)][4].reason.as_deref(), Some("target_budget_capped"));
        assert_eq!((profile.closed, profile.partial, profile.open), (4,0,2));
        assert_eq!((profile.edges, profile.truncated), (4 * 1024, 2));
        let sources: BTreeSet<Pc> = edges[&at(0x100)].iter().map(|e| e.source).collect();
        assert_eq!(sources.len(), 4, "the fifth site gets no edge rather than a subset");
        assert!(seen.contains(&late) && !edges[&at(0x100)].iter().any(|e| Address::from(e.target) == late));
    }

    #[test]
    fn site_inventory_keeps_bounded_constant_targets_without_source() {
        let at = |pc| Address { context: ContextId(0), pc };
        let site = |n: u32| IndirectSite {
            block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Constant(at(0x10_000 + 4 * u64::from(n)))), extension: None,
        };
        let facts = Facts { sites: (0..=MAX_FUNCTION_EDGES as u32).map(site).collect(), ..Facts::default() };
        let collected = BTreeMap::from([(at(0x100), Collected {
            facts, sources: BTreeMap::new(), discovery: Discovered::default(),
        })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true);
        assert!(joined.edges.is_empty());
        assert_eq!((joined.profile.closed, joined.profile.open, joined.profile.truncated), (MAX_FUNCTION_EDGES, 1, 1));
        let rows = &joined.records[&at(0x100)];
        assert_eq!((rows[0].source, rows[0].targets.as_slice()), (None, &[Pc::from(at(0x10_000))][..]));
        assert_eq!(rows[MAX_FUNCTION_EDGES].reason.as_deref(), Some("target_budget_capped"));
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
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new(), discovery: Discovered::default() })]);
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
            let collected = BTreeMap::from([(caller, Collected { facts, sources, discovery: Discovered::default() })]);
            join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == entry)
        };
        let signed = join_with(true);
        let [edge] = signed.edges[&caller].as_slice() else { panic!("one edge: {:?}", signed.edges) };
        assert_eq!((Address::from(edge.target), edge.kind.as_str(), edge.location), (entry, "indirect:field", Some(cell.base)));
        let unsigned = join_with(false);
        assert!(unsigned.edges.get(&caller).is_none_or(Vec::is_empty) && unsigned.profile.uncorroborated == 1);
        let row = &unsigned.records[&caller][0];
        assert_eq!((row.origin, row.completeness, row.location), (SiteOrigin::Field, Completeness::Open, Some(cell.base)));
    }
}
