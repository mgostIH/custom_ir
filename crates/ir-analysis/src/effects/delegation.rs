//! Delegated access evidence and region summaries.

use super::address::{MemoryRegion, RegionBase};
use super::local::{Call, Callee, ImportedEffects, Imports, Variants};
use super::origin::{Location, signed};
use super::summarize::{Budget, Run, summarize_impl, summarize_verified_impl};
use super::summary::{
    AccessPath, DelegationLimits, Effects, GroundedAccess, MAX_RANGE_USES, ParameterAccess, Place, RangeUse,
    RegionEffects, Transfers, Truncation,
};
use arch_common::Abi;
use crate::Analysis;
use crate::globals::{self, CellGround, Globals};
use crate::specialization::Key;
use crate::stride::AddressArithmetic;
use ir_core::ast::{BlockId, Function, RegId, Width};
use ir_core::memory::MemoryContract;
use ir_core::provenance::{Address, Provenance};
use std::collections::{BTreeMap, BTreeSet, HashMap, hash_map};

// Bound exported wrapper paths independently of the size and call order of the
// image. Recursive repetitions are deliberately not part of this evidence.
const DELEGATED_HOPS: usize = 8;

pub fn summarize_region(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &ImportedEffects,
    transfers: &Transfers,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    summarize_region_with_variants(functions, analysis, abi, imports, None, transfers, sources, limits)
}

/// As [`summarize_region`]. A direct call whose site proves the precondition
/// of a summary in `variants` uses that summary in place of
/// the callee's generic one: its footprint, flags, register effects and
/// parameter-access witnesses are those of the callee's reachable part.
#[allow(clippy::too_many_arguments)]
pub fn summarize_region_with_variants(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &ImportedEffects,
    variants: Option<&Variants>,
    transfers: &Transfers,
    sources: &dyn crate::body::BodyTable<Provenance>,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    region(functions, analysis, abi, Imports { generic: imports, variants }, transfers, sources, limits, true, false)
}

/// Like [`summarize_region_with_variants`], reusing the [`crate::module::CanonicalBodies`]
/// verification witness so already-verified canonical IR is not re-verified.
#[allow(clippy::too_many_arguments)]
pub fn summarize_canonical_region_with_variants(
    resident: crate::module::CanonicalBodies<'_>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &ImportedEffects,
    variants: Option<&Variants>,
    transfers: &Transfers,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    let table = resident.region();
    region(table, analysis, abi, Imports { generic: imports, variants }, transfers, table, limits, true, true)
}

/// The summary of the one function in `functions` as later regions import it:
/// a callee sliced to what one entry interval reaches, analyzed alone
/// under that interval, every call in it to an import. Its delegated walk
/// forwards the callees' parameter accesses into its own entry frame and
/// grounds nothing: a variant is exported, never recorded as a row.
pub fn summarize_variant(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &ImportedEffects,
    variants: Option<&Variants>,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<Effects, String> {
    let imports = Imports { generic: imports, variants };
    let mut summarized = region(functions, analysis, abi, imports, &Transfers::default(), sources, limits, false, false)?.effects;
    match (summarized.pop_first(), summarized.is_empty()) {
        (Some((_, effects)), true) => Ok(effects.for_import()),
        (Some(_) | None, _) => Err("a variant summarizes exactly one function".into()),
    }
}

#[allow(clippy::too_many_arguments)]
fn region(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: Imports<'_>,
    transfers: &Transfers,
    sources: &dyn crate::body::BodyTable<Provenance>,
    limits: DelegationLimits,
    grounded: bool,
    already_verified: bool,
) -> Result<RegionEffects, String> {
    let Run { mut effects, calls, components, component } = if already_verified {
        summarize_verified_impl(functions, analysis, abi, Some(imports), transfers, Some(sources), MemoryContract::Normal)?
    } else {
        summarize_impl(functions, analysis, abi, Some(imports), transfers, Some(sources), MemoryContract::Normal)?
    };
    let imported = |predicate: fn(&Effects) -> bool| calls.iter().flatten()
        .any(|call| matches!(call.callee, Callee::Imported(addr, key) if predicate(imports.of(addr, key))));
    let has_leaf = effects.values().any(|e| !e.parameter_accesses.is_empty())
        || imported(|e| !e.parameter_accesses.is_empty());
    // A truncated import must be walked even when empty, so callers inherit its
    // marker; with no witness anywhere there is nothing to ground.
    let walk_calls = has_leaf || imported(|e| e.parameter_accesses_truncated);
    let addresses: Vec<_> = functions.keys().copied().collect();
    // Grounding and walks spend only this pool: delegated evidence is optional.
    let mut pool = Budget(limits.region_work);
    let (globals, ground) = if grounded {
        globals::aggregate_with_call_cells(
            analysis, functions, &effects,
            (has_leaf && calls.iter().any(|c| !c.is_empty())).then_some(&mut pool),
        )
    } else {
        (Globals::default(), Some(CellGround::default()))
    };
    let mut delegation_truncated = BTreeMap::new();
    let ground = ground.unwrap_or_else(|| {
        // Without grounding no delegated witness can name its pointer cell.
        delegation_truncated.extend(addresses.iter().zip(&calls)
            .filter(|(_, c)| !c.is_empty()).map(|(&a, _)| (a, Truncation::Budget)));
        CellGround::default()
    });
    let mut delegated = BTreeMap::new();
    let mut withheld_sites = BTreeMap::new();
    if walk_calls {
        let eligible: Vec<_> = addresses.iter().map(|a| {
            let e = &effects[a];
            !e.unknown_call && if let Some(fixed) = e.fixed_return {
                !e.coverage_for(Some(fixed.bit)).0
            } else {
                !transfers.incomplete.contains(a) && !e.unresolved_indirect
            }
        }).collect();
        let guarded: Vec<_> = addresses.iter().map(|a| effects[a].parameter_accesses.keys().any(guardable)).collect();
        let mut seen = vec![false; effects.len()];
        for members in components {
            for root in members {
                let owner = addresses[root];
                // The root's own sites (distance 0) never depend on the walk or its budget.
                let local = &mut effects.get_mut(&owner).expect("resident effects").parameter_accesses;
                let mut relative = if eligible[root] { std::mem::take(local) } else { BTreeMap::new() };
                let mut concrete = BTreeSet::new();
                let mut truncated = None;
                if !calls[root].is_empty() {
                    let mut budget = Budget(limits.root_work.min(pool.0));
                    let granted = budget.0;
                    let mut walk = Delegation {
                        analysis, imports, calls: &calls, addresses: &addresses, effects: &effects,
                        guarded: &guarded, chain: Vec::new(),
                        component: &component, eligible: &eligible, root, ground: &ground,
                        width: abi.pointer_width, budget: &mut budget,
                        relative: &mut relative, concrete: &mut concrete,
                        frame: BTreeMap::new(), expanded: HashMap::new(), path: Vec::new(), tainted: false,
                    };
                    truncated = if walk.walk(&mut seen).is_err() {
                        Some(Truncation::Budget)
                    } else {
                        walk.tainted.then_some(Truncation::Inherited)
                    };
                    pool.0 -= granted - budget.0;
                    if let Some(cause) = truncated {
                        // Grounding failure (Budget) dominates an inherited cut.
                        delegation_truncated.entry(owner).or_insert(cause);
                    }
                }
                let summary = effects.get_mut(&owner).expect("resident effects");
                if !eligible[root] && !summary.parameter_accesses.is_empty() {
                    withheld_sites.insert(owner, std::mem::take(&mut summary.parameter_accesses));
                }
                summary.parameter_accesses = relative;
                summary.parameter_accesses_truncated = truncated.is_some() && eligible[root];
                if !concrete.is_empty() {
                    delegated.insert(owner, concrete);
                }
            }
        }
    }
    let mut range_uses = Vec::new();
    let arguments = addresses.iter().zip(&calls).flat_map(|(&caller, sites)| {
        sites.iter().map(move |call| (caller, call))
    }).filter_map(|(caller, call)| {
        if grounded && let Callee::Imported(callee, Some(key)) = call.callee
            && call.through.is_empty() && key.is_range() && range_uses.len() < MAX_RANGE_USES
        {
            let (_, before_read, before_write) = imports.of(callee, None).coverage_for(call.token);
            let (_, after_read, after_write) = imports.of(callee, Some(key)).coverage_for(call.token);
            range_uses.push(RangeUse { caller, callee, block: call.block, key,
                bounded_read: before_read && !after_read, bounded_write: before_write && !after_write });
        }
        // Places that may rest on an out-write reload are no unguarded caller evidence.
        if effects[&caller].uses_out_write_values {
            return None;
        }
        let exact = call.regs.iter().map(|(&reg, loc)| (reg, Place {
            base: loc.base, offset: loc.offset, arithmetic: loc.arithmetic, width: loc.width, stride: None,
        }));
        let elements = call.elements.iter().map(|(&reg, element)| (reg, Place {
            base: element.base, offset: element.offset, arithmetic: element.arithmetic, width: element.width,
            stride: Some(element.stride),
        }));
        let mut places: Vec<_> = exact.chain(elements).collect();
        places.sort_unstable_by_key(|&(reg, _)| reg);
        Some(((caller, call.block), places))
    }).collect();
    Ok(RegionEffects { effects, withheld_sites, globals, delegated, delegation_truncated, arguments, range_uses })
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Node {
    Resident(usize),
    Imported(Address, Option<Key>),
}

/// Composed forwarding from a walked function's entry registers to the entry
/// frame of the first callee: sorted by register, each with its location
/// relative to one of the first callee's entry registers.
type Forwarding = Box<[(RegId, Location)]>;

/// `None` is the identity, at the first callee itself.
type Projection = Option<Forwarding>;

// Entry-block accesses have no incoming selector test. All other fixed
// field sites retain the last call identity until query-time guard checks.
fn guardable(access: &ParameterAccess) -> bool {
    access.leaf.site.0 != 0 && access.leaf.field.is_some()
}

type State = (Node, Projection, Option<(Address, BlockId)>);

/// `small ⊆ large` for sorted, duplicate-free slices.
fn subset(small: &[usize], large: &[usize]) -> bool {
    let mut large = large.iter();
    small.iter().all(|x| large.any(|y| y == x))
}

/// One expansion of a state: its depth and the sorted SCC members it blocked.
type Expansion = (usize, Box<[usize]>);

/// Nonrepeating direct call paths of at most [`DELEGATED_HOPS`] hops from one root.
/// Each distinct first callee is expanded once into its own entry frame; every root
/// call site to it then grounds and forwards that frame. Below a first callee, a
/// state (function, projection, relevant last call) is expanded unless an earlier expansion
/// covers it: no deeper, and blocking a subset of the SCC members on the current
/// path. That expansion already walked every nonrepeating continuation of this
/// one at no greater distance, so the witnesses are exactly those of the paths.
struct Delegation<'a, 'call> {
    analysis: &'a Analysis,
    imports: Imports<'a>,
    calls: &'a [Vec<Call<'call>>],
    addresses: &'a [Address],
    effects: &'a BTreeMap<Address, Effects>,
    component: &'a [usize],
    eligible: &'a [bool],
    root: usize,
    ground: &'a CellGround,
    width: Width,
    budget: &'a mut Budget,
    guarded: &'a [bool],
    chain: Vec<(Address, BlockId)>,
    relative: &'a mut BTreeMap<ParameterAccess, AccessPath>,
    concrete: &'a mut BTreeSet<GroundedAccess>,
    /// Accesses in the current first callee's entry frame, at their shortest distance from the root.
    frame: BTreeMap<ParameterAccess, AccessPath>,
    /// Expansions of each state below the current first callee; none is
    /// dominated by another.
    expanded: HashMap<State, Vec<Expansion>>,
    /// The root and the members of its SCC on the current call path.
    path: Vec<usize>,
    /// An observed callee export was itself truncated.
    tainted: bool,
}

impl Delegation<'_, '_> {
    fn walk(&mut self, seen: &mut [bool]) -> Result<(), String> {
        seen[self.root] = true;
        self.path.push(self.root);
        let result = self.walk_calls(seen);
        self.path.pop();
        seen[self.root] = false;
        result
    }

    fn walk_calls(&mut self, seen: &mut [bool]) -> Result<(), String> {
        let calls = self.calls;
        let mut frames = HashMap::<Node, BTreeMap<ParameterAccess, AccessPath>>::new();
        for first in &calls[self.root] {
            self.budget.spend(1)?;
            let Some(node) = self.node(first, seen) else { continue };
            let frame = match frames.entry(node) {
                hash_map::Entry::Occupied(frame) => frame.into_mut(),
                hash_map::Entry::Vacant(slot) => {
                    self.frame.clear();
                    self.expanded.clear();
                    self.enter(node, None, 1, seen)?;
                    slot.insert(std::mem::take(&mut self.frame))
                }
            };
            for (&access, tail) in frame.iter() {
                self.budget.spend(1)?;
                self.forward(first, access, tail);
            }
        }
        Ok(())
    }

    fn node(&self, call: &Call<'_>, seen: &[bool]) -> Option<Node> {
        match call.callee {
            Callee::Resident(callee) if self.eligible[callee] && !seen[callee]
                && self.effects[&self.addresses[callee]].mode_matches(call.token) => Some(Node::Resident(callee)),
            Callee::Imported(addr, key) if self.imports.of(addr, key).mode_matches(call.token) => Some(Node::Imported(addr, key)),
            Callee::Resident(_) | Callee::Imported(..) => None,
        }
    }

    /// Expand `node`, reached `depth` hops from the root, unless an earlier
    /// expansion of the same state below this first callee covers this one.
    fn enter(&mut self, node: Node, projection: Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        self.budget.spend(1)?;
        let member = match node {
            Node::Resident(callee) if self.component[callee] == self.component[self.root] => Some(callee),
            Node::Resident(_) | Node::Imported(..) => None,
        };
        // Only members of the root's SCC can be blocked below; other callees just
        // contribute their export, which no path state changes.
        let blocked: Box<[usize]> = match member {
            Some(callee) => {
                let mut path = self.path.clone();
                path.push(callee);
                path.sort_unstable();
                path.into()
            }
            None => Box::default(),
        };
        let terminal = match node {
            Node::Resident(i) if !self.guarded[i] => None,
            Node::Resident(_) | Node::Imported(..) => self.chain.last().copied(),
        };
        let prior = self.expanded.entry((node, projection.clone(), terminal)).or_default();
        self.budget.spend(prior.len())?;
        if prior.iter().any(|(at, set)| *at <= depth && subset(set, &blocked)) {
            return Ok(());
        }
        prior.retain(|(at, set)| !(depth <= *at && subset(&blocked, set)));
        prior.push((depth, blocked));
        let (effects, imports) = (self.effects, self.imports);
        match node {
            Node::Resident(callee) if member.is_some() => {
                seen[callee] = true;
                self.path.push(callee);
                let result = self.expand(callee, &projection, depth, seen);
                self.path.pop();
                seen[callee] = false;
                result
            }
            Node::Resident(callee) => {
                let callee = &effects[&self.addresses[callee]];
                self.tainted |= callee.parameter_accesses_truncated;
                self.observe(callee, &projection, depth, false)
            }
            Node::Imported(addr, key) => {
                let callee = imports.of(addr, key);
                self.tainted |= callee.parameter_accesses_truncated;
                self.observe(callee, &projection, depth, false)
            }
        }
    }

    fn expand(&mut self, at: usize, projection: &Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        let (effects, calls) = (self.effects, self.calls);
        // A peer in this SCC might already have its own expanded export. Use
        // only its actual local sites here; the current walk owns the path.
        self.observe(&effects[&self.addresses[at]], projection, depth, true)?;
        if depth >= DELEGATED_HOPS {
            return Ok(());
        }
        for call in &calls[at] {
            self.budget.spend(1)?;
            let Some(node) = self.node(call, seen) else { continue };
            // No register reaches the first callee: nothing below can project.
            let Some(next) = self.compose(projection, call)? else { continue };
            self.chain.push((self.addresses[at], call.block));
            self.enter(node, Some(next), depth + 1, seen)?;
            self.chain.pop();
        }
        Ok(())
    }

    /// Forwarding from `call`'s callee to the first callee, as [`Call::parameter`]
    /// followed by `projection`; `None` if no register survives.
    fn compose(&mut self, projection: &Projection, call: &Call) -> Result<Option<Forwarding>, String> {
        self.budget.spend(1 + call.regs.len())?;
        let mut next: Vec<_> = call.regs.iter().filter_map(|(&reg, &loc)| {
            let RegionBase::Register(from) = loc.base else { return None };
            if loc.width != self.width {
                return None;
            }
            let Some(projection) = projection else { return Some((reg, loc)) };
            let &(_, outer) = projection.iter().find(|&&(r, _)| r == from)?;
            Some((reg, loc.at(outer)?))
        }).collect();
        next.sort_unstable_by_key(|&(reg, _)| reg);
        Ok((!next.is_empty()).then(|| next.into_boxed_slice()))
    }

    fn observe(&mut self, effects: &Effects, projection: &Projection, depth: usize, local_only: bool) -> Result<(), String> {
        for (&access, tail) in &effects.parameter_accesses {
            self.budget.spend(1)?;
            if tail.len() + depth > DELEGATED_HOPS || (local_only && !tail.is_empty()) {
                continue;
            }
            let mut access = access;
            if tail.is_empty() && guardable(&access) { access.terminal = self.chain.last().copied(); }
            if let Some(projection) = projection {
                let Some(reg) = access.region.base.register() else { continue };
                let Some(&(_, outer)) = projection.iter().find(|&&(r, _)| r == reg) else { continue };
                let Some(region) = access.region.at(outer) else { continue };
                access.region = region;
            }
            if self.frame.get(&access).is_none_or(|old| old.len() > self.chain.len() + tail.len()) {
                self.frame.insert(access, [self.chain.as_slice(), tail].concat().into_boxed_slice());
            }
        }
        Ok(())
    }

    /// Ground an access in `first`'s callee frame at the root's call site and
    /// forward it into the root's own entry frame. A loaded cell is grounded
    /// through the generating flows of the type graph, as local pointee fields
    /// are; otherwise by the exact argument location: a global address, a
    /// loaded cell, or an element of a strided sequence based on either.
    fn forward(&mut self, first: &Call<'_>, access: ParameterAccess, tail: &AccessPath) {
        let Some(reg) = access.region.base.register() else { return };
        let placed = first.place(reg, access.region);
        // Only an access at the argument itself is a field of what the argument points to.
        let exact = matches!(access.region.base, RegionBase::Register(_))
            && access.region.arithmetic == AddressArithmetic::Native && access.region.stride.is_none()
            && access.region.address_width == self.width;
        let node = self.analysis.calls.get(&(self.addresses[self.root], first.block))
            .and_then(|call| call.signature.inputs.get(&reg)).filter(|_| exact);
        let grounded = node.and_then(|&node| self.ground.at(node, self.width)).map(|(cell, offset)| MemoryRegion {
            base: RegionBase::Loaded(cell),
            offset: signed(self.width, offset.wrapping_add(access.region.offset) as u64),
            ..access.region
        }).or_else(|| placed.filter(|region| matches!(region.base, RegionBase::Global(_) | RegionBase::Loaded(_))));
        if let Some(region) = grounded {
            let anchor = match (region.base, first.regs.get(&reg)) {
                (RegionBase::Global(_), Some(loc)) => loc.constant(),
                (RegionBase::Global(_), None) => first.elements.get(&reg).and_then(|element| match element.base {
                    RegionBase::Global(base) => Some(base),
                    RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                    | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
                }),
                (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                    | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_), _) => None,
            };
            self.concrete.insert(GroundedAccess { region, anchor, block: first.block, callee: first.target,
                leaf: access.leaf, tail: tail.clone() });
        }
        if self.eligible[self.root] && let Some(mut next) = first.parameter(access) {
            let first = (self.addresses[self.root], first.block);
            if tail.is_empty() && guardable(&next) { next.terminal = Some(first); }
            if self.relative.get(&next).is_none_or(|old| old.len() > tail.len() + 1) {
                self.relative.insert(next, std::iter::once(first).chain(tail.iter().copied()).collect());
            }
        }
    }
}
