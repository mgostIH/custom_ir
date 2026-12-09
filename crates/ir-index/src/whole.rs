//! Image-wide analysis: retain the call catalog, but only one SCC's bodies and solver state.
mod cache;
mod codeptr;
pub use codeptr::IndirectProfile;
mod record;
mod reuse;
pub use reuse::SccRecord;
#[cfg(test)]
mod tests;

use ir_analysis::{discover::{Diagnostic, DiagnosticKind, Discovery, EdgeEvidence, Limits, ObservedTargetKind}, effects::{self, Effects}, extract::destination, frame::FrameContract, module::{self, AnalysisTimes, Scheme, components::callee_first}, project::{TargetKind, TargetOrigin}, specialization::{self, Key, MAX_HELD_NODES}};
use crate::{CallEdge, EdgeKind, FunctionSummary};
use ir_analysis::Pc;
use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, Term}, provenance::{Address, Provenance, Site}};
use ir_passes::ReadOnlyImage;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    time::{Duration, Instant},
};

const MAX_REGION_NODES: usize = 100_000;
// Reject an oversized SCC before accumulating bodies or building constraints.
const MAX_REGION_ITEMS: usize = 200_000;

mod memory;
pub use cache::{CacheLimits, CacheProfile};
pub use memory::HighWater;

/// Resident guarded variants. A variant is released once every caller the planner
/// expects to select it has been analyzed: those that requested its key, and
/// direct callers whose call sites the planner never scanned. It also goes with its
/// generic scheme. A caller can still select a released variant's key when its
/// analysis finds a constant the planner's register analysis did not, or when its
/// own variant transforms a forwarded key (forwarding assumes the key unchanged);
/// such a site uses the generic scheme. When one function's new variants overflow
/// [`MAX_HELD_NODES`], the least recently used variants are evicted first; their
/// later call sites use the generic scheme.
#[derive(Default)]
struct VariantCache {
    held: usize,
    peak: usize,
    tick: u64,
    order: BTreeSet<(u64, Address, Key)>,
    /// Recency stamp, nodes, and selecting callers not yet analyzed.
    resident: BTreeMap<(Address, Key), (u64, usize, usize)>,
    /// The resident keys of each callee.
    keys: BTreeMap<Address, BTreeSet<Key>>,
    evicted: usize,
    released: usize,
}

impl VariantCache {
    fn install(&mut self, callee: Address, key: Key, nodes: usize, requesters: usize) {
        self.tick += 1;
        self.order.insert((self.tick, callee, key));
        self.resident.insert((callee, key), (self.tick, nodes, requesters));
        self.keys.entry(callee).or_default().insert(key);
        self.held += nodes;
    }

    fn touch(&mut self, callee: Address, key: Key) {
        if let Some(entry) = self.resident.get_mut(&(callee, key)) {
            self.order.remove(&(entry.0, callee, key));
            self.tick += 1;
            entry.0 = self.tick;
            self.order.insert((self.tick, callee, key));
        }
    }

    fn forget(&mut self, callee: Address, key: Key) -> bool {
        let Some((tick, nodes, _)) = self.resident.remove(&(callee, key)) else { return false };
        self.order.remove(&(tick, callee, key));
        if let Some(keys) = self.keys.get_mut(&callee) {
            keys.remove(&key);
            if keys.is_empty() {
                self.keys.remove(&callee);
            }
        }
        self.held -= nodes;
        true
    }

    fn drop_variant(&mut self, schemes: &mut [&mut BTreeMap<Address, Scheme>], callee: Address, key: Key) {
        if self.forget(callee, key)
            && let Some(scheme) = schemes.iter_mut().find_map(|map| map.get_mut(&callee))
        {
            scheme.evict(key);
        }
    }

    /// Evict least recently used variants until the resident total fits.
    fn fit(&mut self, schemes: &mut [&mut BTreeMap<Address, Scheme>]) {
        while self.held > MAX_HELD_NODES && let Some(&(_, callee, key)) = self.order.first() {
            self.drop_variant(schemes, callee, key);
            self.evicted += 1;
        }
        self.peak = self.peak.max(self.held);
    }

    /// A selecting caller was analyzed; release variants no other caller can select.
    fn finished(&mut self, schemes: &mut [&mut BTreeMap<Address, Scheme>], requests: &[(Address, Key)]) {
        for &(callee, key) in requests {
            if let Some(entry) = self.resident.get_mut(&(callee, key)) {
                entry.2 -= 1;
                if entry.2 == 0 {
                    self.drop_variant(schemes, callee, key);
                    self.released += 1;
                }
            }
        }
    }

    /// An unscanned direct caller was analyzed: it was a possible selector of every
    /// resident key of each callee it calls.
    fn finished_callees(&mut self, schemes: &mut [&mut BTreeMap<Address, Scheme>], callees: &[Address]) {
        for &callee in callees {
            let keys: Vec<_> = self.keys.get(&callee).into_iter().flatten().map(|&key| (callee, key)).collect();
            self.finished(schemes, &keys);
        }
    }
}

#[derive(Default, Serialize)]
pub struct RunProfile {
    /// Indirect call sites and their code-pointer evidence (see `whole::codeptr`).
    pub indirect: codeptr::IndirectProfile,
    /// Components an earlier build's records stood in for (`--reuse-index`).
    pub reused_sccs: usize,
    /// Components analyzed in this build.
    pub reanalyzed_sccs: usize,
    /// The records could not be used without risking another result than a
    /// build without them gives, which this build then was: the earlier
    /// build evicted type variants or ran out of trampoline evaluations, or
    /// this one might have.
    pub reuse_fallback: bool,
    pub discovery_lift_us: u64,
    pub abstract_analysis_us: u64,
    pub retypd_us: u64,
    pub aggregation_us: u64,
    /// Subsets of `retypd_us`: do not add them to stage totals.
    pub kernel_solve_us: u64,
    pub rule_setup_us: u64,
    pub variance_closure_us: u64,
    pub affine_projection_us: u64,
    pub sketch_record_us: u64,
    pub scalar_evidence_us: u64,
    pub scheme_projection_us: u64,
    /// Primary region kernel invocations, not functions carrying loss flags.
    pub exact_region_attempts: usize,
    pub widened_region_retries: usize,
    pub successful_omission_recoveries: usize,
    pub inherited_widening_without_retry: usize,
    pub specialization_built: usize,
    /// Callee effect summaries built under a proved entry condition.
    pub specialization_footprints: usize,
    pub specialization_range_footprints: usize,
    pub specialization_used: usize,
    pub specialization_fallback: usize,
    /// Region nodes presented to guarded solves, including failed solves.
    pub specialization_solver_nodes: usize,
    pub specialization_peak_held_nodes: usize,
    /// Variants dropped least recently used first to stay within the resident bound.
    pub specialization_evicted: usize,
    /// Variants dropped because every caller that requested them was analyzed.
    pub specialization_released: usize,
    /// Functions whose exported type summary exceeded the summary node limit and
    /// was re-derived without oversized callee summaries, or withheld.
    pub reduced_summaries: usize,
    pub withheld_summaries: usize,
    /// Functions typed with omitted or reduced callee constraints, whether the
    /// loss occurred in their own region or was inherited from an import.
    pub partial_regions: usize,
    /// Functions typed with shifting cycles widened here or in a callee import.
    pub widened_regions: usize,
    /// Residual indirect transfers a SAT projection proved have no feasible
    /// target (`--index-sat-indirect`); counted resolved, not unresolved.
    pub sat_dead_transfers: usize,
    /// Guarded-solve portion of `kernel_solve_us`.
    pub specialization_kernel_us: u64,
    /// Body analyses for exact planning, including uncached catalog fallbacks.
    pub specialization_plan_exact_functions: usize,
    /// Eligible call-site/argument pairs submitted to those analyses.
    pub specialization_plan_exact_lanes: usize,
    /// Subset of `specialization_plan_exact_functions` without a cached body.
    pub specialization_plan_uncached_functions: usize,
    /// Planning-only exact analysis; a subset of `abstract_analysis_us`.
    pub specialization_plan_exact_us: u64,
    /// Bounded sample of successful selections at unconditioned caller sites.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub specialization_witnesses: Vec<SpecializationWitness>,
    /// Bounded sample of actual range effect selections in canonical callers.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub range_effect_uses: Vec<RangeEffectWitness>,
    pub requested_roots: usize,
    pub canonical_cache: CacheProfile,
    pub shared_components: Vec<ComponentProfile>,
    pub rss_sampling_us: u64,
    pub high_water: Vec<HighWater>,
    pub functions: Vec<FunctionProfile>,
    pub analyzed_functions: usize,
    pub failed_functions: usize,
    /// Functions retried alone after their joint SCC analysis failed.
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub scc_fallback_functions: usize,
    pub largest_nodes: usize,
    pub largest_scc: usize,
}

#[derive(Serialize)]
pub struct SpecializationWitness {
    pub caller: Pc,
    pub callee: Pc,
    pub source: Pc,
    pub arg: u16,
    pub width: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unsigned: Option<(u64, u64)>,
}

#[derive(Serialize)]
pub struct RangeEffectWitness {
    pub caller: Pc,
    pub callee: Pc,
    pub source: Option<Pc>,
    pub block: u32,
    pub arg: u16,
    pub width: u16,
    pub unsigned: (u64, u64),
    /// Previously unknown effects covered in the selected callee footprint.
    pub bounded_read: bool,
    pub bounded_write: bool,
}

/// Singleton SCC solve/aggregation belongs to its one function. Work genuinely
/// shared by multiple members is listed separately; never divide it arbitrarily.
#[derive(Serialize)]
pub struct FunctionProfile {
    pub entry: Pc,
    pub name: String,
    pub blocks: u32,
    pub ops: u32,
    pub us: u64,
    pub scc_members: usize,
    pub materialized_nodes: Option<usize>,
    pub discovery_lift_us: u64,
    pub abstract_analysis_us: u64,
    pub retypd_us: u64,
    pub aggregation_us: u64,
    pub failed: bool,
}

#[derive(Serialize)]
pub struct ComponentProfile {
    pub members: Vec<Pc>,
    pub shared_abstract_us: u64,
    pub shared_retypd_us: u64,
    pub shared_aggregation_us: u64,
}

fn us(d: Duration) -> u64 {
    d.as_micros().try_into().unwrap_or(u64::MAX)
}

fn address(a: Address) -> String {
    format!("{}:0x{:x}", a.context.0, a.pc)
}

#[derive(Default)]
struct Times {
    lift: Duration,
    abstract_analysis: Duration,
    retypd: Duration,
    aggregation: Duration,
}

impl Times {
    fn function(&self, summary: &FunctionSummary, scc_members: usize, materialized_nodes: Option<usize>) -> FunctionProfile {
        FunctionProfile {
            entry: summary.entry,
            name: summary.name.clone(),
            blocks: summary.blocks,
            scc_members,
            materialized_nodes,
            ops: summary.ops,
            us: us(self.lift + self.abstract_analysis + self.retypd + self.aggregation),
            discovery_lift_us: us(self.lift),
            abstract_analysis_us: us(self.abstract_analysis),
            retypd_us: us(self.retypd),
            aggregation_us: us(self.aggregation),
            failed: summary.failure.is_some(),
        }
    }

    fn include(&mut self, other: &Self) {
        self.lift += other.lift;
        self.abstract_analysis += other.abstract_analysis;
        self.retypd += other.retypd;
        self.aggregation += other.aggregation;
    }
}

#[derive(Default)]
struct Planning {
    functions: usize,
    lanes: usize,
    uncached: usize,
    exact: Duration,
}

impl Planning {
    fn scan(&mut self, lanes: usize, elapsed: Duration) {
        self.functions += 1;
        self.lanes += lanes;
        self.exact += elapsed;
    }
}

#[derive(Default, PartialEq, Eq)]
struct Footprint {
    blocks: u32,
    ops: u32,
    items: usize,
}

impl Footprint {
    fn of(f: &Function) -> Self {
        let blocks = u32::try_from(f.blocks.len()).unwrap_or(u32::MAX);
        let mut ops = 0u32;
        let mut items = f.params.len().saturating_add(f.blocks.len());
        for b in &f.blocks {
            ops = ops.saturating_add(b.insts.len().try_into().unwrap_or(u32::MAX));
            items = items.saturating_add(b.params.len());
            for edge in b.term.edges() {
                items = items.saturating_add(edge.args.len());
            }
            if let Term::Return(values) = &b.term {
                items = items.saturating_add(values.len());
            }
            for i in &b.insts {
                items = items.saturating_add(1 + i.args.len() + i.results.len());
            }
        }
        Self { blocks, ops, items }
    }
}

fn direct_calls(f: &Function) -> impl Iterator<Item = (BlockId, Address)> + '_ {
    f.blocks.iter().enumerate().filter_map(|(n, b)| {
        Some((BlockId(n as u32), destination(&b.term)?))
    })
}

struct LocatedEdge {
    site: Option<BlockId>,
    wire: CallEdge,
}

struct CatalogEntry {
    wire: FunctionSummary,
    size: Footprint,
    canonical: Option<cache::Stored>,
    direct: Vec<(BlockId, Address)>,
    guarded: specialization::Catalog,
    edges: Vec<LocatedEdge>,
    diagnostics: Vec<Diagnostic>,
    times: Times,
    scc_members: usize,
    materialized_nodes: Option<usize>,
    /// The pure register trampoline this function is, if it is one.
    trampoline: Option<ir_analysis::codeptr::Trampoline>,
    /// Code-pointer facts from the function's region analysis.
    code: Option<codeptr::Collected>,
    code_discovery: codeptr::Discovered,
    /// Residual transfers proved to have no feasible target ([`Discovery::dead_transfers`]).
    dead: BTreeSet<BlockId>,
    /// SHA-1 of the canonical body and its provenance, where reuse needs it.
    content: Option<String>,
}

impl CatalogEntry {
    fn new(entry: Address, name: String) -> Self {
        Self {
            wire: FunctionSummary { entry: entry.into(), name, unknown_callers: true, ..Default::default() },
            size: Footprint::default(),
            canonical: None,
            direct: Vec::new(),
            guarded: specialization::Catalog::default(),
            edges: Vec::new(),
            diagnostics: Vec::new(),
            times: Times::default(),
            scc_members: 0,
            materialized_nodes: None,
            trampoline: None,
            code: None,
            code_discovery: codeptr::Discovered::default(),
            dead: BTreeSet::new(),
            content: None,
        }
    }

    fn failed(&mut self, why: String) {
        self.wire.failure = Some(why);
        // A failed function certifies no register value and describes no body.
        self.wire.returns.clear();
        self.wire.returns_mode = None;
        self.wire.return_origins.clear();
        self.wire.return_remainders.clear();
        self.wire.remainder_uses.clear();
        self.wire.out_writes.clear();
        self.wire.unlisted = crate::RelativePlaces::default();
        self.wire.effects_mode = None;
        (self.wire.unmodeled, self.wire.unmodeled_here) = (false, false);
        self.wire.local_unresolved = true;
        self.wire.effects.unknown_call = true;
        self.wire.effects.unknown_read = true;
        self.wire.effects.unknown_write = true;
    }

    fn catalog(&mut self, entry: Address, found: &Discovery, limit: usize, abi: &Abi<'_>) {
        self.diagnostics.extend(found.diagnostics.iter().filter(|d| d.function == entry).cloned());
        self.dead = found.dead_transfers.range((entry, BlockId(0))..=(entry, BlockId(u32::MAX))).map(|&(_, b)| b).collect();
        let Some(f) = found.functions.get(&entry) else {
            self.failed("no canonical function body".into());
            return;
        };
        self.size = Footprint::of(f);
        self.wire.blocks = self.size.blocks;
        self.wire.ops = self.size.ops;
        if f.blocks.len() > limit {
            self.failed("canonical function exceeds block limit".into());
            // Keep the already discovered call witnesses, but never publish liveness or types.
        }
        if self.wire.failure.is_none() {
            let start = Instant::now();
            self.guarded = specialization::Catalog::inspect(f, abi);
            self.trampoline = ir_analysis::codeptr::Trampoline::recognize(f, abi);
            self.code_discovery = codeptr::Discovered::new(entry, found, f);
            self.times.abstract_analysis += start.elapsed();
        }
        self.direct.extend(direct_calls(f));
        self.wire.local_unresolved |= f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none());
        for edge in found.edges().iter().filter(|e| e.function == entry) {
            let block = edge.analysis_site.and_then(|site| match site {
                Site::Term(block) => Some(block),
                Site::Inst(..) => None,
            });
            let term = block.and_then(|b| f.blocks.get(b.0 as usize)).map(|b| &b.term);
            let kind = match edge.evidence {
                EdgeEvidence::Direct if term.and_then(destination) == Some(edge.target) => EdgeKind::Direct,
                EdgeEvidence::RomStatic { .. } if matches!(term, Some(Term::Call { .. })) => EdgeKind::StaticCall,
                EdgeEvidence::Direct | EdgeEvidence::RomStatic { .. } => EdgeKind::StaticLocal,
                EdgeEvidence::SatExhaustive => EdgeKind::SatLocal,
                EdgeEvidence::ExternallyResolved { .. } => EdgeKind::ResolverLocal,
                EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => EdgeKind::TraceBranch,
                EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) if matches!(term, Some(Term::Call { .. })) => EdgeKind::TraceCall,
                EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => EdgeKind::TraceEntry,
                EdgeEvidence::ObservedReturn => EdgeKind::TraceReturn,
                EdgeEvidence::ProjectHint { origin, kind } => match (origin, kind) {
                    (TargetOrigin::Human, TargetKind::Call) => EdgeKind::HumanCall,
                    (TargetOrigin::Human, TargetKind::Branch) => EdgeKind::HumanBranch,
                    (TargetOrigin::Human, TargetKind::Entry) => EdgeKind::HumanEntry,
                    (TargetOrigin::Observed, TargetKind::Call) => EdgeKind::TraceProjectCall,
                    (TargetOrigin::Observed, TargetKind::Branch) => EdgeKind::TraceProjectBranch,
                    (TargetOrigin::Observed, TargetKind::Entry) => EdgeKind::TraceProjectEntry,
                },
            };
            self.edges.push(LocatedEdge {
                site: block,
                wire: CallEdge { target: edge.target.into(), source: edge.source.into(), kind, reads: None, location: None },
            });
        }
        // A canonical discovery provides a witnessed source for every direct call.
        let witnessed: BTreeSet<_> = self.edges.iter()
            .filter(|e| e.wire.kind == EdgeKind::Direct).filter_map(|e| e.site).collect();
        for &(block, target) in &self.direct {
            if !witnessed.contains(&block) {
                self.wire.diagnostics.push(format!("direct call to {} lacks source provenance", address(target)));
                self.wire.local_unresolved = true;
            }
        }
    }
}

fn diagnostic_message(d: Diagnostic) -> String {
    let target = d.target.map(|a| format!(" -> {}", address(a))).unwrap_or_default();
    format!("{:?} at {}{target}", d.kind, address(d.source))
}

fn informative(kind: &DiagnosticKind) -> bool {
    matches!(kind, DiagnosticKind::MachineReturn | DiagnosticKind::ObservedGuard | DiagnosticKind::ObservedExternalEntry)
}


#[allow(clippy::too_many_arguments)]
fn collect_catalog(
    entries: &BTreeMap<Address, String>,
    limits: Limits,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
    guarded: ir_analysis::specialization::RegisterContext<'_, '_>,
    planning: &mut Planning,
    seed_code: Option<(FrameContract, &dyn Fn(Address) -> bool)>,
    digests: bool,
) -> (BTreeMap<Address, CatalogEntry>, BTreeSet<Address>, usize) {
    let mut admitted: BTreeSet<_> = entries.keys().take(limits.max_functions).copied().collect();
    let mut pending: VecDeque<_> = admitted.iter().copied().collect();
    let mut catalog = BTreeMap::new();
    let mut seed_code = seed_code;
    let mut seeds = BTreeMap::new();
    let mut rejected_seeds = BTreeSet::new();
    let mut seeded = 0;
    // Admitted targets the image holds no bytes for: they take no slot of the function cap,
    // and a callee the cap turned away meanwhile gets the slot back, in the order refused.
    let mut external = 0;
    let mut refused = VecDeque::new();
    loop {
        let Some(entry) = pending.pop_front() else {
            let Some((frame, in_code)) = seed_code.take() else { break };
            let free = limits.max_functions.saturating_sub(admitted.len() - external);
            if free == 0 { break; }
            if let Some(image) = guarded.image {
                let trampolines = catalog.iter().filter_map(|(&a, row): (&Address, &CatalogEntry)| {
                    Some((a, row.trampoline.clone()?))
                }).collect();
                let evaluations = ir_analysis::codeptr::Evaluations::new(&trampolines, codeptr::MAX_TRAMPOLINE_EVALUATIONS);
                let mut facts = codeptr::ParameterSeeds::default();
                for (&a, item) in &mut catalog {
                    if item.wire.failure.is_some() || (item.direct.is_empty() && !item.wire.local_unresolved) { continue; }
                    let start = Instant::now();
                    let body = item.canonical.as_ref().and_then(|stored| cache.body(stored))
                        .or_else(|| load(a).ok()?.functions.remove(&a));
                    item.times.lift += start.elapsed();
                    let Some(body) = body else { continue };
                    let start = Instant::now();
                    if let Ok(local) = ir_analysis::codeptr::catalog_parameter_facts(&body, a, guarded.abi, image, frame, &evaluations) {
                        facts.record(a, local);
                    }
                    item.times.abstract_analysis += start.elapsed();
                }
                seeds = facts.targets(image, &evaluations, in_code, &admitted, free);
                admitted.extend(seeds.keys().copied());
                pending.extend(seeds.keys().copied());
            }
            continue;
        };
        let name = entries.get(&entry).cloned().unwrap_or_else(|| format!("sub_{}_{:x}", entry.context.0, entry.pc));
        let mut item = CatalogEntry::new(entry, name);
        let start = Instant::now();
        match load(entry) {
            // A callee the image holds no bytes for (an import bound outside it, a
            // constant that is no code address) is an external target of its
            // callers' edges, not a function whose analysis failed.
            Ok(found) if !entries.contains_key(&entry) && !seeds.contains_key(&entry) && !found.functions.contains_key(&entry)
                && found.diagnostics.iter().any(|d| d.function == entry && d.source == entry && d.kind == DiagnosticKind::Unavailable) =>
            {
                external += 1;
                while admitted.len() - external < limits.max_functions && let Some(callee) = refused.pop_front() {
                    if admitted.insert(callee) {
                        pending.push_back(callee);
                    }
                }
                continue;
            }
            Ok(found) => {
                item.catalog(entry, &found, limits.max_blocks_per_function, guarded.abi);
                if item.wire.failure.is_none() && let Some(f) = found.functions.get(&entry) {
                    if digests {
                        item.content = Some(reuse::hex_sha1(format!("{f}\n{:?}", found.provenance.get(&entry)).as_bytes()));
                    }
                    item.canonical = cache.store(f, found.provenance.get(&entry));
                    if item.canonical.is_none() {
                        let start = Instant::now();
                        let lanes = item.guarded.capture_uncached(f, guarded);
                        let elapsed = start.elapsed();
                        item.times.abstract_analysis += elapsed;
                        if lanes != 0 {
                            planning.uncached += 1;
                            planning.scan(lanes, elapsed);
                        }
                    }
                }
            }
            Err(err) => item.failed(format!("discovery: {err}")),
        }
        item.times.lift += start.elapsed().saturating_sub(item.times.abstract_analysis);
        if let Some(witness) = seeds.remove(&entry) {
            if item.wire.failure.is_some() {
                rejected_seeds.insert(entry);
            } else {
                seeded += 1;
            }
            item.wire.diagnostics.push(format!(
                "parameter-table candidate: caller {}, consumer {}, base {:#x}, immutable word {:#x}",
                address(witness.caller), address(witness.consumer), witness.base, witness.word,
            ));
        }
        peaks.sample("catalog",Some(entry),1);
        // Hints and witnessed external entries can add independent roots. They
        // never contribute a call graph edge or strengthen a caller's semantics.
        let additional = item.edges.iter().filter(|e| e.wire.kind.independent_target())
            .map(|e| Address::from(e.wire.target));
        for callee in item.direct.iter().map(|&(_, target)| target).chain(additional) {
            if admitted.len() - external >= limits.max_functions {
                if !admitted.contains(&callee) { refused.push_back(callee); }
            } else if admitted.insert(callee) {
                pending.push_back(callee);
            }
        }
        catalog.insert(entry, item);
    }
    for (&entry, name) in entries.iter().skip(limits.max_functions) {
        let mut item = CatalogEntry::new(entry, name.clone());
        item.failed("whole-image function limit".into());
        catalog.insert(entry, item);
    }
    for item in catalog.values_mut() {
        for d in std::mem::take(&mut item.diagnostics) {
            if d.kind == DiagnosticKind::FunctionLimit && d.target.is_some_and(|a| admitted.contains(&a)) {
                // The single-root discovery could not admit it; the outer catalog did.
                continue;
            }
            // A cap on admitting a named callee does not hide the local outgoing edge.
            let known_external = d.kind == DiagnosticKind::FunctionLimit
                && d.target.is_some_and(|target| item.direct.iter().any(|&(_, a)| a == target));
            item.wire.local_unresolved |= !known_external && !informative(&d.kind);
            item.wire.diagnostics.push(diagnostic_message(d));
        }
    }
    (catalog, rejected_seeds, seeded)
}

#[derive(Clone, Debug, Default, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct CallerUse {
    observed: BTreeSet<u16>,
    known: bool,
    incomplete: bool,
    /// A known caller's own body holds an instruction the lifter did not
    /// model: what that instruction reads is not in `observed`. A call into
    /// such a body is already an open observer of every register.
    unobserved: bool,
    /// A known caller rests on a declared body.
    declared: bool,
    /// A known caller rests on a proof receipt.
    proved_receipt: bool,
}

impl CallerUse {
    fn merge(&mut self, other: &Self) {
        self.observed.extend(&other.observed);
        self.known |= other.known;
        self.incomplete |= other.incomplete;
        self.unobserved |= other.unobserved;
        self.declared |= other.declared;
        self.proved_receipt |= other.proved_receipt;
    }
}

type Resident = (BTreeMap<Address, Function>, BTreeMap<Address, Provenance>);

fn reload(
    members: &[usize],
    addresses: &[Address],
    catalog: &mut [CatalogEntry],
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
) -> Result<Resident, String> {
    let size = members.iter().fold(0usize, |n, &i| n.saturating_add(catalog[i].size.items));
    if size > MAX_REGION_ITEMS {
        return Err("SCC exceeds resident IR budget".into());
    }
    let mut fs = BTreeMap::new();
    let mut sources = BTreeMap::new();
    for &i in members {
        let entry = addresses[i];
        let start = Instant::now();
        let cached = catalog[i].canonical.take().and_then(|record| cache.take(record));
        let (phase, artifact) = if let Some(artifact) = cached {
            ("cache_read", Ok(artifact))
        } else {
            cache.profile.reloads += 1;
            ("reload", reload_uncached(entry, &mut catalog[i], load))
        };
        catalog[i].times.lift += start.elapsed();
        peaks.sample(phase, Some(entry), members.len());
        let (f, source) = artifact?;
        fs.insert(entry, f);
        if let Some(source) = source {
            sources.insert(entry, source);
        }
    }
    Ok((fs, sources))
}

fn reload_uncached(
    entry: Address,
    item: &mut CatalogEntry,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Function, Option<Provenance>), String> {
    let mut found = load(entry).map_err(|e| format!("reloading {}: {e}", address(entry)))?;
    let Some(f) = found.functions.remove(&entry) else {
        item.wire.diagnostics.extend(found.diagnostics.into_iter()
            .filter(|d| d.function == entry).map(diagnostic_message));
        return Err(format!("missing reloaded body at {}", address(entry)));
    };
    if Footprint::of(&f) != item.size || !direct_calls(&f).eq(item.direct.iter().copied()) {
        return Err(format!("canonical discovery changed at {} between passes", address(entry)));
    }
    Ok((f, found.provenance.remove(&entry)))
}

fn finalize(
    mut catalog: Vec<CatalogEntry>,
    indices: &BTreeMap<Address, usize>,
    caller_use: &BTreeMap<Address, CallerUse>,
    caller_arguments: &BTreeMap<Address, BTreeMap<u16, record::ArgumentUse>>,
    shared: &Times,
    mut profile: RunProfile,
) -> (Vec<FunctionSummary>, RunProfile) {
    let available: Vec<bool> = catalog.iter().map(|e| e.wire.failure.is_none()).collect();
    let mut local_times = Times::default();
    for item in &mut catalog {
        let start = Instant::now();
        for &(_, target) in &item.direct {
            if !indices.get(&target).is_some_and(|&i| available[i]) {
                item.wire.diagnostics.push(format!("direct call target {} not analyzed", address(target)));
            }
        }
        let uses = caller_use.get(&item.wire.entry.into());
        if let Some(uses) = uses && uses.known && !uses.incomplete && !uses.unobserved {
            item.wire.caller_dead = item.wire.outputs.iter().copied()
                .filter(|r| !uses.observed.contains(r)).collect();
        }
        // Evidence about the known sites only: the function's own summary was
        // complete before any caller was read and is not revisited here.
        if item.wire.failure.is_none() && let Some(arguments) = caller_arguments.get(&item.wire.entry.into()) {
            let pointer = |reg| item.wire.input_types.get(&reg).is_some_and(|ty| ty.starts_with("ptr") || ty.starts_with("code"));
            item.wire.caller_arguments = item.wire.inputs.iter()
                .filter_map(|&reg| Some(arguments.get(&reg)?.finish(reg, pointer(reg)))).collect();
            item.wire.caller_arguments_incomplete = !item.wire.caller_arguments.is_empty()
                && caller_use.get(&item.wire.entry.into()).is_none_or(|uses| uses.incomplete);
        }
        item.wire.declared_callers = uses.is_some_and(|uses| uses.declared)
            && (!item.wire.caller_dead.is_empty() || !item.wire.caller_arguments.is_empty());
        item.wire.proved_receipt_callers = uses.is_some_and(|uses| uses.proved_receipt)
            && (!item.wire.caller_dead.is_empty() || !item.wire.caller_arguments.is_empty());
        for edge in std::mem::take(&mut item.edges) {
            let mut wire = edge.wire;
            if wire.kind == EdgeKind::Direct && !indices.get(&wire.target.into()).is_some_and(|&i| available[i]) {
                wire.kind = EdgeKind::DirectExternal;
            }
            item.wire.calls.push(wire);
        }
        item.wire.calls.sort_by(|a, b| (&a.source, &a.target, &a.kind).cmp(&(&b.source, &b.target, &b.kind)));
        item.wire.calls.dedup_by(|later, first| {
            let same = (later.source, later.target, &later.kind) == (first.source, first.target, &first.kind);
            if same {
                if let (Some(a), Some(b)) = (&mut first.reads, &mut later.reads) {
                    a.append(b);
                    a.sort_unstable();
                    a.dedup();
                } else {
                    first.reads = None; // An unknown observation dominates the union.
                }
            }
            same
        });
        item.wire.diagnostics.sort();
        item.wire.diagnostics.dedup();
        item.times.aggregation += start.elapsed();
        local_times.include(&item.times);
    }
    profile.functions = catalog.iter().map(|e| e.times.function(&e.wire,e.scc_members,e.materialized_nodes)).collect();
    profile.analyzed_functions = available.iter().filter(|&&ok| ok).count();
    profile.failed_functions = catalog.len() - profile.analyzed_functions;
    local_times.include(shared);
    profile.discovery_lift_us = us(local_times.lift);
    profile.abstract_analysis_us = us(local_times.abstract_analysis);
    profile.retypd_us = us(local_times.retypd);
    profile.aggregation_us = us(local_times.aggregation);
    (catalog.into_iter().map(|e| e.wire).collect(), profile)
}

/// Discover independent canonical roots, then stream callee-first SCCs through the
/// same type and effect engines as module inspection. A failed joint solve retries
/// members alone; a failed body provides no summary to its callers.
pub fn build(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_with_contract(entries, abi, readonly, limits, FrameContract::AbiPrivateLocals, load)
}

/// Use the chosen frame aliasing contract for region analysis. The discovery
/// callback remains responsible for the guarantees of its canonical view.
pub fn build_with_contract(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    frame_contract: FrameContract,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_profiled(entries,abi,readonly,limits,frame_contract,false,load)
}

/// When requested, sample process-wide Linux VmHWM at phase boundaries. The
/// index result is independent of host support for profiling or sample values.
pub fn build_profiled(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    frame_contract: FrameContract,
    sample_memory: bool,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_with_options(entries, abi, readonly, limits, BuildOptions {
        frame_contract, sample_memory, ..BuildOptions::default()
    }, load)
}

pub const PRIVATE_STACK_VALUE_CONTRACT: &str =
    "guarded ABI schemes, and the memory effects and out-writes of rows marked guarded, assume ABI entry stack alignment and \
     value-preserving plain RAM for proved private frame spills and callee out-write reloads";
pub(crate) const LEGACY_PRIVATE_STACK_VALUE_CONTRACT: &str =
    "guarded ABI schemes, and the memory effects of rows marked guarded, assume ABI entry stack alignment and value-preserving plain RAM for proven private frame spills";

/// The header contract of an index built with declared bodies.
pub const DECLARED_BODY_CONTRACT: &str =
    "rows marked declared-contract rest on function bodies the project declares in place of the lifted ones, at the call \
     sites of those functions and below (their own rows describe the declared body), and known-caller evidence marked so \
     was observed in such rows; nothing checks a declared body against the image";

/// Begins the header contract naming one declared body: the entry, `: `, and
/// the evidence the project gives for it.
pub const DECLARED_BODY_PREFIX: &str = "declared body ";

/// Header evidence for exact, unconditional proof-receipt body replacements.
pub const PROVED_RECEIPT_CONTRACT: &str =
    "rows marked proved-receipt use image-bound exact proof receipts in place of lifted bodies, here or in callees; \
     marked known-caller evidence comes from such rows; a declared body at the same entry takes precedence";

/// Begins an entry-specific receipt header line: entry, `: `, and receipt SHA-1.
pub const PROVED_RECEIPT_PREFIX: &str = "proved receipt ";

/// The header contract of an index whose calls take linked libraries' exports.
pub const LINKED_LIBRARY_CONTRACT: &str =
    "linked libraries: a call bound to a linked library's export takes the summary that library's index exports (its \
     memory and register effects and return values; when the binding names the exporting image, also its scoped return \
     claims and its bounded structural type scheme, instantiated with fresh nodes at each call; an export whose scheme \
     was withheld or exceeds the wire or record bound contributes no type constraints), with the library's own addresses \
     in a window of their own; rows marked linked-library hold only if those indexes describe the libraries the process \
     loads";

/// The wording index versions 14 and 15 wrote for [`LINKED_LIBRARY_CONTRACT`].
/// Version 15 indexes carrying it may still hold structural imports.
pub const LEGACY_LINKED_LIBRARY_CONTRACT: &str =
    "linked libraries: a call bound to a linked library's export takes the summary that library's index exports (its \
     memory and register effects and return values; no type constraints), with the library's own addresses in a window \
     of their own; rows marked linked-library hold only if those indexes describe the libraries the process loads";

/// Either wording of the linked-library header contract.
pub fn is_linked_library_contract(line: &str) -> bool {
    line == LINKED_LIBRARY_CONTRACT || line == LEGACY_LINKED_LIBRARY_CONTRACT
}

/// Begins the header line naming one linked library ([`LinkedLibrary`]).
pub const LINKED_LIBRARY_PREFIX: &str = "linked library ";

/// One library whose exports an index's calls take: its name, the digest
/// of its image, how many imports were bound to its exports, and where its
/// own addresses `[start, end)` went: to `window` and up.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinkedLibrary {
    pub name: String,
    pub sha1: String,
    pub bound: usize,
    pub placement: effects::Placement,
}

impl LinkedLibrary {
    /// The header line, after [`LINKED_LIBRARY_PREFIX`].
    pub fn line(&self) -> String {
        let effects::Placement { start, end, window } = self.placement;
        format!("{}: SHA-1 {} ({} imports bound) at {window:#x} from {start:#x}..{end:#x}", self.name, self.sha1, self.bound)
    }

    pub fn parse(line: &str) -> Result<Self, String> {
        let malformed = || "expected `NAME: SHA-1 HEX (N imports bound) at WINDOW from START..END`".to_owned();
        let (name, rest) = line.rsplit_once(": SHA-1 ").ok_or_else(malformed)?;
        let (sha1, rest) = rest.split_once(" (").ok_or_else(malformed)?;
        let (bound, rest) = rest.split_once(" imports bound) at ").ok_or_else(malformed)?;
        let (window, rest) = rest.split_once(" from ").ok_or_else(malformed)?;
        let (start, end) = rest.split_once("..").ok_or_else(malformed)?;
        let hex = |text: &str| text.strip_prefix("0x").and_then(|digits| u64::from_str_radix(digits, 16).ok()).ok_or_else(malformed);
        let placement = effects::Placement { start: hex(start)?, end: hex(end)?, window: hex(window)? };
        if name.is_empty() || sha1.len() != 40 || !sha1.bytes().all(|b| b.is_ascii_hexdigit()) || placement.start >= placement.end
            || placement.window.checked_add(placement.end - placement.start).is_none()
        {
            return Err(malformed());
        }
        Ok(Self { name: name.into(), sha1: sha1.into(), bound: bound.parse().map_err(|_| malformed())?, placement })
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions<'a> {
    pub frame_contract: FrameContract,
    /// Permit guarded L2 proofs through proven ABI-private, naturally aligned
    /// plain RAM spills, including callee summaries restricted by those guards,
    /// and reloads of proved callee out-writes from caller-owned frame slots.
    /// Affected memory effects are marked `guarded`.
    pub private_stack_values: bool,
    pub sample_memory: bool,
    pub cache: CacheLimits,
    /// Dedicated budgets for optional `via_call` evidence; exhaustion only truncates it.
    pub delegation: effects::DelegationLimits,
    /// Type constraint node budget per generic region solve, including retries.
    /// `None` uses the index default.
    pub max_region_nodes: Option<usize>,
    /// Bodies analyzed in place of what the image holds at these entries.
    /// Their rows, and every row that calls one directly or below, are marked
    /// `declared`; the caller must put [`DECLARED_BODY_CONTRACT`] in the header.
    pub declared: Option<&'a BTreeMap<Address, Function>>,
    /// Bodies admitted from exact proof receipts. Declared bodies take precedence.
    /// The caller records their evidence via [`PROVED_RECEIPT_CONTRACT`].
    pub proved: Option<&'a BTreeMap<Address, Function>>,
    /// Functions of other images at the addresses this one's imports are
    /// bound to: the summary each one's index exports, and where that
    /// image's own addresses go. Rows calling one directly or below are
    /// marked `linked_library`; the caller puts [`LINKED_LIBRARY_CONTRACT`]
    /// and a [`LINKED_LIBRARY_PREFIX`] line per library in the header.
    pub linked: Option<&'a BTreeMap<Address, (effects::ExportSummary, Vec<effects::Placement>)>>,
    /// Exporting image identity at each bound address, after ABI/contract checks.
    /// An anonymous binding may use other summaries but not scoped claims.
    pub linked_sources: Option<&'a BTreeMap<Address, String>>,
    /// Functions other images may call ([`build_exporting`]): their
    /// summaries are kept to the end of the build.
    pub exports: Option<&'a BTreeSet<Address>>,
    /// Record what each component leaves behind ([`Products::components`]),
    /// under this fingerprint of the tool and the build's global contracts.
    /// The digests cover the ABI's data, not its callbacks (code-pointer
    /// decoding, literal pools): the fingerprint must name the ABI.
    pub reusable: Option<&'a str>,
    /// An earlier build's records: a component whose digest one holds is not
    /// analyzed again (see `reuse`). Implies recording under its fingerprint.
    pub reuse: Option<&'a crate::ReuseTable>,
}

/// Analyze immutable canonical inputs. An admitted body may be served from
/// the cache or rediscovered; the callback must provide the same view either way.
pub fn build_with_options(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_cached(entries, abi, readonly, limits, options, cache::Cache::new(options.cache), None, None, None, load)
}

/// The summary each exported function gives callers in other images, by entry.
pub type ExportSummaries = BTreeMap<Address, effects::ExportSummary>;

/// What a build gives besides its rows.
#[derive(Debug, Default)]
pub struct Products {
    /// The summary each function of `options.exports` exports to callers in
    /// other images (none for a failed row, or one resting on a declared or
    /// receipt body).
    pub exports: ExportSummaries,
    /// What each component left behind, callees first, with
    /// `options.reusable` or `options.reuse`.
    pub components: Vec<SccRecord>,
    /// The rows rest on evicted type variants: which variants a call found
    /// resident depends on more than each component's inputs, so these
    /// records replay only into the same build (the same schedule, every
    /// record replayed, nothing analyzed).
    pub evicted: bool,
    /// The build ran out of trampoline evaluations: its code-pointer facts
    /// rest on the order it spent them in, so none of its records replay.
    pub evaluations_refused: bool,
    /// The digest of every component's digest in analysis order, failed
    /// components included.
    pub schedule: String,
}

/// Set when a build with an earlier build's records cannot rule out that a
/// build without them would evict a type variant, so would differ.
const REUSE_FALLBACK: &str = "reuse: a build without the records might evict type variants";

/// [`build_with_options`], also giving its [`Products`].
pub fn build_exporting(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile, Products), String> {
    build_products(entries, abi, readonly, limits, options, None, load)
}

/// [`build_exporting`], with [`build_with_parameter_table_seeds`]'s wave of
/// parameter-table roots where `seed_code` is given. With `options.reuse`,
/// the rows and records are those the same build without it gives: where
/// that cannot be guaranteed, it is that build.
pub fn build_products(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    seed_code: Option<&dyn Fn(Address) -> bool>,
    mut load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile, Products), String> {
    if seed_code.is_some() && readonly.is_empty() {
        return Err("parameter-table seeding requires admitted immutable data".into());
    }
    let mut products = Products::default();
    match build_cached(entries, abi, readonly, limits, options, cache::Cache::new(options.cache), seed_code, None, Some(&mut products), &mut load) {
        Err(error) if error == REUSE_FALLBACK => {
            let fingerprint = options.reuse.map(|table| table.fingerprint.as_str());
            let cold = BuildOptions { reuse: None, reusable: options.reusable.or(fingerprint), ..options };
            let mut products = Products::default();
            let (rows, mut profile) = build_cached(entries, abi, readonly, limits, cold, cache::Cache::new(options.cache), seed_code, None, Some(&mut products), &mut load)?;
            profile.reuse_fallback = true;
            Ok((rows, profile, products))
        }
        built => built.map(|(rows, profile)| (rows, profile, products)),
    }
}

/// Receives an analyzed function and the effect summary its row is recorded from.
pub type Audit<'a> = dyn FnMut(Address, &effects::Effects) + 'a;

/// [`build_with_options`], showing `audit` the effect summary each row was
/// recorded from: every region, where the row keeps flags and witnesses. A
/// function analyzed again after a failed attempt is shown again; one whose
/// row ends up failed may have been shown before the failure.
pub fn build_audited(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    audit: &mut Audit<'_>,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_cached(entries, abi, readonly, limits, options, cache::Cache::new(options.cache), None, Some(audit), None, load)
}

/// Opt in to one bounded wave of independent roots from immutable table words
/// consumed by parameter-table sites and passed by known callers. `in_code`
/// must only admit explicitly executable addresses. This does not edit the CFG
/// or use these candidates as semantic callees.
pub fn build_with_parameter_table_seeds(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    in_code: &dyn Fn(Address) -> bool,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    if readonly.is_empty() {
        return Err("parameter-table seeding requires admitted immutable data".into());
    }
    build_cached(entries, abi, readonly, limits, options, cache::Cache::new(options.cache), Some(in_code), None, None, load)
}

#[allow(clippy::too_many_arguments)]
fn build_cached(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    mut cache: cache::Cache,
    seed_code: Option<&dyn Fn(Address) -> bool>,
    mut audit: Option<&mut Audit<'_>>,
    mut products: Option<&mut Products>,
    mut load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let BuildOptions { frame_contract, private_stack_values, sample_memory, delegation, declared, proved, linked, linked_sources, exports, max_region_nodes, reusable, reuse, cache: _ } = options;
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    // Records of what each component leaves behind, under this fingerprint.
    let fingerprint = reusable.or(reuse.map(|table| table.fingerprint.as_str()));
    let max_region_nodes = max_region_nodes.unwrap_or(MAX_REGION_NODES);
    let declared_body = |entry: &Address| declared.and_then(|bodies| bodies.get(entry));
    let proved_body = |entry: &Address| proved.filter(|_| declared_body(entry).is_none()).and_then(|bodies| bodies.get(entry));
    // Replacement entries are never lifted and have no machine provenance.
    let mut load = |entry: Address| match declared_body(&entry).or_else(|| proved_body(&entry)) {
        Some(body) => {
            let mut found = Discovery::default();
            found.functions.insert(entry, body.clone());
            Ok(found)
        }
        None => load(entry),
    };
    if private_stack_values && frame_contract != FrameContract::AbiPrivateLocals {
        return Err("guarded private stack values require the ABI-private frame contract".into());
    }
    if let Some(bodies) = declared {
        for (&entry, body) in bodies {
            ir_analysis::frame::check_replacement_return(body, abi)
                .map_err(|error| format!("declared bodies: {}: {error}", address(entry)))?;
        }
    }
    let image = ReadOnlyImage::new(readonly)?;
    let image = (!image.is_empty()).then_some(&image);
    let mut peaks=memory::Tracker::new(sample_memory);
    peaks.sample("image_loaded",None,0);
    let guarded = specialization::RegisterContext { abi, image };
    let mut planning = Planning::default();
    let seed_code = seed_code.map(|in_code| (frame_contract, in_code));
    let (catalog, rejected_seeds, seeded) =
        collect_catalog(entries, limits, &mut load, &mut peaks, &mut cache, guarded, &mut planning, seed_code, fingerprint.is_some());
    let (addresses, mut catalog): (Vec<_>, Vec<_>) = catalog.into_iter().unzip();
    let start = Instant::now();
    let indices: BTreeMap<_, _> = addresses.iter().copied().zip(0..).collect();
    let trampolines: BTreeMap<Address, ir_analysis::codeptr::Trampoline> = addresses.iter().zip(&catalog)
        .filter_map(|(&a, item)| Some((a, item.trampoline.clone()?))).collect();
    let known_entry = |a: Address| indices.contains_key(&a) && !rejected_seeds.contains(&a);
    let entry_pcs: BTreeSet<u64> = indices.keys().filter(|a| !rejected_seeds.contains(*a)).map(|a| a.pc).collect();
    let known_entry_pc = |pc: u64| entry_pcs.contains(&pc);
    let code_value = |value: u64| (abi.code_pointer)(value).is_some_and(known_entry);
    let dead_transfers: BTreeSet<(Address, BlockId)> = addresses.iter().zip(&catalog)
        .flat_map(|(&a, item)| item.dead.iter().map(move |&b| (a, b))).collect();
    let dead = |a: Address, b: BlockId| dead_transfers.contains(&(a, b));
    let is_declared = |entry| declared_body(&entry).is_some();
    let evaluations = ir_analysis::codeptr::Evaluations::new(&trampolines, codeptr::MAX_TRAMPOLINE_EVALUATIONS);
    // Proved targets of trampoline calls, before the call graph is ordered: each
    // target is summarized before its caller, which imports the targets' effects
    // in place of the trampoline's transfer (see `effects::Transfers::trampolines`).
    let mut through: Vec<Vec<(BlockId, Vec<Address>)>> = vec![Vec::new(); addresses.len()];
    for (i, item) in catalog.iter_mut().enumerate() {
        if item.wire.failure.is_some() || !item.direct.iter().any(|(_, a)| trampolines.contains_key(a)) { continue; }
        let a = addresses[i];
        let start = Instant::now();
        // As in planning: a body the cache cannot give is rediscovered, so
        // the rows do not depend on the cache.
        let body = match item.canonical.as_ref().and_then(|stored| cache.body(stored)) {
            Some(f) => Some(f),
            None => {
                cache.profile.reloads += 1;
                reload_uncached(a, item, &mut load).ok().map(|(f, _)| f)
            }
        };
        item.times.lift += start.elapsed();
        let Some(body) = body else { continue };
        let start = Instant::now();
        let known = |target: Address| known_entry(target) && target != a;
        if let Ok(sites) = ir_analysis::codeptr::catalog_trampoline_targets(&body, a, abi, image, frame_contract, &evaluations, &known) {
            through[i] = sites;
        }
        item.times.abstract_analysis += start.elapsed();
    }
    let edges: Vec<Vec<usize>> = catalog.iter().zip(&through).map(|(item, through)| {
        let mut targets: Vec<_> = item.direct.iter().map(|(_, a)| a)
            .chain(through.iter().flat_map(|(_, targets)| targets))
            .filter_map(|a| indices.get(a).copied()).collect();
        targets.sort_unstable();
        targets.dedup();
        targets
    }).collect();
    let components = callee_first(&edges);
    let mut component = vec![0; addresses.len()];
    for (id, members) in components.iter().enumerate() {
        for &i in members {
            component[i] = id;
        }
    }
    let mut needed = vec![0usize; addresses.len()];
    for (i, callees) in edges.iter().enumerate() {
        if catalog[i].wire.failure.is_none() {
            for &j in callees {
                if component[i] != component[j] {
                    needed[j] += 1;
                }
            }
        }
    }
    // An exported function's summary outlives its callers in this image.
    for export in exports.into_iter().flatten() {
        if let Some(&i) = indices.get(export) { needed[i] += 1; }
    }
    let mut hints: Vec<_> = catalog.iter_mut().map(|item| std::mem::take(&mut item.guarded)).collect();
    let exact_before = planning.exact;
    let mut plan_reads = Duration::ZERO;
    let demands = specialization::plan(&mut hints, &indices, &components, &component, abi,
        |i, hints, masks, lanes| {
            let item = &mut catalog[i];
            let Some(stored) = item.canonical.as_ref() else { return; };
            let start = Instant::now();
            let body = match cache.body(stored) {
                Some(f) => Some(f),
                None => {
                    // Rediscover instead of planning without the body, so call-site demand
                    // does not depend on a transient cache failure. The cached record stays:
                    // the region pass retries it and rediscovers only if that read fails too.
                    cache.profile.reloads += 1;
                    let reloaded = reload_uncached(addresses[i], item, &mut load);
                    item.wire.diagnostics.push(match &reloaded {
                        Ok(_) => "specialization planning: canonical cache read failed; planned from a rediscovered body".into(),
                        Err(err) => format!("specialization planning: canonical cache read failed and rediscovery failed ({err}); \
                            call sites keep generic callee summaries"),
                    });
                    reloaded.ok().map(|(f, _)| f)
                }
            };
            let elapsed = start.elapsed();
            plan_reads += elapsed;
            item.times.lift += elapsed;
            let Some(f) = body else { return; };
            let start = Instant::now();
            hints.resolve(&f, guarded, masks);
            drop(f);
            let elapsed = start.elapsed();
            item.times.abstract_analysis += elapsed;
            planning.scan(lanes, elapsed);
        });
    let unplanned: Vec<bool> = hints.iter().map(|hints| !hints.planned()).collect();
    drop(hints);
    // Requests by callers that will be analyzed: only they can finish one. A caller
    // the planner did not scan may select any key of a callee it calls directly; it is
    // recorded once per call edge, not once per key, so this metadata stays linear in
    // the call graph plus the planner's own requests.
    let mut unscanned = vec![Vec::new(); addresses.len()];
    let mut unscanned_callers = vec![0usize; addresses.len()];
    // The last component among each callee's unscanned callers.
    let mut last_unscanned = vec![None::<usize>; addresses.len()];
    for (i, callees) in edges.iter().enumerate() {
        if unplanned[i] && catalog[i].wire.failure.is_none() {
            for &j in callees.iter().filter(|&&j| component[j] != component[i]) {
                unscanned[i].push(addresses[j]);
                unscanned_callers[j] += 1;
                last_unscanned[j] = last_unscanned[j].max(Some(component[i]));
            }
        }
    }
    let mut requests = vec![Vec::new(); addresses.len()];
    let mut requesters = BTreeMap::<(Address, Key), usize>::new();
    // The last component whose analysis a variant waits for: it is released
    // once that one finishes (`None`: it stays while its generic scheme does).
    let mut released_after = BTreeMap::<(Address, Key), Option<usize>>::new();
    for (j, demand) in demands.iter().enumerate() {
        for key in demand.keys() {
            // Untracked requesters: no caller can finish the variant early; it goes
            // with its generic scheme or by eviction.
            if demand.untracked() || key.is_range() {
                requesters.insert((addresses[j], key), usize::MAX);
                released_after.insert((addresses[j], key), None);
                continue;
            }
            let planned: BTreeSet<_> = demand.requesters(key)
                .filter(|&i| !unplanned[i] && catalog[i].wire.failure.is_none())
                .collect();
            for &i in &planned {
                requests[i].push((addresses[j], key));
            }
            requesters.insert((addresses[j], key), planned.len() + unscanned_callers[j]);
            released_after.insert((addresses[j], key), planned.iter().map(|&i| component[i]).max().max(last_unscanned[j]));
        }
    }
    // Content digests of the components, callees first (see `reuse`).
    let component_callees: Vec<BTreeSet<usize>> = components.iter().enumerate().map(|(id, members)| {
        members.iter().flat_map(|&i| &edges[i]).map(|&j| component[j]).filter(|&c| c != id).collect()
    }).collect();
    let linked_declares = |target| linked.and_then(|bound| bound.get(target))
        .is_some_and(|(summary, _)| summary.uses_declared_contract());
    let declares = declared.is_some_and(|bodies| !bodies.is_empty())
        || linked.is_some_and(|bound| bound.values().any(|(summary, _)| summary.uses_declared_contract()));
    let mut declared_dependencies = Vec::new();
    if declares {
        declared_dependencies.reserve_exact(components.len());
        for (members, callees) in components.iter().zip(&component_callees) {
            let depends = callees.iter().any(|&callee| declared_dependencies[callee])
                || members.iter().any(|&i| is_declared(addresses[i])
                    || catalog[i].direct.iter().any(|(_, target)| linked_declares(target)));
            declared_dependencies.push(depends);
        }
    }
    let depends_on_declarations = |entry| indices.get(&entry)
        .and_then(|&i| declared_dependencies.get(component[i])).copied().unwrap_or(false);
    let code_facts = ir_analysis::extract::CodeFacts {
        value: &code_value, dead: &dead, declared_body: &is_declared, depends_on_declarations: &depends_on_declarations,
    };
    let digests = match fingerprint {
        Some(fingerprint) => {
            use std::fmt::Write as _;
            let mut global = format!("{fingerprint}\n{frame_contract:?} {private_stack_values} {delegation:?} {max_region_nodes} {limits:?}\n").into_bytes();
            // The calling convention, beyond what the fingerprint names.
            global.extend(format!("{:?} {:?} {} {} {} {:?} {:?} {:?} {:?} {:?} {:?}\n", abi.stack_pointer, abi.program_counter, abi.stack_alignment,
                abi.call_return_stack_adjust, abi.call_stack_home, abi.pointer_width, abi.pointer_displacement, abi.return_address,
                abi.args, abi.results, abi.callee_saved).into_bytes());
            for (base, data) in readonly {
                global.extend(base.to_le_bytes());
                global.extend((data.len() as u64).to_le_bytes());
                global.extend_from_slice(data);
            }
            global.extend(format!("{addresses:?}\n{rejected_seeds:?} {seeded}\n{trampolines:?}\n{dead_transfers:?}\n").into_bytes());
            let global = reuse::hex_sha1(&global);
            let mut digests: Vec<String> = Vec::with_capacity(components.len());
            for (id, members) in components.iter().enumerate() {
                let mut text = format!("{global}\n");
                let mut sorted = members.clone();
                sorted.sort_unstable();
                for &i in &sorted {
                    let (a, item) = (addresses[i], &catalog[i]);
                    let wire = serde_json::to_string(&item.wire).map_err(|e| e.to_string())?;
                    let located: Vec<_> = item.edges.iter().map(|edge| (edge.site, &edge.wire)).collect();
                    // The variants its callers' plan admits, and the effect
                    // variants it may build for their requests: callers that
                    // share a callee compete for them, so they are part of
                    // what it exports.
                    let admitted: Vec<Key> = demands[i].requests().collect();
                    let _ = writeln!(text, "member {a:?} {:?} {wire} {located:?} {:?} {:?} {:?} {:?} {:?} {admitted:?} {} {} {} {}",
                        item.content, item.direct, item.dead, through[i], item.trampoline, item.code_discovery, needed[i] != 0,
                        exports.is_some_and(|set| set.contains(&a)), declared_body(&a).is_some(), proved_body(&a).is_some());
                    for &(_, target) in item.direct.iter().filter(|(_, target)| !indices.contains_key(target)) {
                        let _ = match linked.and_then(|bound| bound.get(&target)) {
                            Some((summary, places)) => {
                                let summary = serde_json::to_string(summary).map_err(|e| e.to_string())?;
                                writeln!(text, "linked {target:?} {summary} {places:?} {:?}", linked_source(target))
                            }
                            None => writeln!(text, "external {target:?}"),
                        };
                    }
                }
                for &callee in &component_callees[id] {
                    let _ = writeln!(text, "callee {}", digests[callee]);
                }
                // Which of its callees' variants stay resident while it is
                // analyzed: other callers' plans decide when they go.
                let callees: BTreeSet<usize> = sorted.iter().flat_map(|&i| &edges[i]).copied().filter(|&j| component[j] != id).collect();
                for j in callees {
                    let resident: Vec<Key> = demands[j].keys()
                        .filter(|&key| released_after.get(&(addresses[j], key)).is_some_and(|last| last.is_none_or(|last| last >= id)))
                        .collect();
                    if !resident.is_empty() {
                        let _ = writeln!(text, "resident {:?} {resident:?}", addresses[j]);
                    }
                }
                digests.push(reuse::hex_sha1(text.as_bytes()));
            }
            digests
        }
        None => Vec::new(),
    };
    // Every component's digest in analysis order, failed ones too: two
    // builds with the same schedule analyze the same inputs in the same order.
    let schedule = fingerprint.map(|_| reuse::hex_sha1(digests.join("\n").as_bytes()));
    // A component nothing analyzes (all its members failed before analysis) needs no record.
    let analyzable: Vec<bool> = components.iter().map(|members| members.iter().any(|&i| catalog[i].wire.failure.is_none())).collect();
    let old: BTreeMap<&str, &SccRecord> = reuse.iter().flat_map(|table| &table.components).map(|record| (record.digest.as_str(), record)).collect();
    let known: Vec<bool> = digests.iter().zip(&analyzable).map(|(digest, &analyzable)| !analyzable || old.contains_key(digest.as_str())).collect();
    let mut again = if reuse.is_some() { reuse::analyzed_again(&known, &component_callees) } else { vec![true; components.len()] };
    let analyzing = again.iter().zip(&analyzable).any(|(&again, &analyzable)| again && analyzable);
    let mut replaying = again.iter().zip(&analyzable).any(|(&again, &analyzable)| !again && analyzable);
    let mut replayed: Vec<&SccRecord> = digests.iter().zip(&again).zip(&analyzable)
        .filter(|((_, again), analyzable)| !**again && **analyzable).map(|((digest, _), _)| old[digest.as_str()]).collect();
    // Every record replays, nothing is analyzed, and the schedule is the
    // earlier one's: this is the build that wrote the records.
    let same_build = !analyzing && replayed.len() == old.len() && reuse.is_some_and(|table| Some(&table.schedule) == schedule.as_ref());
    // An earlier build that evicted type variants left rows resting on which
    // variants their calls found resident: another build may not find the
    // same ones. An earlier build that ran out of trampoline evaluations left
    // code-pointer facts resting on the order it spent them in: none of it
    // replays.
    let declined = replaying && reuse.is_some_and(|table| table.evaluations_refused || table.evicted && !same_build);
    if declined {
        again.fill(true);
        replaying = false;
        replayed.clear();
    }
    // Variant nodes the replayed components installed: a build without the
    // records holds them too, so they count against its eviction budget.
    let replayed_nodes = replayed.iter().fold(0usize, |sum, record| sum.saturating_add(record.variant_nodes));
    let replayed_lookups = replayed.iter().fold(0usize, |sum, record| sum.saturating_add(record.trampoline_lookups));
    let mut records: Vec<SccRecord> = Vec::new();
    let mut cached_exports = BTreeMap::<Address, Option<effects::ExportSummary>>::new();
    let mut shared = Times {
        aggregation: start.elapsed().saturating_sub(plan_reads + (planning.exact - exact_before)),
        ..Default::default()
    };
    let mut profile = RunProfile {
        requested_roots: entries.len(),
        specialization_plan_exact_functions: planning.functions,
        specialization_plan_exact_lanes: planning.lanes,
        specialization_plan_uncached_functions: planning.uncached,
        specialization_plan_exact_us: us(planning.exact),
        ..Default::default()
    };
    let mut schemes = BTreeMap::<Address, Scheme>::new();
    let mut specialization = specialization::Counts::default();
    let mut variants = VariantCache::default();
    let mut imports = BTreeMap::<Address, Effects>::new();
    // Calls bound to another image's exports take the summaries its index exports.
    for (&at, (summary, placement)) in linked.into_iter().flatten() {
        if indices.contains_key(&at) {
            return Err(format!("linked import {at:?} is also a function of this image"));
        }
        let (effects, scheme) = summary.import_with_source(placement, linked_source(at))?;
        imports.insert(at, effects);
        schemes.insert(at, scheme);
    }
    // Summaries of imported callees with proved entry intervals; see
    // `specialization::footprints`.
    let mut footprint_variants = effects::Variants::new();
    let mut caller_use = BTreeMap::<Address, CallerUse>::new();
    let mut caller_arguments = BTreeMap::<Address, BTreeMap<u16, record::ArgumentUse>>::new();
    for item in &catalog {
        // Continuation reads at computed-call sites, and at transfers whose target is
        // only witnessed or hinted as an entry, are not aggregated (as at indirect sites
        // below): caller-dead conclusions for their targets would not cover them.
        let computed = item.edges.iter()
            .filter(|e| e.wire.kind.independent_target())
            .map(|e| (e.site, Address::from(e.wire.target)))
            .filter(|&(site, target)| !site.is_some_and(|block| item.direct.contains(&(block, target))))
            .map(|(_, target)| target);
        let failed = item.direct.iter().filter(|_| item.wire.failure.is_some()).map(|&(_, callee)| callee);
        for callee in failed.chain(computed) {
            caller_use.entry(callee).or_default().incomplete = true;
        }
    }
    let export_set = exports;
    for (id, mut members) in components.into_iter().enumerate() {
        members.retain(|&i| catalog[i].wire.failure.is_none());
        if members.is_empty() {
            continue;
        }
        members.sort_unstable();
        profile.largest_scc = profile.largest_scc.max(members.len());
        for &i in &members {
            catalog[i].scc_members = members.len();
        }
        let mut exports = BTreeMap::<Address, Scheme>::new();
        let mut effect_exports = BTreeMap::new();
        let mut footprint_exports = Vec::new();
        let mut passed = Vec::new();
        let mut staged_variants = VecDeque::new();
        let mut staged_nodes = 0;
        let mut scc_uses = BTreeMap::<Address, CallerUse>::new();
        let mut scc_nodes = 0;
        let mut scc_lookups = 0usize;
        let replayed = (!again[id]).then(|| old[digests[id].as_str()]);
        if let Some(record) = replayed {
            // An earlier build analyzed the same inputs: take what it left behind.
            profile.reused_sccs += 1;
            if !record.entries().eq(members.iter().map(|&i| Pc::from(addresses[i]))) {
                return Err(format!("reuse record {} names other members", record.digest));
            }
            for (member, &i) in record.members.iter().zip(&members) {
                let item = &mut catalog[i];
                item.wire = member.row.clone();
                item.edges = member.edges.iter().map(|(site, wire)| LocatedEdge { site: *site, wire: wire.clone() }).collect();
                item.code = member.code.clone();
                if export_set.is_some_and(|set| set.contains(&addresses[i])) {
                    cached_exports.insert(addresses[i], member.export.clone());
                }
            }
            scc_uses.clone_from(&record.uses);
            passed = record.passed.iter().map(|p| (p.callee, p.register, p.value, p.place)).collect();
        } else {
            profile.reanalyzed_sccs += 1;
            let resident = reload(&members, &addresses, &mut catalog, &mut load, &mut peaks, &mut cache);
            // `Ok(None)`: the members' own bodies, reloaded for this attempt.
            let mut analyze = |members: &[usize], resident: Result<Option<&Resident>, String>, fallback: bool| {
                let reloaded;
                let resident = match resident {
                    Ok(Some(resident)) => Ok(resident),
                    Ok(None) => {
                        reloaded = reload(members, &addresses, &mut catalog, &mut load, &mut peaks, &mut cache);
                        reloaded.as_ref().map_err(String::clone)
                    }
                    Err(error) => Err(error),
                };
                let wanted = members.iter().filter(|&&i| needed[i] != 0).map(|&i| addresses[i]).collect();
                let mut attempt_exports = BTreeMap::new();
                let mut analysis_times = AnalysisTimes::default();
                let mut joint = Times::default();
                let mut region_nodes = None;
                let selection_counts = (specialization.used, specialization.fallback, specialization.witnesses.len());
                let result: Result<(), String> = (|| {
                    let (fs, sources) = resident?;
                    let analysis = module::analyze_region(fs, abi, max_region_nodes, sources, image,
                        module::Region {
                            imports: &schemes, wanted: &wanted, exports: &mut attempt_exports, times: &mut analysis_times,
                            frame_contract, guard: None, counts: &mut specialization, code: Some(&code_facts), footprint_only: false,
                        });
                    for (callee, key) in specialization.uses.drain(..) {
                        variants.touch(callee, key);
                    }
                    peaks.sample("type_region", Some(addresses[members[0]]), members.len());
                    let mut analysis = analysis?;
                    profile.largest_nodes = profile.largest_nodes.max(analysis.constraints.count);
                    region_nodes = Some(analysis.constraints.count);
                    let start = Instant::now();
                    let transfers = effects::Transfers {
                        private_stack_values,
                        incomplete: members.iter().filter(|&&i| catalog[i].wire.local_unresolved).map(|&i| addresses[i]).collect(),
                        dead: members.iter().flat_map(|&i| {
                            let a = addresses[i];
                            catalog[i].dead.iter().map(move |&b| (a, b))
                        }).collect(),
                        proved_receipts: members.iter().map(|&i| addresses[i]).filter(|a| proved_body(a).is_some()).collect(),
                        trampolines: members.iter().flat_map(|&i| {
                            let a = addresses[i];
                            through[i].iter().map(move |(block, targets)| ((a, *block), targets.clone()))
                        }).collect(),
                    };
                    let records = effects::summarize_region_with_variants(fs, &analysis, abi, &imports, Some(&footprint_variants),
                        &transfers, sources, delegation)
                        .and_then(|mut region| {
                        let mut records = record::summarize(fs, sources, &analysis, &region, abi.pointer_width)?;
                        let effects = &mut region.effects;
                        // Finish every fallible step before writing rows or accumulating caller evidence.
                        if !fs.keys().eq(records.keys()) {
                            return Err("summary extraction did not cover the resident region".into());
                        }
                        for site in region.range_uses.into_iter().take(effects::MAX_RANGE_USES - profile.range_effect_uses.len()) {
                            let source = sources.get(&site.caller).and_then(|p| p.get(&ir_core::provenance::Site::Term(site.block)))
                                .and_then(|bundle| bundle.last()).map(|inst| inst.address.into());
                            profile.range_effect_uses.push(RangeEffectWitness {
                                caller: site.caller.into(), callee: site.callee.into(), source, block: site.block.0,
                                arg: site.key.reg.0, width: site.key.width.bits(), unsigned: site.key.bounds(),
                                bounded_read: site.bounded_read, bounded_write: site.bounded_write,
                            });
                        }
                        for &i in members {
                            let a = addresses[i];
                            let start = Instant::now();
                            let reads = record::continuation_reads(&fs[&a], a, &analysis, abi,
                                |target| effects.get(&target).or_else(|| imports.get(&target)));
                            let item = &mut catalog[i];
                            let ranges = &analysis.ranges[&a];
                            for &(block, callee) in &item.direct {
                                let uses = scc_uses.entry(callee).or_default();
                                // Evidence resting on another image's summary has no
                                // premise the callee's row can state: it is withheld.
                                if effects.get(&a).is_some_and(|summary| summary.linked) {
                                    uses.incomplete = true;
                                    continue;
                                }
                                uses.known = true;
                                uses.unobserved |= record::holds_unmodeled(&fs[&a]);
                                uses.declared |= effects.get(&a).is_some_and(|summary| summary.declared);
                                uses.proved_receipt |= effects.get(&a).is_some_and(|summary| summary.proved_receipt);
                                if let Some(reads) = reads.get(&block) {
                                    uses.observed.extend(reads);
                                } else {
                                    uses.incomplete = true;
                                }
                                // What this reachable site holds in the registers its callee may read.
                                if ranges.reachable(block) && let Some(call) = analysis.calls.get(&(a, block)) {
                                    let places = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                                    for &reg in call.signature.inputs.keys() {
                                        let place = places.iter().find(|(at, _)| *at == reg).map(|&(_, place)| place);
                                        passed.push((callee, reg.0, ranges.register(block, reg), place));
                                    }
                                }
                            }
                            for edge in &mut item.edges {
                                if edge.wire.kind.is_call()
                                    && let Some(regs) = edge.site.and_then(|b| reads.get(&b)) {
                                    edge.wire.reads = Some(regs.clone());
                                }
                            }
                            let mut summary = records.remove(&a).expect("checked coverage");
                            // A Thumb BL has two provenance halfwords. Discovery knows
                            // which PC issued the call; a leaf-site bundle alone does not.
                            if summary.delegated_accesses.iter().any(|d| d.access.source.is_none()) {
                                let mut sites = BTreeMap::new();
                                for edge in &item.edges {
                                    if edge.wire.kind == EdgeKind::Direct && let Some(block) = edge.site {
                                        sites.entry((block.0, edge.wire.target))
                                            .and_modify(|pc| {
                                                if *pc != Some(edge.wire.source) { *pc = None; }
                                            })
                                            .or_insert(Some(edge.wire.source));
                                    }
                                }
                                for d in &mut summary.delegated_accesses {
                                    if d.access.source.is_none() {
                                        d.access.source = sites.get(&(d.block, d.callee)).copied().flatten();
                                    }
                                }
                            }
                            summary.name = std::mem::take(&mut item.wire.name);
                            summary.unknown_callers = true; // No closed-world claim for ROM entry targets.
                            summary.local_unresolved = item.wire.local_unresolved;
                            summary.diagnostics.append(&mut item.wire.diagnostics);
                            item.wire = summary;
                            let shared = codeptr::Shared { abi, image, entry: &known_entry, entry_pc: &known_entry_pc, trampolines: &evaluations };
                            evaluations.watch();
                            item.code = Some(codeptr::collect(a, &fs[&a], &analysis, sources, &shared, std::mem::take(&mut item.code_discovery)));
                            scc_lookups = scc_lookups.saturating_add(evaluations.watched());
                            item.times.aggregation += start.elapsed();
                        }
                        if let Some(audit) = audit.as_deref_mut() {
                            for (a, summary) in effects.iter() {
                                audit(*a, summary);
                            }
                        }
                        // Footprint refinement needs this attempt's own generic effects.
                        // Give it a scratch map with only those and the earlier components.
                        let mut scratch = fallback.then(|| std::mem::take(&mut imports));
                        let visible = scratch.as_mut().unwrap_or(&mut imports);
                        for a in &wanted {
                            let mut import = effects.remove(a).expect("effect coverage").for_import();
                            // Export loss blocks consumers, not the resident body's own effects.
                            catalog[indices[a]].wire.unknown_causes = import.unknown_causes;
                            // What a caller takes from here it takes from the declared body.
                            import.declared |= declared_body(a).is_some();
                            visible.insert(*a, import);
                        }
                        Ok(scratch)
                    });
                    joint.aggregation += start.elapsed().saturating_sub(
                        members.iter().map(|&i| catalog[i].times.aggregation).sum::<Duration>());
                    let scratch = records?;
                    let visible = scratch.as_ref().unwrap_or(&imports);
                    let frames = std::mem::take(&mut analysis.frames);
                    drop(analysis);
                    let empty_sources = Provenance::new();
                    for &i in members {
                        let addr = addresses[i];
                        if let Some(export) = attempt_exports.get_mut(&addr) {
                            let installed = specialization::build(specialization::Build {
                                addr, function: &fs[&addr], source: sources.get(&addr).unwrap_or(&empty_sources),
                                context: guarded, frame: &frames[&addr], private_stack_values,
                                demand: &demands[i], imports: &schemes, code: Some(&code_facts),
                            }, export, &mut analysis_times, &mut specialization);
                            for (callee, key) in specialization.uses.drain(..) {
                                variants.touch(callee, key);
                            }
                            for (key, nodes) in installed {
                                scc_nodes += nodes;
                                let requesters = requesters.get(&(addr, key)).copied().unwrap_or(0);
                                if fallback {
                                    staged_variants.push_back((addr, key, nodes, requesters));
                                    staged_nodes += nodes;
                                } else {
                                    variants.install(addr, key, nodes, requesters);
                                }
                            }
                            if fallback {
                                // Keep earlier imports fixed across singleton attempts.
                                // Only staged variants may make room for a new one.
                                while variants.held + staged_nodes > MAX_HELD_NODES {
                                    let (callee, key, nodes, _) = staged_variants.pop_front().expect("over staged budget");
                                    let scheme = attempt_exports.get_mut(&callee).or_else(|| exports.get_mut(&callee));
                                    scheme.expect("staged scheme").evict(key);
                                    staged_nodes -= nodes;
                                    variants.evicted += 1;
                                }
                                variants.peak = variants.peak.max(variants.held + staged_nodes);
                            } else {
                                variants.fit(&mut [&mut schemes, &mut attempt_exports]);
                            }
                        }
                        // Effect variants live exactly as long as their generic summary
                        // and take no part in the type variants' resident bound.
                        if let Some(export) = attempt_exports.get(&addr) && visible.contains_key(&addr) {
                            let against = specialization::Footprints { imports: visible, variants: &footprint_variants, limits: delegation };
                            let built = specialization::footprints(specialization::Build {
                                addr, function: &fs[&addr], source: sources.get(&addr).unwrap_or(&empty_sources),
                                context: guarded, frame: &frames[&addr], private_stack_values,
                                demand: &demands[i], imports: &schemes, code: Some(&code_facts),
                            }, export, against, &mut analysis_times);
                            if !built.is_empty() {
                                profile.specialization_footprints += built.len();
                                profile.specialization_range_footprints += built.keys().filter(|key| key.is_range()).count();
                                footprint_exports.push((addr, built));
                            }
                        }
                    }
                    if let Some(mut scratch) = scratch {
                        for a in &wanted {
                            effect_exports.insert(*a, scratch.remove(a).expect("effect export"));
                        }
                        imports = scratch;
                    }
                    Ok(())
                })();
                peaks.sample("record_region", Some(addresses[members[0]]), members.len());
                joint.abstract_analysis = analysis_times.shared.abstract_analysis;
                joint.retypd = analysis_times.shared.retypd;
                profile.kernel_solve_us += us(analysis_times.kernel_solve);
                profile.exact_region_attempts += analysis_times.attempts.exact_regions;
                profile.widened_region_retries += analysis_times.attempts.widened_retries;
                profile.successful_omission_recoveries += analysis_times.attempts.omission_recoveries;
                profile.inherited_widening_without_retry += analysis_times.attempts.inherited_widening_without_retry;
                let phases = &analysis_times.phases;
                profile.rule_setup_us += us(phases.rule_setup);
                profile.variance_closure_us += us(phases.variance_closure);
                profile.affine_projection_us += us(phases.affine_projection);
                profile.sketch_record_us += us(phases.sketch_record);
                profile.scalar_evidence_us += us(phases.scalar_evidence);
                profile.scheme_projection_us += us(analysis_times.scheme_projection);
                for &i in members {
                    catalog[i].materialized_nodes = region_nodes;
                }
                if let [only] = members {
                    catalog[*only].times.include(&joint);
                } else {
                    profile.shared_components.push(ComponentProfile {
                        members: members.iter().map(|&i| addresses[i].into()).collect(),
                        shared_abstract_us: us(joint.abstract_analysis),
                        shared_retypd_us: us(joint.retypd),
                        shared_aggregation_us: us(joint.aggregation),
                    });
                    shared.include(&joint);
                }
                for (addr, times) in analysis_times.functions {
                    let item = &mut catalog[indices[&addr]];
                    item.times.abstract_analysis += times.abstract_analysis;
                    item.times.retypd += times.retypd;
                }
                if result.is_ok() {
                    for (list, count, note) in [
                        (&analysis_times.reduced_summaries, &mut profile.reduced_summaries,
                            "type summary reduced: callers get it without its oversized callee summaries"),
                        (&analysis_times.withheld_summaries, &mut profile.withheld_summaries,
                            "type summary withheld: callers analyze calls to it without its type constraints"),
                        (&analysis_times.partial_regions, &mut profile.partial_regions,
                            "type analysis is partial: callee type constraints were withheld or reduced for a budget"),
                        (&analysis_times.widened_regions, &mut profile.widened_regions,
                            "type analysis is widened: the region or an import omitted offsets from repeated shifts in affine cycles"),
                    ] {
                        for addr in list.iter().collect::<BTreeSet<_>>() {
                            *count += 1;
                            catalog[indices[addr]].wire.diagnostics.push(note.into());
                        }
                    }
                    if fallback {
                        exports.extend(attempt_exports);
                    } else {
                        exports = attempt_exports;
                    }
                } else {
                    (specialization.used, specialization.fallback, _) = selection_counts;
                    specialization.witnesses.truncate(selection_counts.2);
                    specialization.uses.clear();
                    for (&addr, scheme) in &attempt_exports {
                        for key in scheme.variant_keys() {
                            variants.forget(addr, key);
                        }
                    }
                }
                result
            };
            let mut failed = Vec::new();
            let outcome = match resident {
                // Too large to hold together: each member alone, from its own body.
                Err(error) if members.len() > 1 => {
                    for &i in &members {
                        if let Err(alone_error) = analyze(std::slice::from_ref(&i), Ok(None), true) {
                            failed.push((i, format!("SCC analysis: {error}; singleton analysis: {alone_error}")));
                        }
                    }
                    Ok(Some(error))
                }
                Err(error) => analyze(&members, Err(error), false).map(|()| None),
                Ok(mut resident) => (|| {
                    let Err(error) = analyze(&members, Ok(Some(&resident)), false) else { return Ok(None) };
                    if members.len() == 1 {
                        return Err(error);
                    }
                    let mut alone = Resident::default();
                    for &i in &members {
                        let addr = addresses[i];
                        alone.0.insert(addr, resident.0.remove(&addr).expect("reloaded body"));
                        if let Some(source) = resident.1.remove(&addr) {
                            alone.1.insert(addr, source);
                        }
                        if let Err(alone_error) = analyze(std::slice::from_ref(&i), Ok(Some(&alone)), true) {
                            failed.push((i, format!("SCC analysis: {error}; singleton analysis: {alone_error}")));
                        }
                        alone.0.clear();
                        alone.1.clear();
                    }
                    Ok(Some(error))
                })(),
            };
            match outcome {
                Ok(Some(error)) => {
                    profile.scc_fallback_functions += members.len();
                    let note = format!("SCC fallback: the joint analysis of {} mutually recursive functions failed ({error}); \
                        retried alone with calls to other members of the cycle treated as unknown calls", members.len());
                    for &i in &members {
                        catalog[i].wire.diagnostics.push(note.clone());
                        for &j in edges[i].iter().filter(|&&j| component[j] == id) {
                            scc_uses.entry(addresses[j]).or_default().incomplete = true;
                        }
                    }
                }
                Ok(None) => {}
                Err(error) => failed.extend(members.iter().map(|&i| (i, format!("SCC analysis: {error}")))),
            }
            for (i, error) in failed {
                let item = &mut catalog[i];
                item.failed(error);
                for &(_, target) in &item.direct {
                    scc_uses.entry(target).or_default().incomplete = true;
                }
            }
        }
        // What this component leaves behind, as a later build replays it.
        let record = fingerprint.is_some().then(|| match replayed {
            Some(record) => record.clone(),
            None => SccRecord {
                digest: digests[id].clone(),
                members: members.iter().map(|&i| reuse::MemberRecord {
                    row: catalog[i].wire.clone(),
                    edges: catalog[i].edges.iter().map(|edge| (edge.site, edge.wire.clone())).collect(),
                    code: catalog[i].code.clone(),
                    export: None,
                }).collect(),
                uses: scc_uses.clone(),
                passed: passed.iter().map(|&(callee, register, value, place)| reuse::Passed { callee, register, value, place }).collect(),
                variant_nodes: scc_nodes,
                trampoline_lookups: scc_lookups,
            },
        });
        for (callee, uses) in &scc_uses {
            caller_use.entry(*callee).or_default().merge(uses);
        }
        for (addr, key, nodes, requesters) in staged_variants {
            variants.install(addr, key, nodes, requesters);
        }
        schemes.append(&mut exports);
        imports.extend(effect_exports);
        footprint_variants.extend(footprint_exports);
        for (callee, reg, value, place) in passed {
            caller_arguments.entry(callee).or_default().entry(reg).or_default().observe(value, place);
        }
        for &i in &members {
            variants.finished(&mut [&mut schemes], &requests[i]);
            variants.finished_callees(&mut [&mut schemes], &unscanned[i]);
        }
        for i in members {
            // Failed or oversized SCCs may leave artifacts that were never materialized.
            catalog[i].canonical = None;
            for &j in &edges[i] {
                if component[j] != id {
                    needed[j] -= 1;
                    if needed[j] == 0 {
                        if let Some(scheme) = schemes.remove(&addresses[j]) {
                            for key in scheme.variant_keys() {
                                variants.forget(addresses[j], key);
                            }
                        }
                        imports.remove(&addresses[j]);
                        footprint_variants.remove(&addresses[j]);
                    }
                }
            }
        }
        records.extend(record);
        // Without the records, a build would also hold the variants the
        // replayed components installed: it may not evict where this one did
        // not. (Where every record replays, this is the build that wrote them.)
        if replaying && !same_build && (variants.evicted > 0 || variants.peak.saturating_add(replayed_nodes) > MAX_HELD_NODES) {
            return Err(REUSE_FALLBACK.into());
        }
    }
    profile.reuse_fallback = declined;
    let mut export_summaries = BTreeMap::new();
    for export in exports.into_iter().flatten() {
        let scheme = schemes.remove(export);
        for key in scheme.iter().flat_map(|scheme| scheme.variant_keys().collect::<Vec<_>>()) {
            variants.forget(*export, key);
        }
        let summary = imports.get(export).filter(|e| !e.proved_receipt).zip(scheme.as_ref())
            .and_then(|(effects, scheme)| {
                if effects.declared || scheme.return_values().remainder_claims().any(|claim| claim.scoped.basis.depends_on_declarations) {
                    effects::ExportSummary::declared_remainders(scheme, abi)
                } else {
                    Some(effects::ExportSummary::new(effects, scheme))
                }
            })
            .or_else(|| cached_exports.remove(export).flatten());
        export_summaries.insert(*export, summary);
    }
    for member in records.iter_mut().flat_map(|record| &mut record.members) {
        if let Some(summary) = export_summaries.get(&member.row.entry.into()) {
            member.export.clone_from(summary);
        }
    }
    if let Some(products) = products.as_deref_mut() {
        products.exports = export_summaries.into_iter().filter_map(|(export, summary)| Some((export, summary?))).collect();
        // Replayed rows rest on the evictions of the build that recorded them.
        products.evicted = variants.evicted > 0 || (replaying && reuse.is_some_and(|table| table.evicted));
        products.components = records;
        products.schedule = schedule.unwrap_or_default();
    }
    debug_assert_eq!(variants.held, 0);
    profile.specialization_built = specialization.built;
    profile.specialization_used = specialization.used;
    profile.specialization_fallback = specialization.fallback;
    profile.specialization_solver_nodes = specialization.solver_nodes;
    profile.specialization_peak_held_nodes = variants.peak;
    profile.specialization_evicted = variants.evicted;
    profile.specialization_released = variants.released;
    profile.specialization_kernel_us = us(specialization.kernel_solve);
    profile.specialization_witnesses = specialization.witnesses.into_iter().map(|w| SpecializationWitness {
        caller: w.caller.into(), callee: w.callee.into(), source: w.source.into(),
        arg: w.key.reg.0, width: w.key.width.bits(),
        value: (!w.key.is_range()).then(|| w.key.bounds().0),
        unsigned: w.key.is_range().then(|| w.key.bounds()),
    }).collect();
    profile.rss_sampling_us=us(peaks.overhead);
    profile.high_water=peaks.samples;
    profile.canonical_cache = cache.finish();
    let collected: BTreeMap<Address, codeptr::Collected> = addresses.iter().zip(catalog.iter_mut())
        .filter_map(|(&a, item)| Some((a, item.code.take()?))).collect();
    let marked = |a: Address| {
        let row = indices.get(&a).map(|&i| &catalog[i].wire);
        crate::CodePtrConditions {
            declared_body: declared_body(&a).is_some() || row.is_some_and(|row| row.declared),
            proved_receipt: proved_body(&a).is_some() || row.is_some_and(|row| row.proved_receipt),
            linked_library: row.is_some_and(|row| row.linked_library),
            ..Default::default()
        }
    };
    let joined = codeptr::join(&collected, &evaluations, &known_entry, image, &marked);
    // Trampoline evaluations share one budget. A replayed component's lookups
    // were spent before; this build spends them at the join, if at all. Without
    // a refusal in a build without the records, the order changes nothing.
    // (The build that wrote them did not refuse.)
    let refused = evaluations.counts().1 > 0;
    if replaying && (refused || !same_build && evaluations.spent().saturating_add(replayed_lookups) > codeptr::MAX_TRAMPOLINE_EVALUATIONS) {
        return Err(REUSE_FALLBACK.into());
    }
    if let Some(products) = products {
        products.evaluations_refused = refused;
    }
    // Continuation reads are not analyzed at indirect call sites: caller-dead
    // conclusions for their targets would not cover these callers, written or not.
    for &target in &joined.targets {
        caller_use.entry(target).or_default().incomplete = true;
    }
    for (a, edges) in joined.edges {
        catalog[indices[&a]].wire.calls.extend(edges);
    }
    for (a, sites) in joined.records { catalog[indices[&a]].wire.indirect_sites = Some(sites); }
    profile.indirect = joined.profile;
    profile.indirect.parameter_seeded = seeded;
    profile.sat_dead_transfers = catalog.iter().map(|item| item.dead.len()).sum();
    for (address, item) in addresses.iter().zip(&mut catalog) {
        if declared_body(address).is_some() {
            (item.wire.declared, item.wire.declared_here) = (true, true);
            // In a declared body the only unconstrained memory addresses
            // represent the declaration's explicit `unknown` footprint.
            for causes in [&mut item.wire.unknown_causes.read, &mut item.wire.unknown_causes.write] {
                if causes.contains(crate::UnknownCause::NonAffineAddress) {
                    causes.remove(crate::UnknownCause::NonAffineAddress);
                    causes.insert(crate::UnknownCause::DeclaredMemory);
                }
            }
            for sites in [&mut item.wire.unknown_sites.read, &mut item.wire.unknown_sites.write] {
                for site in sites.iter_mut().filter(|site| site.cause == crate::UnknownCause::NonAffineAddress) {
                    site.cause = crate::UnknownCause::DeclaredMemory;
                }
                sites.sort_unstable_by_key(|site| (site.block, site.op.map_or(u64::MAX, u64::from), site.cause));
                sites.dedup();
            }
        }
        if proved_body(address).is_some() {
            (item.wire.proved_receipt, item.wire.proved_receipt_here) = (true, true);
        }
    }
    Ok(finalize(catalog, &indices, &caller_use, &caller_arguments, &shared, profile))
}
