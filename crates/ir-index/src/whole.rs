//! Image-wide analysis: retain the call catalog, but only one SCC's bodies and solver state
//! per worker. Components run callee-first (see `schedule`): each reads only what its
//! callees published, so `--jobs` changes neither rows nor records.
mod cache;
mod codeptr;
pub use codeptr::IndirectProfile;
pub(crate) use codeptr::{MAX_DISPATCH_WORDS, MAX_FIELD_COMPARISONS, MAX_FUNCTION_EDGES, MAX_WRITERS_PER_SITE};
mod record;
mod reuse;
pub(crate) use reuse::archive;
pub mod rtti;
pub use reuse::{ReuseMisses, SccRecord};
mod schedule;
#[cfg(test)]
mod tests;

use ir_analysis::{discover::{Diagnostic, DiagnosticKind, Discovery, EdgeEvidence, Limits, ObservedTargetKind}, effects::{self, Effects}, extract::destination, frame::FrameContract, module::{self, AnalysisTimes, Scheme, components::callee_first}, project::{TargetKind, TargetOrigin}, specialization::{self, Key}};
use crate::{CallEdge, EdgeKind, FunctionSummary};
use ir_analysis::Pc;
use crate::FlowRejection;
use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, Term}, provenance::{Address, Provenance, Site}};
use ir_passes::ReadOnlyImage;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ops::{Index, IndexMut},
    sync::{Arc, Mutex, PoisonError, atomic::{AtomicBool, AtomicUsize, Ordering}},
    time::{Duration, Instant},
};

const MAX_REGION_NODES: usize = 100_000;
// Reject an oversized SCC before accumulating bodies or building constraints.
const MAX_REGION_ITEMS: usize = 200_000;

mod memory;
pub use cache::{CacheLimits, CacheProfile};
pub use codeptr::leaf::{LeafVtableEntry, LeafVtables};
pub use memory::HighWater;

/// What finished components published for their callers: generic type schemes
/// with every type variant built for them, generic effect summaries and
/// footprint variants. A callee's entries go once its last calling component
/// has finished (exports stay to the end), so every caller sees all of its
/// variants: which variants a call finds cannot depend on the schedule. One
/// function's own variants are bounded by [`specialization::MAX_HELD_NODES`] when it builds them.
#[derive(Default)]
struct Published {
    schemes: BTreeMap<Address, Arc<Scheme>>,
    imports: effects::ImportedEffects,
    footprints: effects::Variants,
    /// Variant nodes of the published schemes, and their high-water mark.
    held: usize,
    peak: usize,
    /// Variants dropped with their generic scheme.
    released: usize,
}

/// What one component gives the run, merged in the callee-first order.
#[derive(Default)]
struct ComponentOutput {
    record: Option<Box<SccRecord>>,
    uses: BTreeMap<Address, CallerUse>,
    passed: Vec<Passed>,
    cached_exports: Vec<(Address, Option<effects::ExportSummary>)>,
    profile: RunProfile,
    shared: Times,
    counts: specialization::Counts,
    audited: Vec<(Address, Effects)>,
}
use reuse::Passed;

/// One component's catalog entries, out of the shared slots while it is analyzed.
struct Members(Vec<(usize, CatalogEntry)>);

impl Members {
    fn take(slots: &[Mutex<Option<CatalogEntry>>], ids: &[usize]) -> Self {
        Self(ids.iter().map(|&i| (i, schedule::lock(&slots[i]).take().expect("a catalog entry is analyzed once"))).collect())
    }

    fn restore(self, slots: &[Mutex<Option<CatalogEntry>>]) {
        for (i, item) in self.0 {
            *schedule::lock(&slots[i]) = Some(item);
        }
    }
}

/// What analysis attempts on a component's members change: their catalog
/// entries, the callees' effects they see (plus, outside a fallback, the
/// members' own), and what they give the component.
struct Attempt<'e> {
    catalog: Members,
    imports: effects::ImportedEffects,
    exports: BTreeMap<Address, Scheme>,
    effect_exports: effects::ImportedEffects,
    footprint_exports: Vec<(Address, BTreeMap<Key, Effects>)>,
    profile: RunProfile,
    shared: Times,
    specialization: specialization::Counts,
    scc_uses: BTreeMap<Address, CallerUse>,
    passed: Vec<Passed>,
    audited: Vec<(Address, Effects)>,
    scc_nodes: usize,
    scc_lookups: usize,
    evaluations: ir_analysis::codeptr::Evaluations<'e>,
}

impl<'e> Attempt<'e> {
    fn new(catalog: Members, imports: effects::ImportedEffects, evaluations: ir_analysis::codeptr::Evaluations<'e>) -> Self {
        Self {
            catalog, imports, evaluations, exports: BTreeMap::new(), effect_exports: BTreeMap::new(), footprint_exports: Vec::new(),
            profile: RunProfile::default(), shared: Times::default(), specialization: specialization::Counts::default(),
            scc_uses: BTreeMap::new(), passed: Vec::new(), audited: Vec::new(), scc_nodes: 0, scc_lookups: 0,
        }
    }

    /// A fresh attempt on member `i` alone; it takes the member's catalog entry
    /// until [`Self::absorb`] returns it. Its callee effects are filled in only
    /// while it runs (see `alone` in the build).
    fn split(&mut self, i: usize, evaluations: ir_analysis::codeptr::Evaluations<'e>) -> Self {
        let at = self.catalog.0.iter().position(|(id, _)| *id == i).expect("a member of the component");
        let entry = self.catalog.0.swap_remove(at);
        Self::new(Members(vec![entry]), BTreeMap::new(), evaluations)
    }

    /// Take back a split attempt's catalog entries and what it gives the component.
    fn absorb(&mut self, other: Self) {
        self.catalog.0.extend(other.catalog.0);
        self.catalog.0.sort_unstable_by_key(|(id, _)| *id);
        self.exports.extend(other.exports);
        self.effect_exports.extend(other.effect_exports);
        self.footprint_exports.extend(other.footprint_exports);
        self.profile.absorb(other.profile);
        self.shared.include(&other.shared);
        self.specialization.absorb(other.specialization);
        for (callee, uses) in &other.scc_uses {
            self.scc_uses.entry(*callee).or_default().merge(uses);
        }
        self.passed.extend(other.passed);
        self.audited.extend(other.audited);
        self.scc_nodes += other.scc_nodes;
        self.scc_lookups += other.scc_lookups;
    }
}

impl Index<usize> for Members {
    type Output = CatalogEntry;

    fn index(&self, i: usize) -> &CatalogEntry {
        &self.0.iter().find(|(id, _)| *id == i).expect("a member of the component").1
    }
}

impl IndexMut<usize> for Members {
    fn index_mut(&mut self, i: usize) -> &mut CatalogEntry {
        &mut self.0.iter_mut().find(|(id, _)| *id == i).expect("a member of the component").1
    }
}

#[derive(Default, Serialize)]
pub struct RunProfile {
    /// Indirect call sites and their code-pointer evidence (see `whole::codeptr`).
    pub indirect: codeptr::IndirectProfile,
    /// Components an earlier build's records stood in for (`--reuse-index`).
    pub reused_sccs: usize,
    /// Components handled without replay, including catalog failures.
    pub reanalyzed_sccs: usize,
    pub reuse_misses: ReuseMisses,
    /// Replay was declined because the shared trampoline evaluation budget or
    /// an older build's type-variant eviction could change the result.
    pub reuse_fallback: bool,
    /// Worker threads that analyzed components (`--jobs`); not part of the index.
    pub jobs: usize,
    /// A parallel build ran out of trampoline evaluations, so which lookups it
    /// refused depended on its schedule: this profile is of the serial build
    /// that replaced it.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub parallel_fallback: bool,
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
    /// Always 0: variants are no longer evicted by residency (kept for profile readers).
    pub specialization_evicted: usize,
    /// Variants dropped with their generic scheme once its last caller was analyzed.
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

impl RunProfile {
    /// The separate PE leaf pass analyzes new bodies without changing the catalog's roots or joins.
    pub fn absorb_leaf_pass(&mut self, mut other: Self) {
        self.reuse_fallback |= other.reuse_fallback;
        self.discovery_lift_us += other.discovery_lift_us;
        self.abstract_analysis_us += other.abstract_analysis_us;
        self.retypd_us += other.retypd_us;
        self.aggregation_us += other.aggregation_us;
        self.specialization_kernel_us += other.specialization_kernel_us;
        self.rss_sampling_us += other.rss_sampling_us;
        self.analyzed_functions += other.analyzed_functions;
        self.failed_functions += other.failed_functions;
        self.functions.append(&mut other.functions);
        self.absorb(other);
    }

    /// Add one component's counters and samples, in the callee-first order.
    fn absorb(&mut self, other: Self) {
        self.reused_sccs += other.reused_sccs;
        self.reanalyzed_sccs += other.reanalyzed_sccs;
        self.reuse_misses.absorb(other.reuse_misses);
        self.kernel_solve_us += other.kernel_solve_us;
        self.rule_setup_us += other.rule_setup_us;
        self.variance_closure_us += other.variance_closure_us;
        self.affine_projection_us += other.affine_projection_us;
        self.sketch_record_us += other.sketch_record_us;
        self.scalar_evidence_us += other.scalar_evidence_us;
        self.scheme_projection_us += other.scheme_projection_us;
        self.exact_region_attempts += other.exact_region_attempts;
        self.widened_region_retries += other.widened_region_retries;
        self.successful_omission_recoveries += other.successful_omission_recoveries;
        self.inherited_widening_without_retry += other.inherited_widening_without_retry;
        self.specialization_footprints += other.specialization_footprints;
        self.specialization_range_footprints += other.specialization_range_footprints;
        self.reduced_summaries += other.reduced_summaries;
        self.withheld_summaries += other.withheld_summaries;
        self.partial_regions += other.partial_regions;
        self.widened_regions += other.widened_regions;
        self.scc_fallback_functions += other.scc_fallback_functions;
        self.range_effect_uses.extend(other.range_effect_uses);
        self.range_effect_uses.truncate(effects::MAX_RANGE_USES);
        self.shared_components.extend(other.shared_components);
        self.largest_nodes = self.largest_nodes.max(other.largest_nodes);
        self.largest_scc = self.largest_scc.max(other.largest_scc);
    }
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
    // Survives even when a block limit prevents code-pointer collection.
    folded_call: bool,
    wire: CallEdge,
}

struct CatalogEntry {
    wire: FunctionSummary,
    size: Footprint,
    canonical: Option<cache::Stored>,
    direct: Vec<(BlockId, Address)>,
    /// Canonical call blocks eligible for computed arguments on SCC replay.
    computed: Vec<u32>,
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
    /// Local L1 slices, rebuilt during discovery even when the SCC replays.
    flow: Option<ir_analysis::codeptr::flow::Body>,
    flow_rejection: FlowRejection,
    /// Normal-return proofs for saved size lanes, not just explicit restorations.
    returning_saved: u64,
    code_discovery: codeptr::Discovered,
    bounded_returns: ir_analysis::frame::LoanReturns,
    /// Residual transfers proved to have no feasible target ([`Discovery::dead_transfers`]).
    dead: BTreeSet<BlockId>,
    /// Discovery reported a gap not accounted for by a retained opaque terminator.
    missing_register_paths: bool,
    /// Non-control constants collected from fresh discovery even on replay.
    data_literals: Vec<u64>,
    /// Canonical discovery read a static-only word, possibly now folded away.
    static_only_reads: bool,
    folded_writes: BTreeMap<Site,ir_core::ast::ValueId>,
    /// Recomputed from the canonical view, never serialized into SCC records.
    forwarded_tails: Vec<BlockId>,
    /// Inclusive ranges from local discovery, before any CFG simplification.
    admitted_windows: Vec<(Address, u64)>,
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
            computed: Vec::new(),
            guarded: specialization::Catalog::default(),
            edges: Vec::new(),
            diagnostics: Vec::new(),
            times: Times::default(),
            scc_members: 0,
            materialized_nodes: None,
            trampoline: None,
            code: None,
            code_discovery: codeptr::Discovered::default(),
            bounded_returns: BTreeMap::new(),
            flow: None,
            flow_rejection: FlowRejection::NoBody,
            returning_saved: 0,
            dead: BTreeSet::new(),
            missing_register_paths: false,
            data_literals: Vec::new(),
            static_only_reads: false,
            folded_writes: BTreeMap::new(),
            forwarded_tails: Vec::new(),
            admitted_windows: Vec::new(),
            content: None,
        }
    }

    fn set_flow(&mut self, result: Result<ir_analysis::codeptr::flow::Body, FlowRejection>) {
        self.flow = match result {
            Ok(body) => Some(body),
            Err(reason) => { self.flow_rejection = reason; None }
        };
    }

    fn verify_flow_exits(&mut self) {
        let Some(body) = &mut self.flow else { return };
        let verified = |block: &ir_analysis::codeptr::flow::Block| block.machine_exit
            .is_none_or(|pc| self.wire.machine_return_sites.contains(&pc.into()));
        body.exits.retain(|&id| {
            let block = &mut body.blocks[id.0 as usize];
            if verified(block) { return true; }
            // A sourced jump that is not a return still transfers control.
            block.unresolved_tail = block.callee.is_none();
            false
        });
        body.results.retain(|&(id, ..)| verified(&body.blocks[id.0 as usize]));
    }

    fn failed(&mut self, why: String) {
        self.wire.failure = Some(why);
        self.returning_saved = 0;
        // A failed function certifies no register value and describes no body.
        self.wire.returns.clear();
        self.wire.return_range = None;
        self.wire.call_observations.clear();
        self.wire.field_deps.clear();
        self.wire.field_deps_truncated = false;
        self.wire.field_payload_incomplete = false;
        self.wire.direct_inputs.clear();
        self.wire.direct_inputs_incomplete = false;
        self.wire.returns_mode = None;
        self.wire.return_origins.clear();
        self.wire.return_remainders.clear();
        self.wire.remainder_uses.clear();
        self.wire.out_writes.clear();
        self.wire.data_refs.clear();
        self.wire.data_refs_truncated = false;
        self.wire.call_args_truncated = false;
        self.wire.call_facts = Default::default();
        self.wire.delegated_accesses.clear();
        self.wire.param_fields.clear();
        self.wire.method_slots.clear();
        (self.wire.param_fields_truncated, self.wire.method_slots_truncated) = (false, false);
        for edge in &mut self.edges { edge.wire.args.clear(); }
        self.wire.unlisted = crate::RelativePlaces::default();
        self.wire.effects_mode = None;
        (self.wire.unmodeled, self.wire.unmodeled_here) = (false, false);
        self.wire.local_unresolved = true;
        self.wire.effects.unknown_call = true;
        self.wire.effects.host_observer = true;
        self.wire.effects.arch_host_observer = false;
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
                folded_call: kind == EdgeKind::Direct && block.is_some_and(|b|
                    found.folded_computed_calls(entry).binary_search_by_key(&b, |c| c.0).is_ok()),
                wire: CallEdge { target: edge.target.into(), source: edge.source.into(), kind, reads: None, location: None, args: Vec::new() },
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

/// Results the discovery workers may hold ahead of the in-order catalog loop,
/// and the encoded cache artifacts among them, at most.
const DISCOVERY_AHEAD: usize = 512;
const DISCOVERY_AHEAD_BYTES: usize = 256 << 20;

/// A discovery callback threads may call at once ([`BuildOptions::discover`]).
pub type Discover<'a> = dyn Fn(Address) -> Result<Discovery, String> + Sync + 'a;

/// One entry's discovery and the catalog record it gives, before the
/// in-order steps (cache, admission) take it.
struct Prefetched {
    found: Result<Discovery, String>,
    item: CatalogEntry,
    /// The body's cache artifact, encoded off the in-order loop.
    encoded: Option<cache::Encoded>,
    elapsed: Duration,
}

#[allow(clippy::too_many_arguments)]
fn catalog_entry(
    entry: Address, name: String, load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    limits: Limits, guarded: specialization::RegisterContext<'_, '_>, contract: FrameContract, guard_dispatch: Option<u64>,
    digests: bool, encode: Option<usize>,
) -> Prefetched {
    let mut item = CatalogEntry::new(entry, name);
    let start = Instant::now();
    let mut found = load(entry);
    let mut encoded = None;
    if let Ok(found) = &mut found {
        item.catalog(entry, found, limits.max_blocks_per_function, guarded.abi);
        item.static_only_reads = found.static_only_reads;
        if let Some(writes) = found.folded_writes.remove(&entry) { item.folded_writes = writes; }
        if item.wire.failure.is_none() {
            item.admitted_windows = found.take_admitted_windows(entry);
            let redirects = &mut item.wire.call_facts.redirects;
            redirects.extend(found.take_redirected_calls(entry).into_iter().map(|call|
                (call.source.into(), call.linked_target.into(), call.original_target.into())));
            redirects.sort_unstable();
            redirects.dedup();
        }
        if item.wire.failure.is_none() && let Some(f) = found.functions.get(&entry) {
            if guarded.image.is_some() {
                item.data_literals = crate::numeric::data_literals(f,guarded.abi);
            }
            if guarded.image.is_some() && let Some(source) = found.provenance.get(&entry) {
                let start = Instant::now();
                item.set_flow(ir_analysis::codeptr::flow::collect_with_dispatch(f, guarded.abi, contract, source, &|_, _| None, guard_dispatch));
                if let Some(body) = &mut item.flow && !body.extents.is_empty()
                    && (body.exits.is_empty() || body.blocks[0].machine_exit.is_some_and(|pc|
                        !item.diagnostics.iter().any(|d| d.source == pc && d.kind == DiagnosticKind::MachineReturn))) {
                    body.extents.clear();
                }
                item.times.abstract_analysis += start.elapsed();
            }
            if digests {
                if let Some(slot) = guard_dispatch {
                    item.forwarded_tails = ir_analysis::codeptr::forwarded_tails(f, guarded.abi, slot);
                }
                item.computed = f.blocks.iter().enumerate().filter_map(|(i,b)| {
                    let block = BlockId(i as u32);
                    (matches!(b.term,Term::Call { .. }) &&
                        (destination(&b.term).is_none() || item.code_discovery.folded_call(block))).then_some(block.0)
                }).collect();
                item.content = Some(reuse::hex_sha1(format!("{f}\n{:?}\n{:?}", found.provenance.get(&entry),item.folded_writes).as_bytes()));
            }
            if let Some(limit) = encode {
                encoded = Some(cache::Encoded::new(f, found.provenance.get(&entry), limit));
            }
        }
    }
    Prefetched { found, item, encoded, elapsed: start.elapsed() }
}

/// Discovery on worker threads ahead of the in-order catalog loop: the loop
/// hands over each entry it queues, in its order, and takes each result in
/// its own order. Workers run at most [`DISCOVERY_AHEAD`] results (and
/// [`DISCOVERY_AHEAD_BYTES`] of artifacts, a running discovery counted at the
/// largest artifact it may encode) ahead, except for the entry the loop
/// waits on.
struct Prefetcher<'a> {
    state: Mutex<Ahead>,
    work: std::sync::Condvar,
    ready: std::sync::Condvar,
    run: &'a (dyn Fn(Address) -> Prefetched + Sync),
    /// The largest artifact one discovery may encode.
    reserve: usize,
}

#[derive(Default)]
struct Ahead {
    queue: VecDeque<Address>,
    /// Queued, running or done, and not yet taken.
    submitted: std::collections::HashSet<Address>,
    running: std::collections::HashSet<Address>,
    done: std::collections::HashMap<Address, Prefetched>,
    /// Encoded artifact bytes in `done`.
    bytes: usize,
    wanted: Option<Address>,
    closed: bool,
    panicked: bool,
}

impl<'a> Prefetcher<'a> {
    fn new(run: &'a (dyn Fn(Address) -> Prefetched + Sync), reserve: usize) -> Self {
        Self { state: Mutex::new(Ahead::default()), work: std::sync::Condvar::new(), ready: std::sync::Condvar::new(), run, reserve }
    }

    fn submit(&self, entries: impl IntoIterator<Item = Address>) {
        let mut state = schedule::lock(&self.state);
        for entry in entries {
            if state.submitted.insert(entry) {
                state.queue.push_back(entry);
            }
        }
        self.work.notify_all();
    }

    fn take(&self, entry: Address) -> Option<Prefetched> {
        let mut state = schedule::lock(&self.state);
        if !state.done.contains_key(&entry) && !state.running.contains(&entry) {
            if state.submitted.insert(entry) {
                state.queue.push_front(entry);
            } else if state.queue.front() != Some(&entry) && let Some(at) = state.queue.iter().position(|&a| a == entry) {
                state.queue.remove(at);
                state.queue.push_front(entry);
            }
        }
        state.wanted = Some(entry);
        self.work.notify_all();
        loop {
            if state.closed { return None; }
            if let Some(found) = state.done.remove(&entry) {
                state.bytes -= found.encoded.as_ref().map_or(0, cache::Encoded::bytes);
                state.submitted.remove(&entry);
                state.wanted = None;
                self.work.notify_all();
                return Some(found);
            }
            if state.panicked {
                drop(state);
                self.close();
                panic!("a discovery worker panicked");
            }
            state = self.ready.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn worker(&self) {
        // A panicking worker wakes the loop and the other workers.
        struct Signal<'s, 'a>(&'s Prefetcher<'a>);
        impl Drop for Signal<'_, '_> {
            fn drop(&mut self) {
                if std::thread::panicking() {
                    schedule::lock(&self.0.state).panicked = true;
                    self.0.ready.notify_all();
                    self.0.work.notify_all();
                }
            }
        }
        let _signal = Signal(self);
        let mut state = schedule::lock(&self.state);
        loop {
            if state.closed || state.panicked {
                return;
            }
            let room = state.running.len() + state.done.len() < DISCOVERY_AHEAD
                && state.bytes + (state.running.len() + 1) * self.reserve < DISCOVERY_AHEAD_BYTES;
            if let Some(&entry) = state.queue.front() && (room || state.wanted == Some(entry)) {
                state.queue.pop_front();
                state.running.insert(entry);
                drop(state);
                let found = (self.run)(entry);
                state = schedule::lock(&self.state);
                state.running.remove(&entry);
                state.bytes += found.encoded.as_ref().map_or(0, cache::Encoded::bytes);
                state.done.insert(entry, found);
                self.ready.notify_all();
            } else {
                state = self.work.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    fn close(&self) {
        schedule::lock(&self.state).closed = true;
        self.work.notify_all();
        self.ready.notify_all();
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_catalog(
    entries: &BTreeMap<Address, String>,
    limits: Limits,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    parallel: Option<(&Discover<'_>, usize)>,
    replacement: &dyn Fn(&Address) -> bool,
    replay: Option<&crate::driver::ReplayInput>,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
    guarded: ir_analysis::specialization::RegisterContext<'_, '_>,
    contract: FrameContract,
    guard_dispatch: Option<u64>,
    planning: &mut Planning,
    seed_code: Option<(FrameContract, &dyn Fn(Address) -> bool)>,
    digests: bool,
) -> (BTreeMap<Address, CatalogEntry>, BTreeSet<Address>, usize) {
    let cancelled = AtomicBool::new(false);
    let Some((discover, jobs)) = parallel.filter(|_| !entries.is_empty()) else {
        return catalog_loop(entries, limits, load, None, replacement, &cancelled, peaks, cache, guarded, contract, guard_dispatch, planning, seed_code, digests);
    };
    let encode = cache.enabled().then(|| cache.ahead_limit());
    let run = |a: Address| catalog_entry(a, entry_name(entries, a), &mut |a| discover(a), limits, guarded, contract, guard_dispatch, digests, encode);
    let pool = Prefetcher::new(&run, encode.unwrap_or(0));
    std::thread::scope(|scope| {
        struct Closing<'p, 'a>(&'p Prefetcher<'a>);
        impl Drop for Closing<'_, '_> {
            fn drop(&mut self) {
                self.0.close();
            }
        }
        let closing = Closing(&pool);
        let spawn = |n: usize| (0..n)
            .take_while(|_| std::thread::Builder::new().spawn_scoped(scope, || pool.worker()).is_ok()).count();
        // Lend a share of the discovery workers to the reader. Its calling
        // thread counts as one job, and joins discovery after validation.
        let mut available = jobs.min(DISCOVERY_AHEAD);
        if let Some(input) = replay {
            let readers = available.div_ceil(3).min(12);
            let (pool, cancelled) = (&pool, &cancelled);
            let read = move || {
                if input.load(readers).is_ok() {
                    spawn(readers - 1);
                    pool.worker();
                } else {
                    cancelled.store(true, Ordering::Relaxed);
                    pool.close();
                }
            };
            if std::thread::Builder::new().spawn_scoped(scope, read).is_ok() {
                available -= readers;
            } else if input.load(available).is_err() {
                return Default::default();
            }
        }
        let pool = (spawn(available) != 0).then_some(closing.0);
        catalog_loop(entries, limits, load, pool, replacement, &cancelled, peaks, cache, guarded, contract, guard_dispatch, planning, seed_code, digests)
    })
}

fn entry_name(entries: &BTreeMap<Address, String>, a: Address) -> String {
    entries.get(&a).cloned().unwrap_or_else(|| format!("sub_{}_{:x}", a.context.0, a.pc))
}

/// The catalog in admission order; `pool` discovers queued entries ahead.
#[allow(clippy::too_many_arguments)]
fn catalog_loop(
    entries: &BTreeMap<Address, String>,
    limits: Limits,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    pool: Option<&Prefetcher<'_>>,
    replacement: &dyn Fn(&Address) -> bool,
    cancelled: &AtomicBool,
    peaks: &mut memory::Tracker,
    cache: &mut cache::Cache,
    guarded: ir_analysis::specialization::RegisterContext<'_, '_>,
    contract: FrameContract,
    guard_dispatch: Option<u64>,
    planning: &mut Planning,
    seed_code: Option<(FrameContract, &dyn Fn(Address) -> bool)>,
    digests: bool,
) -> (BTreeMap<Address, CatalogEntry>, BTreeSet<Address>, usize) {
    let submit = |queued: &mut dyn Iterator<Item = Address>| {
        if let Some(pool) = pool {
            pool.submit(queued);
        }
    };
    let mut loans = (contract == FrameContract::AbiPrivateLocals
        && guarded.abi.return_address != arch_common::ReturnAddress::None)
        .then(ir_analysis::frame::LinkLoans::default);
    let mut admitted: BTreeSet<_> = entries.keys().take(limits.max_functions).copied().collect();
    let mut pending: VecDeque<_> = admitted.iter().copied().collect();
    submit(&mut pending.iter().copied());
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
        // Even when spawning a discovery worker failed, stop promptly and
        // let the caller propagate the reader's original archive error.
        if cancelled.load(Ordering::Relaxed) { return Default::default(); }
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
                    if cancelled.load(Ordering::Relaxed) { return Default::default(); }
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
                submit(&mut seeds.keys().copied());
            }
            continue;
        };
        let prefetched = match pool {
            Some(pool) => match pool.take(entry) {
                Some(found) => found,
                None => return Default::default(),
            },
            None => catalog_entry(entry, entry_name(entries, entry), load, limits, guarded, contract, guard_dispatch, digests, None),
        };
        let Prefetched { found, mut item, encoded, elapsed } = prefetched;
        let start = Instant::now();
        match found {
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
                        submit(&mut std::iter::once(callee));
                    }
                }
                continue;
            }
            Ok(found) => {
                if item.wire.failure.is_none() && let Some(f) = found.functions.get(&entry) {
                    if let Some(loans) = &mut loans && item.direct.len() <= 1 && !replacement(&entry) && !found.is_declared(entry)
                        && !found.is_proved_receipt(entry) && !item.static_only_reads
                        && item.diagnostics.iter().all(|d| d.kind == DiagnosticKind::MachineReturn
                            || d.kind == DiagnosticKind::FunctionLimit && d.target.is_some_and(|a| item.direct.iter().any(|&(_, t)| t == a))) {
                        loans.record(entry,f,guarded.abi);
                    }
                    item.canonical = match encoded {
                        Some(encoded) => cache.store_encoded(encoded),
                        None => cache.store(f, found.provenance.get(&entry)),
                    };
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
        item.times.lift += (elapsed + start.elapsed()).saturating_sub(item.times.abstract_analysis);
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
                submit(&mut std::iter::once(callee));
            }
        }
        catalog.insert(entry, item);
    }
    for (&entry, name) in entries.iter().skip(limits.max_functions) {
        let mut item = CatalogEntry::new(entry, name.clone());
        item.failed("whole-image function limit".into());
        catalog.insert(entry, item);
    }
    if let Some(loans) = loans {
        // This depends on the admitted callees, so do it after discovery
        // and before both the diagnostic inventory and SCC replay checks.
        for (&entry,item) in &mut catalog {
            if item.wire.failure.is_some() || item.direct.is_empty() || item.static_only_reads
                || !item.diagnostics.iter().any(|d| d.kind == DiagnosticKind::ResidualIndirect) { continue; }
            let start = Instant::now();
            let body = item.canonical.as_ref().and_then(|stored| cache.body(stored))
                .or_else(|| load(entry).ok()?.functions.remove(&entry));
            item.times.lift += start.elapsed();
            let Some(f) = body else { continue };
            let start = Instant::now();
            if let Ok(returns) = loans.classify(&f,guarded.abi,entry.context) {
                item.bounded_returns = returns.into_iter().filter(|&(block, verdict)| {
                    if verdict.is_err() { return true; }
                    item.code_discovery.take_return(block, |pc| {
                        if item.edges.iter().any(|e| e.wire.source == pc) { return false; }
                        let Some(d) = item.diagnostics.iter_mut().find(|d|
                            d.kind == DiagnosticKind::ResidualIndirect && d.source == pc.into()) else { return false };
                        d.kind = DiagnosticKind::MachineReturn;
                        true
                    }).is_some()
                }).collect();
            }
            item.times.abstract_analysis += start.elapsed();
        }
    }
    for item in catalog.values_mut() {
        for d in std::mem::take(&mut item.diagnostics) {
            // Counted in the body row; don't serialize a diagnostic string per SSE instruction.
            if d.kind == DiagnosticKind::MxcsrControlGuard { continue; }
            if d.kind == DiagnosticKind::FunctionLimit && d.target.is_some_and(|a| admitted.contains(&a)) {
                // The single-root discovery could not admit it; the outer catalog did.
                continue;
            }
            // A cap on admitting a named callee does not hide the local outgoing edge.
            let known_external = d.kind == DiagnosticKind::FunctionLimit
                && d.target.is_some_and(|target| item.direct.iter().any(|&(_, a)| a == target));
            item.wire.local_unresolved |= !known_external && !informative(&d.kind);
            item.missing_register_paths |= !known_external && matches!(d.kind,
                DiagnosticKind::Unavailable | DiagnosticKind::DecodeFailed(_) | DiagnosticKind::InvalidLift(_)
                | DiagnosticKind::UnsupportedInstruction | DiagnosticKind::InvalidTarget
                | DiagnosticKind::FunctionLimit | DiagnosticKind::BlockLimit);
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
/// A failed joint attempt's error and each member, with its own body when held.
type Fallback = (String, Vec<(usize, Option<Resident>)>);
/// One member retried alone: its body when held, and its attempt.
type Alone<'e> = (usize, Option<Resident>, Attempt<'e>);

fn reload(
    members: &[usize],
    addresses: &[Address],
    catalog: &mut impl IndexMut<usize, Output = CatalogEntry>,
    load: &mut impl FnMut(Address) -> Result<Discovery, String>,
    peaks: &Mutex<memory::Tracker>,
    cache: &Mutex<cache::Cache>,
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
        let cached = catalog[i].canonical.take().and_then(|record| cache::Cache::take(cache, record));
        let (phase, artifact) = if let Some(artifact) = cached {
            ("cache_read", Ok(artifact))
        } else {
            schedule::lock(cache).profile.reloads += 1;
            ("reload", reload_uncached(entry, &mut catalog[i], load))
        };
        catalog[i].times.lift += start.elapsed();
        schedule::lock(peaks).sample(phase, Some(entry), members.len());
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
            .filter(|d| d.function == entry && d.kind != DiagnosticKind::MxcsrControlGuard).map(diagnostic_message));
        return Err(format!("missing reloaded body at {}", address(entry)));
    };
    if found.static_only_reads != item.static_only_reads
        || found.folded_writes.remove(&entry).unwrap_or_default() != item.folded_writes
        || Footprint::of(&f) != item.size || !direct_calls(&f).eq(item.direct.iter().copied()) {
        return Err(format!("canonical discovery changed at {} between passes", address(entry)));
    }
    Ok((f, found.provenance.remove(&entry)))
}

/// Independent structural roots were solved without the other partition's
/// signatures or continuations. Merge their ABI observations, but never infer
/// dead outputs or complete loader coverage across that boundary.
pub fn append_partition(primary: &mut Vec<FunctionSummary>, mut leaves: Vec<FunctionSummary>, abi: &Abi<'_>) {
    fn incoming(rows: &mut [FunctionSummary], other: &[FunctionSummary]) {
        let mut sites = BTreeMap::<Pc, Vec<_>>::new();
        for caller in other {
            for target in caller.calls.iter().map(|edge| edge.target)
                .chain(caller.call_facts.direct.iter().map(|s| s.1)) {
                sites.entry(target).or_default();
            }
            for &(_, target, reg, value) in &caller.call_observations {
                sites.entry(target).or_default().push((reg, value));
            }
        }
        for row in rows {
            let Some(extra) = sites.get(&row.entry) else { continue };
            row.caller_dead.clear();
            if row.failure.is_none() && !extra.is_empty() {
                let mut args: BTreeMap<_,_> = std::mem::take(&mut row.caller_arguments).into_iter()
                    .map(|arg| (arg.register, record::ArgumentUse::resume(arg))).collect();
                for &(reg, value) in extra {
                    args.entry(reg).or_default().observe(value.and_then(crate::RegisterFact::domain), None);
                }
                row.caller_arguments = row.inputs.iter().filter_map(|&reg| {
                    let pointer = row.input_types.get(&reg).is_some_and(|ty| ty.starts_with("ptr") || ty.starts_with("code"));
                    Some(args.get(&reg)?.finish(reg, pointer))
                }).collect();
            }
            row.caller_arguments_incomplete = !row.caller_arguments.is_empty();
            if !row.caller_arguments_incomplete {
                row.declared_callers = false;
                row.proved_receipt_callers = false;
            }
        }
    }
    incoming(primary, &leaves);
    incoming(&mut leaves, primary);
    primary.extend(leaves);
    crate::numeric::open_partition(primary, abi);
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
        // Without a joined site the legacy edge alone drives trace comparison.
        // A folded callee in the static view is only a candidate, even when
        // its canonical destination happens to be an admitted function.
        let failed_static = item.wire.failure.is_some() && item.wire.static_only_reads();
        for edge in std::mem::take(&mut item.edges) {
            let mut wire = edge.wire;
            if failed_static && edge.folded_call {
                wire.kind = EdgeKind::StaticCall;
            } else if wire.kind == EdgeKind::Direct && !indices.get(&wire.target.into()).is_some_and(|&i| available[i]) {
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
                first.args.retain(|arg| later.args.binary_search(arg).is_ok());
            }
            same
        });
        item.wire.call_facts.retain_sites(item.wire.indirect_sites.as_deref().unwrap_or_default(), &item.wire.calls);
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
     claims and its bounded structural type scheme, instantiated with fresh nodes at each call; linked dispatch \
     slots corroborate targets using immutable table layouts and relocated object writes, not execution proofs; an export whose scheme \
     was withheld or exceeds the wire or record bound contributes no type constraints), with the library's own addresses \
     in a window of their own; rows marked linked-library hold only if those indexes describe the libraries the process \
     loads";

/// Begins the header line naming one linked library ([`LinkedLibrary`]).
pub const LINKED_LIBRARY_PREFIX: &str = "linked library ";

/// One library whose exports an index's calls take: its name, the digest
/// of its image, how many imports were bound to its exports, and where its
/// own addresses `[start, end)` went: to `window` and up.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedLibrary {
    pub name: String,
    pub sha1: String,
    pub exports_sha256: String,
    pub declared: bool,
    pub bound: usize,
    pub placement: effects::Placement,
}

impl LinkedLibrary {
    /// The header line, after [`LINKED_LIBRARY_PREFIX`].
    pub fn line(&self) -> String {
        let effects::Placement { start, end, window } = self.placement;
        format!("{}: SHA-1 {} ({} imports bound) at {window:#x} from {start:#x}..{end:#x}", self.name, self.sha1, self.bound)
    }

    pub(crate) fn validate(&self) -> Result<(), String> {
        let placement = self.placement;
        if self.name.is_empty() || !crate::is_sha1(&self.sha1)
            || self.exports_sha256.len() != 64 || !self.exports_sha256.bytes().all(|b| b.is_ascii_hexdigit())
            || placement.start >= placement.end
            || placement.window.checked_add(placement.end - placement.start).is_none()
        {
            return Err("invalid linked-library identity or placement".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
pub struct InitialThunk<'a>(pub &'a (dyn Fn(Address) -> Option<Address> + Sync));

impl std::fmt::Debug for InitialThunk<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("InitialThunk")
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions<'a> {
    /// Analysis contract. The discovery loader must use this same contract in
    /// `ir_analysis::discover::Tails`, including for machine-return recognition.
    pub frame_contract: FrameContract,
    /// Permit guarded L2 proofs through proven ABI-private, naturally aligned
    /// plain RAM spills, including callee summaries restricted by those guards,
    /// and reloads of proved callee out-writes from caller-owned frame slots.
    /// Affected memory effects are marked `guarded`.
    pub private_stack_values: bool,
    /// Presence enables conditional preservation over loader-bound imports
    /// and pinned non-cleanup virtual calls on witnessed, live receivers.
    pub observed_vptr_stability: Option<&'a BTreeSet<Address>>,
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
    /// Validated allocator operations of the declared bodies, if any.
    pub declared_allocators: Option<&'a BTreeMap<Address, ir_analysis::project::contracts::Allocation>>,
    /// Bodies admitted from exact proof receipts. Declared bodies take precedence.
    /// The caller records their evidence via [`PROVED_RECEIPT_CONTRACT`].
    pub proved: Option<&'a BTreeMap<Address, Function>>,
    /// Scoped return claims that don't replace machine bodies.
    pub proved_return_bounds: Option<&'a BTreeMap<Address, std::sync::Arc<ir_analysis::value::ReturnValues>>>,
    /// Functions of other images at the addresses this one's imports are
    /// bound to: the summary each one's index exports, and where that
    /// image's own addresses go. Rows calling one directly or below are
    /// marked `linked_library`; the caller puts [`LINKED_LIBRARY_CONTRACT`]
    /// and a [`LINKED_LIBRARY_PREFIX`] line per library in the header.
    pub linked: Option<&'a BTreeMap<Address, (effects::ExportSummary, Vec<effects::Placement>)>>,
    /// Exporting image identity at each bound address, after ABI/contract checks.
    /// An anonymous binding may use other summaries but not scoped claims.
    pub linked_sources: Option<&'a BTreeMap<Address, String>>,
    /// Verified export entries before placement, including effects-only exports.
    pub linked_entries: Option<&'a BTreeMap<Address, Address>>,
    /// Verified table method effects in placed coordinates, independent of imports.
    pub linked_methods: &'a [(Address, effects::ExportSummary)],
    /// Validated immutable dispatch layouts placed in the same windows.
    pub linked_tables: Option<&'a BTreeMap<u64, crate::DispatchTable>>,
    /// Immutable data section extents eligible to publish local dispatch tables.
    pub dispatch_data: &'a [(u64, u64)],
    /// A stricter immutable image for value analysis. Discovery must report
    /// any substitutions outside it via `Discovery::static_only_reads`.
    pub numeric_readonly: Option<&'a [(u64, &'a [u8])]>,
    /// A load-bound IAT can certify static dispatch under the loader model,
    /// not concrete register or scalar facts about the installed addresses.
    pub pe_loader: Option<crate::PeLoaderModel>,
    /// Loader-provided, relocated initial bytes of mapped writable, non-executable
    /// data. These ranges must be disjoint from `readonly`; they are only used
    /// to corroborate observed callback loads, never as semantic memory.
    pub initial_data: &'a [(u64, &'a [u8])],
    /// Immutable ELF import words keyed by relocation slot, only for tainted rows.
    pub elf_imports: Option<&'a BTreeMap<u64, Address>>,
    /// Loader-owned PE slot whose initial stub jumps through the result register.
    pub guard_dispatch: Option<u64>,
    /// Post-SCC observation only, never a catalog or registry entry.
    pub initial_thunk: Option<InitialThunk<'a>>,
    /// Root coverage for an executable with a writable initializer model.
    /// Some(true) certifies all loader roots, Some(false) a restricted set.
    /// None supplies no coverage certificate (e.g. cartridge RAM).
    pub all_image_roots: Option<bool>,
    /// All available catalog roots were admitted. This weaker property may
    /// corroborate callback registrations under an explicit no-override
    /// assumption, but never proves the set of possible callers is closed.
    pub unrestricted_catalog: bool,
    /// Sorted, disjoint mapped non-executable byte extents `[start, end)`.
    pub data_ranges: &'a [(u64, u64)],
    /// Sorted disjoint address regions; adjacent boundaries remain distinct.
    pub memory_regions: &'a [crate::GlobalRegion],
    /// Conditional backing of the read-only input, if any.
    pub boot_memory: Option<crate::BootMemory>,
    /// Exact object labels, including import and vtable address points.
    pub object_bases: Option<&'a BTreeSet<u64>>,
    /// Functions other images may call ([`build_exporting`]): their
    /// summaries are kept to the end of the build.
    pub exports: Option<&'a BTreeSet<Address>>,
    /// Record what each component leaves behind ([`Products::components`]),
    /// under this fingerprint of the tool and the build's global contracts.
    /// The digests cover the ABI's data, not its callbacks (code-pointer
    /// decoding, literal pools): the fingerprint must name the ABI.
    pub reusable: Option<&'a str>,
    /// An earlier build's records. If `reusable` is also set, its fingerprint
    /// must match before any record can replay. Otherwise use this table's
    /// fingerprint for new records.
    pub reuse: Option<&'a crate::ReuseTable>,
    /// Driver archive to load during discovery, instead of an in-memory table.
    /// Requires the current executable's `reusable` fingerprint.
    pub replay_input: Option<&'a crate::driver::ReplayInput>,
    /// Worker threads for component analysis; 0 or 1 analyzes them on one.
    /// The rows, records and exports do not depend on it.
    pub jobs: usize,
    /// Discovery that threads may run at once, for the catalog's waves of
    /// entries when `jobs` exceeds 1. It must give what the build's own
    /// callback gives; otherwise discovery stays on one thread.
    pub discover: Option<Discoverer<'a>>,
    /// Recover structural leaf vtables after executable analysis, never as
    /// semantic callees in the catalog.
    pub leaf_vtables: Option<LeafVtables<'a>>,
    /// Loader word admission applies to restricted catalogs and leaf passes
    /// too, independently of whether discovering new roots is permitted.
    pub layout_loader: Option<LeafVtables<'a>>,
}

/// A [`Discover`] callback in [`BuildOptions`].
#[derive(Clone, Copy)]
pub struct Discoverer<'a>(pub &'a Discover<'a>);

impl std::fmt::Debug for Discoverer<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Discoverer")
    }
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
    pub dispatch_tables: Vec<crate::DispatchTable>,
    /// Independently bounded entries recovered only from stored vtables.
    pub leaf_vtables: BTreeMap<Address, LeafVtableEntry>,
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

/// Replay could not prove that the shared trampoline budget was sufficient.
const REUSE_FALLBACK: &str = "reuse: a build without the records might exhaust the trampoline evaluation budget";

/// Set when a parallel build refused trampoline evaluations: which ones
/// depended on its schedule, so the serial build replaces it.
const SERIAL_RERUN: &str = "parallel build exhausted the trampoline evaluation budget";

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
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile, Products), String> {
    if seed_code.is_some() && readonly.is_empty() {
        return Err("parameter-table seeding requires admitted immutable data".into());
    }
    let mut products = Products::default();
    build_cached(entries, abi, readonly, limits, options, cache::Cache::new(options.cache), seed_code, None, Some(&mut products), load)
        .map(|(rows, profile)| (rows, profile, products))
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

/// [`build_once`], retried without replay or serially if the first build
/// cannot prove its result independent of the shared evaluation budget.
#[allow(clippy::too_many_arguments)]
fn build_cached(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    mut options: BuildOptions<'_>,
    cache: cache::Cache,
    seed_code: Option<&dyn Fn(Address) -> bool>,
    mut audit: Option<&mut Audit<'_>>,
    mut products: Option<&mut Products>,
    mut load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let mut first_cache = Some(cache);
    let mut allow_replay = true;
    let mut parallel_fallback = false;
    loop {
        let cache = first_cache.take().unwrap_or_else(|| cache::Cache::new(options.cache));
        match build_once(entries, abi, readonly, limits, options, cache, seed_code, allow_replay,
            audit.as_deref_mut(), products.as_deref_mut(), &mut load)
        {
            Err(error) if error == REUSE_FALLBACK && allow_replay => allow_replay = false,
            Err(error) if error == SERIAL_RERUN && options.jobs > 1 => {
                options.jobs = 1;
                parallel_fallback = true;
            }
            Ok((rows, mut profile)) => {
                profile.reuse_fallback |= !allow_replay;
                profile.parallel_fallback = parallel_fallback;
                return Ok((rows, profile));
            }
            Err(error) => return Err(error),
        }
        if let Some(products) = products.as_deref_mut() {
            *products = Products::default();
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_once(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    cache: cache::Cache,
    seed_code: Option<&dyn Fn(Address) -> bool>,
    allow_replay: bool,
    audit: Option<&mut Audit<'_>>,
    mut products: Option<&mut Products>,
    mut load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let BuildOptions { frame_contract, private_stack_values, observed_vptr_stability, sample_memory, delegation, declared, declared_allocators, proved, proved_return_bounds, linked, linked_sources, linked_entries, linked_methods, linked_tables, dispatch_data, numeric_readonly, pe_loader, initial_data, elf_imports, guard_dispatch, initial_thunk, all_image_roots, unrestricted_catalog, data_ranges, memory_regions, boot_memory, object_bases, exports, max_region_nodes, reusable, reuse, replay_input, cache: _, jobs, discover, leaf_vtables, layout_loader } = options;
    if replay_input.is_some() && (reuse.is_some() || reusable.is_none()) {
        return Err("archive replay needs a build fingerprint and no other reuse source".into());
    }
    let mut arg_registers: Vec<_> = abi.all_arg_registers().collect();
    arg_registers.sort_unstable();
    arg_registers.dedup();
    let data_address = |addr| object_bases.is_some_and(|bases| bases.contains(&addr))
        || data_ranges.partition_point(|&(start, _)| start <= addr).checked_sub(1)
            .is_some_and(|i| addr < data_ranges[i].1);
    let collect_data_refs = !data_ranges.is_empty() || object_bases.is_some_and(|bases| !bases.is_empty());
    let empty_tables = BTreeMap::new();
    let linked_tables = linked_tables.unwrap_or(&empty_tables);
    let mut cache = cache;
    let linked_source = |entry: Address| linked_sources.and_then(|sources| sources.get(&entry)).map(String::as_str);
    // Records of what each component leaves behind, under this fingerprint.
    let fingerprint = reusable.or(reuse.map(|table| table.fingerprint.as_str()));
    let max_region_nodes = max_region_nodes.unwrap_or(MAX_REGION_NODES);
    let declared_body = |entry: &Address| declared.and_then(|bodies| bodies.get(entry));
    let track_sizes = declared_allocators.is_some_and(|ops| ops.values().any(|op| op.exclusive()));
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
    let replaced = discover.map(|Discoverer(discover)| move |entry: Address| match declared_body(&entry).or_else(|| proved_body(&entry)) {
        Some(body) => {
            let mut found = Discovery::default();
            found.functions.insert(entry, body.clone());
            Ok(found)
        }
        None => discover(entry),
    });
    let parallel = replaced.as_ref().filter(|_| jobs > 1).map(|discover| (discover as &Discover<'_>, jobs));
    if private_stack_values && frame_contract != FrameContract::AbiPrivateLocals {
        return Err("guarded private stack values require the ABI-private frame contract".into());
    }
    if let Some(bodies) = declared {
        for (&entry, body) in bodies {
            ir_analysis::frame::check_replacement_return(body, abi)
                .map_err(|error| format!("declared bodies: {}: {error}", address(entry)))?;
        }
    }
    let immutable = ReadOnlyImage::new(readonly)?;
    let initial_data = ReadOnlyImage::new(initial_data)?;
    if initial_data.ranges().iter().any(|&(base, bytes)| {
        let last = base + (bytes.len() - 1) as u64;
        immutable.ranges().partition_point(|&(start, _)| start <= last).checked_sub(1)
            .is_some_and(|i| {
                let (start, bytes) = immutable.ranges()[i];
                start + (bytes.len() - 1) as u64 >= base
            })
    }) {
        return Err("writable initial data overlaps immutable image bytes".into());
    }
    // A mapped image without any initialized writable bytes is still an
    // image. Don't fall back to the unscoped field join for its BSS.
    let catalog_coverage = unrestricted_catalog || all_image_roots == Some(true);
    let coverage = (all_image_roots,catalog_coverage);
    let initial_data = (!initial_data.is_empty() || all_image_roots.is_some()).then_some(&initial_data);
    // The registry needs every body, even in a writable-only image.
    let image = (!immutable.is_empty() || catalog_coverage).then_some(&immutable);
    let numeric = numeric_readonly.map(ReadOnlyImage::new).transpose()?;
    let numeric_image = numeric.as_ref().or(image);
    let mut peaks=memory::Tracker::new(sample_memory);
    peaks.sample("image_loaded",None,0);
    let guarded = specialization::RegisterContext { abi, image: numeric_image };
    let mut planning = Planning::default();
    let seed_code = seed_code.map(|in_code| (frame_contract, in_code));
    if parallel.is_none() && let Some(input) = replay_input {
        input.load(jobs)?;
    }
    let replacement = |a: &Address| declared_body(a).is_some() || proved_body(a).is_some();
    let (catalog, rejected_seeds, seeded) = collect_catalog(entries, limits, &mut load, parallel, &replacement, replay_input,
        &mut peaks, &mut cache, guarded, frame_contract, guard_dispatch, &mut planning, seed_code, fingerprint.is_some());
    let reuse = replay_input.map(|input| input.load(jobs)).transpose()?.or(reuse);
    let (addresses, mut catalog): (Vec<_>, Vec<_>) = catalog.into_iter().unzip();
    let bounded_returns: BTreeMap<_,_> = addresses.iter().zip(&mut catalog)
        .filter(|(_,item)| !item.bounded_returns.is_empty())
        .map(|(&a,item)| (a,std::mem::take(&mut item.bounded_returns))).collect();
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
        if let Ok(sites) = ir_analysis::codeptr::catalog_trampoline_targets(&body, a, abi, numeric_image, frame_contract, &evaluations, &known) {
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
    // With workers to spare, every body planning may scan is scanned at once,
    // beforehand: the keys a call passes do not depend on the lanes its callees
    // will ask for. A body the prescan could not read is read (and any failure
    // reported) by planning itself, only if planning asks for it.
    let mut prescans: Vec<Option<(specialization::Prescan, Duration)>> = (0..catalog.len()).map(|_| None).collect();
    if jobs > 1 {
        let wanted: Vec<usize> = (0..catalog.len()).filter(|&i| catalog[i].canonical.is_some() && hints[i].may_resolve()).collect();
        let shared = Mutex::new(cache);
        let next = AtomicUsize::new(0);
        type Scanned = (Option<(specialization::Prescan, Duration)>, Duration);
        let done: Vec<Mutex<Option<Scanned>>> = wanted.iter().map(|_| Mutex::new(None)).collect();
        let work = || {
            let mut scratch = Vec::new();
            loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                let Some(&i) = wanted.get(k) else { break };
                let start = Instant::now();
                let body = catalog[i].canonical.as_ref().and_then(|stored| cache::Cache::body_ahead(&shared, stored, &mut scratch));
                let read = start.elapsed();
                let scanned = body.map(|f| {
                    let start = Instant::now();
                    let prescan = hints[i].prescan(&f, guarded);
                    (prescan, start.elapsed())
                });
                *schedule::lock(&done[k]) = Some((scanned, read));
            }
        };
        // Bodies no worker took stay unscanned: planning reads them itself.
        std::thread::scope(|scope| {
            for _ in 0..jobs.min(wanted.len()) {
                if std::thread::Builder::new().spawn_scoped(scope, work).is_err() {
                    break;
                }
            }
        });
        cache = shared.into_inner().unwrap_or_else(PoisonError::into_inner);
        for (&i, slot) in wanted.iter().zip(done) {
            let Some((scanned, read)) = slot.into_inner().unwrap_or_else(PoisonError::into_inner) else { continue };
            plan_reads += read;
            catalog[i].times.lift += read;
            if let Some((_, elapsed)) = &scanned {
                catalog[i].times.abstract_analysis += *elapsed;
            }
            prescans[i] = scanned;
        }
    }
    let demands = specialization::plan(&mut hints, &indices, &components, &component, abi,
        |i, hints, masks, lanes| {
            let item = &mut catalog[i];
            let Some(stored) = item.canonical.as_ref() else { return; };
            if let Some((prescan, elapsed)) = prescans[i].take() && hints.resolve_prescanned(&prescan, masks) {
                planning.scan(lanes, elapsed);
                return;
            }
            let start = Instant::now();
            let read = cache.body(stored);
            let body = match read {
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
    drop(hints);
    // Content digests of the components, callees first (see `reuse`).
    let component_callees: Vec<BTreeSet<usize>> = components.iter().enumerate().map(|(id, members)| {
        members.iter().flat_map(|&i| &edges[i]).map(|&j| component[j]).filter(|&c| c != id).collect()
    }).collect();
    // A folded load or branch can affect any member of a recursive group.
    // PE callers can analyze an ordinary direct call across this boundary
    // as opaque (below). A trampoline substitution is not an ordinary call;
    // retain the dependency there, and in the unbound ELF dispatch model.
    let mut static_only = Vec::new();
    if numeric.is_some() {
        static_only.reserve_exact(components.len());
        for (members, callees) in components.iter().zip(&component_callees) {
            let tainted = members.iter().any(|&i| catalog[i].static_only_reads)
                || (pe_loader.is_none() || members.iter().any(|&i| !through[i].is_empty()))
                    && callees.iter().any(|&callee| static_only[callee]);
            static_only.push(tainted);
        }
    }
    let numeric_safe = |id: usize| !static_only.get(id).copied().unwrap_or(false);
    // Narrow only callers with a concrete request and a verified leaf.
    // This pass, like the rest of the flow catalog, also runs on SCC replay.
    let mut extents = BTreeMap::new();
    for ((&entry, item), &id) in addresses.iter().zip(&catalog).zip(&component) {
        if !numeric_safe(id) { continue; }
        if let Some(body) = &item.flow {
            for &e in &body.extents { extents.insert((entry, ir_core::ast::RegId(e.register)), e); }
        }
    }
    for (&entry, (summary, _)) in linked.into_iter().flatten() {
        if linked_source(entry).is_none() { continue; }
        if let Some(flow) = &summary.flow {
            for &e in &flow.extents {
                if e.alias.is_none_or(|r| abi.results.contains(&ir_core::ast::RegId(r))) {
                    extents.insert((entry, ir_core::ast::RegId(e.register)), e);
                }
            }
        }
    }
    for (&entry, item) in addresses.iter().zip(&mut catalog) {
        if !item.flow.as_ref().is_some_and(|body| body.requests.iter().any(|k| extents.contains_key(k))) { continue; }
        let (body, sources) = match item.canonical.as_ref().and_then(|stored| cache.artifact(stored)) {
            Some(artifact) => artifact,
            None => {
                cache.profile.reloads += 1;
                reload_uncached(entry, item, &mut load)?
            }
        };
        if let Some(sources) = sources {
            item.set_flow(ir_analysis::codeptr::flow::collect_with_dispatch(&body, abi, frame_contract, &sources,
                &|callee, reg| extents.get(&(callee, reg)).copied(), guard_dispatch));
        }
    }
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
    let digests = match fingerprint {
        Some(fingerprint) => {
            use std::fmt::Write as _;
            let contract = reuse::hex_sha1(format!(
                "arch-host-observer-v3/projected-call-footprint-v1/flow-v4/param-fields-v3/canonical-calls-v2/numeric-fields-v1\n{fingerprint}\n{frame_contract:?} {private_stack_values} {track_sizes} {delegation:?} {max_region_nodes} {limits:?} {coverage:?}\n\
                 {:?} {:?} {:?} {} {} {} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}\n",
                abi.name, abi.stack_pointer, abi.program_counter, abi.stack_alignment,
                abi.call_return_stack_adjust, abi.call_stack_home, abi.pointer_width, abi.pointer_displacement,
                abi.return_address, abi.args, abi.results, abi.callee_saved, abi.fp_args, abi.fp_results, abi.arg_banks,
            ).as_bytes());
            // These inputs are shared by all regions. Hash the normalized
            // byte ranges that analysis actually sees, not the caller's ordering.
            let mut evidence = format!("{addresses:?}\n{rejected_seeds:?}\n{trampolines:?}\n{}", leaf_vtables.is_some()).into_bytes();
            evidence.push(u8::from(layout_loader.is_some()));
            evidence.extend(format!("\nimage-bindings-v2 {elf_imports:?} {guard_dispatch:?}\n").bytes());
            serde_json::to_writer(&mut evidence, &(data_ranges, object_bases.filter(|bases| !bases.is_empty()), linked_tables))
                .map_err(|e| e.to_string())?;
            for ranges in [image, initial_data, numeric.as_ref()] {
                evidence.push(u8::from(ranges.is_some()));
                let ranges = ranges.map_or(&[][..], ReadOnlyImage::ranges);
                evidence.extend((ranges.len() as u64).to_le_bytes());
                for &(base, bytes) in ranges {
                    evidence.extend(base.to_le_bytes());
                    evidence.extend((bytes.len() as u64).to_le_bytes());
                    evidence.extend(arch_common::image_sha1(bytes));
                }
            }
            let global_evidence = reuse::hex_sha1(&evidence);
            let mut digests: Vec<(reuse::InputDigests, String)> = Vec::with_capacity(components.len());
            let (mut body, mut declaration, mut callee, mut specialization) =
                (String::new(), String::new(), String::new(), String::new());
            let mut evidence = String::new();
            let mut sorted = Vec::new();
            // The same library summary may be imported by thousands of sites.
            // Hash its full canonical payload once, not once per reference.
            let mut imports = BTreeMap::new();
            for (id, members) in components.iter().enumerate() {
                let _ = writeln!(evidence, "{global_evidence} {:?}", static_only.get(id));
                sorted.clear();
                sorted.extend(members.iter().copied());
                sorted.sort_unstable();
                for &i in &sorted {
                    let (a, item) = (addresses[i], &catalog[i]);
                    let declared = declared_body(&a).is_some();
                    let receipt = proved_body(&a).is_some();
                    if declared || receipt {
                        let op = declared_allocators.filter(|_| declared).and_then(|m| m.get(&a));
                        let _ = writeln!(declaration, "{a:?} {declared} {receipt} {:?} {op:?}", item.content);
                    } else {
                        let _ = writeln!(body, "{a:?} {:?}", item.content);
                    }
                    let wire = serde_json::to_string(&item.wire).map_err(|e| e.to_string())?;
                    let _ = writeln!(evidence, "machine-calls-v2 member {a:?} {wire} {:?} {:?} {:?} {:?} {:?} {} {} {}",
                        item.direct, item.dead, through[i], item.trampoline, item.code_discovery,
                        item.missing_register_paths, needed[i] != 0, exports.is_some_and(|set| set.contains(&a)));
                    for edge in &item.edges {
                        let _ = writeln!(evidence, "{:?} {:?}", edge.site, edge.wire);
                    }
                    if let Some(exits) = bounded_returns.get(&a) { let _ = writeln!(evidence, "link-loans {exits:?}"); }
                    // Incoming requests affect the variants it publishes.
                    let _ = write!(specialization, "{a:?} {}", demands[i].candidate());
                    for key in demands[i].requests() {
                        let _ = write!(specialization, " {key:?}");
                    }
                    specialization.push('\n');
                    for &(_, target) in &item.direct {
                        if let Some(bound) = proved_return_bounds.and_then(|bounds| bounds.get(&target)) {
                            let _ = writeln!(declaration, "return bound {target:?} {bound:?}");
                        }
                        if indices.contains_key(&target) { continue; }
                        let _ = match linked.and_then(|bound| bound.get(&target)) {
                            Some((summary, places)) => {
                                let hash = imports.entry(target).or_insert_with(|| {
                                    crate::session::sha256::serialized((summary, places))
                                });
                                writeln!(callee, "linked {target:?} {hash:?} {:?}", linked_source(target))
                            }
                            None => writeln!(callee, "external {target:?}"),
                        };
                    }
                }
                for &dependency in &component_callees[id] {
                    let _ = writeln!(callee, "callee {}", digests[dependency].1);
                }
                // The variants its callees built stay resident while it is analyzed.
                let callees: BTreeSet<usize> = sorted.iter().flat_map(|&i| &edges[i]).copied().filter(|&j| component[j] != id).collect();
                for j in callees {
                    let resident: Vec<Key> = demands[j].keys().collect();
                    if !resident.is_empty() {
                        let _ = writeln!(specialization, "resident {:?} {resident:?}", addresses[j]);
                    }
                }
                let inputs = reuse::InputDigests {
                    body: reuse::hex_sha1(body.as_bytes()),
                    contract: contract.clone(),
                    declaration: reuse::hex_sha1(declaration.as_bytes()),
                    callee: reuse::hex_sha1(callee.as_bytes()),
                    specialization: reuse::hex_sha1(specialization.as_bytes()),
                    evidence: reuse::hex_sha1(evidence.as_bytes()),
                };
                let digest = inputs.digest();
                digests.push((inputs, digest));
                body.clear();
                declaration.clear();
                callee.clear();
                specialization.clear();
                evidence.clear();
            }
            digests
        }
        None => Vec::new(),
    };
    // Failure removes unsourced canonical calls. Only retained machine
    // edges can witness a boundary in a failed row, including on replay.
    let failed_boundary = |item: &CatalogEntry| item.edges.iter().any(|e| e.wire.kind.is_direct()
        && indices.get(&e.wire.target.into()).is_some_and(|&j| !numeric_safe(component[j])));
    for (members, &tainted) in components.iter().zip(&static_only) {
        if tainted {
            let marker = if pe_loader.is_some() { crate::BOUND_DISPATCH_READS } else { crate::STATIC_ONLY_READS };
            for &i in members { catalog[i].wire.diagnostics.push(marker.into()); }
        } else if pe_loader.is_some() {
            for &i in members {
                if edges[i].iter().any(|&j| !numeric_safe(component[j]))
                    && (catalog[i].wire.failure.is_none() || failed_boundary(&catalog[i])) {
                    catalog[i].wire.diagnostics.push(crate::OPAQUE_STATIC_CALLS.into());
                }
            }
        }
    }
    // Every component's digest in analysis order, failed ones too: two
    // builds with the same schedule analyze the same inputs in the same order.
    let schedule = fingerprint.map(|_| {
        let text: String = digests.iter().map(|(_, digest)| digest.as_str()).collect();
        reuse::hex_sha1(text.as_bytes())
    });
    use reuse::Miss;
    // All component workers can resolve imported call identities without
    // reloading another body or guessing the issuer of a Thumb BL bundle.
    let mut call_sites = BTreeMap::new();
    for item in &catalog {
        for edge in &item.edges {
            if edge.wire.kind == EdgeKind::Direct && let Some(block) = edge.site {
                call_sites.entry((item.wire.entry, block.0, edge.wire.target))
                    .and_modify(|pc| { if *pc != Some(edge.wire.source) { *pc = None; } })
                    .or_insert(Some(edge.wire.source));
            }
        }
    }
    let mut plan = match reuse {
        None => vec![Err(Miss::Unavailable); components.len()],
        Some(old) if Some(old.fingerprint.as_str()) != fingerprint => vec![Err(Miss::Contract); components.len()],
        Some(old) => {
            let model = crate::query::abi_lifter(abi).map(|lifter| (lifter, abi));
            // A changed input digest cannot be used to find the old record.
            // Match on the stable, sorted entries actually analyzed instead.
            let by_entry: BTreeMap<_, _> = old.components.iter()
                .filter_map(|record| Some((record.entries().next()?, record))).collect();
            crate::ordered_map(components.len(), jobs, |id| {
                let (inputs, digest) = &digests[id];
                let mut ordered: Vec<_> = components[id].iter().copied().filter(|&i| catalog[i].wire.failure.is_none()).collect();
                ordered.sort_unstable();
                let first = *ordered.first().ok_or(Miss::Unavailable)?;
                let record = *by_entry.get(&Pc::from(addresses[first])).ok_or(Miss::Unavailable)?;
                if !record.entries().eq(ordered.iter().map(|&i| Pc::from(addresses[i]))) {
                    return Err(Miss::Unavailable);
                }
                let record = record.compare(inputs, digest)?;
                if record.members.iter().zip(&ordered).any(|(m, &i)| m.row.static_only_reads() == numeric_safe(id)
                    || m.row.opaque_static_calls() != (catalog[i].wire.opaque_static_calls()
                        && (m.row.failure.is_none() || failed_boundary(&catalog[i])))) {
                    return Err(Miss::GlobalEvidence);
                }
                // Without a width model we cannot certify cached arguments.
                let model = model.ok_or(Miss::Unavailable)?;
                record.validate_with_model(Some(model), frame_contract == FrameContract::StrictFlatMemory)
                    .map_err(|_| Miss::Unavailable)?;
                for (member, &i) in record.members.iter().zip(&ordered) {
                    // Reads and arguments are analysis results. The entire
                    // machine transfer inventory must come from this build.
                    let identity = |site, e:&CallEdge| (site,e.source,e.target,e.kind,e.location);
                    if !member.edges.iter().map(|(site,e)| identity(*site,e))
                        .eq(catalog[i].edges.iter().map(|e| identity(e.site,&e.wire))) {
                        return Err(Miss::GlobalEvidence);
                    }
                    if let Some(code) = &member.code {
                        if !code.discovery.matches_catalog(&catalog[i].code_discovery) { return Err(Miss::GlobalEvidence); }
                    } else if member.row.failure.is_none() && !catalog[i].code_discovery.matches_catalog(&Default::default()) {
                        return Err(Miss::GlobalEvidence);
                    }
                    if member.row.call_facts.computed.iter().any(|(b,_)| catalog[i].computed.binary_search(b).is_err()) {
                        return Err(Miss::Unavailable);
                    }
                    if member.row.failure.is_none() {
                        if !member.row.call_facts.direct.iter().copied().eq(catalog[i].direct.iter().map(|&(b, target)| {
                            let target = Pc::from(target);
                            (b.0, target, call_sites.get(&(member.row.entry, b.0, target)).copied().flatten())
                        })) { return Err(Miss::Unavailable); }
                    } else if !member.row.call_facts.is_empty() || !member.row.delegated_accesses.is_empty()
                        || member.edges.iter().any(|(b, edge)| edge.kind.is_direct() && b.is_some_and(|b|
                            !catalog[i].direct.contains(&(b, edge.target.into()))))
                    {
                        return Err(Miss::Unavailable);
                    }
                    for d in &member.row.delegated_accesses {
                        let mut owner = member.row.entry;
                        for &(target,block,source) in std::iter::once(&(d.callee,d.block,d.access.source)).chain(&d.tail) {
                            let Some(&j) = indices.get(&owner.into()) else { return Err(Miss::Unavailable) };
                            if !catalog[j].direct.contains(&(BlockId(block),target.into()))
                                || source.is_some() && call_sites.get(&(owner,block,target)) != Some(&source) {
                                return Err(Miss::Unavailable);
                            }
                            owner = target;
                        }
                    }
                }
                Ok(record)
            })
        }
    };
    // Analyzed callers need live callee summaries, which replay does not
    // publish. Propagate that requirement only through members that run.
    for (id, members) in components.iter().enumerate().rev() {
        if plan[id].is_ok() { continue; }
        for &i in members.iter().filter(|&&i| catalog[i].wire.failure.is_none()) {
            for &j in &edges[i] {
                if component[j] != id && plan[component[j]].is_ok() {
                    plan[component[j]] = Err(Miss::Unavailable);
                }
            }
        }
    }
    let (replayed_count, mut replayed_lookups) = plan.iter().filter_map(|decision| decision.as_ref().ok())
        .fold((0, 0usize), |(count, lookups), record| (count + 1, lookups.saturating_add(record.trampoline_lookups)));
    let mut replaying = replayed_count != 0;
    let same_build = reuse.is_some_and(|table| replayed_count == table.components.len()
        && replayed_count == components.iter().filter(|members| members.iter().any(|&i| catalog[i].wire.failure.is_none())).count()
        && Some(&table.schedule) == schedule.as_ref());
    // Evictions or refused evaluations can make a record depend on the
    // old run's order rather than just on the component's inputs.
    let declined = replaying && reuse.is_some_and(|table| table.evaluations_refused || table.evicted && !same_build);
    if declined || !allow_replay {
        for decision in &mut plan {
            if decision.is_ok() {
                *decision = Err(Miss::Unavailable);
            }
        }
        replaying = false;
        replayed_lookups = 0;
    }
    let mut records: Vec<SccRecord> = Vec::new();
    let mut cached_exports = BTreeMap::<Address, Option<effects::ExportSummary>>::new();
    let mut shared = Times {
        aggregation: start.elapsed().saturating_sub(plan_reads + (planning.exact - exact_before)),
        ..Default::default()
    };
    let mut profile = RunProfile {
        jobs: jobs.max(1),
        requested_roots: entries.len(),
        specialization_plan_exact_functions: planning.functions,
        specialization_plan_exact_lanes: planning.lanes,
        specialization_plan_uncached_functions: planning.uncached,
        specialization_plan_exact_us: us(planning.exact),
        ..Default::default()
    };
    let mut published = Published::default();
    // Calls bound to another image's exports take the summaries its index exports.
    for (&at, (summary, placement)) in linked.into_iter().flatten() {
        if indices.contains_key(&at) {
            return Err(format!("linked import {at:?} is also a function of this image"));
        }
        if frame_contract == FrameContract::StrictFlatMemory {
            summary.validate_conservative_unmodeled()?;
        }
        let (mut effects, scheme) = summary.import_with_source(placement, linked_source(at))?;
        effects.out_writes.retain(|field| field.dispatch_table.is_none_or(|table| linked_tables.get(&table)
            .is_some_and(|table| table.matches(field.access.width.bits(), field.access.endian == ir_core::ast::Endian::Big))));
        published.imports.insert(at, Arc::new(effects));
        published.schemes.insert(at, Arc::new(scheme));
    }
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
    let auditing = audit.is_some();
    // Reusable and audited results carry much larger payloads than ordinary
    // builds. Keep their original count limit; for other builds use a cheap
    // estimate of each pending result's profile and per-call evidence.
    let byte_offsets = (jobs > 1 && fingerprint.is_none() && !auditing).then(|| {
        let mut offsets = Vec::with_capacity(components.len() + 1);
        offsets.push(0usize);
        let call_bytes = size_of::<(Address, CallerUse)>() + abi.all_arg_registers().count() * size_of::<Passed>();
        let mut offset = 0usize;
        for members in &components {
            let mut size = size_of::<ComponentOutput>();
            for &i in members {
                let sites = catalog[i].direct.len().max(catalog[i].edges.len());
                size = size.saturating_add(size_of::<FunctionProfile>())
                    .saturating_add(sites.saturating_mul(call_bytes));
            }
            offset = offset.saturating_add(size);
            offsets.push(offset);
        }
        offsets
    });
    let published = Mutex::new(published);
    let needed: Vec<AtomicUsize> = needed.into_iter().map(AtomicUsize::new).collect();
    let slots: Vec<Mutex<Option<CatalogEntry>>> = catalog.into_iter().map(|item| Mutex::new(Some(item))).collect();
    let cache = Mutex::new(cache);
    let peaks = Mutex::new(peaks);
    // One component, analyzed from its members' bodies and the summaries its
    // callees published (or replayed from an earlier build's record).
    let task = |id: usize, reloader: &schedule::Reloader, permits: &schedule::Permits<'_>| -> Result<ComponentOutput, String> {
        let numeric_safe = numeric_safe(id);
        let mut catalog = Members::take(&slots, &components[id]);
        let mut members = components[id].clone();
        members.retain(|&i| catalog[i].wire.failure.is_none());
        if members.is_empty() {
            catalog.restore(&slots);
            let mut out = ComponentOutput::default();
            out.profile.reanalyzed_sccs = 1;
            out.profile.reuse_misses.record(plan[id].expect_err("no record for catalog failures"));
            return Ok(out);
        }
        members.sort_unstable();
        for &i in &members {
            catalog[i].scc_members = members.len();
        }
        let mut cached_exports = Vec::new();
        let mut st = Attempt::new(catalog, BTreeMap::new(), evaluations.view());
        st.profile.largest_scc = members.len();
        let replayed = plan[id].ok();
        if let Some(record) = replayed {
            // An earlier build analyzed the same inputs: take what it left behind.
            st.profile.reused_sccs += 1;
            for (member, &i) in record.members.iter().zip(&members) {
                let item = &mut st.catalog[i];
                item.wire = member.row.clone();
                item.returning_saved = member.returning_saved;
                for (edge,(_,saved)) in item.edges.iter_mut().zip(&member.edges) {
                    edge.wire.reads.clone_from(&saved.reads);
                    edge.wire.args.clone_from(&saved.args);
                }
                item.code = member.code.clone();
                if let Some(code) = &mut item.code {
                    for site in &mut code.facts.tail_sites {
                        site.forwarded = item.forwarded_tails.binary_search(&site.block).is_ok();
                    }
                }
                if export_set.is_some_and(|set| set.contains(&addresses[i])) {
                    cached_exports.push((addresses[i], member.export.clone()));
                }
            }
            st.scc_uses.clone_from(&record.uses);
            st.passed.clone_from(&record.passed);
        } else {
            st.profile.reanalyzed_sccs += 1;
            st.profile.reuse_misses.record(plan[id].expect_err("component is not replayed"));
            // Only analysis reads live callee summaries; replay uses the record.
            let own: BTreeSet<Address> = members.iter().map(|&i| addresses[i]).collect();
            let callees: BTreeSet<Address> = members.iter()
                .flat_map(|&i| edges[i].iter().map(|&j| addresses[j]).chain(st.catalog[i].direct.iter().map(|&(_, a)| a)))
                // One shared deny-list for type / numeric schemes, generic
                // effects and all specialized footprint variants. Omission
                // uses the ordinary ABI-only unknown-call transfer, never a
                // summary inferred from the static view (even for replay).
                .filter(|a| !own.contains(a) && (!numeric_safe || static_only.is_empty()
                    || indices.get(a).is_none_or(|&i| !static_only[component[i]])))
                .collect();
            fn published_for<V>(map: &BTreeMap<Address, Arc<V>>, wanted: &BTreeSet<Address>) -> Vec<(Address, Arc<V>)> {
                wanted.iter().filter_map(|a| Some((*a, Arc::clone(map.get(a)?)))).collect()
            }
            let (schemes, imports, footprint_variants) = {
                let p = schedule::lock(&published);
                (published_for(&p.schemes, &callees), published_for(&p.imports, &callees), published_for(&p.footprints, &callees))
            };
            let schemes: BTreeMap<Address, Scheme> = schemes.into_iter().map(|(a, s)| (a, Scheme::clone(&s))).collect();
            st.imports = imports.into_iter().collect();
            let footprint_variants = footprint_variants.into_iter().collect();
            let resident = reload(&members, &addresses, &mut st.catalog, &mut |entry| reloader.load(entry), &peaks, &cache);
            // One attempt on `members`, changing only `st`. `Ok(None)`: the
            // members' own bodies, reloaded for this attempt.
            let analyze = |st: &mut Attempt<'_>, members: &[usize], resident: Result<Option<&Resident>, String>, fallback: bool| {
                let Attempt {
                    catalog, imports, exports, effect_exports, footprint_exports, profile, shared, specialization,
                    scc_uses, passed, audited, scc_nodes, scc_lookups, evaluations,
                } = st;
                let code_facts = ir_analysis::extract::CodeFacts {
                    value: &code_value, dead: &dead, declared_body: &is_declared, depends_on_declarations: &depends_on_declarations,
                    return_bounds: proved_return_bounds, bounded_returns: Some(&bounded_returns),
                };
                let reloaded;
                let resident = match resident {
                    Ok(Some(resident)) => Ok(resident),
                    Ok(None) => {
                        reloaded = reload(members, &addresses, &mut *catalog, &mut |entry| reloader.load(entry), &peaks, &cache);
                        reloaded.as_ref().map_err(String::clone)
                    }
                    Err(error) => Err(error),
                };
                let wanted = members.iter().filter(|&&i| needed[i].load(Ordering::Relaxed) != 0).map(|&i| addresses[i]).collect();
                let mut attempt_exports = BTreeMap::new();
                let mut analysis_times = AnalysisTimes::default();
                let mut joint = Times::default();
                let mut region_nodes = None;
                let mut type_budget = None;
                let selection_counts = (specialization.used, specialization.fallback, specialization.witnesses.len());
                let result: Result<(), String> = (|| {
                    let (fs, sources) = resident?;
                    let analyze_types = |footprint_only, times: &mut AnalysisTimes, counts: &mut specialization::Counts, exports: &mut BTreeMap<Address, Scheme>| {
                        module::analyze_region(fs, abi, max_region_nodes, sources, numeric_image,
                            module::Region {
                                imports: &schemes, wanted: &wanted, exports, times,
                                frame_contract, guard: None, counts, code: Some(&code_facts), footprint_only,
                            })
                    };
                    let analysis = analyze_types(false, &mut analysis_times, &mut *specialization, &mut attempt_exports);
                    let analysis = match analysis {
                        // Keep the existing singleton retries for combined node pressure:
                        // they can recover complete types for individual SCC members.
                        Err(error) if module::region_type_budget(&error)
                            && (members.len() == 1 || error != "type constraints exceed analysis node budget") =>
                        {
                            (specialization.used, specialization.fallback, _) = selection_counts;
                            specialization.witnesses.truncate(selection_counts.2);
                            specialization.uses.clear();
                            attempt_exports.clear();
                            analysis_times.partial_regions.clear();
                            analysis_times.widened_regions.clear();
                            analysis_times.reduced_summaries.clear();
                            analysis_times.withheld_summaries.clear();
                            let analysis = analyze_types(true, &mut analysis_times, &mut *specialization, &mut attempt_exports)?;
                            analysis_times.partial_regions.extend(fs.keys().copied());
                            type_budget = Some(format!("partial types: {error}; type constraints omitted"));
                            Ok(analysis)
                        }
                        other => other,
                    };
                    specialization.uses.clear();
                    schedule::lock(&peaks).sample("type_region", Some(addresses[members[0]]), members.len());
                    let mut analysis = analysis?;
                    profile.largest_nodes = profile.largest_nodes.max(analysis.constraints.count);
                    region_nodes = Some(analysis.constraints.count);
                    let start = Instant::now();
                    let transfers = effects::Transfers {
                        private_stack_values,
                        incomplete: members.iter().filter(|&&i| catalog[i].wire.local_unresolved).map(|&i| addresses[i]).collect(),
                        register_cfg_complete: members.iter().filter(|&&i| {
                            catalog[i].wire.local_unresolved && !catalog[i].missing_register_paths
                        }).map(|&i| addresses[i]).collect(),
                        dead: members.iter().flat_map(|&i| {
                            let a = addresses[i];
                            catalog[i].dead.iter().map(move |&b| (a, b))
                        }).collect(),
                        proved_receipts: members.iter().map(|&i| addresses[i]).filter(|a| proved_body(a).is_some()).collect(),
                        allocators: fs.keys().filter(|a| is_declared(**a)).filter_map(|&a| {
                            Some((a, *declared_allocators?.get(&a)?))
                        }).collect(),
                        trampolines: members.iter().flat_map(|&i| {
                            let a = addresses[i];
                            through[i].iter().map(move |(block, targets)| ((a, *block), targets.clone()))
                        }).collect(),
                    };
                    let records = effects::summarize_region_with_variants(fs, &analysis, abi, &*imports, Some(&footprint_variants),
                        &transfers, sources, delegation)
                        .and_then(|mut region| {
                        let mut records = record::summarize(fs, sources, &analysis, &region, abi, numeric_safe)?;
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
                            let reads = if numeric_safe {
                                record::continuation_reads(&fs[&a], a, &analysis, abi,
                                    |target| effects.get(&target).or_else(|| imports.get(&target).map(Arc::as_ref)))
                            } else { BTreeMap::new() };
                            let item = &mut catalog[i];
                            let ranges = &analysis.ranges[&a];
                            let effect = &effects[&a];
                            if track_sizes && numeric_safe {
                                item.returning_saved = reuse::saved_mask(abi, |r| effect.preserves(r));
                            }
                            let unobserved = !effect.linked && !item.direct.is_empty() && record::holds_unmodeled(&fs[&a]);
                            let mut observations = Vec::new();
                            for &(block, callee) in &item.direct {
                                let uses = scc_uses.entry(callee).or_default();
                                // Evidence resting on another image's summary has no
                                // premise the callee's row can state: it is withheld.
                                if effect.linked && numeric_safe {
                                    uses.incomplete = true;
                                    continue;
                                }
                                uses.known = true;
                                uses.unobserved |= unobserved;
                                uses.declared |= effect.declared;
                                uses.proved_receipt |= effect.proved_receipt;
                                if let Some(reads) = reads.get(&block) {
                                    uses.observed.extend(reads);
                                } else {
                                    uses.incomplete = true;
                                }
                                // What this reachable site holds in the registers its callee may read.
                                if ranges.reachable(block) && let Some(call) = analysis.calls.get(&(a, block)) {
                                    let places = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                                    for &reg in call.signature.inputs.keys() {
                                        // Count a static-only caller as unknown, not absent:
                                        // dropping it would narrow the remaining sites' join.
                                        let (value, place) = if numeric_safe {
                                            (ranges.register(block,reg), places.iter().find(|(at, _)| *at == reg).map(|&(_, place)| place))
                                        } else { (None, None) };
                                        let p = Passed { caller:a, block, callee, register:reg.0, value, place };
                                        if abi.is_arg_register(reg) { observations.push(p.observation()); }
                                        passed.push(p);
                                    }
                                }
                            }
                            for edge in item.edges.iter_mut().filter(|_| numeric_safe) {
                                if edge.wire.kind.is_direct()
                                    && let Some(block) = edge.site.filter(|&b| ranges.reachable(b))
                                {
                                    let places = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                                    let frame = analysis.frames[&a].call_stack_arguments(block);
                                    edge.wire.args = record::call_site_args(ranges, block, places, frame, &arg_registers, abi);
                                }
                                if edge.wire.kind.is_call()
                                    && let Some(regs) = edge.site.and_then(|b| reads.get(&b)) {
                                    edge.wire.reads = Some(regs.clone());
                                }
                            }
                            let mut summary = records.remove(&a).expect("checked coverage");
                            summary.call_facts = std::mem::take(&mut item.wire.call_facts);
                            summary.call_facts.direct = item.direct.iter().map(|&(b,target)| {
                                let target = Pc::from(target);
                                (b.0, target, call_sites.get(&(summary.entry,b.0,target)).copied().flatten())
                            }).collect();
                            // Site facts survive the SCC cache before the whole-image
                            // join supplies targets. Never propagate these into caller joins.
                            if numeric_safe && !effect.linked && declared_body(&a).is_none() && proved_body(&a).is_none() {
                                for (i, body) in fs[&a].blocks.iter().enumerate() {
                                    if !matches!(body.term, Term::Call { .. }) { continue; }
                                    let block = BlockId(i as u32);
                                    if !ranges.reachable(block) || destination(&body.term).is_some()
                                        && !item.code_discovery.folded_call(block) { continue; }
                                    let args: Vec<_> = arg_registers.iter().filter_map(|&reg| {
                                        let value = ranges.register(block, reg)?;
                                        let (lo, hi) = value.unsigned()?;
                                        (lo == hi && value.width().bits() <= 64).then_some((reg.0, lo))
                                    }).take(crate::MAX_CALL_SITE_ARGS).collect();
                                    if !args.is_empty() { summary.call_facts.computed.push((block.0, args)); }
                                }
                            }
                            if collect_data_refs && declared_body(&a).is_none() && proved_body(&a).is_none() {
                                let mut accessed: Vec<_> = summary.accesses.iter()
                                    .filter_map(|access| Some((access.direct_addr()?, access.source))).collect();
                                accessed.sort_unstable();
                                let additional = |addr, pc| data_address(addr) && accessed.binary_search(&(addr, pc)).is_err();
                                (summary.data_refs, summary.data_refs_truncated) = record::data_refs(
                                    &fs[&a], sources.get(&a), ranges, &additional,
                                );
                            }
                            for d in &mut summary.delegated_accesses {
                                d.access.source = call_sites.get(&(summary.entry, d.block, d.callee)).copied().flatten();
                                let mut owner = d.callee;
                                for (target, block, pc) in &mut d.tail {
                                    *pc = call_sites.get(&(owner, *block, *target)).copied().flatten();
                                    owner = *target;
                                }
                            }
                            summary.name = std::mem::take(&mut item.wire.name);
                            summary.unknown_callers = true; // No closed-world claim for ROM entry targets.
                            summary.local_unresolved = item.wire.local_unresolved;
                            summary.call_observations = observations;
                            if item.wire.opaque_static_calls() {
                                // Structural edges survive pruning and body replacement. The
                                // published row must describe the boundary even when the solver
                                // never reached the call and produced no open-call effect.
                                summary.effects.unknown_call = true;
                                summary.effects.unknown_read = true;
                                summary.effects.unknown_write = true;
                                summary.effects.host_observer = true;
                                summary.out_writes.clear();
                            }
                            if numeric_safe {
                                summary.return_range = crate::ReturnRange::project(&summary, abi);
                            } else {
                                summary.returns.clear();
                                summary.returns_mode = None;
                                summary.return_origins.clear();
                                summary.return_remainders.clear();
                                summary.remainder_uses.clear();
                                summary.must_write_regs.clear();
                                summary.preserved.clear();
                            }
                            summary.diagnostics.append(&mut item.wire.diagnostics);
                            item.wire = summary;
                            let preserves_entry_vptr = |block| {
                                let Some(&target) = analysis.calls.get(&(a, block)).and_then(|call| call.target.as_ref()) else { return false };
                                let Some(callee) = effects.get(&target).or_else(|| imports.get(&target).map(Arc::as_ref)) else { return false };
                                // An admitted trampoline footprint may describe its targets, not
                                // the trampoline's own register-computed body.
                                if transfers.trampolines.contains_key(&(a, block)) { return false; }
                                let args = region.arguments.get(&(a, block)).map_or(&[][..], Vec::as_slice);
                                let modeled = (fs.contains_key(&target) || schemes.contains_key(&target))
                                    && !analysis.unmodeled_calls.contains(&(a, block));
                                codeptr::call_preserves_entry_vptr(callee, modeled, args, &analysis.frames[&a], abi)
                            };
                            let shared = codeptr::Shared { abi, image, initial_data, entry: &known_entry, entry_pc: &known_entry_pc,
                                bindings: ir_analysis::codeptr::ImageBindings { elf_imports: elf_imports.filter(|_| !numeric_safe),
                                    folded_writes: Some(&item.folded_writes), guard_dispatch },
                                trampolines: &*evaluations, dispatch: leaf_vtables.is_some() || layout_loader.is_some(),
                                preserves_entry_vptr: &preserves_entry_vptr };
                            evaluations.watch();
                            item.code = Some(codeptr::collect(a, &fs[&a], &analysis, sources, &shared,
                                std::mem::take(&mut item.code_discovery), &effect.dispatch_loads));
                            *scc_lookups = scc_lookups.saturating_add(evaluations.watched());
                            item.times.aggregation += start.elapsed();
                        }
                        if auditing {
                            audited.extend(effects.iter().map(|(a, summary)| (*a, summary.clone())));
                        }
                        // Footprint refinement needs this attempt's own generic effects.
                        // Give it a scratch map with only those and the callees'.
                        let mut scratch = fallback.then(|| std::mem::take(&mut *imports));
                        let visible = scratch.as_mut().unwrap_or(&mut *imports);
                        for a in &wanted {
                            let mut import = effects.remove(a).expect("effect coverage").for_import();
                            // Export loss blocks consumers, not the resident body's own effects.
                            catalog[indices[a]].wire.unknown_causes = import.unknown_causes;
                            // What a caller takes from here it takes from the declared body.
                            import.declared |= declared_body(a).is_some();
                            visible.insert(*a, Arc::new(import));
                        }
                        Ok(scratch)
                    });
                    joint.aggregation += start.elapsed().saturating_sub(
                        members.iter().map(|&i| catalog[i].times.aggregation).sum::<Duration>());
                    let scratch = records?;
                    let visible = scratch.as_ref().unwrap_or(&*imports);
                    let frames = std::mem::take(&mut analysis.frames);
                    drop(analysis);
                    let empty_sources = Provenance::new();
                    for &i in members {
                        let addr = addresses[i];
                        if let Some(export) = attempt_exports.get_mut(&addr) {
                            // `build` keeps one function's variants within `MAX_HELD_NODES`.
                            let installed = specialization::build(specialization::Build {
                                addr, function: &fs[&addr], source: sources.get(&addr).unwrap_or(&empty_sources),
                                context: guarded, frame: &frames[&addr], private_stack_values,
                                demand: &demands[i], imports: &schemes, code: Some(&code_facts),
                            }, export, &mut analysis_times, &mut *specialization);
                            specialization.uses.clear();
                            *scc_nodes += installed.iter().map(|&(_, nodes)| nodes).sum::<usize>();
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
                        *imports = scratch;
                    }
                    Ok(())
                })();
                schedule::lock(&peaks).sample("record_region", Some(addresses[members[0]]), members.len());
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
                for (&addr, times) in &analysis_times.functions {
                    let item = &mut catalog[indices[&addr]];
                    item.times.abstract_analysis += times.abstract_analysis;
                    item.times.retypd += times.retypd;
                }
                if result.is_ok() {
                    publish_type_diagnostics(&analysis_times, profile, |addr, partial, note| {
                        let row = &mut catalog[indices[&addr]].wire;
                        row.diagnostics.push(if partial { type_budget.as_deref().unwrap_or(note) } else { note }.into());
                        row.partial_types |= partial;
                    });
                    if fallback {
                        exports.extend(attempt_exports);
                    } else {
                        *exports = attempt_exports;
                    }
                } else {
                    (specialization.used, specialization.fallback, _) = selection_counts;
                    specialization.witnesses.truncate(selection_counts.2);
                    specialization.uses.clear();
                }
                result
            };
            // Members retried alone: no attempt reads another's results (each
            // starts from the same immutable callees' summaries), so idle capacity may help.
            let alone = |imports: &effects::ImportedEffects, attempts: &mut [Alone<'_>]| -> Vec<Option<String>> {
                let run = |(i, resident, attempt): &mut Alone<'_>| {
                    attempt.imports = imports.clone();
                    let resident = resident.take();
                    let error = analyze(attempt, std::slice::from_ref(i), Ok(resident.as_ref()), true).err();
                    attempt.imports = BTreeMap::new();
                    error
                };
                let helpers = if jobs > 1 { permits.enlist(attempts.len().saturating_sub(1)) } else { Vec::new() };
                if helpers.is_empty() {
                    return attempts.iter_mut().map(run).collect();
                }
                let next = AtomicUsize::new(0);
                let slots: Vec<Mutex<(&mut Alone<'_>, Option<String>)>> =
                    attempts.iter_mut().map(|attempt| Mutex::new((attempt, None))).collect();
                // Each helper holds a scheduler permit until its attempts run out, so
                // total active analysis threads never exceed `jobs`.
                let work = || loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    let Some(slot) = slots.get(k) else { break };
                    let mut slot = schedule::lock(slot);
                    let (attempt, error) = &mut *slot;
                    *error = run(attempt);
                };
                std::thread::scope(|scope| {
                    for permit in helpers {
                        // A thread the system refuses drops its permit and leaves its share to the others.
                        if std::thread::Builder::new().spawn_scoped(scope, move || {
                            let _permit = permit;
                            work();
                        }).is_err() {
                            break;
                        }
                    }
                    work();
                });
                slots.into_iter().map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner).1).collect()
            };
            // `Ok(Some(..))`: the joint attempt failed; each member goes alone,
            // from its own body (reloaded when `None`).
            let outcome: Result<Option<Fallback>, String> = match resident {
                // Too large to hold together.
                Err(error) if members.len() > 1 => Ok(Some((error, members.iter().map(|&i| (i, None)).collect()))),
                Err(error) => analyze(&mut st, &members, Err(error), false).map(|()| None),
                Ok(mut resident) => match analyze(&mut st, &members, Ok(Some(&resident)), false) {
                    Ok(()) => Ok(None),
                    Err(error) if members.len() == 1 => Err(error),
                    Err(error) => Ok(Some((error, members.iter().map(|&i| {
                        let addr = addresses[i];
                        let mut own = Resident::default();
                        own.0.insert(addr, resident.0.remove(&addr).expect("reloaded body"));
                        if let Some(source) = resident.1.remove(&addr) {
                            own.1.insert(addr, source);
                        }
                        (i, Some(own))
                    }).collect()))),
                },
            };
            let mut failed = Vec::new();
            match outcome {
                Ok(Some((error, residents))) => {
                    let mut attempts: Vec<_> = residents.into_iter()
                        .map(|(i, resident)| (i, resident, st.split(i, evaluations.view()))).collect();
                    let errors = alone(&st.imports, &mut attempts);
                    // Merged in member order, as one attempt after another would have.
                    for ((i, _, attempt), alone_error) in attempts.into_iter().zip(errors) {
                        st.absorb(attempt);
                        if let Some(alone_error) = alone_error {
                            failed.push((i, format!("SCC analysis: {error}; singleton analysis: {alone_error}")));
                        }
                    }
                    st.profile.scc_fallback_functions += members.len();
                    let note = format!("SCC fallback: the joint analysis of {} mutually recursive functions failed ({error}); \
                        retried alone with calls to other members of the cycle treated as unknown calls", members.len());
                    for &i in &members {
                        st.catalog[i].wire.diagnostics.push(note.clone());
                        for &j in edges[i].iter().filter(|&&j| component[j] == id) {
                            st.scc_uses.entry(addresses[j]).or_default().incomplete = true;
                        }
                    }
                }
                Ok(None) => {}
                Err(error) => failed.extend(members.iter().map(|&i| (i, format!("SCC analysis: {error}")))),
            }
            for (i, error) in failed {
                let item = &mut st.catalog[i];
                item.failed(error);
                if item.wire.opaque_static_calls() && !failed_boundary(item) {
                    item.wire.diagnostics.retain(|d| d != crate::OPAQUE_STATIC_CALLS);
                }
                for &(_, target) in &item.direct {
                    st.scc_uses.entry(target).or_default().incomplete = true;
                }
            }
            // Members' effects a non-fallback attempt left with the callees'.
            for a in &own {
                if let Some(effects) = st.imports.remove(a) {
                    st.effect_exports.insert(*a, effects);
                }
            }
        }
        let Attempt { mut catalog, exports, effect_exports, footprint_exports, profile, shared, specialization, scc_uses, passed, audited, scc_nodes, scc_lookups, .. } = st;
        // What this component leaves behind, as a later build replays it.
        let record = fingerprint.is_some().then(|| Box::new(match replayed {
            Some(record) => record.clone(),
            None => {
                SccRecord {
                digest: digests[id].1.clone(),
                inputs: digests[id].0.clone(),
                members: members.iter().map(|&i| {
                    let item = &catalog[i];
                    let edges: Vec<_> = item.edges.iter().map(|edge| (edge.site, edge.wire.clone())).collect();
                    reuse::MemberRecord {
                        row: item.wire.pre_join(item.wire.name.clone(), item.wire.diagnostics.clone()),
                        returning_saved: item.returning_saved,
                        edges,
                        code: item.code.clone(),
                        export: None,
                    }
                }).collect(),
                uses: scc_uses.clone(),
                summary_digest: [0;32],
                passed: passed.clone(),
                variant_nodes: scc_nodes,
                trampoline_lookups: scc_lookups,
                }
            },
        }));
        for &i in &members {
            // Failed or oversized SCCs may leave artifacts that were never materialized.
            catalog[i].canonical = None;
        }
        catalog.restore(&slots);
        {
            let mut p = schedule::lock(&published);
            for (addr, scheme) in exports {
                p.held += scheme.variant_nodes();
                p.schemes.insert(addr, Arc::new(scheme));
            }
            p.peak = p.peak.max(p.held);
            for (addr, effects) in effect_exports {
                p.imports.insert(addr, effects);
            }
            for (addr, built) in footprint_exports {
                p.footprints.insert(addr, Arc::new(built));
            }
        }
        // A callee's summaries go once its last caller here has finished.
        for &i in &members {
            for &j in &edges[i] {
                if component[j] != id && needed[j].fetch_sub(1, Ordering::AcqRel) == 1 {
                    let mut p = schedule::lock(&published);
                    if let Some(scheme) = p.schemes.remove(&addresses[j]) {
                        p.held -= scheme.variant_nodes();
                        p.released += scheme.variant_keys().count();
                    }
                    p.imports.remove(&addresses[j]);
                    p.footprints.remove(&addresses[j]);
                }
            }
        }
        Ok(ComponentOutput {
            record, uses: scc_uses, passed, cached_exports, profile, shared, counts: specialization, audited,
        })
    };
    // Merge in the callee-first order, as one serial pass would have, as soon
    // as every earlier component has merged.
    let mut specialization = specialization::Counts::default();
    let mut audited = Vec::new();
    schedule::run(jobs, &component_callees, byte_offsets.as_deref(), &task, &mut |out: ComponentOutput| {
        for (callee, uses) in &out.uses {
            caller_use.entry(*callee).or_default().merge(uses);
        }
        for p in out.passed {
            caller_arguments.entry(p.callee).or_default().entry(p.register).or_default().observe(p.value, p.place);
        }
        if let Some(record) = out.record {
            records.push(*record);
        }
        cached_exports.extend(out.cached_exports);
        shared.include(&out.shared);
        profile.absorb(out.profile);
        specialization.absorb(out.counts);
        audited.extend(out.audited);
    }, &mut load)?;
    let mut catalog: Vec<CatalogEntry> = slots.into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner).ok_or_else(|| "a catalog entry was not returned".to_owned()))
        .collect::<Result<_, _>>()?;
    let mut published = published.into_inner().unwrap_or_else(PoisonError::into_inner);
    let peaks = peaks.into_inner().unwrap_or_else(PoisonError::into_inner);
    let cache = cache.into_inner().unwrap_or_else(PoisonError::into_inner);
    profile.reuse_fallback = declined;
    let mut export_summaries = BTreeMap::new();
    for export in exports.into_iter().flatten() {
        // A branch folded using distinct synthetic bindings can leave a
        // perfectly ordinary scalar outside every relocation window. No
        // part of that scheme is an unconditional cross-image interface.
        if indices.get(export).is_some_and(|&i| !numeric_safe(component[i])) { continue; }
        let scheme = published.schemes.remove(export);
        let mut summary = published.imports.get(export).filter(|e| !e.proved_receipt).zip(scheme.as_deref())
            .and_then(|(effects, scheme)| {
                if effects.declared_noreturn || (!effects.has_returned_out_writes()
                    && (effects.declared || scheme.return_values().remainder_claims().any(|claim| claim.scoped.basis.depends_on_declarations)))
                {
                    effects::ExportSummary::declared_interface(effects, scheme, abi)
                } else {
                    Some(effects::ExportSummary::new(effects, scheme))
                }
            })
            .or_else(|| cached_exports.remove(export).flatten());
        // Flow is a post-join product, never an SCC input or result.
        if let Some(summary) = &mut summary { summary.flow = None; }
        export_summaries.insert(*export, summary);
    }
    // Replayed records were verified before admission and already contain
    // their pre-flow exports. Only new results need sealing.
    if !same_build || !replaying {
        for record in &mut records {
            for member in &mut record.members {
                if let Some(summary) = export_summaries.get(&member.row.entry.into()) {
                    member.export.clone_from(summary);
                }
            }
        }
        let hashes = crate::ordered_map(records.len(), jobs, |i| records[i].summary_digest());
        for (record, hash) in records.iter_mut().zip(hashes) { record.summary_digest = hash; }
    }
    if let Some(products) = products.as_deref_mut() {
        products.exports = export_summaries.into_iter().filter_map(|(export, summary)| Some((export, summary?))).collect();
        // Keep the binding, but no facts derived from a possibly pruned CFG.
        if !static_only.is_empty() {
            for &export in exports.into_iter().flatten() {
                if indices.get(&export).is_some_and(|&i| !numeric_safe(component[i])
                    && catalog[i].wire.failure.is_none() && !catalog[i].wire.proved_receipt && !catalog[i].wire.declared) {
                    products.exports.insert(export, effects::ExportSummary::dispatch_only(abi));
                }
            }
        }
        // Replayed rows rest on the evictions of an earlier build that evicted by
        // residency; this one's evictions follow from each function's own variants.
        products.evicted = replaying && reuse.is_some_and(|table| table.evicted);
        products.components = records;
        products.schedule = schedule.unwrap_or_default();
    }
    profile.specialization_built = specialization.built;
    profile.specialization_used = specialization.used;
    profile.specialization_fallback = specialization.fallback;
    profile.specialization_solver_nodes = specialization.solver_nodes;
    profile.specialization_peak_held_nodes = published.peak;
    profile.specialization_evicted = 0;
    profile.specialization_released = published.released;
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
        .filter_map(|(&a, item)| {
            item.verify_flow_exits();
            let mut code = item.code.take()?;
            code.discovery.restrict_to_live();
            Some((a, code))
        }).collect();
    if let Some(products) = products.as_deref_mut() && exports.is_some() {
        products.dispatch_tables = crate::dispatch::export(&mut products.exports, image, dispatch_data, abi,
            &|entry| indices.get(&entry).is_some_and(|&i| catalog[i].wire.failure.is_none()),
            linked_tables, collected.values().flat_map(|item| item.facts.table_stores.iter().map(|&(_, table)| table)));
    }
    // Replay snapshots describe pre-join facts. Mark body identities once
    // replay is done, before evaluating any proof eligibility predicate.
    for (address,item) in addresses.iter().zip(&mut catalog) {
        if declared_body(address).is_some() { (item.wire.declared,item.wire.declared_here) = (true,true); }
        if proved_body(address).is_some() { (item.wire.proved_receipt,item.wire.proved_receipt_here) = (true,true); }
    }
    let premises = |catalog: &[CatalogEntry], a: Address| {
        let row = indices.get(&a).map(|&i| &catalog[i].wire);
        crate::CodePtrConditions {
            declared_body: declared_body(&a).is_some() || row.is_some_and(|row| row.declared),
            proved_receipt: proved_body(&a).is_some() || row.is_some_and(|row| row.proved_receipt),
            linked_library: row.is_some_and(|row| row.linked_library),
            ..Default::default()
        }
    };
    let mut joined = codeptr::join(boot_memory, &collected, &evaluations, &known_entry, &known_entry_pc, image,
        &|a| premises(&catalog, a), linked_tables, leaf_vtables, initial_data);
    if pe_loader.is_none() && !static_only.is_empty() {
        joined.restrict_static_only(|a| !numeric_safe(component[indices[&a]]));
    }
    // Close global footprints before ownership decisions, after freezing
    // reusable rows. Corroboration never removes an open boundary.
    let boundary: Vec<_> = catalog.iter().map(|item| item.direct.iter().any(|(_, target)| !indices.contains_key(target))
        || item.edges.iter().any(|e| e.wire.kind == EdgeKind::DirectExternal
        || e.wire.kind == EdgeKind::Direct && indices.get(&e.wire.target.into()).is_none_or(|&j| catalog[j].wire.failure.is_some()))
        || joined.records.get(&item.wire.entry.into()).is_some_and(|sites| sites.iter().any(|s|
            s.completeness == crate::Completeness::Open || s.kind != crate::SiteKind::IndirectJump))).collect();
    memory::summarize(&mut catalog.iter_mut().map(|e| &mut e.wire).collect::<Vec<_>>(), memory_regions, &components, &edges, &boundary);
    if leaf_vtables.is_none() && let Some(loader) = layout_loader {
        // Limited PE indexing disables new roots, not callback rejection
        // or the receiver/store evidence required for layout membership.
        joined.recover_layouts(loader, &collected, &known_entry, &|a| premises(&catalog, a));
    }
    if let Some(image) = image {
        let mut transport = codeptr::flow::Transport { all_image_roots:catalog_coverage, imports: linked, sources: linked_sources,
            entries: linked_entries, methods: linked_methods, tables: Some(linked_tables),
            data_ranges: options.data_ranges, object_bases: options.object_bases,
            observed_vptr_stability, initial_thunk: initial_thunk.map(|t| t.0), evaluations: Some(&evaluations),
            products: products.as_deref_mut().filter(|_| exports.is_some()), ..Default::default() };
        let mut reload = |entry| {
            let f = load(entry).ok()?.functions.remove(&entry)?;
            let item = &catalog[indices[&entry]];
            (Footprint::of(&f) == item.size && direct_calls(&f).eq(item.direct.iter().copied())).then_some(f)
        };
        transport.filter_copies(abi, image, &catalog, &indices, &mut reload);
        transport.certify(options, abi, &joined, &collected, &catalog, &components, &indices, reload);
        transport.facts.record_checks(&mut catalog, &indices);
        let marked = |a| premises(&catalog, a);
        // Prefix validation still needs leaf boundaries in a limited catalog;
        // flow may use its validated words but must not publish new roots.
        let loader = leaf_vtables.or_else(|| layout_loader.map(|l| LeafVtables { word: l.word, leaf_end: &|_| None }));
        codeptr::flow::resolve(&catalog, &collected, &mut joined, abi, image, initial_data, loader, &marked, transport);
        for (entry, producer) in std::mem::take(&mut joined.producers) {
            for installation in producer.installations() {
                catalog[indices[&installation.stamp.writer.into()]].wire.installations.push(installation);
            }
            catalog[indices[&entry]].wire.installed_return = Some(Box::new(producer));
        }
        for (&owner, records) in &joined.records {
            for site in records {
                if let Some((writer, store)) = site.fresh_writer() {
                    catalog[indices[&writer.into()]].wire.fresh_stores.push(store);
                }
                if let Some(load) = site.confined_load(owner.into()) {
                    catalog[indices[&owner]].wire.confined_loads.push(load);
                }
                if let Some(a) = site.evidence.writer_accounting {
                    use crate::ownership::CallbackStore;
                    if let Some((pc, store)) = a.installation {
                        catalog[indices[&pc.into()]].wire.callback_stores.push(CallbackStore::Installation(store));
                    }
                    for writer in &site.evidence.writers {
                        catalog[indices[&writer.function.into()]].wire.callback_stores.push(CallbackStore::write(a.field, writer));
                    }
                }
            }
        }
        codeptr::flow::record_layouts(&mut catalog, &mut joined, abi, image, &options, &indices);
        // Only now are all contributing stores sorted and deduplicated.
        if !joined.registry_checks.is_empty() {
            let digest = crate::ownership::catalog_digest(indices.values().map(|&i| &catalog[i].wire))
                .ok_or("incomplete closed registry catalog")?;
            for (owner, checks) in std::mem::take(&mut joined.registry_checks) {
                let row = &mut catalog[indices[&owner]].wire;
                row.registry_checks = checks;
                row.registry_catalog = Some(Box::new(digest));
            }
        }
        codeptr::record_scopes(&mut catalog,&indices,&collected,&mut joined,abi,image);
        for (entry, checks) in joined.callback_checks {
            for (check,site) in checks.iter().zip(joined.records[&entry].iter().filter(|s| s.observed_callback())) {
                check.bindings(entry.into(),site,|b| catalog[indices[&b.owner().into()]].wire.callback_bindings.push(b.clone()));
                use crate::ownership::{Binding,CallbackBasis};
                if let CallbackBasis::Grounded { reader,writers } = &check.basis
                    && let [Binding::Veneer { call,.. }] = reader.steps.as_slice() {
                    let owner = call.callee;
                    let row = &mut catalog[indices[&owner.into()]].wire;
                    for p in writers {
                        let [Binding::TableCopy(copy)] = p.steps.as_slice() else { unreachable!() };
                        let target = evaluations.target(owner.into(),copy.word).expect("admitted veneer evaluation");
                        row.callback_bindings.push(Binding::Decode { owner,word:copy.word,target:target.into() });
                    }
                }
            }
            for arg in checks.iter().flat_map(|c| &c.actuals) {
                catalog[indices[&arg.caller.into()]].wire.callback_actuals.push(*arg);
            }
            catalog[indices[&entry]].wire.callback_checks = checks;
        }
        for item in &mut catalog {
            let row = &mut item.wire;
            if row.failure.is_some() { continue; }
            row.callback_actuals.sort_unstable();
            row.callback_actuals.dedup();
            if let Some(body) = &item.flow { row.record_copy_geometry(body); }
            row.callback_bindings.sort_unstable();
            row.callback_bindings.dedup();
            let Some(body) = &item.flow else { continue };
            row.record_returning_tails(body);
            if row.receiver_stamps.is_empty() { continue; }
            for (i,b) in body.blocks.iter().enumerate() {
                for store in &b.stores {
                    let (Some(source), Some(addr), Some(value)) = (store.source, store.address, store.value) else { continue };
                    use ir_analysis::codeptr::flow::Base;
                    let (Base::Entry(reg), Base::Static(table)) = (addr.base, value.base) else { continue };
                    if addr.index.stride == 0 && value.index.stride == 0 && value.offset == 0 && store.access.width == abi.pointer_width
                        && store.access.endian == ir_core::ast::Endian::Little && addr.offset % i64::from(abi.pointer_width.bits()/8) == 0
                        && row.receiver_stamps.iter().any(|s| s.table == table && s.register == reg.0 && s.offset == addr.offset && s.store == source.into()) {
                        row.receiver_stores.push(crate::FreshStore { block: i as u32, instruction: store.index, source: source.into(), table, receiver_offset: addr.offset });
                    }
                }
            }
            row.receiver_stores.sort_unstable();
            row.receiver_stores.dedup();
        }
    } else {
        codeptr::flow::diagnose_unmapped(&mut joined, &collected, abi);
    }
    // Trampoline evaluations share one budget. A replayed component's lookups
    // were spent before; this build spends them at the join, if at all. Without
    // a refusal in a build without the records, the order changes nothing.
    // (The build that wrote them did not refuse.)
    (joined.profile.evaluations, joined.profile.evaluations_refused) = evaluations.counts();
    let refused = joined.profile.evaluations_refused > 0;
    if replaying && (refused || !same_build && evaluations.spent().saturating_add(replayed_lookups) > codeptr::MAX_TRAMPOLINE_EVALUATIONS) {
        return Err(REUSE_FALLBACK.into());
    }
    // Which lookups a parallel build refused depends on its schedule.
    if jobs > 1 && refused {
        return Err(SERIAL_RERUN.into());
    }
    // Only the build whose rows these are shows its effect summaries.
    if let Some(audit) = audit {
        for (a, summary) in &audited {
            audit(*a, summary);
        }
    }
    if let Some(products) = products {
        products.evaluations_refused = refused;
        products.leaf_vtables = joined.leaf_vtables;
    }
    // Continuation reads are not analyzed at indirect call sites: caller-dead
    // conclusions for their targets would not cover these callers, written or not.
    for &target in &joined.targets {
        caller_use.entry(target).or_default().incomplete = true;
    }
    for (a, edges) in joined.edges {
        catalog[indices[&a]].wire.calls.extend(edges);
    }
    for (a, mut sites) in joined.records {
        let item = &mut catalog[indices[&a]];
        let row = &mut item.wire;
        if sites.iter().any(|s| s.evidence.installed.is_some())
            && let Some(body) = &item.flow {
            row.installed_predecessors.extend(body.blocks.iter().enumerate().filter_map(|(id,b)| {
                let &[prev] = b.predecessors.as_slice() else { return None };
                Some((id as u32,prev.0))
            }));
        }
        let word = abi.pointer_displacement.word_width(abi.pointer_width).bits();
        for site in &mut sites {
            if site.evidence.load_source.is_some() && crate::audit::load_witness(row, site, word, abi.pointer_width.bits()).is_none() {
                site.evidence.load_source = None;
            }
            if let Some(load) = site.installed_load(row.entry) { row.installed_loads.push(load); }
        }
        row.indirect_sites = Some(sites);
    }
    for (a, losses) in joined.losses { catalog[indices[&a]].wire.flow_losses = losses; }
    for (a, witnesses) in joined.leaf_relays { catalog[indices[&a]].wire.diagnostics.extend(witnesses); }
    profile.indirect = joined.profile;
    profile.indirect.parameter_seeded = seeded;
    profile.sat_dead_transfers = catalog.iter().map(|item| item.dead.len()).sum();
    for item in &mut catalog {
        if item.wire.declared_here {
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
    }
    // Static-only words cannot witness an exhaustive inventory of pointers.
    let complete = numeric.is_none() && all_image_roots == Some(true) && rejected_seeds.is_empty() && seeded == 0
        && catalog.iter().all(|f| !f.admitted_windows.is_empty());
    let mut exposed = BTreeSet::new();
    if complete && catalog.len() > entries.len() {
        for (&owner, item) in addresses.iter().zip(&catalog) {
            // A foreign body can enter a helper without a call or an
            // address literal. Recompute this evidence even on SCC replay.
            for &(start, last) in &item.admitted_windows {
                for (&entry, _) in indices.range(start..=Address { pc:last, ..start }) {
                    if entry != owner { exposed.insert(entry.into()); }
                }
            }
            for v in &item.data_literals {
                if let Some(entry) = (abi.code_pointer)(*v).filter(|a| known_entry(*a)) { exposed.insert(entry.into()); }
            }
        }
    }
    let (mut rows, profile) = finalize(catalog, &indices, &caller_use, &caller_arguments, &shared, profile);
    crate::numeric::join(&mut rows, abi, entries, exports, complete, (numeric_image.unwrap_or(&immutable), initial_data), exposed);
    Ok((rows, profile))
}

fn publish_type_diagnostics(times: &AnalysisTimes, profile: &mut RunProfile, mut emit: impl FnMut(Address, bool, &str)) {
    let notes = crate::compact::diagnostics::NOTES;
    for (list, count, partial, note) in [
        (&times.reduced_summaries, &mut profile.reduced_summaries, false, notes[2]),
        (&times.withheld_summaries, &mut profile.withheld_summaries, false, notes[3]),
        (&times.partial_regions, &mut profile.partial_regions, true, notes[1]),
        (&times.widened_regions, &mut profile.widened_regions, true, notes[0]),
    ] {
        for &addr in list.iter().collect::<BTreeSet<_>>() {
            *count += 1;
            emit(addr, partial, note);
        }
    }
}
