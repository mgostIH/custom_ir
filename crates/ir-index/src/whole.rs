//! Image-wide analysis: retain the call catalog, but only one SCC's bodies and solver state
//! per worker. Components run callee-first (see `schedule`): each reads only what its
//! callees published, so `--jobs` changes neither rows nor records.
mod analysis;
mod authority;
mod build;
mod cache;
mod catalog;
mod codeptr;
pub use codeptr::IndirectProfile;
pub use codeptr::flow::preservation::{
    CrossingDescriptor, CrossingKey, CrossingObject, CrossingPrecheck, FrameTrialOutcome,
    ProtectedCellDescriptor, run_frame_trial,
};
pub(crate) use codeptr::{MAX_DISPATCH_WORDS, MAX_FIELD_COMPARISONS, MAX_FUNCTION_EDGES, MAX_WRITERS_PER_SITE};
mod planning;
mod publication;
mod record;
pub mod registrations;
mod reuse;
pub(crate) use reuse::archive;
pub mod rtti;
pub use reuse::{ReuseMisses, SccRecord};
mod schedule;
mod store;
mod worklist;
#[cfg(test)]
mod tests;

use ir_analysis::{discover::{Discovery, Limits}, effects::{self, Effects}, extract::destination, frame::FrameContract, module::{AnalysisTimes, Scheme}, specialization::{self, Key}};
use store::{BodyStore, IntegrityError, OptionalLoad, ReloadError};
#[cfg(test)]
use analysis::publish_type_diagnostics;
use build::build_once;
use catalog::{CatalogEntry, JoinedEntry, collect_catalog};
use crate::{CallEdge, EdgeKind, PublishedSummary, summary::{self, ComponentSummary, ReadAuthority}};
use ir_analysis::Pc;
use crate::FlowRejection;
use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, Term}, provenance::{Address, Provenance, Site}};
use ir_passes::ReadOnlyImage;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex, PoisonError, atomic::{AtomicUsize, Ordering}},
    time::{Duration, Instant},
};

const MAX_REGION_NODES: usize = 100_000;
// Reject an oversized SCC before accumulating bodies or building constraints.
const MAX_REGION_ITEMS: usize = 200_000;

mod memory;
pub use cache::{CacheLimits, CacheProfile};
pub use codeptr::leaf::{LeafVtableEntry, LeafVtables};
pub use memory::HighWater;

pub(crate) use reuse::Passed;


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
    fn function(&self, summary: &PublishedSummary, scc_members: usize, materialized_nodes: Option<usize>) -> FunctionProfile {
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
            failed: summary.failure().is_some(),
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

/// A discovery callback threads may call at once ([`BuildOptions::discover`]).
pub type Discover<'a> = dyn Fn(Address) -> Result<Discovery, String> + Sync + 'a;

#[derive(Clone, Debug, Default, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CallerUse {
    pub(crate) observed: BTreeSet<u16>,
    known: bool,
    pub(crate) incomplete: bool,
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

/// Independent structural roots were solved without the other partition's
/// signatures or continuations. Merge their ABI observations, but never infer
/// dead outputs or complete loader coverage across that boundary.
pub fn append_partition(primary: &mut Vec<PublishedSummary>, mut leaves: Vec<PublishedSummary>, abi: &Abi<'_>) {
    fn incoming(rows: &mut [PublishedSummary], other: &[PublishedSummary]) {
        let mut sites = BTreeMap::<Pc, Vec<_>>::new();
        for caller in other {
            for target in caller.joined().calls.iter().map(|edge| edge.target)
                .chain(caller.call_facts().direct.iter().map(|s| s.1)) {
                sites.entry(target).or_default();
            }
            for &(_, target, reg, value) in caller.call_observations() {
                sites.entry(target).or_default().push((reg, value));
            }
        }
        for row in rows {
            let Some(extra) = sites.get(&row.entry) else { continue };
            row.joined_mut().caller_dead.clear();
            if row.failure().is_none() && !extra.is_empty() {
                let mut args: BTreeMap<_,_> = std::mem::take(&mut row.joined_mut().caller_arguments).into_iter()
                    .map(|arg| (arg.register, record::ArgumentUse::resume(arg))).collect();
                for &(reg, value) in extra {
                    args.entry(reg).or_default().observe(value.and_then(crate::RegisterFact::domain), None);
                }
                row.joined_mut().caller_arguments = row.local().inputs.iter().filter_map(|&reg| {
                    let pointer = row.local().input_types.get(&reg).is_some_and(|ty| ty.is_pointer() || ty.is_code());
                    Some(args.get(&reg)?.finish(reg, pointer))
                }).collect();
            }
            row.joined_mut().caller_arguments_incomplete = !row.joined().caller_arguments.is_empty();
            if !row.joined().caller_arguments_incomplete {
                row.joined_mut().declared_callers = false;
                row.joined_mut().proved_receipt_callers = false;
            }
        }
    }
    incoming(primary, &leaves);
    incoming(&mut leaves, primary);
    primary.extend(leaves);
    crate::numeric::open_partition(primary, abi);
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
    /// Opt-in import-callback registration inputs digested for SCC replay separation.
    /// Never fed into `Tails::starts`, `CalleeContract`, or `leaf_vtables`.
    pub import_callbacks: Option<&'a registrations::RegistrationInput>,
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
    pub schedule: [u8; 32],
}

/// Only the shared trampoline budget can request another build. Ordinary
/// failures (including arbitrary loader diagnostics) leave the loop via `?`.
enum Retry {
    WithoutReplay,
    Serial,
}

type BuildAttempt = Result<(Vec<PublishedSummary>, RunProfile), Retry>;

impl From<Retry> for String {
    fn from(retry: Retry) -> Self {
        match retry {
            Retry::WithoutReplay => "replay could not certify the trampoline evaluation budget".into(),
            Retry::Serial => "parallel build exhausted the trampoline evaluation budget".into(),
        }
    }
}

/// [`build_with_options`], also giving its [`Products`].
pub fn build_exporting(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    options: BuildOptions<'_>,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<(Vec<PublishedSummary>, RunProfile, Products), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile, Products), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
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
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
    let mut first_cache = Some(cache);
    with_budget_retries(options.jobs, |jobs, allow_replay| {
        options.jobs = jobs;
        let cache = first_cache.take().unwrap_or_else(|| {
            if let Some(products) = products.as_deref_mut() {
                *products = Products::default();
            }
            cache::Cache::new(options.cache)
        });
        build_once(entries, abi, readonly, limits, options, cache, seed_code, allow_replay,
            audit.as_deref_mut(), products.as_deref_mut(), None, &mut load)
    })
}

fn with_budget_retries(
    mut jobs: usize,
    mut attempt: impl FnMut(usize, bool) -> Result<BuildAttempt, String>,
) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
    let mut allow_replay = true;
    let mut parallel_fallback = false;
    loop {
        match attempt(jobs, allow_replay)? {
            Err(Retry::WithoutReplay) if allow_replay => allow_replay = false,
            Err(Retry::Serial) if jobs > 1 => {
                jobs = 1;
                parallel_fallback = true;
            }
            Ok((rows, mut profile)) => {
                profile.reuse_fallback |= !allow_replay;
                profile.parallel_fallback = parallel_fallback;
                return Ok((rows, profile));
            }
            Err(retry) => return Err(retry.into()),
        }
    }
}
