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
//! - `indirect:param`: pointers passed by known callers, or immutable words at a
//!   table base passed by a known caller: corroborated, never a closed caller set.
//! - `indirect:table_run` also records a dispatch slot, `*(*object + k)`: the
//!   known entries at offset `k` of the read-only tables whose addresses the
//!   image stores anywhere (a vtable a constructor installs): corroborated only,
//!   since nothing proves which table the object holds.
//! - `indirect:abi_candidate`: evidence that relies on open-call preservation or a
//!   stack-frame contract. It never proves completeness or preservation.
//!
//! Stored and passed values are decoded by the consuming site's own transfer.
//! Each function has a shared site-target allowance; a set is retained whole
//! or not at all. Legacy `indirect:*` edges also require source provenance.
use crate::IndirectReason;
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

use crate::{CallEdge, CodePtrConditions, Completeness, DispatchSlot, EdgeKind, FieldWriter, IndirectEvidence, IndirectRecord, ParameterTable, SiteKind, SiteOrigin};

mod callback;
pub(super) mod flow;
pub(super) mod leaf;
mod pipeline;
mod receiver;
pub(super) use receiver::{call_preserves_entry_vptr, corroborate_secondary_rtti, record_scopes};

/// Total retained site targets in one function, including targets with no source PC.
pub const MAX_FUNCTION_EDGES: usize = 4096;

/// Distinct trampoline exit evaluations of one run, at most (see [`Evaluations`]).
pub const MAX_TRAMPOLINE_EVALUATIONS: usize = 1 << 17;

/// Store-location comparisons of one run's field join, at most: past them, field sites
/// get no corroboration (counted as `join_limited`).
pub const MAX_FIELD_COMPARISONS: usize = 1 << 22;

/// One extra discovery wave; separate bounds on scanned words and new roots.
const MAX_PARAMETER_SEED_WORDS: usize = 1 << 16;
const MAX_PARAMETER_SEED_ROOTS: usize = 1024;

pub(crate) const MAX_WRITERS_PER_SITE: usize = 32;
/// Leading words of a read-only table examined for its dispatch extent.
pub(crate) const MAX_DISPATCH_WORDS: u64 = 1024;
const MAX_WRITERS_PER_FUNCTION: usize = 4096;

/// At a fixed dispatch slot the word and target identify the placement.
type Placement = (u64, Pc);
type Installer = (Pc, u32, usize);
type Omitted = BTreeMap<Placement, Installer>;

/// Retain a deterministic prefix covering distinct targets first. The slot
/// scan visits each table once. The shared slot memo keeps one installer
/// per evicted key; additional callback and leaf evictions are site-local.
#[derive(Default, Clone)]
struct Placements {
    writers: Vec<FieldWriter>,
    distinct: usize,
    shared: Option<Rc<Omitted>>,
    omitted: Omitted,
    coalesced: bool,
    writerless: bool,
}

impl Placements {
    fn insert(&mut self, writer: FieldWriter) {
        if self.distinct < MAX_WRITERS_PER_SITE && !self.writers[..self.distinct].iter().any(|w| w.target == writer.target) {
            self.writers.insert(self.distinct, writer);
            self.distinct += 1;
        } else {
            self.writers.push(writer);
        }
        if self.writers.len() > MAX_WRITERS_PER_SITE {
            let removed = self.writers.pop().expect("overflow");
            self.omitted.insert((removed.base, removed.target), (removed.function, removed.block, removed.instruction));
        }
    }

    fn merge(&mut self, writer: FieldWriter) {
        let key = (writer.base, writer.target);
        let installer = self.writers.iter().find(|w| (w.base, w.target) == key)
            .map(|w| (w.function, w.block, w.instruction))
            .or_else(|| self.omitted.get(&key).copied())
            .or_else(|| self.shared.as_ref()?.get(&key).copied());
        if let Some(old) = installer {
            self.coalesced |= old != (writer.function, writer.block, writer.instruction);
        } else {
            self.insert(writer);
        }
    }

    fn publish(mut self, evidence: &mut IndirectEvidence, cap: usize) {
        evidence.installation_witnesses_coalesced |= self.coalesced || self.writerless && !self.writers.is_empty();
        evidence.placement_witnesses_omitted = (self.omitted.len() + self.shared.as_deref().map_or(0, BTreeMap::len)) as u32;
        evidence.scan_incomplete |= self.writers.len() > cap;
        self.writers.truncate(cap);
        evidence.writers = self.writers;
    }
}

type TableBases = BTreeMap<(Address, RegId), BTreeMap<u64, Address>>;

#[derive(Default)]
pub(super) struct ParameterSeeds {
    bases: TableBases,
    consumers: Vec<(Address, IndirectSite)>,
}

pub(super) struct SeedWitness {
    pub caller: Address,
    pub consumer: Address,
    pub base: u64,
    pub word: u64,
}

impl ParameterSeeds {
    pub(super) fn record(&mut self, caller: Address, facts: Facts) {
        for (callee, reg, base) in facts.table_arguments {
            // Catalog callers are visited by entry; retain one witness per base.
            self.bases.entry((callee, reg)).or_default().entry(base).or_insert(caller);
        }
        self.consumers.extend(facts.sites.into_iter().map(|site| (caller, site)));
    }

    pub(super) fn targets(
        self, image: &ir_passes::ReadOnlyImage<'_>, trampolines: &Evaluations<'_>,
        in_code: &dyn Fn(Address) -> bool, admitted: &BTreeSet<Address>, free: usize,
    ) -> BTreeMap<Address, SeedWitness> {
        let mut seeds = BTreeMap::new();
        let root_limit = free.min(MAX_PARAMETER_SEED_ROOTS);
        let mut budget = MAX_PARAMETER_SEED_WORDS;
        'sites: for (consumer, site) in self.consumers {
            let Some(Origin::ParameterTable(table)) = &site.origin else { continue };
            let Some(bases) = self.bases.get(&(consumer, table.register)) else { continue };
            for (&base, &caller) in bases {
                if budget == 0 || seeds.len() == root_limit { break 'sites; }
                budget -= 1; // Even a base outside immutable memory costs one attempt.
                for (word, raw) in table.words(base, image).take(budget) {
                    budget -= 1;
                    let Some(target) = site.decode(raw, trampolines).filter(|&a| in_code(a)) else {
                        if table.bounds.is_none() { break; }
                        continue;
                    };
                    if !admitted.contains(&target) {
                        seeds.entry(target).or_insert(SeedWitness { caller, consumer, base, word });
                        if seeds.len() == root_limit { break 'sites; }
                    }
                }
            }
        }
        seeds
    }
}

/// One function's facts and the source PC of each indirect site.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct Collected {
    pub facts: Facts,
    #[serde(with = "super::reuse::pairs")]
    pub sources: BTreeMap<BlockId, Pc>,
    #[serde(with = "super::reuse::pairs")]
    pub writer_sources: BTreeMap<Site, Pc>,
    pub discovery: Discovered,
    #[serde(default, skip_serializing_if = "callback::Facts::is_empty")]
    callbacks: callback::Facts,
}

impl Collected {
    pub(super) fn computed_blocks(&self) -> BTreeSet<u32> {
        self.facts.sites.iter().filter(|s| !matches!(s.transfer,Some(Transfer::Trampoline(_)))).map(|s| s.block.0)
            .chain(self.discovery.folded_calls.iter().map(|(b,_)| b.0)).collect()
    }

    /// Validate persisted facts before the joins project them into lookup maps.
    pub(super) fn validate(&self) -> Result<(), String> {
        let facts = &self.facts;
        if !facts.table_store_offsets.is_sorted_by(|a, b| a.0 < b.0) {
            return Err("duplicate or out-of-order table store offset site".into());
        }
        if !facts.tail_sites.is_sorted_by(|a, b| a.block < b.block) {
            return Err("duplicate or out-of-order tail site block".into());
        }
        if !facts.dispatch_receivers.is_sorted_by(|a, b| a.0 < b.0) {
            return Err("duplicate or out-of-order dispatch receiver block".into());
        }
        if !facts.receiver_table_stores.is_sorted_by(|a, b| a.0 < b.0) {
            return Err("duplicate or out-of-order receiver table store site".into());
        }
        if !facts.table_stores.is_sorted_by(|a, b| a.0 < b.0) {
            return Err("duplicate or out-of-order table store site".into());
        }
        if !facts.secondary_receiver_stores.is_sorted_by(|a, b| a.site < b.site)
            || facts.secondary_receiver_stores.iter().any(|s| {
                !matches!(s.site, Site::Inst(..))
                    || s.displacement <= 0
                    || s.displacement % 4 != 0
                    || facts.receiver_table_stores.binary_search_by_key(&s.site, |r| r.0).is_ok()
                    || facts.table_stores.binary_search_by_key(&s.site, |t| t.0).is_err()
                    || facts.table_store_offsets.binary_search_by_key(&s.site, |t| t.0)
                        .ok()
                        .is_none_or(|i| facts.table_store_offsets[i].1 != s.displacement)
            })
        {
            return Err("invalid secondary receiver table store".into());
        }
        if !facts.register_only_receivers.is_sorted_by(|a, b| a < b) {
            return Err("duplicate or out-of-order register-only receiver block".into());
        }
        let sites = facts.sites.iter().chain(&facts.tail_sites).filter_map(|site| {
            if let Some(Origin::Table { location, .. } | Origin::Field(location)) = &site.origin { Some(location) } else { None }
        });
        let mut locations = sites.chain(facts.stores.iter().map(|(_, location, _)| location))
            .chain(facts.parameter_stores.iter().map(|store| &store.location));
        if locations.any(|location| !(1..=8).contains(&location.bytes) || location.stride != 0 && location.count == Some(0)) {
            return Err("a code-pointer location names no cell".into());
        }
        if !facts.initial_dispatches.is_sorted_by(|a, b| a.0 < b.0)
            || facts.initial_dispatches.iter().any(|(_, path)| !path.valid())
        {
            return Err("invalid initializer pointer-flow evidence".into());
        }
        self.callbacks.validate()
    }
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
struct DiscoveredJump {
    block: Option<BlockId>,
    proof: ir_analysis::discover::TransferProof,
    table: Option<u64>,
    residual: Option<BlockId>,
    source: Option<Pc>,
    constant: bool,
    closed: bool,
    targets: BTreeSet<Address>,
    static_targets: BTreeSet<Address>,
}

#[derive(Clone, Debug, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct Discovered {
    jumps: Vec<DiscoveredJump>,
    folded_calls: Vec<(BlockId, Address)>,
    #[serde(with = "super::reuse::pairs")]
    call_proofs: BTreeMap<BlockId, ir_analysis::discover::TransferProof>,
    // The value records whether the target belongs to discovery's exhaustive projection.
    #[serde(with = "super::reuse::nested_pairs")]
    calls: BTreeMap<BlockId, BTreeMap<Address, bool>>,
    static_calls: BTreeSet<(BlockId, Address)>,
    /// Derived during fresh discovery, compared before any replay. Filtering
    /// happens after recording the complete, unchanged discovery input.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    inactive: BTreeSet<BlockId>,
}

impl Discovered {
    /// Never replace a recorded transfer witness, a proved table arm, or
    /// an observed successor by a supplemental return proof.
    pub(super) fn take_return(&mut self, block: BlockId, accept: impl FnOnce(Pc) -> bool) -> Option<Pc> {
        let i = self.jumps.iter().position(|j| j.residual == Some(block))?;
        let jump = &self.jumps[i];
        let source = jump.source?;
        if jump.closed || jump.table.is_some() || !jump.targets.is_empty() || jump.constant
            || self.jumps.iter().filter(|j| j.source == Some(source)).count() != 1
            || !accept(source) { return None; }
        self.jumps.remove(i);
        Some(source)
    }

    pub(super) fn matches_catalog(&self, fresh: &Self) -> bool {
        self == fresh
    }

    pub(super) fn restrict_to_live(&mut self) {
        self.folded_calls.retain(|(block, _)| !self.inactive.contains(block));
        self.jumps.retain(|jump| jump.residual.is_none_or(|b| !self.inactive.contains(&b)));
    }

    pub(super) fn folded_call(&self, block: BlockId) -> bool {
        // Discovery records these in canonical block order.
        self.folded_calls.binary_search_by_key(&block, |c| c.0).is_ok()
    }

    pub(super) fn new(owner: Address, found: &Discovery, function: &Function) -> Self {
        let mut jumps: Vec<_> = found.indirect_jumps(owner).iter().map(|jump| DiscoveredJump {
            block: jump.block,
            residual: jump.residual,
            table: jump.table,
            proof: jump.proof,
            source: jump.source.map(Pc::from),
            constant: jump.constant,
            closed: jump.exhaustive_targets.is_some(),
            targets: jump.exhaustive_targets.clone().unwrap_or_default(),
            static_targets: if jump.constant { jump.exhaustive_targets.clone().unwrap_or_default() } else { BTreeSet::new() },
        }).collect();
        let jump_origins: BTreeMap<_, _> = found.indirect_jumps(owner).iter().enumerate()
            .map(|(index, jump)| ((jump.window, jump.site), index)).collect();
        let folded_calls = found.folded_computed_calls(owner).to_vec();
        let mut calls = BTreeMap::<_, BTreeMap<Address, bool>>::new();
        let mut static_calls = BTreeSet::new();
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
                // The origin, not the residual block or machine PC, identifies
                // the guard. Closure may also include dynamic-only guards.
                if !matches!(edge.evidence, EdgeEvidence::Dynamic(_)) { jump.static_targets.insert(edge.target); }
                if jump.targets.insert(edge.target) {
                    // A distinct candidate outside the closed set disagrees with that
                    // projection. Do not label their union as exhaustive.
                    jump.closed = false;
                }
            } else if let Some(Site::Term(block)) = edge.analysis_site
                && matches!(edge.evidence, EdgeEvidence::RomStatic { .. } | EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry))
                && matches!(function.blocks.get(block.0 as usize).map(|b| &b.term), Some(Term::Call { .. }))
            {
                if matches!(edge.evidence, EdgeEvidence::RomStatic { .. }) { static_calls.insert((block, edge.target)); }
                let exhaustive = calls.entry(block).or_default().entry(edge.target).or_default();
                *exhaustive |= proved;
            }
        }
        let inactive = found.graph.inactive_transfers.range((owner, BlockId(0))..=(owner, BlockId(u32::MAX)))
            .map(|&(_, block)| block).collect();
        Self { jumps, folded_calls, calls, static_calls, call_proofs: found.call_proofs(owner).cloned().unwrap_or_default(), inactive }
    }
}

/// The image-wide inputs of every function's collection.
pub(super) struct Shared<'a, 'i> {
    pub abi: &'a arch_common::Abi<'a>,
    pub image: Option<&'a ir_passes::ReadOnlyImage<'i>>,
    pub initial_data: Option<&'a ir_passes::ReadOnlyImage<'i>>,
    pub bindings: codeptr::ImageBindings<'a>,
    pub entry: &'a dyn Fn(Address) -> bool,
    /// Whether a known entry starts at a PC in any execution context.
    pub entry_pc: &'a dyn Fn(u64) -> bool,
    pub trampolines: &'a Evaluations<'a>,
    pub dispatch: bool,
    pub preserves_entry_vptr: &'a dyn Fn(BlockId) -> bool,
}

pub(super) fn collect(
    entry: Address,
    f: &Function,
    analysis: &Analysis,
    sources: &dyn ir_analysis::body::BodyTable<Provenance>,
    shared: &Shared<'_, '_>,
    discovery: Discovered,
    dispatch_loads: &BTreeMap<ir_core::ast::ValueId, (u64, bool)>,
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
    // Call terms with one target and continuation share a checked link bit
    // or have none, so they share the return summary that applies.
    let mut returned = BTreeMap::new();
    for (n, block) in f.blocks.iter().enumerate() {
        if let Term::Call { continuation, .. } = &block.term
            && let Some(target) = ir_analysis::extract::destination(&block.term)
        {
            let values = analysis.returns_at(entry, BlockId(n as u32));
            returned.entry((target, continuation.block))
                .and_modify(|prior: &mut Option<&ir_analysis::value::ReturnValues>| {
                    if prior.map(std::ptr::from_ref) != values.map(std::ptr::from_ref) { *prior = None; }
                })
                .or_insert(values);
        }
    }
    let returns = |term: &Term| {
        let Term::Call { continuation, .. } = term else { return None };
        returned.get(&(ir_analysis::extract::destination(term)?, continuation.block)).copied().flatten()
    };
    let cx = Context {
        abi: shared.abi,
        image: shared.image,
        entry: shared.entry,
        entry_pc: shared.entry_pc,
        trampolines: shared.trampolines,
        frame: analysis.frames.get(&entry),
        closed_writes: &analysis.closed_writes,
        returns: &returns,
        indexed: &indexed,
        constant: &constant,
        dispatch_loads: (!dispatch_loads.is_empty()).then_some(dispatch_loads),
    };
    let ranges = &analysis.ranges[&entry];
    let dispatch = shared.dispatch.then(|| sources.get(&entry)).flatten()
        .map(|source| codeptr::DispatchContext { source, preserves_entry_vptr: shared.preserves_entry_vptr });
    let mut facts = if let Some(data) = shared.initial_data {
        codeptr::collect_initialized(f, ranges, &cx, dispatch, data, shared.bindings)
    } else if let Some(dispatch) = dispatch {
        codeptr::collect_dispatch(f, ranges, &cx, dispatch)
    } else {
        codeptr::collect(f, ranges, &cx)
    };
    // A second table recognizer must not bypass discovery's section policy.
    // Keep independently projected candidates; never publish an unbounded or
    // out-of-section scan as another source of targets for this call.
    for site in &mut facts.sites {
        if let Some((lo, hi)) = discovery.call_proofs.get(&site.block).and_then(|proof| proof.table_section)
            && let Some(Origin::Table { location, .. }) = &site.origin {
            let end = location.count.and_then(|n| n.checked_sub(1))
                .and_then(|n| n.checked_mul(location.stride)).and_then(|delta| location.base.checked_add(delta))
                .and_then(|last| last.checked_add(u64::from(location.bytes)));
            if location.base < lo || end.is_none_or(|past| past > hi) { site.origin = None; }
        }
    }
    // The transfer's first machine address: a Thumb `bl` is a bundle of two halfwords,
    // which `record`'s single-instruction witness rule would reject.
    let first = |block: BlockId| -> Option<Pc> {
        let bundle = sources.get(&entry)?.get(&Site::Term(block))?;
        bundle.first().map(|inst| inst.address.into())
    };
    let writer_sources = facts.stores.iter().map(|&(site, ..)| site)
        .chain(facts.parameter_stores.iter().map(|s| s.site))
        .chain(facts.table_stores.iter().map(|&(site, _)| site))
        .chain(facts.callback_stores.iter().map(|s| s.site))
        .filter_map(|site| match sources.get(&entry)?.get(&site)?.as_ref() {
            [inst] => Some((site, inst.address.into())),
            _ => None,
        }).collect();
    let sources = facts.sites.iter().chain(&facts.tail_sites).map(|site| site.block)
        .chain(discovery.folded_calls.iter().map(|&(block, _)| block))
        .chain(facts.receiver_arguments.iter().map(|&(_, block, _)| block))
        .filter_map(|block| Some((block, first(block)?))).collect();
    let callbacks = callback::Facts::collect(entry, f, analysis, &facts);
    Collected { facts, sources, writer_sources, discovery, callbacks }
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
    /// Origin counts; only `closed` counts exhaustive sites.
    pub constant: usize,
    pub table: usize,
    pub table_run: usize,
    pub field: usize,
    pub parameter: usize,
    pub unclassified: usize,
    /// Parameter-derived table bases (included in `parameter`).
    pub parameter_tables: usize,
    /// Dispatch slots of a loaded pointer (included in `table_run`).
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub slots: usize,
    /// Computed tail jumps that keep the entry frame and read a dispatch slot
    /// or stored field, joined like call sites of that origin. They are jump
    /// rows, so they are not in `sites` or the origin counts.
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub tail_jumps: usize,
    /// Successfully lifted independent roots added by opt-in parameter-table evidence.
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub parameter_seeded: usize,
    /// Independently bounded structural functions and their receiver-scoped sites.
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub leaf_vtable_roots: usize,
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub leaf_vtable_sites: usize,
    /// Rows carrying ABI-conditional (never exhaustive by itself) evidence.
    pub abi_conditional: usize,
    /// Store-side witnesses retained, and sites for which some did not fit.
    pub writer_witnesses: usize,
    pub writer_limited: usize,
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
    /// Previously open sites with a value-flow witness, and sites blocked
    /// by an unvalidated table prefix or an exhausted slice.
    pub flow_sites: usize,
    pub flow_prefix_blocked: usize,
    pub flow_limited: usize,
}

fn join_conditions(into: &mut CodePtrConditions, from: CodePtrConditions) {
    into.open_call_preservation |= from.open_call_preservation;
    into.stack_frame |= from.stack_frame;
    into.declared_body |= from.declared_body;
    into.fresh_unaliased |= from.fresh_unaliased;
    into.observed_vptr_stability |= from.observed_vptr_stability;
    into.proved_receipt |= from.proved_receipt;
    into.linked_library |= from.linked_library;
    into.initial_data_section |= from.initial_data_section;
}

fn joined_edge_kind(kind: EdgeKind, initial_only: bool, linked: bool) -> EdgeKind {
    if initial_only { EdgeKind::IndirectInitialData }
    else if linked { EdgeKind::IndirectLinked }
    else { kind }
}

mod join;
pub(super) use join::join;
fn union_targets(
    primary: &Rc<BTreeSet<Address>>, mut extra: BTreeSet<Address>, mut charge: impl FnMut(usize) -> bool,
) -> Option<Rc<BTreeSet<Address>>> {
    if primary.len().max(extra.len()) > MAX_FUNCTION_EDGES { return None; }
    if primary.is_empty() { return Some(Rc::new(extra)); }
    // Count only novel callback targets before allocating the merged set. An
    // all-duplicate answer keeps sharing the memoized set.
    if !charge(extra.len()) { return None; }
    extra.retain(|target| !primary.contains(target));
    if extra.is_empty() { return Some(Rc::clone(primary)); }
    if extra.len() > MAX_FUNCTION_EDGES - primary.len() || !charge(primary.len()) { return None; }
    extra.extend(primary.iter().copied());
    Some(Rc::new(extra))
}

/// The joined indirect-call evidence.
pub(super) struct Joined {
    /// Written edges by caller, at most `MAX_FUNCTION_EDGES` each.
    pub edges: BTreeMap<Address, Vec<CallEdge>>,
    /// Every evidenced target, including those of unwritten edges.
    pub targets: BTreeSet<Address>,
    pub records: BTreeMap<Address, Vec<IndirectRecord>>,
    pub registry_checks: BTreeMap<Address, Vec<crate::ownership::RegistryCheck>>,
    reserved_slots: BTreeMap<Address, BTreeSet<(u64,u16)>>,
    pub callback_checks: BTreeMap<Address, Vec<crate::ownership::CallbackCheck>>,
    uncorroborated: BTreeSet<(Address, BlockId)>,
    pub profile: IndirectProfile,
    pub leaf_vtables: BTreeMap<Address, leaf::LeafVtableEntry>,
    prefixes: BTreeMap<u64, leaf::Run>,
    membership_incomplete: bool,
    omitted_members: BTreeSet<Address>,
    pub leaf_relays: BTreeMap<Address, Vec<String>>,
    pub losses: BTreeMap<Address, Vec<crate::FlowLoss>>,
    pub producers: BTreeMap<Address, crate::InstalledProducer>,
    pub certified_dispatches: BTreeSet<(Address, BlockId)>,
}

impl IndirectRecord {
    pub(crate) fn clear_receiver_scan(&mut self) {
        self.evidence.receiver_scan = None;
        match self.reason {
            Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan) => {
                self.reason = Some(if self.evidence.scan_incomplete || self.evidence.target_set_incomplete {
                    IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan
                } else { IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding });
            }
            Some(IndirectReason::ReceiverCorroboratedLeafVtable) => self.reason = Some(IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding),
            _ => {}
        }
    }
}

impl Joined {
    /// These are candidates in the static image, not exclusions in every
    /// relocation. Keep the provenance (including the direct call matching
    /// a folded transfer), but never let it close a machine target set.
    pub(super) fn restrict_static_only(&mut self, tainted: impl Fn(Address) -> bool) {
        for (&owner, sites) in &mut self.records {
            if !tainted(owner) { continue; }
            for site in sites {
                site.clear_receiver_scan();
                if site.completeness == Completeness::Corroborated && site.origin == SiteOrigin::Constant {
                    site.reason = Some(IndirectReason::StaticOnlyElfReads);
                }
                if site.completeness == Completeness::Exhaustive {
                    site.completeness = Completeness::Corroborated;
                    site.reason = Some(IndirectReason::StaticOnlyElfReads);
                    self.profile.closed -= 1;
                    self.profile.partial += 1;
                }
            }
            if let Some(edges) = self.edges.get_mut(&owner) {
                for edge in edges {
                    if edge.kind == EdgeKind::IndirectTable {
                        edge.kind = EdgeKind::IndirectTableRun;
                    } else if edge.kind == EdgeKind::IndirectConstant {
                        edge.kind = EdgeKind::StaticCall;
                    }
                }
            }
        }
    }

    pub(super) fn recover_layouts(&mut self, loader: leaf::LeafVtables<'_>, collected: &BTreeMap<Address, Collected>,
        known: &dyn Fn(Address) -> bool, premises: &dyn Fn(Address) -> CodePtrConditions) {
        self.prefixes = leaf::Runs::recover(loader, collected, known, premises, None).tables;
    }
}

#[cfg(test)]
mod tests;
