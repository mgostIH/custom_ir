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
mod receiver;
pub(super) use receiver::{call_preserves_entry_vptr, record_scopes};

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

    /// Every location names at least one cell of one to eight bytes.
    pub(super) fn validate(&self) -> Result<(), String> {
        let facts = &self.facts;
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
        let inactive = found.inactive_transfers.range((owner, BlockId(0))..=(owner, BlockId(u32::MAX)))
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
    sources: &BTreeMap<Address, Provenance>,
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

/// The `indirect:*` edges of every function, and the profile counts.
/// `premises` supplies each row's declaration and receipt provenance for joins.
#[allow(clippy::too_many_arguments)]
pub(super) fn join(
    boot_memory: Option<crate::BootMemory>,
    collected: &BTreeMap<Address, Collected>,
    trampolines: &Evaluations<'_>,
    entry: &dyn Fn(Address) -> bool,
    entry_pc: &dyn Fn(u64) -> bool,
    image: Option<&ir_passes::ReadOnlyImage<'_>>,
    premises: &dyn Fn(Address) -> CodePtrConditions,
    linked: &BTreeMap<u64, crate::DispatchTable>,
    leaf_vtables: Option<leaf::LeafVtables<'_>>,
    initial_data: Option<&ir_passes::ReadOnlyImage<'_>>,
) -> Joined {
    let callback_index = callback::Index::new(collected, premises);
    // Keep writer sites, not just the union of raw values per location. Share
    // the set of imported arguments across all stores of the same entry register.
    let mut params: BTreeMap<(Address, RegId), BTreeSet<u64>> = BTreeMap::new();
    let mut table_bases: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
    if image.is_some() {
        for (&consumer, item) in collected {
            for site in item.facts.sites.iter().chain(&item.facts.tail_sites) {
                if let Some(Origin::ParameterTable(table)) = &site.origin {
                    table_bases.entry((consumer, table.register)).or_default();
                }
            }
        }
    }
    let (mut value_premises, mut base_premises) = (BTreeMap::new(), BTreeMap::new());
    for (&caller, item) in collected {
        let marked = premises(caller);
        for &(callee, reg, base) in &item.facts.table_arguments {
            if let Some(bases) = table_bases.get_mut(&(callee, reg)) {
                bases.insert(base);
                if !marked.is_empty() { join_conditions(base_premises.entry((callee, reg, base)).or_default(), marked); }
            }
        }
        for &(callee, reg, value) in &item.facts.arguments {
            params.entry((callee, reg)).or_default().insert(value);
            if !marked.is_empty() { join_conditions(value_premises.entry((callee, reg, value)).or_default(), marked); }
        }
    }
    #[derive(Clone, Copy)]
    enum Value<'s> {
        Constant(u64),
        Parameter(codeptr::ParameterStore, &'s BTreeSet<u64>),
    }
    #[derive(Clone, Copy)]
    struct Writer<'s> {
        owner: Address,
        function: Pc,
        site: Site,
        source: Option<Pc>,
        value: Value<'s>,
        premises: CodePtrConditions,
    }
    let mut stores: BTreeMap<Location, Vec<Writer<'_>>> = BTreeMap::new();
    for (&function, item) in collected {
        let premises = premises(function);
        let mut push = |site, location, value| stores.entry(location).or_default().push(Writer {
            owner: function, function: function.into(), site, source: item.writer_sources.get(&site).copied(), value, premises,
        });
        for &(site, location, value) in &item.facts.stores {
            push(site, location, Value::Constant(value));
        }
        for &store in &item.facts.parameter_stores {
            if let Some(values) = params.get(&(function, store.register)) {
                push(store.site, store.location, Value::Parameter(store, values));
            }
        }
    }
    // Stores by access size and byte order: single cells by address, patterns by stride.
    type Stored<'s> = &'s [Writer<'s>];
    type Patterns<'s> = Vec<(&'s Location, Stored<'s>)>;
    let mut cells: BTreeMap<(u8, bool), BTreeMap<u64, Stored<'_>>> = BTreeMap::new();
    let mut patterns: BTreeMap<(u8, bool, u64), Patterns<'_>> = BTreeMap::new();
    for (location, writers) in &stores {
        let key = (location.bytes, location.big_endian);
        if location.stride == 0 {
            cells.entry(key).or_default().insert(location.base, writers);
        } else {
            patterns.entry((key.0, key.1, location.stride)).or_default().push((location, writers));
        }
    }
    // Keep a representative per table and per (table, displacement), but
    // remember when that reduction discarded another installation.
    let mut multiple = BTreeSet::new();
    let mut stored_tables: BTreeMap<u64, Writer<'_>> = BTreeMap::new();
    let mut tables_at: BTreeMap<i64, BTreeMap<u64, Writer<'_>>> = BTreeMap::new();
    let mut arg_table_candidates: BTreeMap<u64, Writer<'_>> = BTreeMap::new();
    for (&function, item) in collected {
        let marked = premises(function);
        let offsets: BTreeMap<Site, i64> = item.facts.table_store_offsets.iter().copied().collect();
        for &(site, table) in &item.facts.table_stores {
            let writer = Writer {
                owner: function, function: function.into(), site, source: item.writer_sources.get(&site).copied(),
                value: Value::Constant(table), premises: marked,
            };
            let mut retain = |prior: &Writer<'_>, offset| {
                if (prior.owner, prior.site) != (function, site) { multiple.insert((table, offset)); }
            };
            if let Some(&k) = offsets.get(&site) {
                retain(tables_at.entry(k).or_default().entry(table).or_insert(writer), Some(k));
            }
            retain(stored_tables.entry(table).or_insert(writer), None);
        }
        for &(_, _, base) in &item.facts.table_arguments {
            arg_table_candidates.entry(base).or_insert(Writer {
                owner: function, function: function.into(), site: Site::Term(BlockId(0)), source: None,
                value: Value::Constant(base), premises: marked,
            });
        }
    }
    let receiver_scopes = receiver::Scopes::recover(leaf_vtables, image, collected,
        stored_tables.keys().copied(), &|table| stored_tables.contains_key(&table), entry_pc);
    let catalog_members = image.map(|_| &receiver_scopes);
    let leaf_runs = leaf_vtables.map_or_else(leaf::Runs::default, |loader| {
        leaf::Runs::recover(loader, collected, entry, premises, catalog_members)
    });
    let stored_by_receiver = receiver_scopes.index(stored_tables.keys().copied());
    let no_tables = BTreeMap::new();
    // Leading words of a table that are null or decode (as a site's transfer
    // does) to a known entry, plus optional fat-pointer trait-vtable metadata
    // header `[drop_or_null, size, align, method_0, ...]`, by word width and
    // byte order.
    #[derive(Clone, Copy)]
    struct TableLayout {
        prefix: u64,
        fat_extent: u64,
    }
    type FormatKey = (Option<Transfer>, Option<Extension>, u16, bool);
    type Extent = (u64, Option<Transfer>, Option<Extension>, u16, bool);
    type SlotQuery = (Option<receiver::Scope>, Option<i64>, i64, u16, Option<Transfer>, Option<Extension>, u16, bool);
    #[derive(Clone)]
    struct SlotAnswer {
        targets: Rc<BTreeSet<Address>>,
        conditions: CodePtrConditions,
        placements: Placements,
        used_fat_outside_vptr: bool,
        budget_capped: bool,
    }
    let mut extents: BTreeMap<Extent, TableLayout> = BTreeMap::new();
    type FatTables<'a> = (BTreeMap<u64, Writer<'a>>, receiver::TableIndex);
    let mut fat_tables_by_format: BTreeMap<FormatKey, Option<FatTables<'_>>> = BTreeMap::new();
    let mut slot_memo: BTreeMap<SlotQuery, SlotAnswer> = BTreeMap::new();
    let mut slot_reads = 0usize;
    let mut comparisons = 0usize;
    // Decode raw values through this consumer. A writer witness names the store
    // and its specific decoded candidate; it is not an alias or reachability proof.
    let mut stored = |location: &Location, align: Option<u16>, decode: &dyn Fn(u64) -> Option<Address>, cap: usize| {
        // For images with writable data, a singleton is owned exclusively
        // by the checked registry join. A subset of recognized stores (or
        // an initializer alone) must not preempt the whole-catalog veto.
        if location.considered() == 1 && initial_data.is_some() {
            return Some(Default::default());
        }
        let (bytes, order) = (location.bytes, location.big_endian);
        let near = cells.get(&(bytes, order)).into_iter().flat_map(|cells| cells.range(location.base..=location.last()))
            .map(|(&base, &writers)| (Location::cell(base, bytes, order), writers));
        let strides = if location.stride == 0 { (0, u64::MAX) } else { (location.stride, location.stride) };
        let indexed = patterns.range((bytes, order, strides.0)..=(bytes, order, strides.1))
            .flat_map(|(_, list)| list.iter().map(|&(l, writers)| (*l, writers)));
        let mut targets = BTreeSet::new();
        let mut witnesses: Vec<FieldWriter> = Vec::new();
        let mut omitted = 0u32;
        let mut conditions = CodePtrConditions::default();
        for (candidate, writers) in near.chain(indexed) {
            comparisons += 1;
            if comparisons > MAX_FIELD_COMPARISONS { return None; }
            if !location.may_load(&candidate) { continue; }
            for writer in writers {
                let Site::Inst(block, instruction) = writer.site else { continue };
                let (constant, parameters, parameter, extension, writer_conditions) = match &writer.value {
                    Value::Constant(value) => (Some(value), None, None, None, Default::default()),
                    Value::Parameter(store, values) => (None, Some(*values), Some(store.register.0), store.extension, store.conditions),
                };
                comparisons = comparisons.saturating_add(usize::from(constant.is_some()) + parameters.map_or(0, BTreeSet::len));
                if comparisons > MAX_FIELD_COMPARISONS { return None; }
                // Different caller arguments can narrow to the same stored word.
                // Keep one witness per (writer, target), not one per raw argument.
                let first_witness = witnesses.len();
                let mut overflow = BTreeSet::new();
                for &passed in constant.into_iter().chain(parameters.into_iter().flatten()) {
                    let Some(value) = extension.map_or(Some(passed), |ext| ext.apply(passed)) else { continue };
                    let bits = u32::from(candidate.bytes) * 8;
                    let raw = value & (u64::MAX >> (64 - bits.clamp(1, 64)));
                    let Some(target) = decode(raw) else { continue };
                    let mut premised = writer.premises;
                    if let Some(from_call) = parameter.and_then(|reg| value_premises.get(&(writer.owner, RegId(reg), passed))) {
                        join_conditions(&mut premised, *from_call);
                    }
                    join_conditions(&mut premised, writer_conditions.into());
                    targets.insert(target);
                    join_conditions(&mut conditions, premised);
                    let target = Pc::from(target);
                    if let Some(witness) = witnesses[first_witness..].iter_mut().find(|w| w.target == target) {
                        join_conditions(&mut witness.conditions, premised);
                        continue;
                    }
                    if witnesses.len() < MAX_WRITERS_PER_SITE {
                        witnesses.push(FieldWriter {
                            function: writer.function, source: writer.source, block: block.0, instruction, target,
                            base: candidate.base, stride: candidate.stride, count: candidate.count,
                            parameter, conditions: premised,
                        });
                    } else if constant.is_some() || overflow.insert(target) {
                        omitted += 1;
                    }
                }
            }
        }
        let mut initial_only = BTreeSet::new();
        if let Some(initial) = initial_data.zip(align).and_then(|(data, align)| callback_index.initial_field(*location, align, data, decode)) {
            initial_only = initial;
            initial_only.retain(|target| !targets.contains(target));
            targets.extend(initial_only.iter().copied());
            conditions.initial_data_section = true;
        }
        let scan_incomplete = witnesses.len() > cap;
        witnesses.truncate(cap);
        Some((targets, witnesses, omitted, scan_incomplete, conditions, initial_only))
    };
    let decode = |site: &IndirectSite, value: u64| site.decode(value, trampolines).filter(|&target| entry(target));
    let callback_targets = |item: &Collected, site: &IndirectSite, cap: usize,
                            primary: Option<&Rc<BTreeSet<Address>>>, row: &mut IndirectRecord, placements: Option<&mut Placements>| {
        let answer = callback_index.query(item, site, image, &|raw| decode(site, raw), initial_data);
        callback_index.take_limits(&mut row.evidence);
        let mut answer = answer?;
        row.evidence.slot = row.evidence.slot.or(answer.slot);
        let initial = answer.initial;
        let mut abi_targets = answer.abi_targets;
        let targets = if let Some(primary) = primary {
            abi_targets.retain(|target| !primary.contains(target));
            let Some(targets) = union_targets(primary, answer.targets, |work| callback_index.charge(work)) else {
                if !callback_index.take_limits(&mut row.evidence) {
                    row.evidence.target_set_incomplete = true;
                }
                return None;
            };
            targets
        } else {
            Rc::new(answer.targets)
        };
        if matches!(row.reason.as_deref(), None | Some("residual_indirect_jump")) {
            row.reason = Some(answer.reason.into());
        }
        if let Some(placements) = placements {
            placements.writerless |= answer.writerless;
            for writer in answer.writers { placements.merge(writer); }
        } else if row.evidence.slot.is_some() {
            let mut placements = Placements { writerless: answer.writerless, ..Default::default() };
            for writer in answer.writers { placements.merge(writer); }
            placements.publish(&mut row.evidence, cap);
        } else {
            row.evidence.placement_witnesses_omitted = answer.writers.len().saturating_sub(MAX_WRITERS_PER_SITE) as u32;
            row.evidence.scan_incomplete |= answer.writers.len().min(MAX_WRITERS_PER_SITE) > cap;
            answer.writers.truncate(cap);
            row.evidence.writers = answer.writers;
        }
        join_conditions(&mut row.evidence.conditions, answer.conditions);
        Some((targets, initial, abi_targets))
    };
    let table_layout = |
        table: u64,
        site: &IndirectSite,
        access: ir_core::ast::Access,
        image: &ir_passes::ReadOnlyImage<'_>,
        extents: &mut BTreeMap<Extent, TableLayout>,
        slot_reads: &mut usize,
    | -> Option<TableLayout> {
        let bits = access.width.bits();
        let width = u64::from(bits / 8);
        let big = access.endian == ir_core::ast::Endian::Big;
        let key = (table, site.transfer, site.extension, bits, big);
        if let Some(&layout) = extents.get(&key) {
            return Some(layout);
        }
        // Each probe, the terminating one included, spends the slot-read budget
        // first; a scan it cuts short is not a cached layout.
        let word = ir_core::ast::Access { align: width as u16, ..access };
        let mut prefix = 0u64;
        let mut first_words = [0u64; 3];
        let mut first_present = [false; 3];
        while prefix < MAX_DISPATCH_WORDS {
            *slot_reads += 1;
            if *slot_reads > MAX_FIELD_COMPARISONS {
                return None;
            }
            let Some(at) = table.checked_add(prefix.saturating_mul(width)) else { break };
            if prefix > 0 && stored_tables.contains_key(&at) {
                break;
            }
            let Some(raw) = image.read(at, word).map(|w| w.low_u64()) else { break };
            if (prefix as usize) < 3 {
                first_words[prefix as usize] = raw;
                first_present[prefix as usize] = true;
            }
            if raw == 0 || decode(site, raw).is_some() {
                prefix += 1;
            } else {
                break;
            }
        }
        let mut fat_extent = 0u64;
        // Metadata-headed fat-pointer vtable: `[drop_or_null, size, align, method_0, ...]`.
        // Word 0 was null or a known entry (`prefix >= 1`); for zero-sized types `prefix`
        // stops at word 2 (`align`), otherwise at word 1 (`size`). Require non-code `size`
        // and power-of-two `align` dividing `size` within signed address bounds, followed
        // by non-null known entries from word 3 onward.
        if (prefix == 1 || prefix == 2) && (32..=64).contains(&bits) {
            let max_meta = (1u64 << (u32::from(bits) - 1)) - 1;
            let probe = |k: usize, slot_reads: &mut usize| -> Result<Option<u64>, ()> {
                let Some(at) = table.checked_add((k as u64).saturating_mul(width)) else { return Ok(None) };
                if stored_tables.contains_key(&at) {
                    return Ok(None);
                }
                if first_present[k] {
                    return Ok(Some(first_words[k]));
                }
                *slot_reads += 1;
                if *slot_reads > MAX_FIELD_COMPARISONS {
                    return Err(());
                }
                Ok(image.read(at, word).map(|w| w.low_u64()))
            };
            let valid_header = (|| -> Result<bool, ()> {
                let Some(w1) = probe(1, slot_reads)? else { return Ok(false) };
                if w1 > max_meta || decode(site, w1).is_some() {
                    return Ok(false);
                }
                let Some(w2) = probe(2, slot_reads)? else { return Ok(false) };
                if !w2.is_power_of_two() || w2 > max_meta + 1 || !w1.is_multiple_of(w2) || decode(site, w2).is_some() {
                    return Ok(false);
                }
                *slot_reads += 1;
                if *slot_reads > MAX_FIELD_COMPARISONS {
                    return Err(());
                }
                let Some(at3) = table.checked_add(3u64.saturating_mul(width)) else { return Ok(false) };
                if stored_tables.contains_key(&at3) {
                    return Ok(false);
                }
                let Some(w3) = image.read(at3, word).map(|w| w.low_u64()) else { return Ok(false) };
                Ok(w3 != 0 && decode(site, w3).is_some())
            })();
            match valid_header {
                Err(()) => return None,
                Ok(true) => {
                    fat_extent = 4;
                    while fat_extent < MAX_DISPATCH_WORDS {
                        *slot_reads += 1;
                        if *slot_reads > MAX_FIELD_COMPARISONS {
                            return None;
                        }
                        let Some(at) = table.checked_add(fat_extent.saturating_mul(width)) else { break };
                        if stored_tables.contains_key(&at) {
                            break;
                        }
                        let Some(raw) = image.read(at, word).map(|w| w.low_u64()) else { break };
                        if raw != 0 && decode(site, raw).is_some() {
                            fat_extent += 1;
                        } else {
                            break;
                        }
                    }
                }
                Ok(false) => {}
            }
        }
        let layout = TableLayout { prefix, fat_extent };
        extents.insert(key, layout);
        Some(layout)
    };
    let mut query_slot = |
        site: &IndirectSite,
        offset: i64,
        access: ir_core::ast::Access,
        vptr: Option<i64>,
        scope: Option<receiver::Scope>,
        index: u64,
        image: &ir_passes::ReadOnlyImage<'_>,
    | -> SlotAnswer {
        let bits = access.width.bits();
        let big = access.endian == ir_core::ast::Endian::Big;
        let query_key = (scope, vptr, offset, access.align, site.transfer, site.extension, bits, big);
        if let Some(cached) = slot_memo.get(&query_key) {
            return cached.clone();
        }
        let format_key = (site.transfer, site.extension, bits, big);
        let mut targets = BTreeSet::new();
        let mut conditions = CodePtrConditions::default();
        let mut placements = Placements::default();
        let mut used_fat_outside_vptr = false;
        let mut budget_capped = false;

        let mut consider = |
            table: u64,
            writer: &Writer<'_>,
            from_fat_only: bool,
            extents: &mut BTreeMap<Extent, TableLayout>,
            slot_reads: &mut usize,
        | -> bool {
            *slot_reads += 1;
            if *slot_reads > MAX_FIELD_COMPARISONS {
                return false;
            }
            let Some(layout) = table_layout(table, site, access, image, extents, slot_reads) else {
                return false;
            };
            let reaches_fat = layout.fat_extent > index && (index == 0 || index >= 3);
            let reaches = if from_fat_only { reaches_fat } else { layout.prefix > index || reaches_fat };
            if !reaches {
                return true;
            }
            let Some(slot) = table.checked_add(offset as u64) else { return true };
            let Some(target) = image.read(slot, access).and_then(|word| decode(site, word.low_u64())) else { return true };
            targets.insert(target);
            used_fat_outside_vptr |= from_fat_only;
            join_conditions(&mut conditions, writer.premises);
            if let Site::Inst(block, instruction) = writer.site {
                placements.coalesced |= multiple.contains(&(table, if from_fat_only { None } else { vptr }));
                placements.insert(FieldWriter {
                    function: writer.function, source: writer.source, block: block.0, instruction,
                    target: target.into(), base: slot, stride: 0, count: Some(1), parameter: None,
                    conditions: writer.premises,
                });
            } else {
                placements.writerless = true;
            }
            true
        };

        let direct = match vptr {
            None => &stored_tables,
            Some(k) => tables_at.get(&k).unwrap_or(&no_tables),
        };
        let fat_eligible = index >= 3 || (index == 0 && vptr != Some(0));
        if fat_eligible && !fat_tables_by_format.contains_key(&format_key) {
            let width = u64::from(bits / 8);
            let word = ir_core::ast::Access { align: width as u16, ..access };
            let mut fat = BTreeMap::new();
            let mut complete = true;
            for (&table, writer) in &stored_tables {
                if !charge_slot_comparison(&mut slot_reads) {
                    complete = false;
                    break;
                }
                let Some(layout) = table_layout(table, site, access, image, &mut extents, &mut slot_reads) else {
                    complete = false;
                    break;
                };
                if layout.fat_extent >= 4 {
                    fat.insert(table, *writer);
                }
            }
            if complete && width > 0 {
                for (&table, writer) in &arg_table_candidates {
                    if !charge_slot_comparison(&mut slot_reads) {
                        complete = false;
                        break;
                    }
                    if stored_tables.contains_key(&table) || !table.is_multiple_of(width)
                        || decode(site, table).is_some() || image.read(table, word).is_none()
                    {
                        continue;
                    }
                    let Some(layout) = table_layout(table, site, access, image, &mut extents, &mut slot_reads) else {
                        complete = false;
                        break;
                    };
                    if layout.fat_extent >= 4 {
                        fat.insert(table, *writer);
                    }
                }
            }
            fat_tables_by_format.insert(format_key, complete.then(|| {
                let indexed = receiver_scopes.index(fat.keys().copied());
                (fat, indexed)
            }));
        }
        let fat_map = if fat_eligible {
            match fat_tables_by_format.get(&format_key) {
                Some(Some(tables)) => Some(tables),
                Some(None) => {
                    budget_capped = true;
                    None
                }
                None => None,
            }
        } else {
            None
        };
        if !budget_capped && let Some(scope) = scope {
            let mut candidates = BTreeSet::new();
            match scope {
                receiver::Scope::Store(table) => { candidates.insert(table); }
                receiver::Scope::Family(family) => {
                    let common = receiver_scopes.family(family);
                    budget_capped = stored_by_receiver.candidates(
                        common, &mut slot_reads, MAX_FIELD_COMPARISONS, &mut candidates,
                    ).is_none() || fat_map.is_some_and(|(_, index)| index.candidates(
                        common, &mut slot_reads, MAX_FIELD_COMPARISONS, &mut candidates,
                    ).is_none());
                }
            }
            if !budget_capped {
                for table in candidates {
                    if !charge_slot_comparison(&mut slot_reads) {
                        budget_capped = true;
                        break;
                    }
                    let writer = direct.get(&table).map(|writer| (writer, false)).or_else(||
                        fat_map.and_then(|(map, _)| map.get(&table)).map(|writer| (writer, true))
                    );
                    if let Some((writer, from_fat_only)) = writer
                        && !consider(table, writer, from_fat_only, &mut extents, &mut slot_reads)
                    {
                        budget_capped = true;
                        break;
                    }
                }
            }
        } else if !budget_capped {
            let mut direct_iter = direct.iter().peekable();
            let mut fat_iter = fat_map.into_iter().flat_map(|(m, _)| m.iter()).peekable();
            loop {
                let next_item = match (direct_iter.peek(), fat_iter.peek()) {
                    (Some(&(&dt, dw)), Some(&(&ft, fw))) => {
                        if dt <= ft {
                            direct_iter.next();
                            Some((dt, dw, false))
                        } else {
                            fat_iter.next();
                            Some((ft, fw, true))
                        }
                    }
                    (Some(&(&dt, dw)), None) => {
                        direct_iter.next();
                        Some((dt, dw, false))
                    }
                    (None, Some(&(&ft, fw))) => {
                        fat_iter.next();
                        Some((ft, fw, true))
                    }
                    (None, None) => None,
                };
                let Some((table, writer, from_fat_only)) = next_item else { break };
                if from_fat_only && direct.contains_key(&table) {
                    if !charge_slot_comparison(&mut slot_reads) {
                        budget_capped = true;
                        break;
                    }
                    continue;
                }
                if !consider(table, writer, from_fat_only, &mut extents, &mut slot_reads) {
                    budget_capped = true;
                    break;
                }
            }
        }
        if !placements.omitted.is_empty() {
            placements.shared = Some(Rc::new(std::mem::take(&mut placements.omitted)));
        }
        let answer = SlotAnswer {
            targets: Rc::new(targets),
            conditions,
            placements,
            used_fat_outside_vptr,
            budget_capped,
        };
        slot_memo.insert(query_key, answer.clone());
        answer
    };
    // The dispatch-slot join shared by computed calls and virtual tail jumps:
    // fills the row's slot evidence, witnesses and reason, and returns the
    // candidates, whether the join budget alone left them empty, and whether a
    // witness rests on ABI conditions.
    let mut leaf_relays = BTreeMap::<Address, Vec<(BlockId, leaf::Relay)>>::new();
    let mut join_slot = |
        owner: (Address, &Collected),
        site: &IndirectSite,
        offset: i64,
        access: ir_core::ast::Access,
        linked_table: Option<u64>,
        vptr: Option<i64>,
        cap: usize,
        row: &mut IndirectRecord,
        initial_only: &mut BTreeSet<Address>,
        abi_only: &mut BTreeSet<Address>,
        fits: &dyn Fn(&BTreeSet<Address>, Address) -> bool,
    | -> (Rc<BTreeSet<Address>>, bool, bool) {
        row.evidence.slot = Some(DispatchSlot { offset, vptr });
        let receiver = receiver::at(owner.1, site.block);
        // A possibly aliasing frame store is not indexed by object-relative displacement.
        let vptr = if matches!(receiver, Some((codeptr::DispatchReceiver::EntryShape, _))) { None } else { vptr };
        if let Some(base) = linked_table {
            if let Some(target) = linked.get(&base).and_then(|table| table.target(offset, access, site)) {
                row.evidence.linked_table = Some(base);
                row.evidence.conditions.linked_library = true;
                row.reason = Some("linked_readonly_dispatch_slot".into());
                return (Rc::new(BTreeSet::from([target])), false, false);
            }
            row.reason = Some("linked_dispatch_slot_unavailable".into());
            return (Rc::new(BTreeSet::new()), false, false);
        }
        let width = i64::from(access.width.bits() / 8);
        // The slot's index among the table's words, when it names one.
        let index = (offset >= 0 && width > 0 && offset % width == 0).then(|| (offset / width) as u64);
        // A candidate is a word of a stored table whose code prefix reaches
        // it. Trampoline decoding spends a shared budget, so only a site whose
        // transfer fixes the context can check that prefix; a negative or
        // unaligned offset names no word. Either way the slot corroborates nothing.
        let checkable = index.filter(|_| matches!(site.transfer, Some(Transfer::Context(_))));
        let mut slot_scan_capped = false;
        let leaf = checkable.and_then(|index| leaf_runs.answer(owner, site, index,
            premises(owner.0), catalog_members, &mut row.evidence.scan_incomplete));
        let (mut budget_empty, mut fat_outside, mut abi) = (false, false, false);
        let mut scoped = false;
        let mut placements = Placements::default();
        // Even a validated leaf only corroborates its own structural run.
        // Never skip the ordinary scan: catalog layouts accept prefixes
        // (e.g. null slots and metadata) that strict leaf recovery does not.
        let mut targets = if let (Some(image), Some(index)) = (image, checkable) {
            let scope = receiver.and_then(|(receiver, conditions)| {
                // A competing membership (including one reached through a
                // receiver relay) can be outside the owner's RTTI family.
                if receiver == codeptr::DispatchReceiver::Entry
                    && (leaf.as_ref().is_some_and(|answer| answer.unchecked_membership)
                        || conditions.open_call_preservation
                            && owner.1.facts.register_only_receivers.binary_search(&site.block).is_err())
                { return None; }
                let scope = receiver_scopes.scope(owner.0, owner.1, receiver)?;
                (matches!(scope, receiver::Scope::Store(_))
                    || access.width == ir_core::ast::Width::B64
                        && access.endian == ir_core::ast::Endian::Little && site.extension.is_none())
                    .then_some((scope, conditions))
            });
            let mut answer = query_slot(site, offset, access, vptr, scope.map(|(scope, _)| scope), index, image);
            if let Some((scope, conditions)) = scope {
                scoped = !answer.targets.is_empty();
                if scoped {
                    join_conditions(&mut row.evidence.conditions, conditions.into());
                } else if !(answer.budget_capped || leaf.is_some() && matches!(scope, receiver::Scope::Store(_))) {
                    answer = query_slot(site, offset, access, vptr, None, index, image);
                }
            }
            placements = answer.placements;
            row.evidence.scan_incomplete |= answer.budget_capped;
            join_conditions(&mut row.evidence.conditions, answer.conditions);
            abi = row.evidence.conditions.abi();
            budget_empty = answer.budget_capped && answer.targets.is_empty();
            slot_scan_capped = answer.budget_capped;
            fat_outside = answer.used_fat_outside_vptr;
            answer.targets
        } else {
            Rc::new(BTreeSet::new())
        };
        let generic_reason = if slot_scan_capped && scoped {
            "receiver_scoped_readonly_dispatch_slot_incomplete_scan"
        } else if slot_scan_capped {
            "join_budget_capped"
        } else if scoped {
            "receiver_scoped_readonly_dispatch_slot_complete_scan"
        } else {
            match (checkable, vptr, targets.is_empty(), fat_outside) {
                (None, ..) => "slot_extent_not_checkable",
                (Some(_), Some(_), true, _) => "no_table_stored_at_the_vptr_offset_reaches_the_slot",
                (Some(_), Some(_), false, false) => "slot_of_readonly_tables_stored_at_the_vptr_offset",
                (Some(_), Some(_), false, true) | (Some(_), None, false, _) => "slot_of_stored_readonly_tables",
                (Some(_), None, true, _) => "no_stored_table_holds_a_target_at_the_slot",
            }
        };
        if !targets.is_empty() && (leaf.is_some() || row.reason.is_none()) { row.reason = Some(generic_reason.into()); }
        row.evidence.receiver_scan = (scoped && !slot_scan_capped).then_some(crate::ReceiverScan::Scoped);
        if let Some((merged, initial, abi_targets)) = callback_targets(owner.1, site, cap, Some(&targets), row, Some(&mut placements)) {
            if merged != targets { row.evidence.receiver_scan = None; }
            abi_only.extend(abi_targets);
            initial_only.extend(initial);
            targets = merged;
            budget_empty = false;
        }
        // A capped catalog scan cannot exclude targets, but it does not
        // invalidate a leaf already corroborated without an open-call premise.
        let omitted_leaf = leaf.as_ref().is_some_and(|answer| !targets.contains(&answer.target));
        if let Some(leaf::Answer { target, writers, writerless, conditions, receiver, .. }) = leaf
            && (!budget_empty || receiver != leaf::Receiver::Conditional)
            && {
                let fits = fits(&targets, target);
                row.evidence.target_set_incomplete |= !fits;
                fits
            }
            && let Some(merged) = union_targets(&targets, BTreeSet::from([target]), |work| callback_index.charge(work))
        {
            let competing = targets.iter().any(|&candidate| candidate != target);
            row.evidence.receiver_scan = (receiver == leaf::Receiver::Installed && !slot_scan_capped && !competing)
                .then_some(crate::ReceiverScan::StructuralLeaf);
            row.reason = Some(match receiver {
                leaf::Receiver::Conditional if slot_scan_capped => generic_reason,
                leaf::Receiver::Conditional => leaf::CONDITIONAL_REASON,
                leaf::Receiver::Installed if row.evidence.receiver_scan.is_some() => leaf::REASON,
                leaf::Receiver::Installed | leaf::Receiver::External => leaf::MIXED_REASON,
            }.into());
            placements.writerless |= writerless;
            for (writer, relay) in writers {
                if let Some(relay) = relay { leaf_relays.entry(owner.0).or_default().push((site.block, relay)); }
                placements.coalesced |= writer.base.checked_sub_signed(offset)
                    .is_some_and(|table| multiple.contains(&(table, vptr)));
                placements.merge(writer);
                join_conditions(&mut row.evidence.conditions, writer.conditions);
            }
            join_conditions(&mut row.evidence.conditions, conditions);
            if receiver == leaf::Receiver::Conditional {
                if !targets.contains(&target) { abi_only.insert(target); }
            } else {
                abi = row.evidence.conditions.abi();
            }
            targets = merged;
            budget_empty = false;
        } else if scoped && !slot_scan_capped && omitted_leaf {
            // The retained catalog candidates do not exclude an omitted leaf.
            row.evidence.receiver_scan = None;
            if row.reason.as_deref() == Some(generic_reason) {
                row.reason = Some("receiver_scoped_readonly_dispatch_slot_incomplete_scan".into());
            }
        }
        callback_index.take_limits(&mut row.evidence);
        placements.publish(&mut row.evidence, cap);
        row.reason.get_or_insert_with(|| generic_reason.into());
        if row.evidence.scan_incomplete || row.evidence.target_set_incomplete || row.evidence.receiver_scan.is_none() {
            row.clear_receiver_scan();
        }
        (targets, budget_empty, abi)
    };
    let join_parameter_table = |
        (function, item): (Address, &Collected), site: &IndirectSite, table: &codeptr::ParameterTable,
        cap: usize, parameter_values: &mut usize, row: &mut IndirectRecord,
    | -> (EdgeKind, Rc<BTreeSet<Address>>) {
        row.origin = SiteOrigin::Param;
        row.evidence.parameter_table = Some(ParameterTable {
            register: table.register.0, offset: table.offset, stride: table.stride,
            base_conversion: table.base_extension.map(|ext| (ext.from.bits(), ext.to.bits(), ext.signed)),
            sign_extended_sum: match table.arithmetic {
                AddressArithmetic::Native => None,
                AddressArithmetic::SignExtended { word, outer_offset } => Some((word.bits(), outer_offset)),
            },
        });
        let mut targets = BTreeSet::new();
        if let Some(image) = image && let Some(bases) = table_bases.get(&(function, table.register)) {
            for &base in bases {
                if *parameter_values >= MAX_FIELD_COMPARISONS { row.evidence.scan_incomplete = true; break; }
                *parameter_values += 1;
                let premised = base_premises.get(&(function, table.register, base)).copied().unwrap_or_default();
                for (_, raw) in table.words(base, image) {
                    if *parameter_values >= MAX_FIELD_COMPARISONS { row.evidence.scan_incomplete = true; break; }
                    *parameter_values += 1;
                    let Some(target) = decode(site, raw) else {
                        if table.bounds.is_none() { break; }
                        continue;
                    };
                    targets.insert(target);
                    join_conditions(&mut row.evidence.conditions, premised);
                }
            }
        }
        if !targets.is_empty() {
            row.reason = Some("immutable_table_from_known_callers_only".into());
        }
        let targets = Rc::new(targets);
        if let Some((matches, _, _)) = callback_targets(item, site, cap, Some(&targets), row, None) {
            if targets.is_empty() {
                row.origin = SiteOrigin::Field;
                row.evidence.parameter_table = None;
                return (EdgeKind::IndirectField, matches);
            }
            return (EdgeKind::IndirectParam, matches);
        }
        if targets.is_empty() {
            row.reason = Some("parameter_table_contents_unknown".into());
        }
        (EdgeKind::IndirectParam, targets)
    };
    let mut profile = IndirectProfile::default();
    // Discovery refusals and unclassified sites never entered this count.
    // Keep the actual charged site keys until every post-join pass is done.
    let mut uncorroborated = BTreeSet::new();
    let (mut tables, mut locations) = (BTreeSet::new(), BTreeSet::new());
    let (mut edges, mut targets_seen): (BTreeMap<Address, Vec<CallEdge>>, BTreeSet<Address>) = Default::default();
    // Decoded parameter targets per (callee, register, transfer, extension): sites
    // sharing them decode once, and the decoded values count against one join-wide
    // budget. Keep the provenance of any contributing argument.
    type Decoding = (Address, RegId, Option<Transfer>, Option<Extension>);
    type Decoded = Option<(Rc<BTreeSet<Address>>, CodePtrConditions)>;
    let mut decoded: BTreeMap<Decoding, Decoded> = BTreeMap::new();
    let mut parameter_values = 0usize;
    let mut records = BTreeMap::new();
    let no_targets = BTreeSet::new();
    let no_discovery = BTreeMap::new();
    for (&function, item) in collected {
        let mut written = 0;
        let proof_size = |site: &IndirectSite| {
            let local = match &site.origin {
                Some(Origin::Constant(_)) if site.conditions.is_empty() => 1,
                Some(Origin::Table { exhaustive: true, targets, .. }) if site.conditions.is_empty() => {
                    if targets.is_sorted_by(|a, b| a < b) { targets.len() }
                    else { targets.iter().collect::<BTreeSet<_>>().len() }
                }
                _ => 0,
            };
            let discovered = if !matches!(site.transfer, Some(Transfer::Trampoline(_))) {
                item.discovery.calls.get(&site.block).filter(|targets| targets.values().all(|&proved| proved))
                    .map_or(0, BTreeMap::len)
            } else { 0 };
            local.max(discovered)
        };
        let mut reserved = item.discovery.jumps.iter().filter(|jump| jump.closed).map(|jump| jump.targets.len())
            .chain(item.facts.sites.iter().map(proof_size))
            .fold(item.discovery.folded_calls.len(), usize::saturating_add);
        let mut written_writers = 0;
        let rows = records.entry(function).or_insert_with(Vec::new);
        let tail_sites: BTreeMap<BlockId, &IndirectSite> = item.facts.tail_sites.iter().map(|s| (s.block, s)).collect();
        for jump in &item.discovery.jumps {
            let mut row = IndirectRecord {
                block: jump.block.map(|b| b.0), source: jump.source, kind: SiteKind::IndirectJump,
                origin: if jump.constant { SiteOrigin::Constant } else if jump.table.is_some() { SiteOrigin::Table } else { SiteOrigin::Unclassified },
                completeness: Completeness::Open, reason: Some("residual_indirect_jump".into()),
                location: jump.table, targets: Vec::new(),
                evidence: IndirectEvidence::default(),
            };
            if !jump.closed && let Some(&site) = jump.residual.and_then(|b| tail_sites.get(&b))
                && (jump.targets.is_empty() || site.forwarded && matches!(site.origin, Some(Origin::Constant(_) | Origin::Table { .. }))
                    || matches!(site.origin, None | Some(Origin::Slot { .. } | Origin::ParameterTable(_)))
                    || site.conditions.open_call_preservation && matches!(site.origin, Some(Origin::Table { .. })))
            {
                row.source = row.source.or_else(|| item.sources.get(&site.block).copied());
                row.evidence.conditions = site.conditions.into();
                join_conditions(&mut row.evidence.conditions, premises(function));
                let mut conditional = !site.conditions.is_empty();
                let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - written_writers);
                let mut initial_only = BTreeSet::new();
                let mut abi_only = BTreeSet::new();
                profile.tail_jumps += usize::from(matches!(site.origin,
                    Some(Origin::Field(_) | Origin::Slot { .. } | Origin::ParameterTable(_))));
                let (kind, targets, location) = match &site.origin {
                    Some(Origin::Constant(target)) if site.forwarded => {
                        row.origin = SiteOrigin::Constant;
                        row.reason = Some("guard_dispatch_register_forwarding".into());
                        targets_seen.insert(*target);
                        (Some(EdgeKind::IndirectAbi), Some(Rc::new(BTreeSet::from([*target]))), None)
                    }
                    Some(Origin::Table { location, targets, .. }) if site.conditions.open_call_preservation => {
                        row.origin = SiteOrigin::TableRun;
                        row.location = Some(location.base);
                        row.reason = Some(if site.forwarded { "guard_dispatch_register_forwarding" }
                            else { "candidates_not_exhaustive" }.into());
                        tables.insert(*location);
                        targets_seen.extend(targets.iter().copied());
                        (Some(EdgeKind::IndirectAbi), Some(Rc::new(targets.iter().copied().collect())), Some(location.base))
                    }
                    Some(Origin::Field(location)) => {
                        row.origin = SiteOrigin::Field;
                        row.location = Some(location.base);
                        locations.insert(*location);
                        if let Some((targets, writers, omitted, scan_incomplete, conditions, initial)) =
                            stored(location, item.callbacks.initial_alignment(site.block), &|raw| decode(site, raw), cap)
                        {
                            initial_only = initial;
                            conditional |= conditions.abi();
                            join_conditions(&mut row.evidence.conditions, conditions);
                            row.evidence.writers = writers;
                            row.evidence.placement_witnesses_omitted = omitted;
                            row.evidence.scan_incomplete = scan_incomplete;
                            callback_index.take_limits(&mut row.evidence);
                            row.reason = Some(if conditions.initial_data_section { "initial_data_callback_field" }
                                else if targets.is_empty() { "no_admitted_stored_code_pointers" }
                                else { "candidates_not_exhaustive" }.into());
                            if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                            targets_seen.extend(targets.iter().copied());
                            (Some(EdgeKind::IndirectField), Some(Rc::new(targets)), Some(location.base))
                        } else {
                            profile.join_limited += 1;
                            row.evidence.scan_incomplete = true;
                            row.reason = Some("join_budget_capped".into());
                            (None, None, Some(location.base))
                        }
                    }
                    Some(Origin::Slot { offset, access, vptr, linked_table }) => {
                        row.origin = SiteOrigin::TableRun;
                        let (targets, budget_empty, abi) = join_slot((function, item), site, *offset, *access, *linked_table, *vptr, cap,
                            &mut row, &mut initial_only, &mut abi_only, &|targets, leaf| {
                                let count = jump.targets.len() + targets.iter().filter(|a| !jump.targets.contains(a)).count()
                                    + usize::from(!targets.contains(&leaf) && !jump.targets.contains(&leaf));
                                count <= MAX_FUNCTION_EDGES.saturating_sub(written).saturating_sub(reserved)
                            });
                        conditional |= abi;
                        if budget_empty {
                            row.evidence.scan_incomplete = true;
                            row.reason = Some("join_budget_capped".into());
                            profile.join_limited += 1;
                        } else if targets.is_empty() && jump.targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        targets_seen.extend(targets.iter().copied());
                        (if budget_empty { None } else { Some(EdgeKind::IndirectTableRun) }, Some(targets), None)
                    }
                    Some(Origin::ParameterTable(table)) => {
                        let (kind, targets) = join_parameter_table((function, item), site, table, cap, &mut parameter_values, &mut row);
                        conditional |= row.evidence.conditions.abi();
                        if targets.is_empty() && jump.targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        targets_seen.extend(targets.iter().copied());
                        (Some(kind), Some(targets), None)
                    }
                    None => {
                        if let Some((targets, initial, abi_targets)) = callback_targets(item, site, cap, None, &mut row, None) {
                            abi_only = abi_targets;
                            initial_only = initial;
                            row.origin = if row.evidence.slot.is_some() { SiteOrigin::TableRun } else { SiteOrigin::Field };
                            targets_seen.extend(targets.iter().copied());
                            let kind = if row.evidence.slot.is_some() { EdgeKind::IndirectTableRun } else { EdgeKind::IndirectField };
                            (Some(kind), Some(targets), None)
                        } else {
                            (None, None, None)
                        }
                    }
                    Some(_) => (None, None, None),
                };
                let kind = if conditional { kind.map(|_| EdgeKind::IndirectAbi) } else { kind };
                let local = targets.as_deref().unwrap_or(&no_targets);
                let linked_target = row.evidence.linked_table.and_then(|_| local.first().copied());
                // Discovery may only have observed the target. Preserve the
                // independent join edge even on overlap, as for computed calls.
                let new_targets = || local.iter().filter(|target| !jump.targets.contains(target));
                let added = if jump.targets.len() <= MAX_FUNCTION_EDGES && local.len() <= MAX_FUNCTION_EDGES {
                    if jump.targets.is_empty() { local.len() } else { new_targets().count() }
                } else {
                    local.len()
                };
                let count = jump.targets.len() + added;
                if reserve_with_pending(&mut written, reserved, count, &mut profile, &mut row) {
                    written_writers += row.evidence.writers.len();
                    if count != 0 {
                        if count != 1 && row.evidence.linked_table.take().is_some() {
                            // The layout witnesses only its slot target, not the discovery union.
                            row.reason = Some("discovery_and_linked_dispatch_candidates".into());
                        }
                        if count > 1 && row.reason.as_deref() == Some(leaf::REASON) {
                            row.reason = Some(leaf::MIXED_REASON.into());
                        }
                        row.completeness = Completeness::Corroborated;
                        row.targets.reserve_exact(count);
                        row.targets.extend(jump.targets.iter().chain(new_targets()).copied().map(Pc::from));
                        row.targets.sort_unstable();
                        certify(&mut row, |p| local.contains(&p) || jump.static_targets.contains(&p));
                        if let (Some(kind), Some(source)) = (kind, row.source) && !local.is_empty() {
                            profile.edges += local.len();
                            edges.entry(function).or_default().extend(local.iter().copied().map(|target| CallEdge {
                                target: target.into(), source, reads: None, location, args: Vec::new(),
                                kind: joined_edge_kind(if abi_only.contains(&target) { EdgeKind::IndirectAbi } else { kind },
                                    initial_only.contains(&target), Some(target) == linked_target),
                            }));
                        }
                    }
                } else {
                    row.evidence.writers.clear();
                    row.evidence.linked_table = None;
                }
                publish_proof(&mut row, jump.proof, boot_memory);
                rows.push(row);
                continue;
            }
            if jump.closed { reserved = reserved.saturating_sub(jump.targets.len()); }
            // A folded terminator already has a canonical direct fact. Its
            // companion computed row must retain the matching proof even
            // when a closed jump alone could consume the entire allowance.
            let pending = if jump.closed { item.discovery.folded_calls.len() } else { reserved };
            if reserve_with_pending(&mut written, pending, jump.targets.len(), &mut profile, &mut row) {
                row.targets.extend(jump.targets.iter().copied().map(Pc::from));
                certify(&mut row, |p| jump.static_targets.contains(&p));
                if jump.closed {
                    row.completeness = Completeness::Exhaustive;
                    row.reason = None;
                } else if !row.targets.is_empty() {
                    row.completeness = Completeness::Corroborated;
                    if jump.residual.is_none() { row.reason = Some("conflicting_resolution_evidence".into()); }
                }
            }
            publish_proof(&mut row, jump.proof, boot_memory);
            rows.push(row);
        }
        for &(block, target) in &item.discovery.folded_calls {
            let source = item.sources.get(&block).copied();
            profile.sites += 1;
            profile.constant += 1;
            profile.unsourced += usize::from(source.is_none());
            let mut row = IndirectRecord { block: Some(block.0), source, kind: SiteKind::ComputedCall,
                origin: SiteOrigin::Constant, completeness: Completeness::Open, location: None, targets: Vec::new(), reason: None,
                evidence: IndirectEvidence::default() };
            reserved = reserved.saturating_sub(1);
            if reserve_targets(&mut written, 1, &mut profile, &mut row) {
                row.targets.push(Pc::from(target));
                row.completeness = Completeness::Exhaustive;
                row.evidence.derivation = Some(crate::TargetDerivation::FoldedCall);
            }
            rows.push(row);
        }
        for site in &item.facts.sites {
            let proof = proof_size(site);
            reserved = reserved.saturating_sub(proof);
            profile.sites += 1;
            let origin = match &site.origin {
                Some(Origin::Constant(_)) => SiteOrigin::Constant,
                Some(Origin::Table { exhaustive: true, .. }) if site.conditions.is_empty() => SiteOrigin::Table,
                Some(Origin::Table { .. }) => SiteOrigin::TableRun,
                Some(Origin::Slot { .. }) => SiteOrigin::TableRun,
                Some(Origin::Field(_)) => SiteOrigin::Field,
                Some(Origin::Parameter(_) | Origin::ParameterTable(_)) => SiteOrigin::Param,
                None => SiteOrigin::Unclassified,
            };
            let location = match &site.origin {
                Some(Origin::Field(location) | Origin::Table { location, .. }) => Some(location.base),
                Some(Origin::Constant(_) | Origin::Parameter(_) | Origin::ParameterTable(_) | Origin::Slot { .. }) | None => None,
            };
            // Corroboration cannot change a proved discovery target set. Keep
            // independent local proofs on their normal path, but skip joins.
            if (!matches!(origin, SiteOrigin::Constant | SiteOrigin::Table) || !site.conditions.is_empty())
                && !matches!(site.transfer, Some(Transfer::Trampoline(_)))
                && let Some(proved) = item.discovery.calls.get(&site.block)
                && !proved.is_empty() && proved.values().all(|&proved| proved)
            {
                let mut row = IndirectRecord { block: Some(site.block.0), source: item.sources.get(&site.block).copied(),
                    kind: SiteKind::ComputedCall, origin: SiteOrigin::Unclassified, completeness: Completeness::Open,
                    location: None, targets: Vec::new(), reason: None,
                    evidence: IndirectEvidence { conditions: premises(function), ..Default::default() } };
                profile.unsourced += usize::from(row.source.is_none());
                if reserve_with_pending(&mut written, 0, proved.len(), &mut profile, &mut row) {
                    row.completeness = Completeness::Exhaustive;
                    row.targets.extend(proved.keys().copied().map(Pc::from));
                    row.evidence.derivation = Some(crate::TargetDerivation::All);
                }
                rows.push(row);
                continue;
            }
            let row = rows.push_mut(IndirectRecord { block: Some(site.block.0), source: item.sources.get(&site.block).copied(),
                kind: if matches!(site.transfer, Some(Transfer::Trampoline(_))) {SiteKind::TrampolineCall} else {SiteKind::ComputedCall},
                origin, completeness: Completeness::Open, location, targets: Vec::new(), reason: None,
                // What this row's own analysis concluded rests on whatever the row does.
                evidence: IndirectEvidence {
                    conditions: {
                        let mut conditions = site.conditions.into();
                        join_conditions(&mut conditions, premises(function));
                        conditions
                    }, ..Default::default()
                } });
            let mut conditional = !site.conditions.is_empty();
            let mut initial_only = BTreeSet::new();
            let mut abi_only = BTreeSet::new();
            let (kind, targets) = match &site.origin {
                Some(Origin::Constant(target)) => {
                    profile.constant += 1;
                    targets_seen.insert(*target);
                    (Some(EdgeKind::IndirectConstant), Some(Rc::new(BTreeSet::from([*target]))))
                }
                Some(Origin::Table { location, targets, exhaustive }) => {
                    tables.insert(*location);
                    if origin == SiteOrigin::Table { profile.table += 1 } else { profile.table_run += 1 }
                    targets_seen.extend(targets.iter().copied());
                    (Some(if *exhaustive { EdgeKind::IndirectTable } else { EdgeKind::IndirectTableRun }),
                        Some(Rc::new(targets.iter().copied().collect())))
                }
                Some(Origin::Field(location)) => {
                    profile.field += 1;
                    locations.insert(*location);
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - written_writers);
                    if let Some((targets, writers, omitted, scan_incomplete, conditions, initial)) =
                        stored(location, item.callbacks.initial_alignment(site.block), &|raw| decode(site, raw), cap)
                    {
                        initial_only = initial;
                        conditional |= conditions.abi();
                        join_conditions(&mut row.evidence.conditions, conditions);
                        row.evidence.writers = writers;
                        row.evidence.placement_witnesses_omitted = omitted;
                        row.evidence.scan_incomplete = scan_incomplete;
                        callback_index.take_limits(&mut row.evidence);
                        if conditions.initial_data_section { row.reason = Some("initial_data_callback_field".into()); }
                        if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        targets_seen.extend(targets.iter().copied());
                        (Some(EdgeKind::IndirectField), Some(Rc::new(targets)))
                    } else {
                        profile.join_limited += 1;
                        row.evidence.scan_incomplete = true;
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
                            let mut premised = CodePtrConditions::default();
                            let targets: BTreeSet<_> = values.into_iter().flatten().filter_map(|&value| {
                                let target = decode(site, value)?;
                                if let Some(mark) = value_premises.get(&(function, *reg, value)) { join_conditions(&mut premised, *mark); }
                                Some(target)
                            }).collect();
                            targets_seen.extend(targets.iter().copied());
                            Some((Rc::new(targets), premised))
                        };
                        decoded.insert(key, targets.clone());
                        targets
                    };
                    if let Some((targets, premised)) = targets {
                        if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        join_conditions(&mut row.evidence.conditions, premised);
                        (Some(EdgeKind::IndirectParam), Some(targets))
                    } else {
                        profile.join_limited += 1;
                        row.evidence.scan_incomplete = true;
                        row.reason = Some("join_budget_capped".into());
                        (None, None)
                    }
                }
                Some(Origin::ParameterTable(table)) => {
                    profile.parameter += 1;
                    profile.parameter_tables += 1;
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - written_writers);
                    let (kind, targets) = join_parameter_table((function, item), site, table, cap, &mut parameter_values, row);
                    conditional |= row.evidence.conditions.abi();
                    if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                    targets_seen.extend(targets.iter().copied());
                    (Some(kind), Some(targets))
                }
                Some(Origin::Slot { offset, access, vptr, linked_table }) => {
                    profile.table_run += 1;
                    profile.slots += 1;
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - written_writers);
                    let (targets, budget_empty, abi) = if linked_table.is_some() && item.discovery.calls.contains_key(&site.block) {
                        (Rc::new(BTreeSet::new()), false, false)
                    } else {
                        let discovered = item.discovery.calls.get(&site.block).unwrap_or(&no_discovery);
                        join_slot((function, item), site, *offset, *access, *linked_table, *vptr, cap, row, &mut initial_only,
                            &mut abi_only, &|targets, leaf| {
                                let count = discovered.len() + targets.iter().filter(|a| !discovered.contains_key(a)).count()
                                    + usize::from(!targets.contains(&leaf) && !discovered.contains_key(&leaf));
                                count <= MAX_FUNCTION_EDGES.saturating_sub(written).saturating_sub(reserved)
                            })
                    };
                    conditional |= abi;
                    if budget_empty {
                        row.evidence.scan_incomplete = true;
                        row.reason = Some("join_budget_capped".into());
                        profile.join_limited += 1;
                    } else if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                    targets_seen.extend(targets.iter().copied());
                    (if budget_empty { None } else { Some(EdgeKind::IndirectTableRun) }, Some(targets))
                }
                None => {
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - written_writers);
                    if let Some((targets, initial, abi_targets)) = callback_targets(item, site, cap, None, row, None) {
                        abi_only = abi_targets;
                        initial_only = initial;
                        if row.evidence.slot.is_some() {
                            row.origin = SiteOrigin::TableRun;
                            profile.table_run += 1;
                            profile.slots += 1;
                        } else {
                            row.origin = SiteOrigin::Field;
                            profile.field += 1;
                        }
                        targets_seen.extend(targets.iter().copied());
                        let kind = if row.evidence.slot.is_some() { EdgeKind::IndirectTableRun } else { EdgeKind::IndirectField };
                        (Some(kind), Some(targets))
                    } else {
                        profile.unclassified += 1;
                        (None, None)
                    }
                }
            };
            let mut kind = if conditional { kind.map(|_| EdgeKind::IndirectAbi) } else { kind };
            let local = targets.as_deref().unwrap_or(&no_targets);
            let discovered = if row.kind == SiteKind::ComputedCall {
                item.discovery.calls.get(&site.block).unwrap_or(&no_discovery)
            } else {
                &no_discovery
            };
            let count = local.len() + discovered.keys().filter(|&t| !local.contains(t)).count();
            profile.unsourced += usize::from(row.source.is_none());
            let local_complete = !conditional && matches!(origin, SiteOrigin::Constant | SiteOrigin::Table)
                && count == local.len();
            let discovery_complete = !matches!(row.reason.as_deref(), Some(
                "receiver_scoped_readonly_dispatch_slot_complete_scan" | "receiver_scoped_readonly_dispatch_slot_incomplete_scan"
                | "receiver_scoped_readonly_dispatch_slot_non_excluding"))
                && count == discovered.len() && discovered.values().all(|&proved| proved);
            let exhaustive = discovery_complete || local_complete && !row.evidence.conditions.initial_data_section;
            let pending = if exhaustive { 0 } else { reserved };
            if !reserve_with_pending(&mut written, pending, count, &mut profile, row) {
                row.evidence.writers.clear();
                row.evidence.linked_table = None;
                continue;
            }
            written_writers += row.evidence.writers.len();
            if count == 0 {
                row.reason.get_or_insert_with(|| match origin {
                    SiteOrigin::Field => "no_admitted_stored_code_pointers", SiteOrigin::Param => "no_admitted_argument_targets",
                    SiteOrigin::TableRun | SiteOrigin::Table => "no_admitted_table_targets",
                    SiteOrigin::Constant => "no_admitted_target",
                    SiteOrigin::Unclassified => "unclassified_origin",
                }.into());
                continue;
            }
            if exhaustive {
                if discovery_complete && (!local_complete || row.evidence.conditions.initial_data_section) {
                    written_writers -= row.evidence.writers.len();
                    row.origin = SiteOrigin::Unclassified;
                    row.location = None;
                    row.evidence = IndirectEvidence {
                        conditions: premises(function),
                        ..IndirectEvidence::default()
                    };
                    kind = None;
                }
                row.completeness = Completeness::Exhaustive;
                row.reason = None;
            } else {
                row.completeness = Completeness::Corroborated;
                row.reason.get_or_insert_with(|| "candidates_not_exhaustive".into());
            }
            row.targets.reserve_exact(count);
            row.targets.extend(local.iter().chain(discovered.keys().filter(|&t| !local.contains(t))).copied().map(Pc::from));
            row.targets.sort_unstable();
            let computed = row.kind == SiteKind::ComputedCall;
            certify(row, |p| local.contains(&p) || computed && item.discovery.static_calls.contains(&(site.block, p)));
            // Discovery edges already exist in the legacy call graph. Without a
            // machine source, the V5 site row is itself the call witness.
            if boot_memory.is_some() && kind == Some(EdgeKind::IndirectTable) {
                kind = Some(EdgeKind::IndirectTableRun);
            }
            if let (Some(kind), Some(source)) = (kind, row.source)
                && !local.is_empty()
            {
                profile.edges += local.len();
                edges.entry(function).or_default().extend(local.iter().map(|&target| CallEdge {
                    target: target.into(), kind: joined_edge_kind(if abi_only.contains(&target) { EdgeKind::IndirectAbi } else { kind },
                        initial_only.contains(&target), row.evidence.linked_table.is_some()),
                    source, reads: None, location, args: Vec::new(),
                }));
            }
        }
        rows.sort_unstable_by_key(|r| r.block);
        for row in rows.iter_mut() {
            if row.kind != SiteKind::IndirectJump {
                let proof = row.block.and_then(|b| item.discovery.call_proofs.get(&BlockId(b))).copied().unwrap_or_default();
                publish_proof(row, proof, boot_memory);
            }
            if row.evidence.receiver_scan.is_some_and(|scan| !row.supports_receiver_scan(scan)) {
                row.clear_receiver_scan();
            }
            profile.leaf_vtable_sites += usize::from(matches!(row.reason.as_deref(),
                Some(leaf::REASON | leaf::CONDITIONAL_REASON | leaf::MIXED_REASON)));
            profile.abi_conditional += usize::from(row.evidence.conditions.abi());
            profile.writer_witnesses += row.evidence.writers.len();
            profile.writer_limited += usize::from(row.evidence.placement_witnesses_omitted != 0 || row.evidence.scan_incomplete);
            match row.completeness {
                Completeness::Exhaustive => profile.closed += 1,
                Completeness::Corroborated => profile.partial += 1,
                Completeness::Open => profile.open += 1,
            }
        }
    }
    profile.tables = tables.len();
    profile.fields = locations.len();
    (profile.evaluations, profile.evaluations_refused) = trampolines.counts();
    profile.leaf_vtable_roots = leaf_runs.entries.len();
    let leaf_relays = leaf_relays.into_iter().map(|(owner, relays)| {
        let rows = &records[&owner];
        let witnesses = relays.into_iter().filter_map(|(block, relay)| {
            let key = Some(block.0);
            let start = rows.partition_point(|row| row.block < key);
            if !rows[start..].iter().take_while(|row| row.block == key)
                .any(|row| matches!(row.reason.as_deref(), Some(leaf::REASON | leaf::CONDITIONAL_REASON | leaf::MIXED_REASON)))
            {
                return None;
            }
            Some(format!("pe-vtable-receiver-forward: block={} member={:#x} call={:#x}", block.0, relay.member.pc, relay.call.1))
        }).collect();
        (owner, witnesses)
    }).collect();
    profile.uncorroborated = uncorroborated.len();
    Joined { edges, targets: targets_seen, profile, records, uncorroborated, registry_checks: BTreeMap::new(), leaf_vtables: leaf_runs.entries,
        callback_checks: BTreeMap::new(), reserved_slots: BTreeMap::new(),
        prefixes: leaf_runs.tables, leaf_relays, losses: BTreeMap::new(), producers: BTreeMap::new() }
}

fn certify(row: &mut IndirectRecord, derived: impl Fn(Address) -> bool) {
    if row.targets.is_empty() { return; }
    row.evidence.derivation = Some(if row.targets.iter().all(|&p| derived(p.into())) {
        crate::TargetDerivation::All
    } else {
        crate::TargetDerivation::Subset(row.targets.iter().copied().filter(|&p| derived(p.into())).collect())
    });
}

fn publish_proof(row: &mut IndirectRecord, proof: ir_analysis::discover::TransferProof, boot: Option<crate::BootMemory>) {
    row.evidence.load_source = proof.load;
    // Table and parameter-table joins may read immutable cells independently
    // of discovery. A syntactically recognized jump alone is not evidence.
    let joined_read = (row.kind != SiteKind::IndirectJump && matches!(row.origin, SiteOrigin::Table | SiteOrigin::TableRun)
        && !row.evidence.conditions.initial_data_section) || row.evidence.parameter_table.is_some();
    if let Some(policy) = boot && !row.targets.is_empty() && (proof.immutable_read || joined_read) {
        row.evidence.boot_memory = Some(policy);
        if row.completeness == Completeness::Exhaustive {
            row.completeness = Completeness::Corroborated;
            row.reason = Some("immutable_boot_rodata_contract".into());
        }
    }
}

fn charge_slot_comparison(spent: &mut usize) -> bool {
    if *spent >= MAX_FIELD_COMPARISONS { return false; }
    *spent += 1;
    true
}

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

fn reserve_targets(written: &mut usize, count: usize, profile: &mut IndirectProfile, row: &mut IndirectRecord) -> bool {
    if count > MAX_FUNCTION_EDGES - *written {
        profile.truncated += 1;
        row.evidence.target_set_incomplete = true;
        row.reason = Some("target_budget_capped".into());
        return false;
    }
    *written += count;
    true
}

fn reserve_with_pending(written: &mut usize, pending: usize, count: usize, profile: &mut IndirectProfile, row: &mut IndirectRecord) -> bool {
    if count > (MAX_FUNCTION_EDGES - *written).saturating_sub(pending) {
        profile.truncated += 1;
        row.evidence.target_set_incomplete = true;
        row.reason = Some("target_budget_capped".into());
        return false;
    }
    reserve_targets(written, count, profile, row)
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
    pub leaf_relays: BTreeMap<Address, Vec<String>>,
    pub losses: BTreeMap<Address, Vec<crate::FlowLoss>>,
    pub producers: BTreeMap<Address, crate::InstalledProducer>,
}

impl IndirectRecord {
    pub(crate) fn clear_receiver_scan(&mut self) {
        self.evidence.receiver_scan = None;
        match self.reason.as_deref() {
            Some("receiver_scoped_readonly_dispatch_slot_complete_scan") => {
                self.reason = Some(if self.evidence.scan_incomplete || self.evidence.target_set_incomplete {
                    "receiver_scoped_readonly_dispatch_slot_incomplete_scan"
                } else { "receiver_scoped_readonly_dispatch_slot_non_excluding" }.into());
            }
            Some(leaf::REASON) => self.reason = Some(leaf::MIXED_REASON.into()),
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
                    site.reason = Some("static_only_elf_reads".into());
                }
                if site.completeness == Completeness::Exhaustive {
                    site.completeness = Completeness::Corroborated;
                    site.reason = Some("static_only_elf_reads".into());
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
mod tests {
    use super::*;
    use ir_core::ast::ContextId;

    fn join(
        collected: &BTreeMap<Address, Collected>, trampolines: &Evaluations<'_>, entry: &dyn Fn(Address) -> bool,
        image: Option<&ir_passes::ReadOnlyImage<'_>>, premises: &dyn Fn(Address) -> CodePtrConditions,
        leaf_vtables: Option<leaf::LeafVtables<'_>>,
    ) -> Joined {
        super::join(None, collected, trampolines, entry, &|pc| entry(Address { context: ContextId(0), pc }),
            image, premises, &BTreeMap::new(), leaf_vtables, None)
    }

    #[test]
    fn forwarded_tail_table_and_spilled_import_remain_conditional() {
        let at = |pc| Address {context: ContextId(0),pc};
        let owner = at(0x100);
        let block = BlockId(0);
        let location = Location {base:0x4000,stride:8,count:Some(2),bytes:8,big_endian:false};
        let discovery = Discovered {
            jumps:vec![DiscoveredJump {block:Some(block),proof:Default::default(),table:None,residual:Some(block),
                source:Some(owner.into()),constant:false,closed:false,targets:BTreeSet::from([at(0x200)]),static_targets:BTreeSet::new()}],
            ..Default::default()
        };
        let tail = IndirectSite {block,forwarded:true,transfer:Some(Transfer::Context(owner.context)),extension:None,
            conditions:codeptr::Conditions {open_call_preservation:true,..Default::default()},
            origin:Some(Origin::Table {location,targets:vec![at(0x200),at(0x300)],exhaustive:false})};
        let spill = IndirectSite {block:BlockId(1),forwarded:false,transfer:tail.transfer,extension:None,
            conditions:codeptr::Conditions {stack_frame:true,..Default::default()},origin:Some(Origin::Constant(at(0x8000)))};
        let facts = Facts {tail_sites:vec![tail],sites:vec![spill],..Default::default()};
        let mut items = BTreeMap::from([(owner,Collected {discovery,facts,sources:BTreeMap::new(),
            writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
        let resolve = |items: &BTreeMap<_,_>| join(items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
        let mut joined = resolve(&items);
        assert_eq!(joined.records[&owner][0].reason.as_deref(),Some("guard_dispatch_register_forwarding"));
        joined.restrict_static_only(|_| true);
        let rows = &joined.records[&owner];
        assert_eq!(rows[0].targets,[at(0x200).into(),at(0x300).into()]);
        assert_eq!(rows[0].completeness,Completeness::Corroborated);
        assert!(rows[0].evidence.conditions.open_call_preservation);
        assert_eq!(joined.edges[&owner].iter().filter(|e| e.kind == EdgeKind::IndirectAbi).map(|e| e.target).collect::<Vec<_>>(),rows[0].targets);
        assert_eq!(rows[1].reason.as_deref(),Some("static_only_elf_reads"));
        assert_eq!(rows[1].completeness,Completeness::Corroborated);
        assert!(!rows[1].evidence.conditions.open_call_preservation);

        items.get_mut(&owner).expect("caller").facts.tail_sites[0].forwarded = false;
        let ordinary = resolve(&items);
        let row = &ordinary.records[&owner][0];
        assert_eq!(row.reason.as_deref(),Some("candidates_not_exhaustive"));
        assert_eq!(row.completeness,Completeness::Corroborated);
        assert_eq!(row.targets,rows[0].targets);

        let site = &mut items.get_mut(&owner).expect("caller").facts.tail_sites[0];
        site.forwarded = true;
        site.origin = Some(Origin::Constant(at(0x300)));
        let forwarded = resolve(&items);
        let row = &forwarded.records[&owner][0];
        assert_eq!(row.reason.as_deref(),Some("guard_dispatch_register_forwarding"));
        assert_eq!(row.completeness,Completeness::Corroborated);
        assert_eq!(row.targets,[at(0x200).into(),at(0x300).into()]);
        assert_eq!(row.evidence.derivation,Some(crate::TargetDerivation::Subset(vec![at(0x300).into()])));
        assert!(forwarded.edges[&owner].iter().any(|e| e.kind == EdgeKind::IndirectAbi && e.target == at(0x300).into()));
    }

    #[test]
    fn closed_guards_and_folded_boot_calls_have_separate_derivations() {
        let at = |pc| Address { context: ContextId(0), pc };
        let owner = at(0x100);
        let discovery = Discovered {
            jumps: vec![DiscoveredJump { block: Some(BlockId(0)), proof: Default::default(), table: None,
                residual: None, source: Some(owner.into()), constant: false, closed: true,
                targets: BTreeSet::from([at(0x200), at(0x300)]), static_targets: BTreeSet::from([at(0x200)]) }],
            folded_calls: vec![(BlockId(1), at(0x400))],
            call_proofs: BTreeMap::from([(BlockId(1), ir_analysis::discover::TransferProof {
                immutable_read: true, ..Default::default()
            })]), ..Default::default()
        };
        let items = BTreeMap::from([(owner, Collected { discovery, facts: Default::default(),
            sources: BTreeMap::from([(BlockId(1), at(0x104).into())]), writer_sources: BTreeMap::new(), callbacks: Default::default() })]);
        let boot = Some(crate::BootMemory::ImmutablePayload);
        let joined = super::join(boot, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| true, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        let sites = &joined.records[&owner];
        let supports = |i: usize, p| sites[i].statically_supports(at(p).into(), std::iter::empty(), sites.iter());
        assert_eq!(sites[0].completeness, Completeness::Exhaustive);
        assert!(supports(0, 0x200) && !supports(0, 0x300));
        assert_eq!(sites[1].completeness, Completeness::Corroborated);
        assert_eq!(sites[1].evidence.boot_memory, boot);
        assert!(supports(1, 0x400));
    }

    #[test]
    fn closed_jump_cannot_crowd_out_direct_fold_proof() -> Result<(),String> {
        let at = |pc| Address {context:ContextId(0),pc};
        let owner = at(0x100);
        let target = Pc::from(at(0x400));
        let source = Pc::from(at(0x104));
        for size in [MAX_FUNCTION_EDGES-1,MAX_FUNCTION_EDGES] {
            let discovery = Discovered {
                jumps:vec![DiscoveredJump {block:Some(BlockId(0)),proof:Default::default(),table:None,
                    residual:None,source:Some(owner.into()),constant:false,closed:true,
                    targets:(0..size as u64).map(|i| at(0x10000+4*i)).collect(),static_targets:BTreeSet::new()}],
                folded_calls:vec![(BlockId(1),target.into())],..Default::default()
            };
            let items = BTreeMap::from([(owner,Collected {discovery,facts:Default::default(),
                sources:BTreeMap::from([(BlockId(1),source)]),writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
            let mut joined = join(&items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
            let sites = joined.records.remove(&owner).expect("caller");
            assert_eq!(sites[0].targets.len(),if size == MAX_FUNCTION_EDGES {0} else {size});
            assert_eq!(sites[1].targets,[target]);
            assert_eq!(sites[1].evidence.derivation,Some(crate::TargetDerivation::FoldedCall));
            let mut row = crate::FunctionSummary {entry:owner.into(),blocks:2,indirect_sites:Some(sites),..Default::default()};
            row.calls.push(CallEdge {target,source,kind:EdgeKind::Direct,location:None,reads:None,args:vec![]});
            row.call_facts.direct.push((1,target,Some(source)));
            row.call_facts.validate(&row,None,&row.calls,true)?;
        }
        Ok(())
    }

    #[test]
    fn folds_alone_can_exhaust_the_function_target_budget() -> Result<(),String> {
        let owner = Address {context:ContextId(0),pc:0x100};
        let target = Address {pc:0x200,..owner};
        let blocks = MAX_FUNCTION_EDGES as u32+1;
        let discovery = Discovered {folded_calls:(0..blocks).map(|b| (BlockId(b),target)).collect(),..Default::default()};
        let items = BTreeMap::from([(owner,Collected {discovery,facts:Default::default(),sources:BTreeMap::new(),
            writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
        let mut joined = join(&items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
        let mut row = crate::FunctionSummary {entry:owner.into(),blocks,indirect_sites:joined.records.remove(&owner),..Default::default()};
        row.call_facts.direct = (0..blocks).map(|b| (b,target.into(),None)).collect();
        let capped = &row.indirect_sites.as_ref().expect("sites")[MAX_FUNCTION_EDGES];
        assert_eq!(capped.reason.as_deref(),Some("target_budget_capped"));
        assert!(capped.evidence.target_set_incomplete);
        assert!(!capped.evidence.scan_incomplete);
        assert!(capped.targets.is_empty());
        row.call_facts.validate(&row,None,&row.calls,true)?;
        row.blocks += 1;
        let sites = row.indirect_sites.as_mut().expect("sites");
        let mut extra = sites[0].clone();
        extra.block = Some(blocks);
        extra.evidence.derivation = Some(crate::TargetDerivation::All);
        sites.push(extra);
        assert!(row.call_facts.validate(&row,None,&row.calls,true).is_err());
        row.indirect_sites.as_mut().expect("sites").pop();
        row.indirect_sites.as_mut().expect("sites").remove(0);
        assert!(row.call_facts.validate(&row,None,&row.calls,true).is_err());
        Ok(())
    }

    #[test]
    fn trampoline_is_not_a_computed_argument_site() {
        let thunk = Address { context: ContextId(0), pc: 0x100 };
        let mut facts = Facts::default();
        facts.sites.push(IndirectSite { forwarded: false, block: BlockId(1), transfer: Some(Transfer::Trampoline(thunk)),
            origin: None, extension: None, conditions: Default::default() });
        let mut code = Collected { facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
            discovery: Discovered::default(), callbacks: Default::default() };
        code.discovery.folded_calls.push((BlockId(2), thunk));
        assert_eq!(code.computed_blocks(),BTreeSet::from([2]));
    }

    #[test]
    fn partially_resolved_linked_tail_jump_round_trips_both_targets() -> Result<(), String> {
        check_partially_resolved_linked_tail_jump(false)
    }

    #[test]
    fn overlapping_discovered_tail_jump_keeps_linked_provenance() -> Result<(), String> {
        check_partially_resolved_linked_tail_jump(true)
    }

    fn check_partially_resolved_linked_tail_jump(overlap: bool) -> Result<(), String> {
        let at = |pc| Address { context: ContextId(0), pc };
        let (owner, linked_target) = (at(0x100), at(0x1020));
        let discovered = if overlap { linked_target } else { at(0x200) };
        let table = crate::DispatchTable {
            base: 0x1000, bits: 32, big_endian: false, targets: vec![linked_target.into()],
        };
        let block = BlockId(0);
        let facts = Facts {
            tail_sites: vec![IndirectSite {
                forwarded: false,
                block, transfer: Some(Transfer::Context(owner.context)), extension: None,
                conditions: codeptr::Conditions { stack_frame: true, ..Default::default() },
                origin: Some(Origin::Slot {
                    offset: 0, vptr: Some(0), linked_table: Some(table.base),
                    access: ir_core::ast::Access {
                        width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4,
                    },
                }),
            }],
            ..Facts::default()
        };
        let discovery = Discovered {
            jumps: vec![DiscoveredJump {
                block: Some(block), residual: Some(block), source: Some(owner.into()),
                proof: Default::default(),
                table: None, constant: false, closed: false, targets: BTreeSet::from([discovered]),
                static_targets: BTreeSet::from([discovered]),
            }],
            ..Discovered::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, discovery, sources: BTreeMap::new(), writer_sources: BTreeMap::new(), callbacks: Default::default(),
        })]);
        let mut joined = super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|target| target == discovered, &|pc| pc == discovered.pc, None, &|_| Default::default(),
            &BTreeMap::from([(table.base, table.clone())]), None, None);
        let mut calls = vec![CallEdge {
            source: owner.into(), target: discovered.into(), kind: EdgeKind::StaticLocal, reads: None, location: None, args: Vec::new(),
        }];
        calls.extend(joined.edges.remove(&owner).ok_or("missing joined tail edge")?);
        let index = crate::Index {
            header: crate::Header {
                semantic_contract: crate::SemanticContract {
                    linked_exports: vec![crate::whole::LinkedLibrary {
                        name: "dependency".into(), sha1: "0".repeat(40), exports_sha256: "0".repeat(64), bound: 1, declared: false,
                        placement: ir_analysis::effects::Placement { start: 0, end: 0x100, window: 0x1000 },
                    }],
                    ..crate::SemanticContract::new(&"1".repeat(40), "gba", arch_gba::AAPCS.name, Default::default())
                },
                contracts: Vec::new(),
            },
            functions: vec![crate::FunctionSummary {
                entry: owner.into(), blocks: 1, indirect_sites: joined.records.remove(&owner),
                calls,
                ..Default::default()
            }],
            linked_dispatch: vec![table],
            linked_dispatch_entries: vec![linked_target.into()],
            ..Default::default()
        };
        let mut wire = Vec::new();
        index.write(&mut wire)?;
        let restored = crate::Index::read(wire.as_slice())?;
        let rows = restored.functions[0].indirect_sites.as_deref().expect("tail-jump inventory");
        let [row] = rows else { panic!("expected one tail-jump row, got {rows:?}") };
        let expected_targets = if overlap { vec![Pc::from(linked_target)] } else { vec![discovered.into(), linked_target.into()] };
        assert_eq!(row.targets, expected_targets);
        assert_eq!(row.completeness, Completeness::Corroborated);
        assert_eq!(row.evidence.linked_table, overlap.then_some(0x1000));
        assert!(row.evidence.conditions.linked_library);
        assert_eq!(restored.functions[0].calls.iter().map(|edge| (edge.target, edge.kind)).collect::<Vec<_>>(),
            [(discovered.into(), EdgeKind::StaticLocal), (linked_target.into(), EdgeKind::IndirectLinked)]);
        for (option, address) in [("--callers", "0x1020"), ("--callees", "0x100")] {
            let mut answer = Vec::new();
            restored.query(option, Some(address), &mut answer)?;
            let answer = String::from_utf8(answer).map_err(|error| error.to_string())?;
            assert!(answer.contains("linked-library corroboration") && answer.contains("ABI-conditional (stack frame)"), "{answer}");
        }
        Ok(())
    }

    #[test]
    fn callback_union_bounds_shared_target_merge() {
        let at = |pc| Address { context: ContextId(0), pc };
        let primary = Rc::new((0..MAX_FUNCTION_EDGES as u64 - 1).map(at).collect::<BTreeSet<_>>());
        let shared = Rc::clone(&primary);
        let novel = at(MAX_FUNCTION_EDGES as u64);
        let mut budget = MAX_FUNCTION_EDGES + 1;
        let mut charge = |steps| {
            let Some(left) = budget.checked_sub(steps) else { return false };
            budget = left;
            true
        };
        let merged = union_targets(&primary, BTreeSet::from([at(0), novel]), &mut charge).expect("one bounded union");
        assert_eq!(merged.len(), MAX_FUNCTION_EDGES);
        assert!(merged.contains(&novel) && primary.is_subset(&merged) && !shared.contains(&novel));
        assert!(union_targets(&primary, BTreeSet::from([novel]), &mut charge).is_none());
        assert_eq!(budget, 0);

        assert!(union_targets(&merged, BTreeSet::from([at(novel.pc + 1)]), |steps| steps == 1).is_none());
        let duplicate = union_targets(&primary, BTreeSet::from([at(0)]), |steps| steps == 1).expect("only a probe");
        assert!(Rc::ptr_eq(&shared, &duplicate));
    }

    /// Review regression: a function's indirect edges are bounded, and a complete
    /// table set is published whole or not at all; every evidenced target is still
    /// reported (it has an indirect caller), also past the allowance.
    #[test]
    fn indirect_edges_per_function_are_bounded_by_whole_sites() {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let targets: Vec<Address> = (0..1024).map(|k| at(0x1_0000 + 4 * k)).collect();
        let location = Location { base: 0x0800_0000, stride: 4, count: Some(1024), bytes: 4, big_endian: false };
        let mut sites: Vec<IndirectSite> = (0..5).map(|n| IndirectSite {
            forwarded: false,
            block: BlockId(n),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Table { location, targets: targets.clone(), exhaustive: true }),
            extension: None,
            conditions: Default::default(),
        }).collect();
        let late = at(0x9000);
        sites.push(IndirectSite { block: BlockId(5), transfer: Some(Transfer::Context(ContextId(0))), origin: Some(Origin::Constant(late)),
            forwarded: false,
            extension: None, conditions: Default::default() });
        let sources = (0..6).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, ..Facts::default() }, sources,
            writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
        let Joined { edges, targets: seen, profile, records, .. } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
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
            forwarded: false,
            block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Constant(at(0x10_000 + 4 * u64::from(n)))), extension: None,
            conditions: Default::default(),
        };
        let facts = Facts { sites: (0..=MAX_FUNCTION_EDGES as u32).map(site).collect(), ..Facts::default() };
        let collected = BTreeMap::from([(at(0x100), Collected {
            facts, sources: BTreeMap::new(), discovery: Discovered::default(),
            writer_sources: BTreeMap::new(),
            callbacks: Default::default(),
        })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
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
        let stores = (0..2048).map(|n| (Site::Inst(BlockId(0), n as usize), pattern(n), 0x100)).collect();
        let sites = (0..3000).map(|n| IndirectSite {
            forwarded: false,
            block: BlockId(n),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Field(Location::cell(0x0300_0000 + 4 * u64::from(n), 4, false))),
            extension: None,
            conditions: Default::default(),
        }).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new(),
            writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
        let Joined { profile, .. } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
        assert!(profile.join_limited > 0 && profile.join_limited < 3000, "{profile:?}");
    }

    /// A dispatch slot `*(*(object + vptr) + offset)` takes only tables stored at
    /// that object displacement, and only where every word from the table's base
    /// through the slot is code (or null): a slot past a table's end reads the
    /// next table or unrelated data, which corroborates nothing.
    #[test]
    fn vtable_slots_match_the_vptr_offset_and_stay_inside_the_table() -> Result<(), String> {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let words: [u32; 12] = [
            0x2000, 0x2010, 0x2020, 0x5555, // table A, stored at [object + 0], then data
            0x3000, 0x3010, 0, 0x5555,      // table B, stored at [object + 0]
            0x4000, 0x4010, 0x4020, 0x4030, // table C, stored at [object + 8]
        ];
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let spans = [(0x1000u64, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let code = [0x2000, 0x2010, 0x2020, 0x3000, 0x3010, 0x4000, 0x4010, 0x4020, 0x4030];
        let entry = |a: Address| code.contains(&a.pc);
        let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let slot = |n: u32, offset, vptr| IndirectSite {
            forwarded: false,
            block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
        };
        let sites = vec![slot(0, 8, Some(0)), slot(1, 0x10, Some(0)), slot(2, 4, Some(8)), slot(3, 4, None), slot(4, 4, Some(16))];
        let stores = [(0, 0x1000, 0), (1, 0x1010, 0), (2, 0x1020, 8)];
        let facts = Facts {
            sites,
            table_stores: stores.iter().map(|&(n, table, _)| (Site::Inst(BlockId(9), n), table)).collect(),
            table_store_offsets: stores.iter().map(|&(n, _, k)| (Site::Inst(BlockId(9), n), k)).collect(),
            ..Facts::default()
        };
        let sources = (0..5).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image), &|_| Default::default(), None);
        let targets = |n: usize| joined.records[&at(0x100)][n].targets.iter().map(|&pc| Address::from(pc).pc).collect::<Vec<_>>();
        // Slot 2 of the tables at offset 0: A's third entry; B holds null there; C is at offset 8.
        assert_eq!(targets(0), [0x2020]);
        // Slot 4 lies past A (its fourth word is data) and past B: neither the next
        // table's entries nor anything else corroborate it.
        assert_eq!(targets(1), Vec::<u64>::new());
        assert_eq!(joined.records[&at(0x100)][1].reason.as_deref(), Some("no_table_stored_at_the_vptr_offset_reaches_the_slot"));
        // The secondary vptr at offset 8 takes C alone.
        assert_eq!(targets(2), [0x4010]);
        assert_eq!(joined.records[&at(0x100)][2].completeness, Completeness::Corroborated);
        // Without a known vptr offset, every stored table whose extent reaches the slot.
        assert_eq!(targets(3), [0x2010, 0x3010, 0x4010]);
        // A displacement no constructor stored a table at corroborates nothing.
        assert_eq!(targets(4), Vec::<u64>::new());
        Ok(())
    }

    #[test]
    fn metadata_headed_fat_pointer_vtables_and_virtual_tail_jumps_corroborate_cleanly() -> Result<(), String> {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let words: [u32; 22] = [
            // 0x1000: ZST fat-pointer vtable (drop=0, size=0, align=1, methods=[0x2000, 0x2010])
            0, 0, 1, 0x2000, 0x2010,
            // 0x1014: adjacent ZST fat-pointer vtable (drop=0, size=0, align=1, method=[0x2020])
            // Must NOT bleed into 0x1000 at slot +0x14 (index 5)!
            0, 0, 1, 0x2020,
            // 0x1024: non-ZST fat-pointer vtable (drop=0x2030, size=24, align=8, method=[0x2040])
            0x2030, 24, 8, 0x2040,
            // 0x1034: invalid header (align=3 not power of two) -> rejected at slot +0x0c
            0, 6, 3, 0x2050,
            // 0x1044: invalid header (size=12 not multiple of align=8) -> rejected at slot +0x0c
            0, 12, 8, 0x2060,
            // 0x1054: direct C++ vtable at vptr=0 for tail jump test
            0x3000,
        ];
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let spans = [(0x1000u64, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let code = [0x2000, 0x2010, 0x2020, 0x2030, 0x2040, 0x2050, 0x2060, 0x3000];
        let entry = |a: Address| code.contains(&a.pc);
        let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let slot = |n: u32, offset, vptr| IndirectSite {
            forwarded: false,
            block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
        };
        // Stored into an unrolled fat-pointer array at offsets +4, +12, +20, +28, +36; C++ table at +0.
        let stores = [
            (0, 0x1000, 4),
            (1, 0x1014, 12),
            (2, 0x1024, 20),
            (3, 0x1034, 28),
            (4, 0x1044, 36),
            (5, 0x1054, 0),
            (6, 0x1054, 0),
        ];
        let sites = vec![
            slot(0, 12, Some(8)),  // method 0 (+0x0c) via container fat-ptr at +8 -> 0x2000, 0x2020, 0x2040 (NOT 0x2050/0x2060)
            slot(1, 16, Some(8)),  // method 1 (+0x10) -> only 0x1000 reaches index 4 -> 0x2010
            slot(2, 20, Some(8)),  // method 2 (+0x14) -> 0x1000 stops before 0x1014's null drop! -> empty
            slot(3, 0, Some(16)),  // drop_in_place (+0x00) via fat-ptr at +16 -> 0x2030 (NOT C++ 0x3000 at vptr=0!)
            slot(4, 8, Some(4)),   // header word 2 (`align`) -> not code -> empty
        ];
        let tail_sites = vec![slot(5, 0, Some(0))];
        let discovery = Discovered {
            jumps: vec![DiscoveredJump {
                block: Some(BlockId(5)), residual: Some(BlockId(5)), source: Some(Pc::from(at(0x180))),
                proof: Default::default(),
                table: None, constant: false, closed: false, targets: BTreeSet::new(),
                static_targets: BTreeSet::new(),
            }],
            ..Discovered::default()
        };
        let facts = Facts {
            sites,
            tail_sites,
            table_stores: stores.iter().map(|&(n, table, _)| (Site::Inst(BlockId(9), n), table)).collect(),
            table_store_offsets: stores.iter().map(|&(n, _, k)| (Site::Inst(BlockId(9), n), k)).collect(),
            ..Facts::default()
        };
        let sources = (0..6).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery, callbacks: Default::default() })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image), &|_| Default::default(), None);
        let rows = &joined.records[&at(0x100)];
        let by_block = |b: u32| rows.iter().find(|r| r.block == Some(b)).expect("row");
        let pcs = |b: u32| by_block(b).targets.iter().map(|&pc| Address::from(pc).pc).collect::<Vec<_>>();
        assert_eq!(pcs(0), [0x2000, 0x2020, 0x2040]);
        assert_eq!(by_block(0).reason.as_deref(), Some("slot_of_stored_readonly_tables"));
        assert_eq!(pcs(1), [0x2010]);
        assert_eq!(pcs(2), Vec::<u64>::new(), "adjacent ZST vtable must not bleed into preceding vtable");
        assert_eq!(pcs(3), [0x2030], "fat-pointer drop_in_place matches without pulling in vptr=0 C++ tables");
        assert_eq!(pcs(4), Vec::<u64>::new());
        // Virtual tail jump (`IndirectJump` at block 5) gets full dispatch-slot corroboration and call edge.
        assert_eq!((by_block(5).kind, by_block(5).origin, by_block(5).completeness),
            (SiteKind::IndirectJump, SiteOrigin::TableRun, Completeness::Corroborated));
        assert_eq!(by_block(5).evidence.slot, Some(DispatchSlot { offset: 0, vptr: Some(0) }));
        assert_eq!(pcs(5), [0x3000]);
        assert!(by_block(5).evidence.installation_witnesses_coalesced);
        assert_eq!(by_block(5).evidence.placement_witnesses_omitted, 0);
        assert!(!by_block(5).evidence.scan_incomplete);
        assert!(joined.edges[&at(0x100)].iter().any(|e| Address::from(e.target).pc == 0x3000 && e.kind == EdgeKind::IndirectTableRun));
        Ok(())
    }

    /// Seeded differential for dispatch slots against a direct reading of the
    /// rule (tables stored at the vptr offset, in read-only memory, whose code
    /// prefix reaches the slot), with mutant controls: a join that ignored the
    /// vptr offset, the table's extent, or the read-only requirement must
    /// disagree with it on the corpus. `IR_FUZZ_SEED`/`IR_FUZZ_CASES` override.
    #[test]
    fn slot_join_matches_the_rule_and_kills_its_mutants() -> Result<(), String> {
        let env = |name: &str, default: u64| std::env::var(name).ok().and_then(|v| match v.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16).ok(),
            None => v.parse().ok(),
        }).unwrap_or(default);
        let mut state = env("IR_FUZZ_SEED", 0x5107_7ab1e);
        let mut next = move |bound: u64| {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (z ^ (z >> 31)) % bound
        };
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let is_code = |w: u64| (0x2000..0x2400).contains(&w) && w.is_multiple_of(0x10);
        const WRITABLE: u64 = 0x9000;
        #[derive(Clone, Copy)]
        enum Mutant { Exact, AnyVptr, NoExtent, Writable, BadHeader }
        let (mut killed, cases) = ([false; 4], env("IR_FUZZ_CASES", 256));
        for case in 0..cases {
            // Tables back to back in read-only memory (both direct C++ prefix tables
            // and metadata-headed fat-pointer tables, plus malformed header near-misses),
            // some ended by a data word, and a few in memory the image does not hold read-only.
            let mut words: Vec<u32> = Vec::new();
            let mut writable: Vec<u32> = Vec::new();
            let mut tables = Vec::new();
            for _ in 0..1 + next(5) {
                let (list, base) = if next(6) == 0 { (&mut writable, WRITABLE) } else { (&mut words, 0x1000) };
                tables.push(base + 4 * list.len() as u64);
                match next(5) {
                    // Valid metadata-headed fat-pointer vtable: [drop_or_0, size, align, methods...]
                    0 => {
                        let align = 1u32 << next(4);
                        let size = align * next(5) as u32;
                        list.push(if next(2) == 0 { 0 } else { 0x2000 + 0x10 * next(64) as u32 });
                        list.push(size);
                        list.push(align);
                        for _ in 0..1 + next(4) {
                            list.push(0x2000 + 0x10 * next(64) as u32);
                        }
                    }
                    // Near-miss invalid metadata header: non-power-of-two align or unaligned size.
                    1 => {
                        list.push(0);
                        list.push(7);
                        list.push(3);
                        list.push(0x2000 + 0x10 * next(64) as u32);
                    }
                    _ => {
                        for _ in 0..1 + next(5) {
                            list.push(if next(5) == 0 { 0 } else { 0x2000 + 0x10 * next(64) as u32 });
                        }
                    }
                }
                if next(3) != 0 {
                    list.push(0x5555);
                }
            }
            words.push(0x5555);
            let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let spans = [(0x1000u64, bytes.as_slice())];
            let image = ir_passes::ReadOnlyImage::new(&spans)?;
            let mut stores = Vec::new();
            for &table in &tables {
                for k in [0, 8, 16] {
                    if next(3) == 0 {
                        stores.push((table, k));
                    }
                }
            }
            // A few sites read below the table or between its words, or reach
            // the target through a trampoline: no prefix can be checked there.
            let sites: Vec<(i64, Option<i64>, bool)> = (0..6).map(|_| {
                let offset = match next(10) {
                    0 => 2 + 4 * next(8) as i64,
                    1 => -4 * (1 + next(4) as i64),
                    _ => 4 * next(8) as i64,
                };
                (offset, [Some(0), Some(8), Some(16), Some(24), None][next(5) as usize], next(10) == 0)
            }).collect();
            let facts = Facts {
                sites: sites.iter().enumerate().map(|(n, &(offset, vptr, trampoline))| IndirectSite {
                    forwarded: false,
                    block: BlockId(n as u32),
                    transfer: Some(if trampoline { Transfer::Trampoline(at(0x500)) } else { Transfer::Context(ContextId(0)) }),
                    origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
                }).collect(),
                table_stores: stores.iter().enumerate().map(|(n, &(table, _))| (Site::Inst(BlockId(99), n), table)).collect(),
                table_store_offsets: stores.iter().enumerate().map(|(n, &(_, k))| (Site::Inst(BlockId(99), n), k)).collect(),
                ..Facts::default()
            };
            let collected = BTreeMap::from([(at(0x100), Collected {
                facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(), discovery: Discovered::default(),
                callbacks: Default::default(),
            })]);
            let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a: Address| is_code(a.pc), Some(&image), &|_| Default::default(), None);
            // The writable mutant also reads tables the image does not hold read-only.
            let word = |mutant: Mutant, address: u64| {
                if matches!(mutant, Mutant::Writable) && address >= WRITABLE {
                    return writable.get(((address - WRITABLE) / 4) as usize).filter(|_| address.is_multiple_of(4)).map(|&w| u64::from(w));
                }
                image.read(address, access).map(|w| w.low_u64())
            };
            let rule = |mutant: Mutant, offset: i64, vptr: Option<i64>, trampoline: bool| -> BTreeSet<u64> {
                let mut out = BTreeSet::new();
                // A negative or unaligned offset names no word of any table, and a
                // trampoline's transfer is not checked against a table's prefix.
                if offset < 0 || offset % 4 != 0 || trampoline {
                    return out;
                }
                let index = (offset / 4) as u64;
                let all_tables: BTreeSet<u64> = stores.iter().map(|&(table, _)| table).collect();
                let boundary = |mutant: Mutant, at: u64| !matches!(mutant, Mutant::NoExtent) && all_tables.contains(&at);
                let layout = |table: u64| -> (u64, u64) {
                    let prefix = (0..MAX_DISPATCH_WORDS)
                        .take_while(|&k| {
                            (k == 0 || !boundary(mutant, table + 4 * k))
                                && word(mutant, table + 4 * k).is_some_and(|w| w == 0 || is_code(w))
                        })
                        .count() as u64;
                    let mut fat = 0u64;
                    if (prefix == 1 || prefix == 2)
                        && !boundary(mutant, table + 4)
                        && !boundary(mutant, table + 8)
                        && !boundary(mutant, table + 12)
                    {
                        let (w1, w2, w3) = (word(mutant, table + 4), word(mutant, table + 8), word(mutant, table + 12));
                        let ok = match (w1, w2, w3) {
                            (Some(w1), Some(w2), Some(w3)) if matches!(mutant, Mutant::BadHeader) => {
                                !is_code(w1) && !is_code(w2) && w3 != 0 && is_code(w3)
                            }
                            (Some(w1), Some(w2), Some(w3)) => {
                                w1 <= 0x7fff_ffff && !is_code(w1)
                                    && w2.is_power_of_two() && w2 <= 0x8000_0000 && w1.is_multiple_of(w2) && !is_code(w2)
                                    && w3 != 0 && is_code(w3)
                            }
                            _ => false,
                        };
                        if ok {
                            fat = 4 + (4..MAX_DISPATCH_WORDS)
                                .take_while(|&k| {
                                    !boundary(mutant, table + 4 * k)
                                        && word(mutant, table + 4 * k).is_some_and(|w| w != 0 && is_code(w))
                                })
                                .count() as u64;
                        }
                    }
                    (prefix, fat)
                };
                for &table in &all_tables {
                    let at_vptr = matches!(mutant, Mutant::AnyVptr)
                        || vptr.is_none_or(|v| stores.iter().any(|&(t, k)| t == table && k == v));
                    let (prefix, fat) = layout(table);
                    let reaches_fat = fat > index && (index == 0 || index >= 3);
                    let cross_fat = fat > index && (index >= 3 || (index == 0 && vptr != Some(0)));
                    if !matches!(mutant, Mutant::NoExtent) {
                        let reaches = if at_vptr { prefix > index || reaches_fat } else { cross_fat };
                        if !reaches {
                            continue;
                        }
                    } else if !at_vptr && !cross_fat {
                        continue;
                    }
                    out.extend(word(mutant, table.wrapping_add_signed(offset)).filter(|&w| is_code(w)));
                }
                out
            };
            for (n, &(offset, vptr, trampoline)) in sites.iter().enumerate() {
                let row = &joined.records[&at(0x100)][n];
                let got: BTreeSet<u64> = row.targets.iter().map(|&pc| Address::from(pc).pc).collect();
                let expected = rule(Mutant::Exact, offset, vptr, trampoline);
                if got != expected {
                    return Err(format!("case {case} site {n} (slot {offset:+} vptr {vptr:?} trampoline {trampoline}): got {got:x?}, rule {expected:x?}"));
                }
                // Observed tables never close the target set.
                assert_ne!(row.completeness, Completeness::Exhaustive, "case {case} site {n}");
                assert_eq!(row.evidence.slot, Some(DispatchSlot { offset, vptr }));
                let uncheckable = offset < 0 || offset % 4 != 0 || trampoline;
                assert_eq!(row.reason.as_deref() == Some("slot_extent_not_checkable"), uncheckable, "case {case} site {n}: {:?}", row.reason);
                for (kill, mutant) in killed.iter_mut().zip([Mutant::AnyVptr, Mutant::NoExtent, Mutant::Writable, Mutant::BadHeader]) {
                    *kill |= rule(mutant, offset, vptr, trampoline) != got;
                }
            }
        }
        assert_eq!(killed, [true; 4], "mutants (any vptr, no extent, writable table, bad header) survived {cases} cases");
        Ok(())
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
            forwarded: false,
            block: BlockId(0),
            transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Field(cell)),
            extension: Some(Extension { signed, from: Width::B32, to: Width::B64 }),
            conditions: Default::default(),
        };
        let caller = mips(0xffff_ffff_8000_0400);
        let join_with = |signed| {
            let facts = Facts { sites: vec![site(signed)], stores: vec![(Site::Inst(BlockId(0), 2), cell, 0x8000_1000)], ..Facts::default() };
            let sources = BTreeMap::from([(BlockId(0), Pc::from(mips(0xffff_ffff_8000_0414)))]);
            let writer_sources = BTreeMap::from([(Site::Inst(BlockId(0), 2), Pc::from(mips(0xffff_ffff_8000_0408)))]);
            let collected = BTreeMap::from([(caller, Collected { facts, sources, writer_sources, discovery: Discovered::default(), callbacks: Default::default() })]);
            join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == entry, None, &|_| Default::default(), None)
        };
        let signed = join_with(true);
        let [edge] = signed.edges[&caller].as_slice() else { panic!("one edge: {:?}", signed.edges) };
        assert_eq!((Address::from(edge.target), edge.kind.as_str(), edge.location), (entry, "indirect:field", Some(cell.base)));
        let row = &signed.records[&caller][0];
        assert_eq!(row.completeness, Completeness::Corroborated);
        assert_eq!(row.evidence.writers, [FieldWriter {
            function: caller.into(), source: Some(mips(0xffff_ffff_8000_0408).into()), block: 0, instruction: 2,
            target: entry.into(), base: cell.base, stride: 0, count: Some(1), parameter: None, conditions: Default::default(),
        }]);
        let unsigned = join_with(false);
        assert!(unsigned.edges.get(&caller).is_none_or(Vec::is_empty) && unsigned.profile.uncorroborated == 1);
        let row = &unsigned.records[&caller][0];
        assert_eq!((row.origin, row.completeness, row.location), (SiteOrigin::Field, Completeness::Open, Some(cell.base)));
        assert!(row.evidence.writers.is_empty());
    }

    #[test]
    fn abi_origin_and_caller_fed_writers_are_not_exhaustive() {
        let at = |pc| Address { context: ContextId(0), pc };
        let use_fn = at(0x100);
        let writer = at(0x200);
        let callback = at(0x300);
        let cell = Location::cell(0x3000, 4, false);
        let access = Site::Inst(BlockId(1), 2);
        let transfer = Some(Transfer::Context(ContextId(0)));
        let collect = |facts, sources, writer_sources| Collected { facts, sources, writer_sources, discovery: Discovered::default(), callbacks: Default::default() };
        let collected = BTreeMap::from([
            (use_fn, collect(Facts {
                sites: vec![
                    IndirectSite { forwarded: false, block: BlockId(0), transfer, origin: Some(Origin::Field(cell)), extension: None, conditions: Default::default() },
                    IndirectSite { forwarded: false, block: BlockId(1), transfer, origin: Some(Origin::Constant(callback)), extension: None,
                        conditions: codeptr::Conditions { open_call_preservation: true, stack_frame: false } },
                    IndirectSite { forwarded: false, block: BlockId(2), transfer, extension: None, conditions: Default::default(),
                        origin: Some(Origin::ParameterTable(codeptr::ParameterTable {
                            register: RegId(4), base_extension: None, offset: 0, stride: 4, arithmetic: AddressArithmetic::Native,
                            access: ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Big, align: 4 },
                            address_width: ir_core::ast::Width::B64, bounds: None,
                        })) },
                ],
                arguments: vec![(writer, RegId(4), 0xab00_0000_0000_0300), (writer, RegId(4), callback.pc), (use_fn, RegId(4), callback.pc)],
                ..Facts::default()
            }, BTreeMap::from([(BlockId(0), Pc::from(use_fn)), (BlockId(1), Pc::from(at(0x108)))]), BTreeMap::new())),
            (writer, collect(Facts { parameter_stores: vec![codeptr::ParameterStore {
                site: access, location: cell, register: RegId(4), extension: None,
                conditions: codeptr::Conditions { stack_frame: true, open_call_preservation: false },
            }], ..Facts::default() }, BTreeMap::new(), BTreeMap::new())),
        ]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None, &|_| Default::default(), None);
        let rows = &joined.records[&use_fn];
        assert_eq!((rows[0].completeness, rows[1].completeness, rows[2].completeness),
            (Completeness::Corroborated, Completeness::Corroborated, Completeness::Open));
        assert_eq!(rows[0].targets, [Pc::from(callback)]);
        let [witness] = rows[0].evidence.writers.as_slice() else { panic!("{rows:?}") };
        assert_eq!((witness.function, witness.source, witness.block, witness.instruction, witness.parameter),
            (writer.into(), None, 1, 2, Some(4)));
        assert!(witness.conditions.stack_frame && rows[0].evidence.conditions.stack_frame);
        assert!(rows[1].evidence.conditions.open_call_preservation);
        assert!(rows[2].targets.is_empty() && rows[2].evidence.parameter_table.is_some());
        assert_eq!(joined.edges[&use_fn].len(), 2);
        assert!(joined.edges[&use_fn].iter().all(|edge| edge.kind == EdgeKind::IndirectAbi));
        assert!(!rows[0].evidence.conditions.declared_body && !witness.conditions.declared_body);
        // The storing row rests on a declared body: the candidate and its
        // witness say so; the reader's own constant site does not.
        let marked = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None,
            &|a| CodePtrConditions { declared_body: a == writer, ..Default::default() }, None);
        let rows = &marked.records[&use_fn];
        assert!(rows[0].evidence.conditions.declared_body && rows[0].evidence.writers[0].conditions.declared_body);
        assert!(!rows[1].evidence.conditions.declared_body && !rows[2].evidence.conditions.declared_body);
        assert_eq!(rows[0].targets, [Pc::from(callback)]);
        assert!(marked.edges[&use_fn].iter().all(|edge| edge.kind == EdgeKind::IndirectAbi));
        // The reader rests on one itself (it also passes the stored argument):
        // every site its own analysis resolved says so.
        let owner = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None,
            &|a| CodePtrConditions { proved_receipt: a == use_fn, ..Default::default() }, None);
        assert!(owner.records[&use_fn].iter().all(|row| row.evidence.conditions.proved_receipt && !row.evidence.conditions.declared_body));
        assert!(owner.records[&use_fn][0].evidence.writers[0].conditions.proved_receipt);
    }

    #[test]
    fn placement_retention_prioritizes_coverage_and_counts_each_omission_once() {
        let writer = |word, target, instruction| FieldWriter {
            function: Pc(0, 0x100), source: None, block: 0, instruction, target: Pc(0, target),
            base: word, stride: 0, count: Some(1), parameter: None,
            conditions: CodePtrConditions { declared_body: instruction != 0, ..Default::default() },
        };
        let mut placements = Placements::default();
        for word in 0..MAX_WRITERS_PER_SITE as u64 {
            placements.merge(writer(word, 1, 0));
        }
        placements.merge(writer(100, 2, 1));
        let evicted = MAX_WRITERS_PER_SITE as u64 - 1;
        placements.merge(writer(evicted, 1, 0));
        assert!(!placements.coalesced);
        placements.shared = Some(Rc::new(std::mem::take(&mut placements.omitted)));
        let memo = placements.clone();
        placements.merge(writer(evicted, 1, 2));
        assert!(placements.coalesced && !memo.coalesced);
        let mut extra = memo.clone();
        extra.merge(writer(101, 2, 0));
        extra.merge(writer(101, 2, 1));
        let mut overflow = IndirectEvidence::default();
        extra.publish(&mut overflow, MAX_WRITERS_PER_SITE);
        assert!(overflow.installation_witnesses_coalesced);
        assert_eq!(overflow.placement_witnesses_omitted, 2);
        let mut limited = IndirectEvidence::default();
        placements.clone().publish(&mut limited, 2);
        assert!(limited.scan_incomplete && !limited.target_set_incomplete);
        assert_eq!(limited.placement_witnesses_omitted, 1);
        assert_eq!(limited.writers, [writer(0, 1, 0), writer(100, 2, 1)]);
        let mut full = IndirectEvidence::default();
        placements.publish(&mut full, MAX_WRITERS_PER_SITE);
        assert_eq!(full.placement_witnesses_omitted, 1);
        assert!(full.installation_witnesses_coalesced && !full.scan_incomplete && !full.target_set_incomplete);
        assert_eq!(full.writers.len(), MAX_WRITERS_PER_SITE);
        assert!(full.writers.contains(&writer(100, 2, 1)));
    }

    #[test]
    fn writer_witness_cap_does_not_remove_candidates() {
        let at = |pc| Address { context: ContextId(0), pc };
        let owner = at(0x100);
        let location = Location::cell(0x3000, 4, false);
        let stores = (0..=MAX_WRITERS_PER_SITE).map(|i| (Site::Inst(BlockId(0), i), location, 0x200 + 4 * i as u64)).collect();
        let sites = vec![IndirectSite { block: BlockId(1), origin: Some(Origin::Field(location)),
            forwarded: false,
            transfer: Some(Transfer::Context(ContextId(0))), extension: None, conditions: Default::default() }];
        let collected = BTreeMap::from([(owner, Collected {
            facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new(),
            writer_sources: BTreeMap::new(), discovery: Discovered::default(),
            callbacks: Default::default(),
        })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
        let row = &joined.records[&owner][0];
        assert_eq!(row.completeness, Completeness::Corroborated);
        assert_eq!(row.targets.len(), MAX_WRITERS_PER_SITE + 1);
        assert_eq!(row.evidence.writers.len(), MAX_WRITERS_PER_SITE);
        assert_eq!(row.evidence.placement_witnesses_omitted, 1);
        assert!(!row.evidence.scan_incomplete && !row.evidence.target_set_incomplete);
        assert_eq!(joined.profile.writer_limited, 1);
    }

    #[test]
    fn argument_passed_fat_vtables_negative_vptr_drops_and_discovery_closed_slots() -> Result<(), String> {
        let at = |pc: u64| Address { context: ContextId(0), pc };
        let words: [u32; 7] = [
            // 0x1000: register-passed fat-pointer vtable (never stored via `table_stores`)
            0x2000, 16, 8, 0x2010,
            // 0x1010: arbitrary non-vtable read-only argument data
            0, 7,
            // 0x1018: direct C++ vtable stored at vptr=0
            0x3000,
        ];
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let spans = [(0x1000u64, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let code = [0x2000, 0x2010, 0x3000, 0x4000];
        let entry = |a: Address| code.contains(&a.pc);
        let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
        let slot = |n: u32, offset, vptr| IndirectSite {
            forwarded: false,
            block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
        };
        let discovery = Discovered {
            calls: BTreeMap::from([(BlockId(2), BTreeMap::from([(at(0x3000), true)]))]),
            ..Discovered::default()
        };
        let facts = Facts {
            sites: vec![
                slot(0, 12, None),      // trait method (+0x0c) from register-passed fat-ptr vtable 0x1000
                slot(1, 0, Some(-8)),   // reverse-cursor Vec<Box<dyn Trait>>::drop at vptr=-8 -> 0x2000 only
                slot(2, 0, Some(0)),    // slot independently proved exhaustive by discovery -> Constant, no slot metadata
            ],
            table_stores: vec![(Site::Inst(BlockId(9), 0), 0x1018)],
            table_store_offsets: vec![(Site::Inst(BlockId(9), 0), 0)],
            table_arguments: vec![
                (at(0x500), RegId(1), 0x1000),
                (at(0x500), RegId(1), 0x1010),
                (at(0x500), RegId(1), 0x2000), // code address must not be misread as a fat-pointer table
            ],
            ..Facts::default()
        };
        let sources = (0..3).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
        let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery, callbacks: Default::default() })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image),
            &|fn_addr| CodePtrConditions { declared_body: fn_addr == at(0x100), ..Default::default() }, None);
        let rows = &joined.records[&at(0x100)];
        assert_eq!(rows[0].targets, [Pc::from(at(0x2010))]);
        assert!(rows[0].evidence.writers.is_empty(), "argument-passed vtable has no memory-store FieldWriter");
        assert!(rows[0].evidence.conditions.declared_body);
        assert_eq!(rows[1].targets, [Pc::from(at(0x2000))], "vptr=-8 matches fat-pointer drop without vptr=0 C++ table");
        assert_eq!(rows[2].completeness, Completeness::Exhaustive);
        assert_eq!(rows[2].origin, SiteOrigin::Unclassified);
        assert_eq!(rows[2].evidence.slot, None, "discovery-closed row must not carry unproved slot metadata");
        assert!(rows[2].evidence.writers.is_empty());
        assert_eq!(rows[2].targets, [Pc::from(at(0x3000))]);
        assert!(!joined.edges.get(&at(0x100)).into_iter().flatten().any(|e| e.source == Pc::from(at(0x108))),
            "discovery-proved target must not receive a duplicate indirect edge");
        Ok(())
    }
}
