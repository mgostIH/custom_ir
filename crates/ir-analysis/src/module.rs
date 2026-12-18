use crate::{
    Analysis, AnalysisBudget, AnalysisError, CallInfo, Signature,
    body::CanonicalBody,
    extract::{Interface, destination, extract, interfaces},
    frame,
    l3::{StatefulDisposition, state},
    literal,
    model::{Affine, Field, Graph, Inferred, Node, SketchFields},
    project::{BoundSummaries, BoundSummary},
    solve,
    specialization::{Counts, Key},
    timing::{KernelPhases, Timer},
};
use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, Op, RegId, Term, TrapReason, Width}, provenance::{Address, Provenance}, verified::VerifiedFunction};
use ir_passes::ReadOnlyImage;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
    time::Duration,
};

pub mod components;
mod summary;
pub(crate) mod wire;

fn rebase(n: Node, offset: usize) -> Node {
    Node(n.0 + offset)
}

fn rebase_sketches(types: &mut [Inferred], offset: usize) {
    let shift_targets =
        |targets: &BTreeSet<Node>| targets.iter().map(|&node| rebase(node, offset)).collect();
    let shift_origin = |((field, node), origins)| ((field, rebase(node, offset)), origins);
    let mut translated = HashMap::new();
    for ty in types {
        let own = ty.own_fields_mut();
        for targets in own.targets.values_mut() {
            *targets = shift_targets(targets);
        }
        own.origins = std::mem::take(&mut own.origins).into_iter().map(shift_origin).collect();
        let inherited = ty.inherited_fields_mut();
        if let Some(old) = inherited.take() {
            // All remaining originals are still live, so none can reuse a map
            // identity already translated and dropped during this pass.
            let shifted = translated.entry(Arc::as_ptr(&old)).or_insert_with(|| {
                let targets = old
                    .targets
                    .iter()
                    .map(|(&field, targets)| (field, shift_targets(targets)))
                    .collect();
                let origins = match Arc::try_unwrap(old) {
                    Ok(fields) => fields.origins.into_iter().map(shift_origin).collect(),
                    Err(shared) => shared
                        .origins
                        .iter()
                        .map(|(&key, origins)| shift_origin((key, origins.clone())))
                        .collect(),
                };
                Arc::new(SketchFields { targets, origins })
            });
            *inherited = Some(Arc::clone(shifted));
        }
    }
}

fn remap_signature(s: &Signature, map: impl Fn(Node) -> Node) -> Signature {
    Signature {
        inputs: s.inputs.iter().map(|(&r, &v)| (r, map(v))).collect(),
        outputs: s.outputs.iter().map(|(&r, &v)| (r, map(v))).collect(),
        params: s.params.iter().copied().map(&map).collect(),
        returns: s.returns.iter().copied().map(&map).collect(),
    }
}

fn reserve_nodes(g: &mut Graph, count: usize, limit: usize) -> Result<usize, AnalysisError> {
    let offset = g.count;
    g.count = offset.checked_add(count).filter(|&n| n <= limit).ok_or(AnalysisBudget::TypeConstraintNode)?;
    Ok(offset)
}

fn append(g: &mut Graph, source: &Graph, limit: usize) -> Result<usize, AnalysisError> {
    let offset = reserve_nodes(g, source.count, limit)?;
    let v = |n| rebase(n, offset);
    g.subtypes
        .extend(source.subtypes.iter().map(|&(a, b)| (v(a), v(b))));
    g.fields
        .extend(source.fields.iter().map(|&(a, f, b)| (v(a), f, v(b))));
    g.requires
        .extend(source.requires.iter().map(|&(a, t)| (v(a), t)));
    g.produces
        .extend(source.produces.iter().map(|&(a, t)| (v(a), t)));
    g.tag_origins.extend(
        source
            .tag_origins
            .iter()
            .map(|(&(n, c), w)| ((v(n), c), w.clone())),
    );
    g.field_origins.extend(
        source
            .field_origins
            .iter()
            .map(|(&(a, f, b), w)| ((v(a), f, v(b)), w.clone())),
    );
    g.extensions
        .extend(source.extensions.iter().map(|&(a, b, t)| (v(a), v(b), t)));
    g.affines.extend(source.affines.iter().map(|a| Affine {
        base: v(a.base),
        result: v(a.result),
        ..*a
    }));
    merge_transfers(&mut g.transfer_sites, &source.transfer_sites);
    Ok(offset)
}

fn merge_transfers(target: &mut crate::model::TransferSites, source: &crate::model::TransferSites) {
    for (&origin, uses) in source {
        target.entry(origin).or_default().extend(uses.iter().cloned());
    }
}

/// Return summaries of the callees analyzed or imported so far, checked
/// against the link bit each call site establishes.
struct KnownReturns<'a> {
    values: &'a BTreeMap<Address, Arc<crate::value::ReturnValues>>,
    tokens: &'a crate::extract::CallTokens,
    receipt_bounds: Option<&'a BTreeMap<Address, Arc<crate::value::ReturnValues>>>,
}

impl crate::value::Returns for KnownReturns<'_> {
    fn at(&self, term: &Term) -> Option<&crate::value::ReturnValues> {
        self.values.get(&destination(term)?).filter(|values| values.applies(self.tokens.bit(term))).map(Arc::as_ref)
    }

    fn guarded_at(&self, term: &Term) -> Option<&crate::value::ReturnValues> {
        self.receipt_bounds?.get(&destination(term)?)
            .filter(|claim| claim.applies(self.tokens.bit(term))).map(Arc::as_ref)
    }
}

/// The generic return summary a scheme exports. A guarded region's residents
/// were analyzed under an entry precondition, so they export none.
fn exported_returns(result: &Analysis, guard: Option<Guard<'_>>, addr: Address) -> Arc<crate::value::ReturnValues> {
    if guard.is_some() {
        return Arc::default();
    }
    result.return_values.get(&addr).cloned().unwrap_or_default()
}

fn connect(g: &mut Graph, site: &Signature, callee: &Signature, offset: usize) {
    // Machine calls pass registers. IR parameters/results remain separate: a Call has
    // neither explicit argument operands nor SSA result bindings.
    for (&r, &actual) in &site.inputs {
        if let Some(&formal) = callee.inputs.get(&r) {
            g.flow(actual, rebase(formal, offset));
        }
    }
    for (&r, &formal) in &callee.outputs {
        if let Some(&receiver) = site.outputs.get(&r) {
            g.flow(rebase(formal, offset), receiver);
        }
    }
}

/// An ABI interface and its projected, freshenable constraints; no SSA metadata.
/// Cloning shares the summaries.
#[derive(Clone)]
pub struct Scheme {
    interface: Interface,
    constraints: Arc<summary::Summary>,
    /// Solved generic input labels, before export compaction or reduction.
    input_fields: Arc<[(RegId, Field)]>,
    candidate: bool,
    guarded: BTreeMap<Key, Arc<summary::Summary>>,
    /// The type summary was withheld (too large even without oversized callee
    /// instances): callers keep the known interface and instantiate no constraints.
    withheld: bool,
    /// Register values proved at every return of the generic body; see
    /// [`crate::value::ReturnValues`]. Empty when its returning paths are open.
    returns: Arc<crate::value::ReturnValues>,
}

impl Scheme {
    pub fn mark_candidate(&mut self, candidate: bool) {
        self.candidate = candidate;
    }

    pub fn return_values(&self) -> &crate::value::ReturnValues {
        &self.returns
    }

    /// A scheme for a function of another image, from what its index exports:
    /// the register interface and return values, with its type constraints
    /// withheld (callers instantiate none).
    pub(crate) fn linked(interface: Interface, returns: crate::value::ReturnValues) -> Self {
        Self::without_types(interface, Arc::new(returns))
    }

    fn without_types(interface: Interface, returns: Arc<crate::value::ReturnValues>) -> Self {
        Self { interface, constraints: Arc::default(), input_fields: Arc::default(), candidate: false,
            guarded: BTreeMap::new(), withheld: true, returns }
    }

    pub(crate) fn interface(&self) -> &Interface {
        &self.interface
    }

    pub(crate) fn preserves(&self, bit: Option<bool>, reg: ir_core::ast::RegId) -> bool {
        self.interface.preserves(bit, reg)
    }

    pub fn withheld(&self) -> bool {
        self.withheld
    }

    pub fn variant_keys(&self) -> impl Iterator<Item = Key> + '_ {
        self.guarded.keys().copied()
    }

    pub(crate) fn has_input_field(&self, field: (RegId, Field)) -> bool {
        self.input_fields.binary_search(&field).is_ok()
    }

    /// Type constraint nodes its installed variants hold.
    pub fn variant_nodes(&self) -> usize {
        self.guarded.values().map(|variant| variant.graph.count).sum()
    }

    pub fn guard<'a>(&'a self, key: Key, canonical_blocks: &'a [BlockId], private_stack_values: bool) -> Guard<'a> {
        Guard { key, canonical_blocks, canonical_insts: None, interface: &self.interface, private_stack_values }
    }

    pub fn install(&mut self, key: Key, variant: Scheme) -> usize {
        let nodes = variant.constraints.graph.count;
        self.guarded.insert(key, variant.constraints);
        nodes
    }

    /// Drop one installed variant; later sites with this key use the generic scheme.
    pub fn evict(&mut self, key: Key) -> usize {
        self.guarded.remove(&key).map_or(0, |variant| variant.graph.count)
    }

    fn select<'a>(&'a self, values: &crate::value::ValueAnalysis, block: BlockId) -> Option<(Key, &'a summary::Summary)> {
        let key = Key::select(&self.guarded, values, block)?;
        Some((key, &*self.guarded[&key]))
    }

    pub fn applies(&self, values: &crate::value::ValueAnalysis, block: BlockId) -> bool {
        self.select(values, block).is_some()
    }
}

#[derive(Clone, Copy)]
pub struct Guard<'a> {
    key: Key,
    canonical_blocks: &'a [BlockId],
    canonical_insts: Option<&'a [Vec<usize>]>,
    interface: &'a Interface,
    private_stack_values: bool,
}

impl<'a> Guard<'a> {
    pub(crate) fn with_canonical_insts(mut self, indices: Option<&'a [Vec<usize>]>) -> Self {
        self.canonical_insts = indices;
        self
    }
}

#[derive(Default)]
pub struct PhaseTimes {
    pub abstract_analysis: Duration,
    pub retypd: Duration,
}

#[derive(Default)]
pub struct SolveAttempts {
    pub exact_regions: usize,
    pub widened_retries: usize,
    pub omission_recoveries: usize,
    pub inherited_widening_without_retry: usize,
}

#[derive(Default)]
pub struct AnalysisTimes {
    /// Nested subsets of shared Retypd time, not additional wall-clock stages.
    pub kernel_solve: Duration,
    pub attempts: SolveAttempts,
    pub phases: KernelPhases,
    pub scheme_projection: Duration,
    pub shared: PhaseTimes,
    pub functions: BTreeMap<Address, PhaseTimes>,
    /// Functions whose summary exceeded [`MAX_SUMMARY_NODES`] or a projection
    /// budget: re-derived without oversized callee instances, or withheld when even
    /// that stayed too large.
    pub reduced_summaries: Vec<Address>,
    pub withheld_summaries: Vec<Address>,
    /// Functions typed with omitted or reduced callee constraints, including
    /// omissions inherited from their imports.
    pub partial_regions: Vec<Address>,
    /// Functions typed with shifting cycles widened here or in an import.
    pub widened_regions: Vec<Address>,
}

/// A callee summary larger than this many nodes is re-derived from its region
/// without the region's oversized callee instances ([`reduced_summary`]). The
/// function's own types always come from the full region.
pub const MAX_SUMMARY_NODES: usize = 16_000;

/// One callee summary instantiated in a region: its node range, and whether that
/// summary was itself reduced.
#[derive(Clone, Copy)]
struct Instance {
    start: usize,
    nodes: usize,
    reduced: bool,
    proved_receipt: bool,
}

/// Positions in the region's instance list of omitted callee instances, ascending.
type Omitted = Vec<usize>;

/// Progressively omit reduced summaries, then large instances (above a quarter,
/// then a sixteenth of `max`). Last, try the local constraints alone: many
/// individually small instances can exhaust the region's closure budget together.
/// Dropping an instance removes the callee's type constraints from its call site;
/// the call boundary stays the callee's known register interface (an effect fact,
/// not a type constraint). Each graph thus keeps only constraints of the full
/// region and is less precise than it.
fn omission_levels<'r>(
    region: &'r Graph,
    instances: &'r [Instance],
    max: usize,
    already_omitted: &'r [usize],
) -> impl Iterator<Item = (Graph, Omitted)> + 'r {
    let mut previous = Vec::new();
    [usize::MAX, max / 4, max / 16, 0].into_iter().filter_map(move |above| {
        let omitted: Omitted = (0..instances.len())
            .filter(|&k| instances[k].reduced || instances[k].nodes > above).collect();
        if omitted.is_empty() || omitted == previous || omitted.iter().all(|i| already_omitted.binary_search(i).is_ok()) {
            return None;
        }
        let ranges: Vec<_> = omitted.iter().map(|&k| (instances[k].start, instances[k].start + instances[k].nodes)).collect();
        let graph = without(region, &ranges);
        previous.clone_from(&omitted);
        Some((graph, omitted))
    })
}

/// The fallback for one oversized summary: the first omission level whose summary
/// projects within its budgets and fits `max` (in production
/// [`MAX_SUMMARY_NODES`]), or `None` to withhold it.
fn reduced_summary(
    region: &Graph,
    instances: &[Instance],
    interface: &Signature,
    width: impl Fn(Node) -> Option<Width>,
    limit: usize,
    max: usize,
    already_omitted: &[usize],
) -> Result<Option<summary::Summary>, AnalysisError> {
    for (graph, _) in omission_levels(region, instances, max, already_omitted) {
        let Some(solved) = field_budget_retry(solve::saturate(&graph))? else { continue; };
        let mut summary = match summary::project(&graph, &solved, interface, &width, limit) {
            Ok(summary) => summary,
            Err(error) if is_summary_budget(&error) => continue,
            Err(error) => return Err(error),
        };
        if summary.graph.count <= max {
            summary.reduced = true;
            return Ok(Some(summary));
        }
    }
    Ok(None)
}

fn is_field_budget(error: &AnalysisError) -> bool {
    matches!(error, AnalysisError::Budget(budget) if budget.is_field_budget())
}

fn is_summary_budget(error: &AnalysisError) -> bool {
    matches!(error, AnalysisError::Budget(budget) if budget.is_summary_budget())
}

/// Whether only the region's type constraints exhausted a budget. A caller
/// may retry without solving types, but must not suppress other analysis errors.
pub fn region_type_budget(error: &AnalysisError) -> bool {
    matches!(error, AnalysisError::Budget(budget) if budget.is_region_type_budget())
}

fn field_budget_retry<T>(result: Result<T, AnalysisError>) -> Result<Option<T>, AnalysisError> {
    match result {
        Ok(solved) => Ok(Some(solved)),
        Err(error) if is_field_budget(&error) => Ok(None),
        Err(error) => Err(error),
    }
}

type ReducedRegion = (Graph, solve::Saturation<'static>, Omitted);

/// The first omission level whose region solves within the budgets, after the full
/// region exhausted one, with its omitted instances. The members are then
/// typed without those callees' type constraints.
fn reduced_region(
    region: &Graph,
    instances: &[Instance],
    max: usize,
) -> Result<Option<ReducedRegion>, AnalysisError> {
    for (graph, omitted) in omission_levels(region, instances, max, &[]) {
        if let Some(solved) = field_budget_retry(solve::saturate(&graph).map(solve::Saturation::into_owned))? {
            return Ok(Some((graph, solved, omitted)));
        }
    }
    Ok(None)
}

/// Keep scalar, register, and value facts when even local field constraints
/// cannot be closed. Node IDs stay unchanged for signatures and IR witnesses.
fn omit_fields(graph: &mut Graph, error: AnalysisError, allowed: bool) -> Result<solve::Saturation<'static>, AnalysisError> {
    if !allowed || !is_field_budget(&error) { return Err(error); }
    graph.fields.clear();
    graph.field_origins.clear();
    Ok(solve::saturate(graph)?.into_owned())
}

/// The region with every node of the `omitted` ranges isolated: their relations
/// are dropped and ids are kept, so the remaining nodes need no renumbering.
fn without(g: &Graph, omitted: &[(usize, usize)]) -> Graph {
    let mut gone = vec![false; g.count];
    for &(start, end) in omitted {
        gone[start..end].fill(true);
    }
    let keep = |n: Node| !gone[n.0];
    Graph {
        count: g.count,
        subtypes: g.subtypes.iter().copied().filter(|&(a, b)| keep(a) && keep(b)).collect(),
        fields: g.fields.iter().copied().filter(|&(a, _, b)| keep(a) && keep(b)).collect(),
        affines: g.affines.iter().copied().filter(|a| keep(a.base) && keep(a.result)).collect(),
        requires: g.requires.iter().copied().filter(|&(n, _)| keep(n)).collect(),
        produces: g.produces.iter().copied().filter(|&(n, _)| keep(n)).collect(),
        tag_origins: g.tag_origins.iter().filter(|((n, _), _)| keep(*n)).map(|(&k, w)| (k, w.clone())).collect(),
        transfer_sites: g.transfer_sites.clone(),
        field_origins: g.field_origins.iter().filter(|((a, _, b), _)| keep(*a) && keep(*b))
            .map(|(&k, w)| (k, w.clone())).collect(),
        extensions: g.extensions.iter().copied().filter(|&(a, b, _)| keep(a) && keep(b)).collect(),
    }
}

#[derive(Default)]
struct Context<'a> {
    imports: Option<&'a BTreeMap<Address, Scheme>>,
    bound: Option<&'a BoundSummaries>,
    exports: Option<(&'a BTreeSet<Address>, &'a mut BTreeMap<Address, Scheme>)>,
    times: Option<&'a mut AnalysisTimes>,
    guard: Option<Guard<'a>>,
    counts: Option<&'a mut Counts>,
    /// Values that are code pointers to known entries (tags their literals).
    code: Option<&'a crate::extract::CodeFacts<'a>>,
    /// Generic index regions degrade instead of failing on oversized callee
    /// summaries (see [`MAX_SUMMARY_NODES`]) and record it in [`AnalysisTimes`].
    /// Elsewhere, and in guarded variants, a budget error stays an error.
    fallbacks: bool,
    /// Live reports can still show the L1 and effects if a local field closure
    /// exceeds budget. Index regions must not export such a scalar-only graph.
    omit_local_fields: bool,
    /// See [`Region::footprint_only`].
    footprint_only: bool,
}

/// Borrow either legacy inputs or the already verified, provenance-bound bodies.
#[derive(Clone, Copy)]
pub(crate) enum Bodies<'a> {
    Legacy(&'a BTreeMap<Address, Function>, &'a BTreeMap<Address, Provenance>),
    Canonical(&'a BTreeMap<Address, CanonicalBody>),
}

impl<'a> Bodies<'a> {
    pub(crate) fn iter(self) -> impl Iterator<Item = (&'a Address, &'a Function)> {
        let (legacy, canonical) = match self {
            Self::Legacy(fs, _) => (fs.iter(), Default::default()),
            Self::Canonical(bodies) => (Default::default(), bodies.iter()),
        };
        legacy.chain(canonical.map(|(addr, body)| (addr, body.function())))
    }

    pub(crate) fn get(self, addr: &Address) -> Option<&'a Function> {
        match self {
            Self::Legacy(fs, _) => fs.get(addr),
            Self::Canonical(bodies) => bodies.get(addr).map(CanonicalBody::function),
        }
    }

    fn provenance(self, addr: &Address) -> Option<&'a Provenance> {
        match self {
            Self::Legacy(_, provenance) => provenance.get(addr),
            Self::Canonical(bodies) => bodies.get(addr).map(CanonicalBody::provenance),
        }
    }
}

impl std::ops::Index<&Address> for Bodies<'_> {
    type Output = Function;

    fn index(&self, addr: &Address) -> &Function {
        self.get(addr).expect("resident function")
    }
}

/// Analyze raw functions, retaining verification and budget failures as typed errors.
pub fn analyze_with_error(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, Provenance>,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<Analysis, AnalysisError> {
    analyze_impl(Bodies::Legacy(fs, provenance), abi, limit, frame_contract, image, Context::default())
}

pub(super) fn analyze_canonical(
    bodies: &BTreeMap<Address, CanonicalBody>,
    abi: &Abi<'_>,
    limit: usize,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<Analysis, AnalysisError> {
    analyze_impl(Bodies::Canonical(bodies), abi, limit, frame_contract, image, Context::default())
}

pub(super) fn analyze_for_report(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    frame: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
    bound: Option<&BoundSummaries>,
) -> Result<(Analysis, AnalysisTimes), AnalysisError> {
    let mut times = AnalysisTimes::default();
    let context = Context { bound, times: Some(&mut times), fallbacks: true, omit_local_fields: true, ..Context::default() };
    let analysis = analyze_impl(Bodies::Legacy(fs, provenance), abi, limit, frame, image, context)?;
    Ok((analysis, times))
}

pub fn analyze_stateful(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
    bound: &BoundSummaries,
) -> Result<Analysis, AnalysisError> {
    let context = Context { bound: Some(bound), ..Context::default() };
    analyze_impl(Bodies::Legacy(fs, provenance), abi, limit, frame_contract, image, context)
}

fn stateful_scheme(
    target: Address,
    bound: &BoundSummary,
    abi: &Abi<'_>,
    limit: usize,
) -> Result<summary::Summary, AnalysisError> {
    let contract = &bound.record.contract;
    let spec = &bound.spec;
    let ranges = crate::value::analyze_verified_with_image(spec, None).map_err(AnalysisError::Internal)?;
    let (_, indexed, _) = crate::stride::recover_verified(spec, &ranges, abi, None);
    let context = crate::extract::ExtractContext {
        indexed,
        ranges: &ranges,
        immutable_literals: &BTreeMap::new(),
        call_tokens: &crate::extract::CallTokens::default(),
        stateful: None,
        canonical_blocks: None,
        canonical_insts: None,
        code: None,
    };
    let known = BTreeMap::from([(target, Interface::default())]);
    let mut local = extract(target, spec, abi, &known, &frame::Frame::default(), context, None);
    if local.graph.count > limit {
        return Err(AnalysisBudget::StatefulSpecNode.into());
    }
    // The specification's SSA sites are not evidence of guest instruction sites.
    for evidence in local.graph.tag_origins.values_mut().chain(local.graph.field_origins.values_mut()) {
        *evidence = Default::default();
    }
    let interface = Signature {
        inputs: contract.parameters.iter().zip(local.signature.params)
            .map(|(binding, node)| (ir_core::ast::RegId(binding.register), node)).collect(),
        outputs: contract.results.iter().zip(local.signature.returns)
            .map(|(binding, node)| (ir_core::ast::RegId(binding.register), node)).collect(),
        ..Signature::default()
    };
    let solved = solve::saturate(&local.graph)?;
    summary::project(&local.graph, &solved, &interface, |n| local.widths.get(&n).copied(), limit)
}

pub struct Region<'a> {
    pub imports: &'a BTreeMap<Address, Scheme>,
    pub wanted: &'a BTreeSet<Address>,
    pub exports: &'a mut BTreeMap<Address, Scheme>,
    pub times: &'a mut AnalysisTimes,
    pub frame_contract: frame::FrameContract,
    pub guard: Option<Guard<'a>>,
    pub counts: &'a mut Counts,
    /// Values that are code pointers to known entries: their immutable literals get
    /// the `CodePointer` tag. `None` tags no literal.
    pub code: Option<&'a crate::extract::CodeFacts<'a>>,
    /// Extract only what effects read (value ranges, frames, call interfaces,
    /// indexed accesses). Do not solve or instantiate type constraints. An
    /// unguarded region can still export its interface and return facts.
    pub footprint_only: bool,
}

pub fn analyze_region(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    image: Option<&ReadOnlyImage<'_>>,
    region: Region<'_>,
) -> Result<Analysis, AnalysisError> {
    let context = Context {
        imports: Some(region.imports),
        exports: Some((region.wanted, region.exports)),
        bound: None,
        times: Some(region.times),
        guard: region.guard,
        counts: Some(region.counts),
        code: region.code,
        fallbacks: region.guard.is_none(),
        omit_local_fields: false,
        footprint_only: region.footprint_only,
    };
    analyze_impl(Bodies::Legacy(fs, provenance), abi, limit, region.frame_contract, image, context)
}

fn supplement_return(frame: &mut frame::Frame, id: BlockId, ret: frame::MachineReturn) {
    if let std::collections::btree_map::Entry::Vacant(entry) = frame.machine_returns.entry(id) {
        entry.insert(ret);
        frame.return_rejections.remove(&id);
        frame.return_causes.remove(&id);
        frame.tail_ready.remove(&id);
        if frame.fixed_returns.remove(&id).is_none() {
            // The common exit displacement did not include this exit.
            frame.exit_sp = None;
        }
        // The original preservation intersection and bookkeeping were
        // computed before this exit was known to be unconditional.
        frame.fixed_preserved.clear();
        frame.preserved_registers.clear();
        frame.save_reads.clear();
        frame.restore_writes.clear();
    }
}

fn analyze_impl(
    fs: Bodies<'_>,
    abi: &Abi<'_>,
    limit: usize,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
    Context { imports, bound, mut exports, mut times, guard, mut counts, code, fallbacks, omit_local_fields, footprint_only }: Context<'_>,
) -> Result<Analysis, AnalysisError> {
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    if let Bodies::Legacy(functions, _) = fs {
        for f in functions.values() {
            VerifiedFunction::verify(f).map_err(AnalysisError::Verification)?;
        }
    }
    let mut stateful = match bound {
        Some(bound) => state::prepare(fs, abi, frame_contract, bound),
        None => state::Sites::new(),
    };
    let mut stateful_schemes = BTreeMap::new();
    let addresses: Vec<_> = fs.iter().map(|(&addr, _)| addr).collect();
    let index: BTreeMap<_, _> = addresses.iter().copied().zip(0..).collect();
    let edges: Vec<Vec<_>> = fs
        .iter()
        .map(|(_, f)| {
            f.blocks
                .iter()
                .filter_map(|b| index.get(&destination(&b.term)?).copied())
                .collect()
        })
        .collect();
    let components = components::callee_first(&edges);
    drop(graph_timer);
    let frames = fs.iter().map(|(&addr, f)| {
        let _timer = Timer::new(times.as_mut().map(|t| {
            &mut t.functions.entry(addr).or_default().abstract_analysis
        }));
        let mut frame = frame::recover_verified(f, abi, frame_contract, Some(addr.context))?;
        // Supplement control flow before deriving interfaces and returns.
        // Never import a borrower's isolation or slot facts into this frame.
        if let Some(exits) = code.and_then(|c| c.bounded_returns?.get(&addr)) {
            for (i,b) in f.blocks.iter().enumerate() {
                let id = BlockId(i as u32);
                if matches!(b.term,Term::IndirectJump { .. })
                    && let Some(&verdict) = exits.get(&guard.map_or(id, |g| g.canonical_blocks[i]))
                {
                    match verdict {
                        Ok(ret) => supplement_return(&mut frame, id, ret),
                        Err(reason) => {
                            if let Some(failure) = frame.return_rejections.get_mut(&id)
                                && matches!(*failure, "argument_conflict" | "call_argument_above_spill") {
                                *failure = reason;
                            }
                        }
                    }
                }
            }
        }
        Ok((addr, frame))
    }).collect::<Result<BTreeMap<_, _>, String>>().map_err(AnalysisError::Internal)?;
    if guard.is_some() {
        // A missing dispatch arm remains missing even if the transfer's target
        // became a singleton. Only canonical local edges and proved returns count.
        for (&addr, f) in fs.iter() {
            for (i, block) in f.blocks.iter().enumerate() {
                if (matches!(block.term, Term::IndirectJump { .. })
                    && !frames[&addr].machine_returns.contains_key(&BlockId(i as u32)))
                    || matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                    || matches!(block.term, Term::Call { .. }) && destination(&block.term).is_none()
                    || block.insts.iter().any(|i| matches!(i.op, Op::Trap(TrapReason::Unimplemented)))
                {
                    return Err(AnalysisError::Internal("guarded path reaches an unresolved transfer or instruction".into()));
                }
            }
        }
    }
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    let targets: BTreeSet<_> = fs.iter().flat_map(|(_, f)| f.blocks.iter())
        .filter_map(|b| destination(&b.term))
        .collect();
    // Return values are unconditional callee facts, usable under a guard too.
    let imported_returns: BTreeMap<_, _> = targets.iter()
        .filter_map(|a| Some((*a, Arc::clone(&imports?.get(a).filter(|scheme| !scheme.returns.is_empty())?.returns))))
        .collect();
    let imported_interfaces = if let Some(imports) = imports {
        targets.into_iter().filter_map(|a| Some((a, imports.get(&a)?.interface.clone()))).collect()
    } else {
        BTreeMap::new()
    };
    let dead = |addr, block: BlockId| code.is_some_and(|code| {
        let canonical = guard.map_or(block, |g| g.canonical_blocks[block.0 as usize]);
        (code.dead)(addr, canonical)
    });
    let tokens: BTreeMap<_, _> = fs.iter().map(|(&addr, f)| (addr, crate::extract::CallTokens::collect(f, abi))).collect();
    let mut known = interfaces(
        fs,
        &frames,
        abi,
        &tokens,
        components
            .iter()
            .map(|members| members.iter().map(|&i| addresses[i])),
        imported_interfaces,
        &stateful,
        dead,
        |addr| code.is_some_and(|facts| (facts.declared_body)(addr)),
    );
    if let Some(g) = guard {
        // A guarded arm may preserve a register written by another arm.
        // Keep the generic ports and model such pass-throughs explicitly.
        known.insert(addresses[0], g.interface.clone());
    }
    let mut component = vec![0; addresses.len()];
    for (id, members) in components.iter().enumerate() {
        for &i in members {
            component[i] = id;
        }
    }
    let mut uses = vec![0; addresses.len()];
    for (i, callees) in edges.iter().enumerate() {
        for &j in callees {
            if component[i] != component[j] {
                uses[j] += 1;
            }
        }
    }
    let mut summaries: Vec<Option<summary::Summary>> = (0..addresses.len()).map(|_| None).collect();
    // Callers instantiate no type constraints for a withheld summary; their call
    // boundary stays the callee's known interface.
    let mut withheld = vec![false; addresses.len()];
    let mut result = Analysis {
        return_stack_deltas: known.iter().filter_map(|(&entry, interface)| {
            (!interface.unmodeled && !interface.opaque).then_some((entry, interface.sp_exit?))
        }).collect(),
        signed_pointer_word: match abi.pointer_displacement {
            arch_common::PointerDisplacement::SignExtended(word) if word != abi.pointer_width => Some((word, abi.pointer_width)),
            arch_common::PointerDisplacement::Native | arch_common::PointerDisplacement::SignExtended(_) => None,
        },
        types: Vec::new(),
        values: BTreeMap::new(),
        widths: BTreeMap::new(),
        facts: BTreeMap::new(),
        signatures: BTreeMap::new(),
        closed_writes: BTreeMap::new(),
        returning_preserved: BTreeMap::new(),
        fixed_writes: BTreeMap::new(),
        frames,
        scoped_nodes: BTreeMap::new(),
        calls: BTreeMap::new(),
        constant_accesses: BTreeMap::new(),
        immutable_literals: BTreeMap::new(),
        ranges: BTreeMap::new(),
        inductions: BTreeMap::new(),
        receipt_types: BTreeSet::new(),
        strided: BTreeMap::new(),
        declared_noreturn: known.iter().filter(|(_, interface)| interface.declared_noreturn).map(|(&a, _)| a).collect(),
        strided_arguments: BTreeMap::new(),
        return_values: imported_returns,
        unmodeled: BTreeSet::new(),
        unmodeled_calls: BTreeSet::new(),
        constraints: Graph::default(),
    };
    for &a in &result.declared_noreturn {
        result.return_values.insert(a, Arc::new(crate::value::ReturnValues::from_parts(None, Vec::new(), Vec::new(), true)));
    }
    let mut local_offsets = vec![0; addresses.len()];
    let mut local_positions = vec![0; addresses.len()];
    drop(graph_timer);
    // Exported schemes are requested only for graph edges crossing this resident region.
    let wanted = exports.as_ref().map(|(wanted, _)| *wanted);
    for (id, members) in components.into_iter().enumerate() {
        let mut region = Graph::default();
        let mut instances = Vec::new();
        // Selected variants, committed to `counts` once their instance is kept:
        // (instance position, caller, call block, callee, key).
        let mut selections = Vec::new();
        // With fallbacks, a callee instance over the node budget is skipped: its call
        // keeps the callee's interface but no type constraints. A guarded variant
        // fails instead, so its callers keep the complete generic summary.
        let mut skipped = false;
        let mut imported_widened = false;
        let mut locals = Vec::with_capacity(members.len());
        // Induction on finite normal returns. During iteration only, a local
        // edge starts at bottom (no completed calls of smaller depth). Larger
        // depths join monotonically, then widen. Never export a provisional
        // no-return or remainder proof; the ordinary pass below rechecks all
        // exits using only the stabilized numeric postconditions.
        if guard.is_none() && (members.len() > 1 || edges[members[0]].contains(&members[0])) {
            use crate::value::{self, ReturnValues};
            let modes: BTreeMap<_,_> = members.iter().filter_map(|&i| {
                let a = addresses[i];
                let interface = &known[&a];
                if interface.unmodeled || interface.declared_noreturn { return None; }
                let mode = interface.fixed_writes.as_ref().map(|(bit,_)| *bit);
                (!interface.opaque || mode.is_some()).then_some((a,mode))
            }).collect();
            for (&addr,&mode) in &modes {
                result.return_values.insert(addr,Arc::new(ReturnValues::from_parts(mode,Vec::new(),Vec::new(),true)));
            }
            for round in 0..8 {
                let mut changed = false;
                for (&addr,&mode) in &modes {
                    let old = &result.return_values[&addr];
                    if old.is_empty() { continue; } // absorbing Top
                    let f = &fs[&addr];
                    let frame = &result.frames[&addr];
                    let preserves = |term: &Term, reg| destination(term).and_then(|a| known.get(&a))
                        .is_some_and(|callee| callee.preserves(tokens[&addr].bit(term), reg));
                    let returns = KnownReturns { values:&result.return_values,tokens:&tokens[&addr],receipt_bounds:None };
                    let calls = value::CallFacts { preserves:Some(&preserves),returns:Some(&returns) };
                    let next = value::analyze_frame_registers(f,image,abi,None,frame,calls,value::SpillFacts::Origins)
                        .map(|ranges| value::return_values(f,&ranges,frame,abi,mode,value::RemainderBasis {
                            trust:value::RemainderTrust::DerivedFromBody,
                            evidence:value::RemainderEvidence::AbstractInterpretation,
                            transport:value::RemainderTransport::Local,depends_on_declarations:false,
                        },|block| dead(addr,block))).unwrap_or_default();
                    if next.never() { continue; }
                    let values = next.iter().filter_map(|(reg,v)| {
                        if old.never() { return Some((reg,v)); }
                        let prior = old.get(reg).filter(|p| p.width() == v.width())?;
                        let joined = prior.join(v);
                        Some((reg,if round >= 2 { prior.widen(joined) } else { joined }))
                    }).collect();
                    let joined = ReturnValues::from_parts(mode,values,Vec::new(),false);
                    if **old != joined { changed = true; result.return_values.insert(addr,Arc::new(joined)); }
                }
                if !changed { break; }
                if round == 7 { // No post-fixpoint within the work bound: widen the component to Top.
                    for addr in modes.keys() { result.return_values.remove(addr); }
                }
            }
            for addr in modes.keys() {
                if result.return_values.get(addr).is_some_and(|v| v.never() || v.is_empty()) {
                    result.return_values.remove(addr);
                }
            }
        }
        let base = result.constraints.count;
        let remaining = limit.saturating_sub(base);
        for &i in &members {
            let addr = addresses[i];
            let f = &fs[&addr];
            let frame = &result.frames[&addr];
            let value_timer = Timer::new(times.as_mut().map(|t| {
                &mut t.functions.entry(addr).or_default().abstract_analysis
            }));
            let preserves = |term: &Term, reg| destination(term).and_then(|a| known.get(&a))
                .is_some_and(|callee| callee.preserves(tokens[&addr].bit(term), reg));
            let returns = KnownReturns {
                values: &result.return_values, tokens: &tokens[&addr], receipt_bounds: code.and_then(|c| c.return_bounds),
            };
            let calls = crate::value::CallFacts { preserves: Some(&preserves), returns: Some(&returns) };
            let ranges = if let Some(g) = guard {
                let entry = Some(g.key.entry());
                if g.private_stack_values {
                    crate::value::analyze_frame_registers(f, image, abi, entry, frame, calls,
                        crate::value::SpillFacts::GuardValues)
                } else if footprint_only {
                    // An effect summary places a reloaded pointer where the generic one does.
                    crate::value::analyze_frame_registers(f, image, abi, entry, frame, calls,
                        crate::value::SpillFacts::Origins)
                } else {
                    crate::value::analyze_registers(f, image, entry, calls)
                }
            } else {
                // This is the primary canonical view, regardless of optional
                // specialization requests, builds or eviction. A range budget
                // failure must not make a register-dependent precision loss fatal.
                crate::value::analyze_frame_registers(f, image, abi, None, frame, calls,
                    crate::value::SpillFacts::Origins)
                    .or_else(|_| crate::value::analyze_verified_with_image(f, image))
            }.map_err(AnalysisError::Internal)?;
            // A guarded body's returns hold only under its entry precondition. Elsewhere
            // export only under a closed returning-path proof: it validates the
            // frame's return recognition against what the callees actually keep.
            // Members analyzed later in a recursive region may use this summary; it
            // assumed nothing about the calls that were still unknown here.
            let closed = match &known[&addr] {
                Interface { unmodeled: true, .. } => None,
                Interface { fixed_writes: Some((bit, _)), .. } => Some(Some(*bit)),
                Interface { opaque: false, .. } => Some(None),
                Interface { opaque: true, .. } => None,
            };
            if known[&addr].unmodeled {
                result.unmodeled.insert(addr);
                result.unmodeled_calls.extend(f.blocks.iter().enumerate()
                    .filter(|(_, block)| destination(&block.term).and_then(|callee| known.get(&callee)).is_some_and(|callee| callee.unmodeled))
                    .map(|(n, _)| (addr, BlockId(n as u32))));
            }
            if guard.is_none() && let Some(mode) = closed {
                let trust = if code.is_some_and(|code| (code.declared_body)(addr)) {
                    crate::value::RemainderTrust::DeclaredContract
                } else {
                    crate::value::RemainderTrust::DerivedFromBody
                };
                let basis = crate::value::RemainderBasis {
                    trust,
                    evidence: crate::value::RemainderEvidence::AbstractInterpretation,
                    transport: crate::value::RemainderTransport::Local,
                    depends_on_declarations: trust == crate::value::RemainderTrust::DeclaredContract
                        || code.is_some_and(|code| (code.depends_on_declarations)(addr)),
                };
                let exported = crate::value::return_values(f, &ranges, frame, abi, mode, basis, |block| dead(addr, block));
                if !exported.is_empty() {
                    result.return_values.insert(addr, Arc::new(exported));
                }
            }
            // A loader thunk has a direct call followed by an empty return.
            // Its callee may be opaque: forwarding one scoped bound requires
            // neither a closed clobber list nor a register-preservation claim.
            if guard.is_none() && !known[&addr].unmodeled
                && let [thunk, resume] = f.blocks.as_slice()
                && let Term::Call { continuation, .. } = &thunk.term
                && continuation.block == BlockId(1) && resume.insts.is_empty()
                && matches!(&resume.term, Term::Return(values) if values.is_empty())
                && thunk.insts.iter().all(|i| i.op.is_total_pure() || matches!(i.op, Op::ReadReg(..) | Op::ReadMem(_))
                    || matches!(i.op, Op::WriteReg(r, _) if Some(r) == abi.program_counter))
                && let Some(src) = destination(&thunk.term).and_then(|a| result.return_values.get(&a))
                && src.mode().is_none()
            {
                let claims: Vec<_> = src.remainder_claims().filter(|c| {
                    matches!(c.scoped.basis.transport, crate::value::RemainderTransport::Linked { .. })
                        && abi.program_counter.is_none_or(|pc| pc.0 != c.divisor)
                }).cloned().collect();
                if !claims.is_empty() {
                    result.return_values.insert(addr, Arc::new(crate::value::ReturnValues::from_parts(None, Vec::new(), claims, false)));
                }
            }
            let source = fs.provenance(&addr);
            let literals = literal::collect(f, &ranges, image, source, abi.literal_pool_address);
            let (ivs, mut indexed, arguments) = crate::stride::recover_verified(f, &ranges, abi, Some(&preserves));
            indexed.retain(|a| !literals.contains_key(&a.access.site));
            result.inductions.insert(addr, ivs);
            for (block, argument) in arguments {
                result.strided_arguments.entry((addr, block)).or_default().push(argument);
            }
            let context = crate::extract::ExtractContext {
                indexed,
                ranges: &ranges,
                immutable_literals: &literals,
                call_tokens: &tokens[&addr],
                stateful: stateful.get(&addr),
                canonical_blocks: guard.map(|g| g.canonical_blocks),
                canonical_insts: guard.and_then(|g| g.canonical_insts),
                code,
            };
            drop(value_timer);
            let _type_timer = Timer::new(times.as_mut().map(|t| {
                &mut t.functions.entry(addr).or_default().retypd
            }));
            let local = extract(addr, f, abi, &known, frame, context, source);
            result.immutable_literals.extend(
                literals.into_iter().map(|(site, literal)| ((addr, site), literal)),
            );
            result.ranges.insert(addr, ranges);
            let offset = if footprint_only {
                // Cell grounding uses the original node namespace and exact
                // generating flows, not solved or imported type constraints.
                let limit = if guard.is_some() { remaining } else { usize::MAX - base };
                let offset = reserve_nodes(&mut region, local.graph.count, limit)?;
                result.constraints.subtypes.extend(local.graph.subtypes.into_iter().map(|(from, to)| {
                    (rebase(from, base + offset), rebase(to, base + offset))
                }));
                result.constraints.affines.extend(local.graph.affines.into_iter().map(|affine| crate::model::Affine {
                    base: rebase(affine.base, base + offset),
                    result: rebase(affine.result, base + offset),
                    ..affine
                }));
                offset
            } else if region.count == 0 {
                if local.graph.count > remaining {
                    return Err(AnalysisBudget::TypeConstraintNode.into());
                }
                region = local.graph;
                0
            } else {
                append(&mut region, &local.graph, remaining)?
            };
            local_offsets[i] = offset;
            local_positions[i] = locals.len();
            result.widths.extend(
                local
                    .widths
                    .into_iter()
                    .map(|(n, w)| (rebase(n, base + offset), w)),
            );
            result.facts.extend(
                local
                    .facts
                    .into_iter()
                    .map(|(n, v)| (rebase(n, base + offset), v)),
            );
            result
                .strided
                .extend(local.strided.into_iter().map(|(site, mut a)| {
                    a.base = rebase(a.base, base + offset);
                    a.payload = rebase(a.payload, base + offset);
                    ((addr, site), a)
                }));
            result.scoped_nodes.extend(
                local
                    .scoped_nodes
                    .into_iter()
                    .enumerate()
                    .map(|(id, node)| ((addr, id), rebase(node, base + offset))),
            );
            result.signatures.insert(
                addr,
                remap_signature(&local.signature, |n| rebase(n, base + offset)),
            );
            for (value, node) in local.values {
                result
                    .values
                    .insert((addr, value), rebase(node, base + offset));
            }
            for (site, mut access) in local.constant_accesses {
                access.address_node = rebase(access.address_node, base + offset);
                access.payload = rebase(access.payload, base + offset);
                result.constant_accesses.insert((addr, site), access);
            }
            locals.push((local.signature, local.calls));
        }
        for (&i, (_, calls)) in members.iter().zip(&locals) {
            let addr = addresses[i];
            let _type_timer = Timer::new(times.as_mut().map(|t| {
                &mut t.functions.entry(addr).or_default().retypd
            }));
            let offset = local_offsets[i];
            for (&block, call) in calls {
                let site = remap_signature(&call.signature, |n| rebase(n, offset));
                let stateful_call = stateful.get_mut(&addr).and_then(|sites| sites.remove(&block));
                if footprint_only {
                    // The call keeps its interface; nothing is typed.
                } else if let Some(&j) = call.target.as_ref().and_then(|a| index.get(a)) {
                    if component[j] == id {
                        connect(
                            &mut region,
                            &site,
                            &locals[local_positions[j]].0,
                            local_offsets[j],
                        );
                    } else {
                        if let Some(scheme) = summaries[j].as_ref() {
                            match scheme.graph.append_to(&mut region, remaining) {
                                Ok(fresh) => {
                                    connect(&mut region, &site, &scheme.signature, fresh);
                                    result.widths.extend(scheme.widths.iter()
                                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                                    skipped |= scheme.reduced;
                                    imported_widened |= scheme.widened;
                                    instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced, proved_receipt: scheme.proved_receipt });
                                }
                                Err(AnalysisError::Budget(AnalysisBudget::TypeConstraintNode)) if fallbacks => skipped = true,
                                Err(error) => return Err(error),
                            }
                        } else if withheld[j] {
                            skipped = true;
                        } else {
                            return Err(AnalysisError::Internal("missing callee summary".into()));
                        }
                        uses[j] -= 1;
                        if uses[j] == 0 {
                            summaries[j] = None;
                        }
                    }
                } else if let Some((target, import)) = call.target.and_then(|a| Some((a, imports?.get(&a)?))) {
                    if import.withheld {
                        skipped = true;
                        if let Some(counts) = counts.as_deref_mut() {
                            counts.fallback += usize::from(import.candidate);
                        }
                    } else {
                        let specialized = import.select(&result.ranges[&addr], block)
                            .filter(|(_, s)| s.graph.count <= remaining - region.count);
                        if specialized.is_none() && let Some(counts) = counts.as_deref_mut() {
                            counts.fallback += usize::from(import.candidate);
                        }
                        let scheme = specialized.map_or(&*import.constraints, |(_, s)| s);
                        match scheme.graph.append_to(&mut region, remaining) {
                            Ok(fresh) => {
                                connect(&mut region, &site, &scheme.signature, fresh);
                                result.widths.extend(scheme.widths.iter()
                                    .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                                skipped |= scheme.reduced;
                                imported_widened |= scheme.widened;
                                if let Some((key, _)) = specialized {
                                    selections.push((instances.len(), addr, block, target, key));
                                }
                                instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced, proved_receipt: scheme.proved_receipt });
                            }
                            Err(AnalysisError::Budget(AnalysisBudget::TypeConstraintNode)) if fallbacks => skipped = true,
                            Err(error) => return Err(error),
                        }
                    }
                } else if let Some(record) = stateful_call.as_ref()
                    .filter(|record| matches!(record.disposition, StatefulDisposition::Applied))
                {
                    use std::collections::btree_map::Entry;
                    let scheme = match stateful_schemes.entry(record.callee) {
                        Entry::Occupied(entry) => entry.into_mut(),
                        Entry::Vacant(entry) => {
                            let callee = bound.and_then(|m| m.get(&record.callee))
                                .ok_or_else(|| AnalysisError::Internal("missing bound stateful spec".into()))?;
                            entry.insert(stateful_scheme(record.callee, callee, abi, limit)?)
                        }
                    };
                    let fresh = scheme.graph.append_to(&mut region, remaining)?;
                    connect(&mut region, &site, &scheme.signature, fresh);
                    result.widths.extend(scheme.widths.iter()
                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                    instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced, proved_receipt: false });
                    for (actuals, formals) in [
                        (&site.inputs, &scheme.signature.inputs),
                        (&site.outputs, &scheme.signature.outputs),
                    ] {
                        for (&reg, &formal) in formals {
                            if let Some((&actual, &width)) = actuals.get(&reg).zip(scheme.widths.get(&formal)) {
                                result.widths.entry(rebase(actual, base)).or_insert(width);
                            }
                        }
                    }
                }
                result.calls.insert(
                    (addr, block),
                    CallInfo {
                        target: call.target,
                        signature: remap_signature(&site, |n| rebase(n, base)),
                        stateful: stateful_call,
                        return_token_bit: call.return_token_bit,
                        return_stack_delta: call.target.and_then(|target| known.get(&target))
                            .filter(|callee| !callee.unmodeled && (!callee.opaque
                                || callee.fixed_writes.as_ref().is_some_and(|(bit, _)| call.return_token_bit == Some(*bit))))
                            .and_then(|callee| callee.sp_exit),
                    },
                );
            }
        }
        if footprint_only {
            result.constraints.count = base + region.count;
            if let Some((wanted, out)) = &mut exports {
                for &i in &members {
                    let addr = addresses[i];
                    if wanted.contains(&addr) {
                        out.insert(addr, Scheme::without_types(known[&addr].clone(), exported_returns(&result, guard, addr)));
                    }
                }
            }
            continue;
        }
        if guard.is_some() && let Some(counts) = counts.as_deref_mut() {
            counts.solver_nodes += region.count;
        }
        let (outer, mut kernel, mut phases, mut projection, mut lists, mut attempts) = match times.as_deref_mut() {
            Some(t) => (
                Some(&mut t.shared.retypd), Some(&mut t.kernel_solve), Some(&mut t.phases), Some(&mut t.scheme_projection),
                // Optional guarded analysis must not change the generic region's
                // diagnostics. Its exported constraints still record their loss.
                guard.is_none().then_some((&mut t.reduced_summaries, &mut t.withheld_summaries,
                    &mut t.partial_regions, &mut t.widened_regions)),
                Some(&mut t.attempts),
            ),
            None => (None, None, None, None, None, None),
        };
        let _type_timer = Timer::new(outer);
        let wanted = |i: usize| wanted.is_some_and(|wanted| wanted.contains(&addresses[i]));
        // A budget error retries without oversized callee instances: the members are
        // then typed, and summarized, as if those callees had no summary. An affine
        // projection budget first retries with shifting cycles widened, keeping every
        // instance but no offset reached only through repeated shifts in a cycle with
        // several affine sources.
        let mut partial = skipped;
        let mut widened = imported_widened;
        let mut reduced_graph = None;
        let mut omitted = Vec::new();
        if let Some(stats) = attempts.as_deref_mut() { stats.exact_regions += 1; }
        let first = { let _kernel = Timer::new(kernel.as_deref_mut()); solve::saturate_profiled(&region, phases.as_deref_mut()) };
        let solved = match first {
            Ok(solved) => {
                if imported_widened && let Some(stats) = attempts.as_deref_mut() { stats.inherited_widening_without_retry += 1; }
                solved
            }
            Err(AnalysisError::Budget(budget)) if fallbacks && budget.is_field_budget() => {
                let retry = if budget.is_affine_projection_budget() {
                    if let Some(stats) = attempts.as_deref_mut() { stats.widened_retries += 1; }
                    let _kernel = Timer::new(kernel);
                    field_budget_retry(solve::saturate_widened_profiled(&region, phases))?
                } else {
                    None
                };
                match retry {
                    Some(solved) => {
                        widened = true;
                        solved
                    }
                    None => {
                        if let Some((graph, solved, dropped)) = reduced_region(&region, &instances, MAX_SUMMARY_NODES)? {
                            if let Some(stats) = attempts.as_mut() { stats.omission_recoveries += 1; }
                            reduced_graph = Some(graph);
                            omitted = dropped;
                            partial = true;
                            solved
                        } else {
                            let solved = omit_fields(&mut region, budget.into(), omit_local_fields)?;
                            partial = true;
                            solved
                        }
                    }
                }
            }
            Err(error) => return Err(error),
        };
        // Only variants whose instances the members' types use count as used.
        if let Some(counts) = counts.as_deref_mut() {
            for (position, addr, block, target, key) in selections {
                if omitted.binary_search(&position).is_ok() {
                    continue;
                }
                counts.used += 1;
                counts.uses.push((target, key));
                if guard.is_none() {
                    let source = fs.provenance(&addr)
                        .and_then(|p| p.get(&ir_core::provenance::Site::Term(block)))
                        .and_then(|b| b.last()).map(|i| i.address);
                    counts.witness(addr, target, source, key);
                }
            }
        }
        let proved_receipt = members.iter().any(|&i| result.ranges[&addresses[i]].remainder_uses().iter()
            .any(|site| site.claim.scoped.basis.trust == crate::value::RemainderTrust::ProvedReceipt))
            || instances.iter().enumerate().any(|(i, instance)| instance.proved_receipt && omitted.binary_search(&i).is_err());
        if proved_receipt {
            result.receipt_types.extend(members.iter().map(|&i| addresses[i]));
        }
        let graph = reduced_graph.as_ref().unwrap_or(&region);
        if let Some((_, _, partials, widenings)) = lists.as_mut() {
            for (flag, list) in [(partial, partials), (widened, widenings)] {
                if flag {
                    list.extend(members.iter().map(|&i| addresses[i]));
                }
            }
        }
        for (&i, (signature, _)) in members.iter().zip(&locals) {
            if uses[i] == 0 && !wanted(i) {
                continue;
            }
            let interface = remap_signature(signature, |n| rebase(n, local_offsets[i]));
            let width = |n| result.widths.get(&rebase(n, base)).copied();
            let _projection=Timer::new(projection.as_deref_mut());
            let full = summary::project(graph, &solved, &interface, width, limit);
            let projected = match full {
                Ok(mut projected) if !fallbacks || projected.graph.count <= MAX_SUMMARY_NODES => {
                    projected.reduced |= partial;
                    projected.widened |= widened;
                    projected.proved_receipt = proved_receipt;
                    Some(projected)
                }
                Err(error) if !fallbacks || !is_summary_budget(&error) => return Err(error),
                // Oversized, or over a projection budget: without oversized callee instances.
                Ok(_) | Err(_) => {
                    let smaller = reduced_summary(graph, &instances, &interface, width, limit, MAX_SUMMARY_NODES, &omitted)?
                        .map(|mut summary| { summary.widened |= widened; summary.proved_receipt = proved_receipt; summary });
                    if let Some((reduced, withheld, _, _)) = lists.as_mut() {
                        if smaller.is_some() { reduced } else { withheld }.push(addresses[i]);
                    }
                    smaller
                }
            };
            match projected {
                Some(projected) if uses[i] != 0 => summaries[i] = Some(projected),
                Some(projected) => if let Some((_, out)) = &mut exports {
                    let addr = addresses[i];
                    let input_fields = if guard.is_none() && fs[&addr].blocks.iter()
                        .any(|block| block.insts.iter().any(|inst| inst.op == Op::Select))
                    {
                        interface.inputs.iter().flat_map(|(&reg, node)|
                            solved.types[node.0].fields().map(move |(&field, _)| (reg, field))
                        ).collect()
                    } else {
                        Arc::default()
                    };
                    out.insert(addresses[i], Scheme {
                        interface: known[&addresses[i]].clone(),
                        constraints: Arc::new(projected),
                        input_fields,
                        candidate: false,
                        guarded: BTreeMap::new(),
                        withheld: false,
                        returns: exported_returns(&result, guard, addresses[i]),
                    });
                },
                None => {
                    withheld[i] = true;
                    // Callers in later regions keep the callee's known interface.
                    if wanted(i) && let Some((_, out)) = &mut exports {
                        let addr = addresses[i];
                        out.insert(addr, Scheme::without_types(known[&addr].clone(), exported_returns(&result, guard, addr)));
                    }
                }
            }
        }
        let mut types = solved.types;
        let region = reduced_graph.unwrap_or(region);
        if base != 0 {
            rebase_sketches(&mut types, base);
        }
        if base == 0 {
            result.constraints = region;
        } else {
            append(&mut result.constraints, &region, limit)?;
        }
        result.types.append(&mut types);
    }
    for (addr, interface) in known {
        // These maps are proofs about returning paths; a body with an
        // unmodeled instruction has returns the model does not see.
        if interface.unmodeled {
            continue;
        }
        if !interface.opaque {
            result.closed_writes.insert(addr, interface.clobbers);
        } else if !interface.returning_preserved.is_empty() {
            result.returning_preserved.insert(addr, interface.returning_preserved);
        }
        if let Some(fixed) = interface.fixed_writes {
            result.fixed_writes.insert(addr, fixed);
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{AccessKind, Field};
    use ir_core::ast::RegId;

    #[test]
    fn a_new_loan_exit_invalidates_only_preexisting_preservation_proofs() {
        let mut frame = frame::Frame::default();
        let ret = frame::MachineReturn { scratch: None };
        frame.machine_returns.insert(BlockId(1), ret);
        frame.fixed_returns.extend([(BlockId(2), true), (BlockId(3), true)]);
        frame.fixed_preserved.insert(RegId(4));
        frame.preserved_registers.insert(RegId(13));
        supplement_return(&mut frame, BlockId(1), ret);
        assert!(frame.preserved_registers.contains(&RegId(13)));
        assert!(frame.fixed_preserved.contains(&RegId(4)));

        supplement_return(&mut frame, BlockId(2), ret);
        assert!(frame.fixed_preserved.is_empty() && frame.preserved_registers.is_empty());
        assert_eq!(frame.fixed_return_link_bit(BlockId(2)), None);
        assert_eq!(frame.fixed_return_link_bit(BlockId(3)), Some(true));
        assert_eq!(frame.machine_returns[&BlockId(2)], ret);
    }

    #[test]
    fn inspection_retains_local_nodes_after_field_closure_budget() -> Result<(), AnalysisError> {
        let mut graph = Graph::default();
        for offset in 0..2 {
            let [base, value] = std::array::from_fn(|_| graph.fresh());
            graph.field(base, Field { offset, width: Width::B32, access: AccessKind::Load, big_endian: false }, value);
        }
        let Err(error) = solve::saturate_with_work_budget(&graph, 10) else { panic!("field closure unexpectedly fit the work budget"); };
        assert_eq!(error, AnalysisBudget::FieldWork { stage: "field closure", limit: 10 }.into());
        assert_eq!(omit_fields(&mut graph, error.clone(), false).err(), Some(error.clone()));
        assert_eq!(graph.fields.len(), 2);
        let partial = omit_fields(&mut graph, error, true)?;
        assert!(graph.fields.is_empty());
        assert_eq!(partial.types.len(), 4);
        Ok(())
    }

    #[test]
    fn body_return_survives_an_undischarged_receipt() -> Result<(), Box<dyn std::error::Error>> {
        use crate::effects::{self, DelegationLimits, Effects, Transfers};
        use crate::value::*;
        let callee = Address { context: arch_gba::THUMB, pc: 8192 };
        let values = BTreeMap::from([(callee, Arc::new(ReturnValues::from_parts(
            None, vec![(RegId(0), AbsVal::constant(Width::B32, 0))], vec![], false,
        )))]);
        let receipt_bounds = BTreeMap::from([(callee, Arc::new(ReturnValues::from_parts(
            Some(true), vec![], vec![RemainderClaim { register: 0, divisor: 1, scoped: ScopedRemainder {
                bits: 32, scope: RemainderScope { exits: RemainderExit::NormalReturn, link_mode: Some(true) },
                basis: RemainderBasis { trust: RemainderTrust::ProvedReceipt, evidence: RemainderEvidence::Exact,
                    transport: RemainderTransport::Local, depends_on_declarations: false },
                obligations: RemainderObligations::EntryDivisorAtLeast { min: 4 },
            } }], false,
        )))]);
        for divisor in [0, 4] {
            let f = ir_core::text::parse(&format!("fn @caller() -> bv32 {{
                entry:
                    write_reg[14, bv32] 1:bv32
                    write_reg[1, bv32] {divisor}:bv32
                    call 1:bv32, 8192:bv32, done
                done:
                    %result: bv32 = read_reg[0, bv32]
                    ret %result
            }}"))?;
            let tokens = crate::extract::CallTokens::collect(&f, &arch_gba::AAPCS);
            let returns = KnownReturns { values: &values, tokens: &tokens, receipt_bounds: Some(&receipt_bounds) };
            let ranges = analyze_registers(&f, None, None, CallFacts { returns: Some(&returns), preserves: None })?;
            assert_eq!(ranges.register(BlockId(1), RegId(0)).and_then(AbsVal::unsigned), Some((0, 0)));
            assert_eq!(ranges.remainder_uses().len(), usize::from(divisor == 4));
        }

        let caller = Address { pc: 4096, ..callee };
        let fs = BTreeMap::from([(caller, ir_core::text::parse("fn @guarded() -> () {
            entry:
                write_reg[14, bv32] 1:bv32
                call 1:bv32, 8192:bv32, done
            done: ret
        }")?)]);
        let abi = &arch_gba::AAPCS;
        let sources = BTreeMap::new();
        let code = crate::extract::CodeFacts {
            value: &|_| false, dead: &|_, _| false, declared_body: &|_| false,
            depends_on_declarations: &|_| false, return_bounds: Some(&receipt_bounds), bounded_returns: None,
        };
        let interface = Interface::default();
        let mut scheme = Scheme::linked(interface.clone(), Default::default());
        scheme.returns = values[&callee].clone();
        let imports = BTreeMap::from([(callee, scheme)]);
        let leaf_effect = Arc::new(Effects { can_return: true, ..Default::default() });
        for divisor in [0, 4] {
            let guard = Guard {
                key: Key::constant(RegId(1), Width::B32, divisor),
                canonical_blocks: &[BlockId(0), BlockId(1)],
                canonical_insts: None,
                interface: &interface, private_stack_values: false,
            };
            let analysis = analyze_region(&fs, abi, 1000, &sources, None, Region {
                imports: &imports, wanted: &BTreeSet::new(), exports: &mut BTreeMap::new(),
                times: &mut AnalysisTimes::default(), frame_contract: frame::FrameContract::default(),
                guard: Some(guard), counts: &mut Counts::default(), code: Some(&code), footprint_only: true,
            })?;
            assert_eq!(analysis.ranges[&caller].remainder_uses().len(), usize::from(divisor == 4));
            let variant = effects::summarize_variant(&fs, &analysis, abi,
                &BTreeMap::from([(callee, leaf_effect.clone())]), None, &sources, DelegationLimits::default())?;
            assert_eq!(variant.proved_receipt, divisor == 4);

            let outer = Address { pc: 2048, ..caller };
            let bodies = BTreeMap::from([(outer, ir_core::text::parse("fn @outer() -> () {
                entry: call 1:bv32, 4096:bv32, done
                done: ret
            }")?)]);
            let analysis = analyze_region(&bodies, abi, 1000, &sources, None, Region {
                imports: &BTreeMap::new(), wanted: &BTreeSet::new(), exports: &mut BTreeMap::new(),
                times: &mut AnalysisTimes::default(), frame_contract: frame::FrameContract::default(),
                guard: None, counts: &mut Counts::default(), code: None, footprint_only: false,
            })?;
            let outer_effects = effects::summarize_region(&bodies, &analysis, abi,
                &BTreeMap::from([(caller, Arc::new(variant))]), &Transfers::default(), &sources, DelegationLimits::default())?;
            assert_eq!(outer_effects.effects[&outer].proved_receipt, divisor == 4);
        }
        Ok(())
    }

    #[test]
    fn reduced_and_widened_imports_taint_the_caller_and_its_export() -> Result<(), Box<dyn std::error::Error>> {
        let address = |pc| Address { context: arch_gba::ARM, pc };
        let (caller, callee) = (address(4096), address(8192));
        let fs = BTreeMap::from([(caller, ir_core::text::parse("fn @caller() -> () {
            entry: call 0:bv32, 8192:bv32, done
            done: ret
        }")?)]);
        let imports = BTreeMap::from([(callee, Scheme {
            interface: Interface::default(),
            constraints: Arc::new(summary::Summary { reduced: true, widened: true, ..Default::default() }),
            input_fields: Arc::default(),
            candidate: false,
            guarded: BTreeMap::new(),
            withheld: false,
            returns: Arc::default(),
        })]);
        let interface = Interface::default();
        let guarded = Guard {
            key: Key::constant(RegId(0), Width::B32, 1),
            canonical_blocks: &[BlockId(0), BlockId(1)],
            canonical_insts: None,
            interface: &interface,
            private_stack_values: false,
        };
        for guard in [None, Some(guarded)] {
            let mut exports = BTreeMap::new();
            let mut times = AnalysisTimes::default();
            analyze_region(&fs, &arch_gba::AAPCS, 1000, &BTreeMap::new(), None, Region {
                imports: &imports, wanted: &BTreeSet::from([caller]),
                exports: &mut exports, times: &mut times, frame_contract: frame::FrameContract::default(),
                guard, counts: &mut Counts::default(), code: None, footprint_only: false,
            })?;
            let diagnostics = if guard.is_some() { &[][..] } else { std::slice::from_ref(&caller) };
            assert_eq!(times.partial_regions, diagnostics);
            assert_eq!(times.widened_regions, diagnostics);
            let export = &exports[&caller].constraints;
            assert!(export.reduced && export.widened);
        }
        Ok(())
    }

    #[test]
    fn primary_effects_use_the_same_facts_with_or_without_guarded_imports() -> Result<(), Box<dyn std::error::Error>> {
        use crate::effects::{self, DelegationLimits, Effects, Transfers};
        let address = |pc| Address { context: arch_gba::ARM, pc };
        let (caller, callee) = (address(4096), address(8192));
        let fs = BTreeMap::from([(caller, ir_core::text::parse("fn @caller() -> () {
            entry:
                write_reg[0, bv32] 1:bv32
                write_reg[4, bv32] 7:bv32
                call 0:bv32, 8192:bv32, done
            done:
                %r: bv32 = read_reg[4, bv32]
                %ok: bv1 = eq %r, 7:bv32
                br_if %ok, good, bad
            good:
                ret
            bad:
                write_mem[bv8, le, align=1] 0x02001000:bv32, 0:bv8
                ret
        }")?)]);
        let abi = &arch_gba::AAPCS;
        let sources = BTreeMap::new();
        let mut imports = BTreeMap::from([(callee, Scheme {
            interface: Interface::default(),
            constraints: Arc::default(),
            input_fields: Arc::default(),
            candidate: false,
            guarded: BTreeMap::new(),
            withheld: false,
            returns: Arc::default(),
        })]);
        let mut previous = None;
        for with_guard in [false, true] {
            if with_guard {
                let scheme = imports.get_mut(&callee).expect("callee");
                scheme.candidate = true;
                let mut variant = Scheme::linked(Interface::default(), Default::default());
                variant.constraints = Arc::new(summary::Summary { proved_receipt: true, ..Default::default() });
                scheme.install(Key::constant(RegId(0), Width::B32, 1), variant);
            }
            let mut counts = Counts::default();
            let analysis = analyze_region(&fs, abi, 1000, &sources, None, Region {
                imports: &imports, wanted: &BTreeSet::new(), exports: &mut BTreeMap::new(),
                times: &mut AnalysisTimes::default(), frame_contract: frame::FrameContract::default(),
                guard: None, counts: &mut counts, code: None, footprint_only: false,
            })?;
            assert_eq!(counts.used, usize::from(with_guard));
            let mut summary = effects::summarize_region(&fs, &analysis, abi,
                &BTreeMap::from([(callee, Arc::new(Effects { can_return: true, ..Effects::default() }))]),
                &Transfers::default(), &sources, DelegationLimits::default())?.effects;
            assert!(summary[&caller].memory_writes.is_empty());
            assert_eq!(summary[&caller].proved_receipt, with_guard);
            summary.get_mut(&caller).expect("caller").proved_receipt = false;
            if let Some(previous) = &previous { assert_eq!(previous, &summary); }
            previous = Some(summary);
        }
        Ok(())
    }

    fn load(offset: i64) -> Field {
        Field { offset, width: Width::B32, access: AccessKind::Load, big_endian: false }
    }

    /// A member port with its own field, a large callee instance with four fields
    /// and a small one with one field, both instantiated on the port.
    fn region() -> (Graph, Vec<Instance>, Signature) {
        let mut g = Graph::default();
        let port = g.fresh();
        let own = g.fresh();
        g.field(port, load(100), own);
        let large = g.count;
        let formal = g.fresh();
        g.flow(port, formal);
        for offset in 0..4 {
            let target = g.fresh();
            g.field(formal, load(offset * 4), target);
        }
        let small = g.count;
        let formal = g.fresh();
        g.flow(port, formal);
        let target = g.fresh();
        g.field(formal, load(200), target);
        let instances = vec![
            Instance { start: large, nodes: small - large, reduced: false, proved_receipt: false },
            Instance { start: small, nodes: g.count - small, reduced: false, proved_receipt: false },
        ];
        let interface = Signature { inputs: BTreeMap::from([(RegId(0), port)]), ..Signature::default() };
        (g, instances, interface)
    }

    fn offsets(summary: &summary::Summary) -> BTreeSet<i64> {
        summary.graph.fields.iter().map(|&(_, field, _)| field.offset).collect()
    }

    #[test]
    fn oversized_summaries_drop_large_instances_first_and_are_marked() -> Result<(), Box<dyn std::error::Error>> {
        let (g, instances, interface) = region();
        let full = summary::project(&g, &solve::saturate(&g)?, &interface, |_| None, 1_000)?;
        assert!(!full.reduced);
        assert_eq!(offsets(&full), BTreeSet::from([0, 4, 8, 12, 100, 200]));
        // Just too small for the full summary: the large instance (above a quarter
        // of the limit) goes, the small one and the member's own field stay.
        let max = full.graph.count - 1;
        assert!(instances[0].nodes > max / 4 && instances[1].nodes <= max / 4);
        let reduced = reduced_summary(&g, &instances, &interface, |_| None, 1_000, max, &[])?.ok_or("no reduced summary")?;
        assert!(reduced.reduced && reduced.graph.count <= max);
        assert_eq!(offsets(&reduced), BTreeSet::from([100, 200]));
        // Instances of reduced callee summaries go first, whatever their size.
        let marked = [instances[0], Instance { reduced: true, ..instances[1] }];
        let first = reduced_summary(&g, &marked, &interface, |_| None, 1_000, full.graph.count + 1, &[])?.ok_or("no summary")?;
        assert_eq!(offsets(&first), BTreeSet::from([0, 4, 8, 12, 100]));
        // Nothing fits: the summary is withheld.
        assert!(reduced_summary(&g, &instances, &interface, |_| None, 1_000, 1, &[])?.is_none());
        Ok(())
    }

    #[test]
    fn reduced_summary_propagates_non_budget_solve_errors() {
        let (mut g, instances, interface) = region();
        g.affine(Affine { base: Node(0), result: Node(1), delta: 1,
            width: Width::B32, kind: crate::model::AffineKind::Alignment });
        let error = reduced_summary(&g, &instances, &interface, |_| None, 1_000, 4, &[])
            .err().expect("invalid local affine must propagate");
        assert!(matches!(&error, AnalysisError::Internal(message) if message.starts_with("invalid affine displacement")), "{error}");
    }

    #[test]
    fn subthreshold_imports_can_degrade_to_a_local_region() -> Result<(), Box<dyn std::error::Error>> {
        let (g, instances, signature) = region();
        let (graph, solved, omitted) = reduced_region(&g, &instances, MAX_SUMMARY_NODES)?.ok_or("no local fallback")?;
        assert_eq!(omitted, [0, 1]);
        let projected = summary::project(&graph, &solved, &signature, |_| None, 1_000)?;
        assert_eq!(offsets(&projected), BTreeSet::from([100]));
        Ok(())
    }

    #[test]
    fn field_budget_retries_propagate_non_budget_errors() {
        let allocation_error = AnalysisError::Internal("allocating sketches for 42 nodes: memory allocation failed".into());
        assert_eq!(field_budget_retry::<()>(Err(allocation_error.clone())), Err(allocation_error));

        let (mut g, instances, _) = region();
        g.affine(Affine { base: Node(0), result: Node(1), delta: 1,
            width: Width::B32, kind: crate::model::AffineKind::Alignment });
        let error = reduced_region(&g, &instances, MAX_SUMMARY_NODES).err().expect("invalid local affine must propagate");
        assert!(matches!(&error, AnalysisError::Internal(message) if message.starts_with("invalid affine displacement")), "{error}");
    }

    #[test]
    fn budget_diagnostic_text_does_not_trigger_retries() {
        let error = AnalysisError::Internal(AnalysisBudget::FieldRelation { limit: 1 }.to_string());
        assert!(!is_field_budget(&error));
        assert!(!is_summary_budget(&error));
        assert!(!region_type_budget(&error));
        assert_eq!(field_budget_retry::<()>(Err(error.clone())), Err(error.clone()));
        assert_eq!(omit_fields(&mut Graph::default(), error.clone(), true).err(), Some(error));
    }

    #[test]
    fn dropped_instances_keep_node_ids_and_only_their_relations_go() -> Result<(), Box<dyn std::error::Error>> {
        let (g, instances, _) = region();
        let range = (instances[0].start, instances[0].start + instances[0].nodes);
        let reduced = without(&g, &[range]);
        assert_eq!(reduced.count, g.count);
        let inside = |n: Node| (range.0..range.1).contains(&n.0);
        assert!(reduced.subtypes.iter().all(|&(a, b)| !inside(a) && !inside(b)));
        assert!(reduced.fields.iter().all(|&(a, _, b)| !inside(a) && !inside(b)));
        assert!(reduced.requires.iter().all(|&(n, _)| !inside(n)));
        let kept = |&(a, b): &(Node, Node)| !inside(a) && !inside(b);
        assert_eq!(reduced.subtypes, g.subtypes.iter().copied().filter(kept).collect());
        // The retry takes the first level whose region solves, and names what it omitted.
        let (graph, solved, omitted) = reduced_region(&g, &instances, 16)?.ok_or("no reduced region")?;
        assert_eq!(graph.fields, reduced.fields);
        assert_eq!(omitted, [0]);
        assert_eq!(solved.types.len(), g.count);
        Ok(())
    }
}
