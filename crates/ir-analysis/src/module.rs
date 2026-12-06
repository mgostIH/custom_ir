use crate::{
    Analysis, CallInfo, Signature,
    extract::{Interface, destination, extract, interfaces},
    frame,
    l3::{StatefulDisposition, state},
    literal,
    model::{Affine, Graph, Inferred, Node, SketchFields},
    project::{BoundSummaries, BoundSummary},
    solve,
    specialization::{Counts, Key, RegisterContext},
    timing::{KernelPhases, Timer},
};
use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, Op, RegId, Term, TrapReason, Width}, provenance::Address, verify::verify};
use ir_passes::ReadOnlyImage;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
    time::Duration,
};

pub mod components;
mod summary;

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

fn append(g: &mut Graph, source: &Graph, limit: usize) -> Result<usize, String> {
    let offset = g.count;
    g.count = offset
        .checked_add(source.count)
        .filter(|&n| n <= limit)
        .ok_or("type constraints exceed analysis node budget")?;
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
    Ok(offset)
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
pub struct Scheme {
    interface: Interface,
    constraints: summary::Summary,
    candidate: bool,
    guarded: BTreeMap<Key, summary::Summary>,
    /// The planner requested variants of this callee. Callers choose their analysis
    /// mode from this, not from the variants built or resident, so build success and
    /// eviction or release order cannot change it.
    planned: bool,
    /// The type summary was withheld (too large even without oversized callee
    /// instances): callers keep the known interface and instantiate no constraints.
    withheld: bool,
}

impl Scheme {
    pub fn mark_candidate(&mut self, candidate: bool) {
        self.candidate = candidate;
    }

    pub fn mark_planned(&mut self, planned: bool) {
        self.planned = planned;
    }

    pub fn withheld(&self) -> bool {
        self.withheld
    }

    pub fn variant_keys(&self) -> impl Iterator<Item = Key> + '_ {
        self.guarded.keys().copied()
    }

    pub fn guard<'a>(&'a self, key: Key, canonical_blocks: &'a [BlockId], private_stack_values: bool) -> Guard<'a> {
        Guard { key, canonical_blocks, interface: &self.interface, private_stack_values }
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
        let mut last = None;
        for &Key(reg, ..) in self.guarded.keys() {
            if last == Some(reg) { continue; }
            last = Some(reg);
            if let Some(key) = Key::at(values, block, reg)
                && let Some(summary) = self.guarded.get(&key)
            {
                return Some((key, summary));
            }
        }
        None
    }

    pub fn applies(&self, values: &crate::value::ValueAnalysis, block: BlockId) -> bool {
        self.select(values, block).is_some()
    }
}

#[derive(Clone, Copy)]
pub struct Guard<'a> {
    key: Key,
    canonical_blocks: &'a [BlockId],
    interface: &'a Interface,
    private_stack_values: bool,
}

#[derive(Default)]
pub struct PhaseTimes {
    pub abstract_analysis: Duration,
    pub retypd: Duration,
}

#[derive(Default)]
pub struct AnalysisTimes {
    /// Nested subsets of shared Retypd time, not additional wall-clock stages.
    pub kernel_solve: Duration,
    pub phases: KernelPhases,
    pub scheme_projection: Duration,
    pub shared: PhaseTimes,
    pub functions: BTreeMap<Address, PhaseTimes>,
    /// Functions whose summary exceeded [`MAX_SUMMARY_NODES`] or a projection
    /// budget: re-derived without oversized callee instances, or withheld when even
    /// that stayed too large.
    pub reduced_summaries: Vec<Address>,
    pub withheld_summaries: Vec<Address>,
    /// Functions typed without the type constraints of some callee instances
    /// because their region exceeded a budget with all of them.
    pub partial_regions: Vec<Address>,
    /// Functions whose affine field projection exceeded a budget and was redone
    /// with shifting cycles widened ([`solve::saturate_widened_profiled`]).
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
}

/// Positions in the region's instance list of omitted callee instances, ascending.
type Omitted = Vec<usize>;

/// Graphs of the region without progressively more callee instances, at most
/// three, with the omitted instances: drop the instances of reduced callee
/// summaries, then also those above a quarter, then above a sixteenth of `max`.
/// Dropping an instance removes the callee's type constraints from its call site;
/// the call boundary stays the callee's known register interface (an effect fact,
/// not a type constraint). Each graph thus keeps only constraints of the full
/// region and is less precise than it.
fn omission_levels<'r>(
    region: &'r Graph,
    instances: &'r [Instance],
    max: usize,
) -> impl Iterator<Item = (Graph, Omitted)> + 'r {
    let mut previous = Vec::new();
    [usize::MAX, max / 4, max / 16].into_iter().filter_map(move |above| {
        let omitted: Omitted = (0..instances.len())
            .filter(|&k| instances[k].reduced || instances[k].nodes > above).collect();
        if omitted.is_empty() || omitted == previous {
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
) -> Option<summary::Summary> {
    omission_levels(region, instances, max).find_map(|(graph, _)| {
        let solved = solve::saturate(&graph).ok()?;
        let mut summary = summary::project(&graph, &solved, interface, &width, limit).ok()?;
        summary.reduced = true;
        (summary.graph.count <= max).then_some(summary)
    })
}

/// The first omission level whose region solves within the budgets, after the full
/// region exhausted one, with its omitted instances. The members are then
/// typed without those callees' type constraints.
fn reduced_region(
    region: &Graph,
    instances: &[Instance],
    max: usize,
) -> Option<(Graph, solve::Saturation<'static>, Omitted)> {
    omission_levels(region, instances, max).find_map(|(graph, omitted)| {
        let solved = solve::saturate(&graph).ok()?.into_owned();
        Some((graph, solved, omitted))
    })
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
    preserved: Option<&'a dyn Fn(Address, RegId) -> bool>,
    /// Values that are code pointers to known entries (tags their literals).
    code: Option<&'a crate::extract::CodeFacts<'a>>,
    /// Generic index regions degrade instead of failing on oversized callee
    /// summaries (see [`MAX_SUMMARY_NODES`]) and record it in [`AnalysisTimes`].
    /// Elsewhere, and in guarded variants, a budget error stays an error.
    fallbacks: bool,
}

pub(super) fn analyze(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<Analysis, String> {
    analyze_impl(fs, abi, limit, provenance, frame_contract, image, Context::default())
}

pub fn analyze_stateful(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
    bound: &BoundSummaries,
) -> Result<Analysis, String> {
    let context = Context { bound: Some(bound), ..Context::default() };
    analyze_impl(fs, abi, limit, provenance, frame_contract, image, context)
}

fn stateful_scheme(
    target: Address,
    bound: &BoundSummary,
    abi: &Abi<'_>,
    limit: usize,
) -> Result<summary::Summary, String> {
    let contract = &bound.record.contract;
    let spec = &bound.spec;
    let ranges = crate::value::analyze_verified_with_image(spec, None)?;
    let (_, indexed) = crate::stride::recover_verified(spec, &ranges, abi, None);
    let context = crate::extract::ExtractContext {
        indexed,
        ranges: &ranges,
        immutable_literals: &BTreeMap::new(),
        stateful: None,
        canonical_blocks: None,
        code: None,
    };
    let known = BTreeMap::from([(target, Interface::default())]);
    let mut local = extract(target, spec, abi, &known, &frame::Frame::default(), context, None);
    if local.graph.count > limit {
        return Err("stateful spec exceeds analysis node budget".into());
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
    /// Proves an out-of-region callee returns with a register unchanged, so
    /// stride evidence can trace that register across a call. `None` proves
    /// nothing: register reads after any call stay opaque.
    pub preserved: Option<&'a dyn Fn(Address, RegId) -> bool>,
    /// Values that are code pointers to known entries: their immutable literals get
    /// the `CodePointer` tag. `None` tags no literal.
    pub code: Option<&'a crate::extract::CodeFacts<'a>>,
}

pub fn analyze_region(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    image: Option<&ReadOnlyImage<'_>>,
    region: Region<'_>,
) -> Result<Analysis, String> {
    let context = Context {
        imports: Some(region.imports),
        exports: Some((region.wanted, region.exports)),
        bound: None,
        times: Some(region.times),
        guard: region.guard,
        counts: Some(region.counts),
        preserved: region.preserved,
        code: region.code,
        fallbacks: region.guard.is_none(),
    };
    analyze_impl(fs, abi, limit, provenance, region.frame_contract, image, context)
}

fn analyze_impl(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, ir_core::provenance::Provenance>,
    frame_contract: frame::FrameContract,
    image: Option<&ReadOnlyImage<'_>>,
    Context { imports, bound, mut exports, mut times, guard, mut counts, preserved, code, fallbacks }: Context<'_>,
) -> Result<Analysis, String> {
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    for (a, f) in fs {
        verify(f).map_err(|e| format!("{a:?}: {e}"))?;
    }
    let mut stateful = match bound {
        Some(bound) => state::prepare(fs, abi, frame_contract, bound),
        None => state::Sites::new(),
    };
    let mut stateful_schemes = BTreeMap::new();
    let addresses: Vec<_> = fs.keys().copied().collect();
    let index: BTreeMap<_, _> = addresses.iter().copied().zip(0..).collect();
    let edges: Vec<Vec<_>> = fs
        .values()
        .map(|f| {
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
        Ok((addr, frame::recover_verified(f, abi, frame_contract, Some(addr.context))?))
    }).collect::<Result<BTreeMap<_, _>, String>>()?;
    if guard.is_some() {
        // A missing dispatch arm remains missing even if the transfer's target
        // became a singleton. Only canonical local edges and proved returns count.
        for (&addr, f) in fs {
            for (i, block) in f.blocks.iter().enumerate() {
                if (matches!(block.term, Term::IndirectJump { .. })
                    && !frames[&addr].machine_returns.contains_key(&BlockId(i as u32)))
                    || matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                    || matches!(block.term, Term::Call { .. }) && destination(&block.term).is_none()
                    || block.insts.iter().any(|i| matches!(i.op, Op::Trap(TrapReason::Unimplemented)))
                {
                    return Err("guarded path reaches an unresolved transfer or instruction".into());
                }
            }
        }
    }
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    let imported_interfaces = if let Some(imports) = imports {
        let targets: BTreeSet<_> = fs.values().flat_map(|f| f.blocks.iter())
            .filter_map(|b| destination(&b.term))
            .collect();
        targets.into_iter().filter_map(|a| Some((a, imports.get(&a)?.interface.clone()))).collect()
    } else {
        BTreeMap::new()
    };
    let mut known = interfaces(
        fs,
        &frames,
        abi,
        components
            .iter()
            .map(|members| members.iter().map(|&i| addresses[i])),
        imported_interfaces,
        &stateful,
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
        frames,
        scoped_nodes: BTreeMap::new(),
        calls: BTreeMap::new(),
        constant_accesses: BTreeMap::new(),
        immutable_literals: BTreeMap::new(),
        ranges: BTreeMap::new(),
        inductions: BTreeMap::new(),
        strided: BTreeMap::new(),
        constraints: Graph::default(),
    };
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
        let mut locals = Vec::with_capacity(members.len());
        let base = result.constraints.count;
        let remaining = limit - base;
        for &i in &members {
            let addr = addresses[i];
            let f = &fs[&addr];
            let frame = &result.frames[&addr];
            let value_timer = Timer::new(times.as_mut().map(|t| {
                &mut t.functions.entry(addr).or_default().abstract_analysis
            }));
            let ranges = if let Some(g) = guard {
                RegisterContext { abi, image }.analyze(f, Some(g.key), g.private_stack_values.then_some(frame))?
            } else if imports.is_some_and(|imports| f.blocks.iter().any(|block|
                destination(&block.term).and_then(|a| imports.get(&a)).is_some_and(|s| s.planned)))
            {
                // Register versions cross a call only where the callee is proved to
                // preserve them, never by the ABI alone. Failure to prove the exact
                // register version must leave the generic import available rather than
                // fail this caller.
                let proved: crate::fx::FxHashMap<usize, Vec<RegId>> = f.blocks.iter().enumerate()
                    .filter(|(_, block)| matches!(block.term, Term::Call { .. }))
                    .map(|(n, block)| {
                        let kept = destination(&block.term).map_or_else(Vec::new, |callee| {
                            abi.callee_saved.iter().copied()
                                .filter(|&reg| preserved.is_some_and(|proof| proof(callee, reg)))
                                .collect()
                        });
                        (n, kept)
                    })
                    .collect();
                crate::value::analyze_registers_proven(f, image, abi, &proved)
                    .or_else(|_| crate::value::analyze_verified_with_image(f, image))?
            } else {
                crate::value::analyze_verified_with_image(f, image)?
            };
            let literals = literal::collect(f, &ranges, image, provenance.get(&addr), abi.literal_pool_address);
            let preserved_call = |term: &Term, reg: RegId| {
                destination(term).is_some_and(|callee| preserved.is_some_and(|proved| proved(callee, reg)))
            };
            let (ivs, mut indexed) = crate::stride::recover_verified(f, &ranges, abi, Some(&preserved_call));
            indexed.retain(|a| !literals.contains_key(&a.access.site));
            result.inductions.insert(addr, ivs);
            let context = crate::extract::ExtractContext {
                indexed,
                ranges: &ranges,
                immutable_literals: &literals,
                stateful: stateful.get(&addr),
                canonical_blocks: guard.map(|g| g.canonical_blocks),
                code,
            };
            drop(value_timer);
            let _type_timer = Timer::new(times.as_mut().map(|t| {
                &mut t.functions.entry(addr).or_default().retypd
            }));
            let local = extract(addr, f, abi, &known, frame, context, provenance.get(&addr));
            result.immutable_literals.extend(
                literals.into_iter().map(|(site, literal)| ((addr, site), literal)),
            );
            result.ranges.insert(addr, ranges);
            let offset = if region.count == 0 {
                if local.graph.count > remaining {
                    return Err("type constraints exceed analysis node budget".into());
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
                if let Some(&j) = call.target.as_ref().and_then(|a| index.get(a)) {
                    if component[j] == id {
                        connect(
                            &mut region,
                            &site,
                            &locals[local_positions[j]].0,
                            local_offsets[j],
                        );
                    } else {
                        if let Some(scheme) = summaries[j].as_ref() {
                            match append(&mut region, &scheme.graph, remaining) {
                                Ok(fresh) => {
                                    connect(&mut region, &site, &scheme.signature, fresh);
                                    result.widths.extend(scheme.widths.iter()
                                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                                    instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced });
                                }
                                Err(error) if !fallbacks => return Err(error),
                                Err(_) => skipped = true,
                            }
                        } else if !withheld[j] {
                            return Err("missing callee summary".into());
                        }
                        uses[j] -= 1;
                        if uses[j] == 0 {
                            summaries[j] = None;
                        }
                    }
                } else if let Some((target, import)) = call.target.and_then(|a| Some((a, imports?.get(&a)?)))
                    .filter(|(_, import)| !import.withheld)
                {
                    let specialized = import.select(&result.ranges[&addr], block)
                        .filter(|(_, s)| s.graph.count <= remaining - region.count);
                    if specialized.is_none() && let Some(counts) = counts.as_deref_mut() {
                        counts.fallback += usize::from(import.candidate);
                    }
                    let scheme = specialized.map_or(&import.constraints, |(_, s)| s);
                    match append(&mut region, &scheme.graph, remaining) {
                        Ok(fresh) => {
                            connect(&mut region, &site, &scheme.signature, fresh);
                            result.widths.extend(scheme.widths.iter()
                                .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                            if let Some((key, _)) = specialized {
                                selections.push((instances.len(), addr, block, target, key));
                            }
                            instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced });
                        }
                        Err(error) if !fallbacks => return Err(error),
                        Err(_) => skipped = true,
                    }
                } else if let Some(record) = stateful_call.as_ref()
                    .filter(|record| matches!(record.disposition, StatefulDisposition::Applied))
                {
                    use std::collections::btree_map::Entry;
                    let scheme = match stateful_schemes.entry(record.callee) {
                        Entry::Occupied(entry) => entry.into_mut(),
                        Entry::Vacant(entry) => {
                            let callee = bound.and_then(|m| m.get(&record.callee))
                                .ok_or("missing bound stateful spec")?;
                            entry.insert(stateful_scheme(record.callee, callee, abi, limit)?)
                        }
                    };
                    let fresh = append(&mut region, &scheme.graph, remaining)?;
                    connect(&mut region, &site, &scheme.signature, fresh);
                    result.widths.extend(scheme.widths.iter()
                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                    instances.push(Instance { start: fresh, nodes: scheme.graph.count, reduced: scheme.reduced });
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
                    },
                );
            }
        }
        if guard.is_some() && let Some(counts) = counts.as_deref_mut() {
            counts.solver_nodes += region.count;
        }
        let (outer, mut kernel, mut phases, mut projection, mut lists) = match times.as_deref_mut() {
            Some(t) => (
                Some(&mut t.shared.retypd), Some(&mut t.kernel_solve), Some(&mut t.phases), Some(&mut t.scheme_projection),
                Some((&mut t.reduced_summaries, &mut t.withheld_summaries, &mut t.partial_regions, &mut t.widened_regions)),
            ),
            None => (None, None, None, None, None),
        };
        let _type_timer = Timer::new(outer);
        let wanted = |i: usize| wanted.is_some_and(|wanted| wanted.contains(&addresses[i]));
        // A budget error retries without oversized callee instances: the members are
        // then typed, and summarized, as if those callees had no summary. An affine
        // projection budget first retries with shifting cycles widened, keeping every
        // instance but no offset reached only through repeated shifts in a cycle with
        // several affine sources.
        let mut partial = skipped;
        let mut widened = false;
        let mut reduced_graph = None;
        let mut omitted = Vec::new();
        let first = { let _kernel = Timer::new(kernel.as_deref_mut()); solve::saturate_profiled(&region, phases.as_deref_mut()) };
        let solved = match first {
            Ok(solved) => solved,
            Err(error) if fallbacks && error.contains("budget") => {
                let retry = error.contains("affine field projection").then(|| {
                    let _kernel = Timer::new(kernel);
                    solve::saturate_widened_profiled(&region, phases)
                });
                match retry {
                    Some(Ok(solved)) => {
                        widened = true;
                        solved
                    }
                    Some(Err(_)) | None => {
                        let (graph, solved, dropped) = reduced_region(&region, &instances, MAX_SUMMARY_NODES).ok_or(error)?;
                        reduced_graph = Some(graph);
                        omitted = dropped;
                        partial = true;
                        solved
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
                    let source = provenance.get(&addr)
                        .and_then(|p| p.get(&ir_core::provenance::Site::Term(block)))
                        .and_then(|b| b.last()).map(|i| i.address);
                    counts.witness(addr, target, source, key);
                }
            }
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
                    Some(projected)
                }
                Err(error) if !fallbacks || !error.contains("budget") => return Err(error),
                // Oversized, or over a projection budget: without oversized callee instances.
                Ok(_) | Err(_) => {
                    let smaller = reduced_summary(graph, &instances, &interface, width, limit, MAX_SUMMARY_NODES);
                    if let Some((reduced, withheld, _, _)) = lists.as_mut() {
                        if smaller.is_some() { reduced } else { withheld }.push(addresses[i]);
                    }
                    smaller
                }
            };
            match projected {
                Some(projected) if uses[i] != 0 => summaries[i] = Some(projected),
                Some(projected) => if let Some((_, out)) = &mut exports {
                    out.insert(addresses[i], Scheme {
                        interface: known[&addresses[i]].clone(),
                        constraints: projected,
                        candidate: false,
                        guarded: BTreeMap::new(),
                        planned: false,
                        withheld: false,
                    });
                },
                None => {
                    withheld[i] = true;
                    // Callers in later regions keep the callee's known interface.
                    if wanted(i) && let Some((_, out)) = &mut exports {
                        out.insert(addresses[i], Scheme {
                            interface: known[&addresses[i]].clone(),
                            constraints: summary::Summary::default(),
                            candidate: false,
                            guarded: BTreeMap::new(),
                            planned: false,
                            withheld: true,
                        });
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
    result.closed_writes.extend(known.into_iter().filter(|(_, s)| !s.opaque).map(|(a, s)| (a, s.clobbers)));
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{AccessKind, Field};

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
            Instance { start: large, nodes: small - large, reduced: false },
            Instance { start: small, nodes: g.count - small, reduced: false },
        ];
        let interface = Signature { inputs: BTreeMap::from([(RegId(0), port)]), ..Signature::default() };
        (g, instances, interface)
    }

    fn offsets(summary: &summary::Summary) -> BTreeSet<i64> {
        summary.graph.fields.iter().map(|&(_, field, _)| field.offset).collect()
    }

    #[test]
    fn oversized_summaries_drop_large_instances_first_and_are_marked() -> Result<(), String> {
        let (g, instances, interface) = region();
        let full = summary::project(&g, &solve::saturate(&g)?, &interface, |_| None, 1_000)?;
        assert!(!full.reduced);
        assert_eq!(offsets(&full), BTreeSet::from([0, 4, 8, 12, 100, 200]));
        // Just too small for the full summary: the large instance (above a quarter
        // of the limit) goes, the small one and the member's own field stay.
        let max = full.graph.count - 1;
        assert!(instances[0].nodes > max / 4 && instances[1].nodes <= max / 4);
        let reduced = reduced_summary(&g, &instances, &interface, |_| None, 1_000, max).ok_or("no reduced summary")?;
        assert!(reduced.reduced && reduced.graph.count <= max);
        assert_eq!(offsets(&reduced), BTreeSet::from([100, 200]));
        // Instances of reduced callee summaries go first, whatever their size.
        let marked = [instances[0], Instance { reduced: true, ..instances[1] }];
        let first = reduced_summary(&g, &marked, &interface, |_| None, 1_000, full.graph.count + 1).ok_or("no summary")?;
        assert_eq!(offsets(&first), BTreeSet::from([0, 4, 8, 12, 100]));
        // Nothing fits: the summary is withheld.
        assert!(reduced_summary(&g, &instances, &interface, |_| None, 1_000, 1).is_none());
        Ok(())
    }

    #[test]
    fn dropped_instances_keep_node_ids_and_only_their_relations_go() -> Result<(), String> {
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
        let (graph, solved, omitted) = reduced_region(&g, &instances, 16).ok_or("no reduced region")?;
        assert_eq!(graph.fields, reduced.fields);
        assert_eq!(omitted, [0]);
        assert_eq!(solved.types.len(), g.count);
        Ok(())
    }
}
