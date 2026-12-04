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
use ir_core::{ast::{BlockId, Function, Op, RegId, Term, TrapReason}, provenance::Address, verify::verify};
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
}

impl Scheme {
    pub fn mark_candidate(&mut self, candidate: bool) {
        self.candidate = candidate;
    }

    pub fn held_nodes(&self) -> usize {
        self.guarded.values().map(|s| s.graph.count).sum()
    }

    pub fn guard<'a>(&'a self, key: Key, canonical_blocks: &'a [BlockId], private_stack_values: bool) -> Guard<'a> {
        Guard { key, canonical_blocks, interface: &self.interface, private_stack_values }
    }

    pub fn install(&mut self, key: Key, variant: Scheme) -> usize {
        let nodes = variant.constraints.graph.count;
        self.guarded.insert(key, variant.constraints);
        nodes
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
    Context { imports, bound, mut exports, mut times, guard, mut counts, preserved }: Context<'_>,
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
    let mut result = Analysis {
        types: Vec::new(),
        values: BTreeMap::new(),
        widths: BTreeMap::new(),
        facts: BTreeMap::new(),
        signatures: BTreeMap::new(),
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
                destination(&block.term).and_then(|a| imports.get(&a)).is_some_and(|s| !s.guarded.is_empty())))
            {
                // Failure to prove the exact register version must leave the
                // generic import available rather than fail this caller.
                crate::value::analyze_registers(f, image, abi, None)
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
                        let scheme = summaries[j].as_ref().ok_or("missing callee summary")?;
                        let fresh = append(&mut region, &scheme.graph, remaining)?;
                        connect(&mut region, &site, &scheme.signature, fresh);
                        result.widths.extend(scheme.widths.iter()
                            .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                        uses[j] -= 1;
                        if uses[j] == 0 {
                            summaries[j] = None;
                        }
                    }
                } else if let Some((target, import)) = call.target.and_then(|a| Some((a, imports?.get(&a)?))) {
                    let specialized = import.select(&result.ranges[&addr], block)
                        .filter(|(_, s)| s.graph.count <= remaining - region.count);
                    if let Some(counts) = counts.as_deref_mut() {
                        if let Some((key, _)) = specialized {
                            counts.used += 1;
                            if guard.is_none() {
                                let source = provenance.get(&addr)
                                    .and_then(|p| p.get(&ir_core::provenance::Site::Term(block)))
                                    .and_then(|b| b.last()).map(|i| i.address);
                                counts.witness(addr, target, source, key);
                            }
                        } else {
                            counts.fallback += usize::from(import.candidate);
                        }
                    }
                    let scheme = specialized.map_or(&import.constraints, |(_, s)| s);
                    let fresh = append(&mut region, &scheme.graph, remaining)?;
                    connect(&mut region, &site, &scheme.signature, fresh);
                    result.widths.extend(scheme.widths.iter()
                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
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
        let (outer, kernel, phases, mut projection) = match times.as_deref_mut() {
            Some(t) => (Some(&mut t.shared.retypd), Some(&mut t.kernel_solve), Some(&mut t.phases), Some(&mut t.scheme_projection)),
            None => (None, None, None, None),
        };
        let _type_timer = Timer::new(outer);
        let wanted = |i: usize| wanted.is_some_and(|wanted| wanted.contains(&addresses[i]));
        let mut types = if members.iter().any(|&i| uses[i] != 0 || wanted(i)) {
            let solved = { let _kernel=Timer::new(kernel); solve::saturate_profiled(&region, phases)? };
            for (&i, (signature, _)) in members.iter().zip(&locals) {
                if uses[i] != 0 || wanted(i) {
                    let interface = remap_signature(signature, |n| rebase(n, local_offsets[i]));
                    let width = |n| result.widths.get(&rebase(n, base)).copied();
                    let _projection=Timer::new(projection.as_deref_mut());
                    let projected = summary::project(&region, &solved, &interface, width, limit)?;
                    if uses[i] != 0 {
                        summaries[i] = Some(projected);
                    } else if let Some((_, out)) = &mut exports {
                        out.insert(addresses[i], Scheme {
                            interface: known[&addresses[i]].clone(),
                            constraints: projected,
                            candidate: false,
                            guarded: BTreeMap::new(),
                        });
                    }
                }
            }
            solved.types
        } else {
            let _kernel=Timer::new(kernel);
            solve::saturate_profiled(&region, phases)?.types
        };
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
    Ok(result)
}
