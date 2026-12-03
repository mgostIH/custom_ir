use crate::{
    Analysis, CallInfo, Signature,
    extract::{Interface, destination, extract, interfaces},
    frame,
    literal,
    model::{Affine, Graph, Node},
    solve,
};
use arch_common::Abi;
use ir_core::{ast::Function, provenance::Address, verify::verify};
use ir_passes::ReadOnlyImage;
use std::{
    collections::{BTreeMap, BTreeSet},
    time::{Duration, Instant},
};

pub(crate) mod components;
mod summary;

fn rebase(n: Node, offset: usize) -> Node {
    Node(n.0 + offset)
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
pub(crate) struct Scheme {
    interface: Interface,
    constraints: summary::Summary,
}

#[derive(Default)]
pub(crate) struct PhaseTimes {
    pub abstract_analysis: Duration,
    pub retypd: Duration,
}

#[derive(Default)]
pub(crate) struct AnalysisTimes {
    pub shared: PhaseTimes,
    pub functions: BTreeMap<Address, PhaseTimes>,
}

struct Timer<'a>(Option<(&'a mut Duration, Instant)>);

impl<'a> Timer<'a> {
    fn new(total: Option<&'a mut Duration>) -> Self {
        Self(total.map(|total| (total, Instant::now())))
    }
}

impl Drop for Timer<'_> {
    fn drop(&mut self) {
        if let Some((total, start)) = self.0.take() {
            *total += start.elapsed();
        }
    }
}

#[derive(Default)]
struct Context<'a> {
    imports: Option<&'a BTreeMap<Address, Scheme>>,
    exports: Option<(&'a BTreeSet<Address>, &'a mut BTreeMap<Address, Scheme>)>,
    times: Option<&'a mut AnalysisTimes>,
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

pub(crate) struct Region<'a> {
    pub imports: &'a BTreeMap<Address, Scheme>,
    pub wanted: &'a BTreeSet<Address>,
    pub exports: &'a mut BTreeMap<Address, Scheme>,
    pub times: &'a mut AnalysisTimes,
    pub frame_contract: frame::FrameContract,
}

pub(crate) fn analyze_region(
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
        times: Some(region.times),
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
    Context { imports, mut exports, mut times }: Context<'_>,
) -> Result<Analysis, String> {
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    for (a, f) in fs {
        verify(f).map_err(|e| format!("{a:?}: {e}"))?;
    }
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
    let graph_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
    let imported_interfaces = if let Some(imports) = imports {
        let targets: BTreeSet<_> = fs.values().flat_map(|f| f.blocks.iter())
            .filter_map(|b| destination(&b.term))
            .collect();
        targets.into_iter().filter_map(|a| Some((a, imports.get(&a)?.interface.clone()))).collect()
    } else {
        BTreeMap::new()
    };
    let known = interfaces(
        fs,
        &frames,
        abi,
        components
            .iter()
            .map(|members| members.iter().map(|&i| addresses[i])),
        imported_interfaces,
    );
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
            let ranges = crate::value::analyze_verified_with_image(f, image)?;
            let literals = literal::collect(f, &ranges, image, provenance.get(&addr));
            let (ivs, mut indexed) = crate::stride::recover_verified(f, &ranges, abi);
            indexed.retain(|a| !literals.contains_key(&a.access.site));
            result.inductions.insert(addr, ivs);
            let context = crate::extract::ExtractContext {
                indexed,
                ranges: &ranges,
                immutable_literals: &literals,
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
                } else if let Some(import) = call.target.and_then(|a| imports?.get(&a)) {
                    let scheme = &import.constraints;
                    let fresh = append(&mut region, &scheme.graph, remaining)?;
                    connect(&mut region, &site, &scheme.signature, fresh);
                    result.widths.extend(scheme.widths.iter()
                        .map(|(&n, &w)| (rebase(n, base + fresh), w)));
                }
                result.calls.insert(
                    (addr, block),
                    CallInfo {
                        target: call.target,
                        signature: remap_signature(&site, |n| rebase(n, base)),
                    },
                );
            }
        }
        let _type_timer = Timer::new(times.as_mut().map(|t| &mut t.shared.retypd));
        let wanted = |i: usize| wanted.is_some_and(|wanted| wanted.contains(&addresses[i]));
        let mut types = if members.iter().any(|&i| uses[i] != 0 || wanted(i)) {
            let solved = solve::saturate(&region)?;
            for (&i, (signature, _)) in members.iter().zip(&locals) {
                if uses[i] != 0 || wanted(i) {
                    let interface = remap_signature(signature, |n| rebase(n, local_offsets[i]));
                    let width = |n| result.widths.get(&rebase(n, base)).copied();
                    let projected = summary::project(&region, &solved, &interface, width, limit)?;
                    if uses[i] != 0 {
                        summaries[i] = Some(projected);
                    } else if let Some((_, out)) = &mut exports {
                        out.insert(addresses[i], Scheme {
                            interface: known[&addresses[i]].clone(),
                            constraints: projected,
                        });
                    }
                }
            }
            solved.types
        } else {
            solve::solve(&region)?
        };
        if base != 0 {
            for ty in &mut types {
                ty.field_origins = std::mem::take(&mut ty.field_origins)
                    .into_iter()
                    .map(|((f, n), w)| ((f, rebase(n, base)), w))
                    .collect();
                for witnesses in ty.fields.values_mut() {
                    *witnesses = std::mem::take(witnesses)
                        .into_iter()
                        .map(|n| rebase(n, base))
                        .collect();
                }
            }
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
