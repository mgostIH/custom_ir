use super::components;
use crate::{
    AnalysisBudget, AnalysisError, Signature,
    model::{Affine, AffineKind, Claim, Field, Graph, Node, Tag, TransferSites, Witnesses},
    solve::{Disjoint, Saturation},
};
use ir_core::ast::Width;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Summary {
    pub graph: PackedGraph,
    pub signature: Signature,
    /// Definition widths of projected ports, including instantiated callee ports.
    pub widths: BTreeMap<Node, Width>,
    /// Derived from the region without some oversized callee instances
    /// (see `module::MAX_SUMMARY_NODES`), not from the full region.
    pub reduced: bool,
    /// Analysis or an import widened shifting affine walks.
    pub widened: bool,
    /// Whether this projection rests on a proved-receipt bound.
    pub proved_receipt: bool,
}

type FieldRow = (Node, Field, Node);

/// Read-only relations in canonical key order. Frozen schemes never insert,
/// remove or seek copy/field edges: callers replay them in one pass.
#[derive(Default)]
pub(super) struct PackedGraph {
    pub count: usize,
    pub subtypes: Box<[(Node, Node)]>,
    pub fields: Box<[FieldRow]>,
    pub affines: Box<[Affine]>,
    requires: Box<[(Node, Tag)]>,
    produces: Box<[(Node, Tag)]>,
    pub tag_origins: Box<[((Node, Claim), Witnesses)]>,
    field_origins: Box<[(FieldRow, Witnesses)]>,
    pub transfer_sites: TransferSites,
    pub extensions: Box<[(Node, Node, Tag)]>,
}

impl From<Graph> for PackedGraph {
    fn from(g: Graph) -> Self {
        Self {
            count: g.count,
            subtypes: g.subtypes.into_iter().collect(),
            fields: g.fields.into_iter().collect(),
            affines: g.affines.into_iter().collect(),
            requires: g.requires.into_iter().collect(),
            produces: g.produces.into_iter().collect(),
            tag_origins: g.tag_origins.into_iter().collect(),
            field_origins: g.field_origins.into_iter().collect(),
            transfer_sites: g.transfer_sites,
            extensions: g.extensions.into_iter().collect(),
        }
    }
}

impl PackedGraph {
    pub(super) fn field_origins(&self, row: FieldRow) -> Option<&Witnesses> {
        self.field_origins.binary_search_by_key(&row, |&(key, _)| key)
            .ok().map(|i| &self.field_origins[i].1)
    }

    pub(super) fn append_to(&self, g: &mut Graph, limit: usize) -> Result<usize, AnalysisError> {
        let offset = super::reserve_nodes(g, self.count, limit)?;
        let v = |n: Node| super::rebase(n, offset);
        g.subtypes.extend(self.subtypes.iter().map(|&(a, b)| (v(a), v(b))));
        g.fields.extend(self.fields.iter().map(|&(a, f, b)| (v(a), f, v(b))));
        g.requires.extend(self.requires.iter().map(|&(a, t)| (v(a), t)));
        g.produces.extend(self.produces.iter().map(|&(a, t)| (v(a), t)));
        g.tag_origins.extend(self.tag_origins.iter().map(|((n, c), w)| ((v(*n), *c), w.clone())));
        g.field_origins.extend(self.field_origins.iter().map(|((a, f, b), w)| ((v(*a), *f, v(*b)), w.clone())));
        g.affines.extend(self.affines.iter().map(|a| Affine { base: v(a.base), result: v(a.result), ..*a }));
        g.extensions.extend(self.extensions.iter().map(|&(a, b, t)| (v(a), v(b), t)));
        super::merge_transfers(&mut g.transfer_sites, &self.transfer_sites);
        Ok(offset)
    }
}

/// Eliminate body-local transit nodes. Field witnesses and affine edges are kept as
/// constraints, not inferred sketches: replaying a sketch as an observation would
/// conflate opposing variance, and replaying widened fields could unwind a cycle again.
pub(super) fn project(
    g: &Graph,
    solved: &Saturation<'_>,
    interface: &Signature,
    width: impl Fn(Node) -> Option<Width>,
    limit: usize,
) -> Result<Summary, AnalysisError> {
    // Machine call sites can only bind ABI registers. Explicit SSA parameters and
    // returns are still exposed on Analysis::signatures for the original function.
    let roots: BTreeSet<_> = interface
        .inputs
        .values()
        .chain(interface.outputs.values())
        .copied()
        .collect();
    if roots.is_empty() {
        return Ok(Summary::default());
    }
    let mut out = Graph::default();

    // Solved subtypes may name closure hubs: they only relay (weak) reachability.
    let mut connected = Disjoint::new(solved.nodes);
    let mut reverse = (!g.affines.is_empty()).then(|| vec![Vec::new(); solved.nodes]);
    for (a, b) in solved
        .subtypes
        .iter()
        .copied()
        .chain(g.affines.iter().map(|a| (a.base, a.result)))
    {
        connected.join(a.0, b.0);
        if let Some(reverse) = &mut reverse { reverse[b.0].push(a.0); }
    }
    for &(base, _, target) in &g.fields {
        connected.join(base.0, target.0);
    }
    let mut reachable = vec![false; solved.nodes];
    for root in &roots { reachable[connected.find(root.0)] = true; }
    let reachable: Vec<_> = (0..g.count).map(|i| reachable[connected.find(i)]).collect();
    drop(connected);
    let mut live = vec![false; g.count];
    for &root in &roots {
        live[root.0] = true;
    }
    for &(base, _, target) in &g.fields {
        if reachable[base.0] {
            live[base.0] = true;
            live[target.0] = true;
        }
    }
    let affines = reverse.map_or_else(Vec::new, |reverse| {
        let returns_to_interface = self::reachable(
            &reverse, live.iter().enumerate().filter_map(|(n, &yes)| yes.then_some(n)),
        );
        g.affines.iter().copied()
            .filter(|a| reachable[a.base.0] && returns_to_interface[a.result.0])
            .collect()
    });
    for a in &affines {
        live[a.base.0] = true;
        live[a.result.0] = true;
    }
    let extensions = project_extensions(g, solved, &live);
    for &(narrow, wide, _) in &extensions {
        live[narrow.0] = true;
        live[wide.0] = true;
    }
    let mut ports = vec![None; g.count];
    for (n, &keep) in live.iter().enumerate() {
        if keep {
            ports[n] = Some(out.fresh());
        }
    }
    for observation @ &(base, field, target) in &g.fields {
        if let (Some(base), Some(target)) = (ports[base.0], ports[target.0]) {
            let projected = (base, field, target);
            out.fields.insert(projected);
            if let Some(origins) = g.field_origins.get(observation) {
                out.field_origins.insert(projected, origins.clone());
            }
        }
    }
    for (node, port) in ports.iter().copied().enumerate() {
        if let Some(port) = port {
            for (&claim, origins) in &solved.types[node].evidence {
                // Projected seeds always carry an explicit claim. Do not
                // construct bare tags just to discard them after compaction.
                out.tag_origins.insert((port, claim), origins.clone());
                if claim.tag == Tag::CodePointer {
                    for origin in origins.iter() {
                        if let Some(uses) = g.transfer_sites.get(origin) {
                            out.transfer_sites.entry(*origin).or_insert_with(|| uses.clone());
                        }
                    }
                }
            }
        }
    }
    for a in affines {
        if let (Some(base), Some(result)) = (ports[a.base.0], ports[a.result.0]) {
            out.affines
                .insert(crate::model::Affine { base, result, ..a });
        }
    }
    for (narrow, wide, tag) in extensions {
        if let (Some(narrow), Some(wide)) = (ports[narrow.0], ports[wide.0]) {
            out.extensions.insert((narrow, wide, tag));
        }
    }
    project_subtypes(g, &ports, &mut out, limit)?;
    let pinned: Vec<_> = roots.iter().filter_map(|n| ports[n.0]).collect();
    let mut port_widths = vec![None; out.count];
    for (n, &port) in ports.iter().enumerate() {
        if let Some(port) = port {
            port_widths[port.0] = width(Node(n));
        }
    }
    let colors = share_witnesses(&out, &pinned, &port_widths);
    let map = |n: Node| {
        ports[n.0]
            .map(|p| colors[p.0])
            .ok_or_else(|| AnalysisError::Internal("missing interface port".into()))
    };
    let signature = Signature {
        inputs: interface
            .inputs
            .iter()
            .map(|(&r, &n)| Ok((r, map(n)?)))
            .collect::<Result<_, AnalysisError>>()?,
        outputs: interface
            .outputs
            .iter()
            .map(|(&r, &n)| Ok((r, map(n)?)))
            .collect::<Result<_, AnalysisError>>()?,
        ..Signature::default()
    };
    let mut graph = remap(out, &colors);
    compact_scalar_seeds(&mut graph);
    let widths = colors.into_iter().zip(port_widths)
        .filter_map(|(node, width)| Some((node, width?)))
        .collect();
    Ok(Summary { graph: graph.into(), signature, widths, ..Summary::default() })
}

fn claim_bit(c: Claim) -> u32 {
    1 << ((c.direction as usize * 2 + c.strength as usize) * 8 + c.tag as usize)
}

/// Solving the body also propagated scalar claims *between* its surviving
/// ports. Do not retain and instantiate the same evidence at every transit
/// port. Only discharge a seed against an actual retained subtype edge and
/// an identical claim/witness set; monotone top-k union remains exact when
/// a caller adds constraints. Ascending subtype IDs orient the justifications
/// acyclically (in reverse order for requirements), even on recursive types.
fn compact_scalar_seeds(graph: &mut Graph) {
    use crate::model::Direction;
    if graph.tag_origins.is_empty() || graph.subtypes.is_empty() { return; }
    let mut offsets = vec![0; graph.count + 1];
    let seeds: Vec<_> = graph.tag_origins.iter().map(|(&(n, claim), witnesses)| {
        offsets[n.0 + 1] += 1;
        (claim, witnesses)
    }).collect();
    for i in 0..graph.count {
        offsets[i + 1] += offsets[i];
    }
    let at = |n: Node| &seeds[offsets[n.0]..offsets[n.0 + 1]];
    let mut redundant = vec![0u32; graph.count];
    for &(sub, sup) in &graph.subtypes {
        if sub >= sup { continue; }
        for (src, dst, direction) in [(sub, sup, Direction::Produces), (sup, sub, Direction::Requires)] {
            let dst_seeds = at(dst);
            if dst_seeds.is_empty() { continue; }
            for &(claim, evidence) in at(src) {
                if claim.direction == direction && redundant[dst.0] & claim_bit(claim) == 0
                    && let Ok(i) = dst_seeds.binary_search_by_key(&claim, |&(c, _)| c)
                    && dst_seeds[i].1 == evidence
                {
                    redundant[dst.0] |= claim_bit(claim);
                }
            }
        }
    }
    graph.tag_origins.retain(|&(n, c), _| redundant[n.0] & claim_bit(c) == 0);
}

fn reachable(edges: &[Vec<usize>], seeds: impl IntoIterator<Item = usize>) -> Vec<bool> {
    let mut seen = vec![false; edges.len()];
    let mut pending = Vec::new();
    for seed in seeds {
        if !std::mem::replace(&mut seen[seed], true) {
            pending.push(seed);
        }
    }
    while let Some(node) = pending.pop() {
        for &next in &edges[node] {
            if !std::mem::replace(&mut seen[next], true) {
                pending.push(next);
            }
        }
    }
    seen
}

// An external use can traverse an extension only on a same-tag demand path
// between live ports. Uses terminating in the body are already solved evidence.
fn project_extensions(g: &Graph, solved: &Saturation<'_>, live: &[bool]) -> Vec<(Node, Node, Tag)> {
    let mut out = Vec::new();
    for tag in [Tag::Signed, Tag::Unsigned] {
        let extensions = || g.extensions.iter().copied().filter(|&(_, _, t)| t == tag);
        if extensions().next().is_none() {
            continue;
        }
        let mut forward = vec![vec![]; solved.nodes];
        let mut reverse = vec![vec![]; solved.nodes];
        for (narrow, wide) in solved
            .subtypes
            .iter()
            .copied()
            .chain(extensions().map(|(narrow, wide, _)| (narrow, wide)))
        {
            forward[narrow.0].push(wide.0);
            reverse[wide.0].push(narrow.0);
        }
        let live_ports = || {
            live.iter()
                .enumerate()
                .filter_map(|(n, &set)| set.then_some(n))
        };
        let from_port = reachable(&forward, live_ports());
        let to_port = reachable(&reverse, live_ports());
        out.extend(
            extensions().filter(|&(narrow, wide, _)| from_port[narrow.0] && to_port[wide.0]),
        );
    }
    out
}

/// Total input edges and attempted bypass edges in one projection.
const PROJECTION_STEPS: usize = 16_000_000;

/// Preserve directed transit, common subtypes for store/load interaction, and
/// weak connectivity for shape inheritance, without keeping the original SSA graph.
fn project_subtypes(
    g: &Graph,
    ports: &[Option<Node>],
    out: &mut Graph,
    limit: usize,
) -> Result<(), AnalysisError> {
    project_subtypes_within(g, ports, out, limit, PROJECTION_STEPS)
}

fn project_subtypes_within(
    g: &Graph,
    ports: &[Option<Node>],
    out: &mut Graph,
    limit: usize,
    steps: usize,
) -> Result<(), AnalysisError> {
    let mut remaining = steps;
    let mut charge = |n| {
        remaining = remaining.checked_sub(n).ok_or(AnalysisBudget::SummaryWork)?;
        Ok::<(), AnalysisBudget>(())
    };
    let mut reverse = vec![Neighbors::default(); g.count];
    let mut weak = Disjoint::new(g.count);
    for (a, b) in g.subtypes.iter().copied().chain(
        g.affines
            .iter()
            .filter(|a| a.identity())
            .map(|a| (a.base, a.result)),
    ) {
        charge(1)?;
        reverse[b.0].insert(a.0);
        weak.join(a.0, b.0);
    }
    let mut reaches = vec![false; g.count];
    let mut pending = Vec::new();
    for (n, port) in ports.iter().enumerate() {
        if port.is_some() {
            reaches[n] = true;
            pending.push(n);
        }
    }
    while let Some(node) = pending.pop() {
        for parent in reverse[node].iter() {
            if !std::mem::replace(&mut reaches[parent], true) {
                pending.push(parent);
            }
        }
    }
    // Keep outgoing sets only for demand-reachable nodes. Dense slot order is
    // original node order, as is the contraction loop below.
    let mut slot = vec![0; g.count];
    let mut reached = Vec::new();
    let mut pred = reverse;
    for (n, demand) in reaches.into_iter().enumerate() {
        if demand {
            slot[n] = reached.len();
            reached.push(n);
        } else {
            pred[n] = Neighbors::Empty;
        }
    }
    let mut kept: Vec<_> = reached.iter().map(|&n| ports[n]).collect();
    let mut succ = vec![Neighbors::default(); reached.len()];
    for (i, &b) in reached.iter().enumerate() {
        pred[b].remove(b);
        for a in pred[b].iter() { succ[slot[a]].insert(i); }
    }
    // Measure degrees in the current graph: earlier contractions can turn
    // two small diamonds into a much larger product.
    for (i, &v) in reached.iter().enumerate() {
        if kept[i].is_some() { continue; }
        let (p, s) = (pred[v].len(), succ[i].len());
        // A common lower bound is itself a witness for store/load interaction.
        // Preserve the transit node instead of materializing a larger product.
        if (p == 0 && s > 1) || p.saturating_mul(s) > p.saturating_add(s) {
            kept[i] = Some(fresh(out, limit)?);
            continue;
        }
        let before = std::mem::take(&mut pred[v]);
        let after = std::mem::take(&mut succ[i]);
        charge(p * s)?;
        for b in after.iter() { pred[reached[b]].remove(v); }
        for a in before.iter() {
            let a_slot = slot[a];
            succ[a_slot].remove(i);
            for b in after.iter() {
                if a_slot != b && succ[a_slot].insert(b) { pred[reached[b]].insert(a); }
            }
        }
    }
    drop(pred);
    for (a, after) in succ.into_iter().enumerate() {
        if let Some(from) = kept[a] {
            for b in after.iter() { out.flow(from, kept[b].expect("retained successor")); }
        }
    }

    // A common supertype without observations has no variance of its own. Use
    // one only when an original weak component would otherwise be disconnected.
    let mut projected = Disjoint::new(out.count);
    for &(a, b) in &out.subtypes {
        projected.join(a.0, b.0);
    }
    let mut weak_ports: Vec<_> = reached.into_iter().zip(kept).filter_map(|(old, port)| {
        let port = port?;
        Some((weak.find(old), projected.find(port.0), old, port))
    }).collect();
    weak_ports.sort_unstable();
    for parts in weak_ports.chunk_by(|a, b| a.0 == b.0) {
        // Keep the last original node as representative, as before.
        if parts[0].1 == parts[parts.len() - 1].1 { continue; }
        let hub = fresh(out, limit)?;
        for part in parts.chunk_by(|a, b| a.1 == b.1) {
            out.flow(part[part.len() - 1].3, hub);
        }
    }
    Ok(())
}

/// Most transit nodes have at most one neighbor in each direction. Keep those
/// edges inline, while retaining ordered, logarithmic updates at fan-out hubs.
#[derive(Clone, Default)]
enum Neighbors {
    #[default]
    Empty,
    One(usize),
    Many(BTreeSet<usize>),
}

impl Neighbors {
    fn len(&self) -> usize {
        match self { Self::Empty => 0, Self::One(_) => 1, Self::Many(neighbors) => neighbors.len() }
    }

    fn insert(&mut self, node: usize) -> bool {
        *self = match self {
            Self::Empty => Self::One(node),
            Self::One(other) if *other == node => return false,
            Self::One(other) => Self::Many(BTreeSet::from([*other, node])),
            Self::Many(neighbors) => return neighbors.insert(node),
        };
        true
    }

    fn remove(&mut self, node: usize) {
        match self {
            Self::One(other) if *other == node => *self = Self::Empty,
            Self::Many(neighbors) => { neighbors.remove(&node); }
            Self::Empty | Self::One(_) => {}
        }
    }

    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        let (one, many) = match self {
            Self::Empty => (None, None),
            Self::One(node) => (Some(*node), None),
            Self::Many(neighbors) => (None, Some(neighbors.iter())),
        };
        one.into_iter().chain(many.into_iter().flatten().copied())
    }
}

fn fresh(g: &mut Graph, limit: usize) -> Result<Node, AnalysisError> {
    if g.count >= limit {
        return Err(AnalysisBudget::SummaryNode.into());
    }
    Ok(g.fresh())
}


#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Link {
    Sub(bool),
    Field(bool, Field),
    Affine(bool, i64, Width, AffineKind),
    Extension(bool, Tag),
}

/// Equivalent anonymous witnesses may be shared inside a scheme. Both directions of
/// every relation and distinct interface colors matter: e.g. equally typed fields of
/// disconnected arguments are not equivalent. Each separate instantiation is fresh.
fn share_witnesses(g: &Graph, roots: &[Node], widths: &[Option<Width>]) -> Vec<Node> {
    let identity = || (0..g.count).map(Node).collect();
    if g.count == roots.len() { return identity(); }
    let mut pins = vec![None; g.count];
    for &n in roots {
        pins[n.0] = Some(n);
    }
    // Caller constraints can close a cycle through an affine edge after
    // projection, and the affine solver counts its distinct sources, including
    // in that new cycle. A caller adds edges only at interface ports and at
    // field targets (the closure pairs targets, never bases), so such a cycle
    // leaves the summary at one of those nodes and re-enters at one. Pin the
    // endpoints of affine edges on a directed path between them, and an affine
    // endpoint that itself lies on a directed path between interface ports;
    // an acyclic field-offset chain hanging off a port stays shareable.
    //
    // Known limit (as before): the exact walk is a simple path per cycle, so
    // merging two equivalent copy nodes or field targets on a cycle that a
    // caller closes with its own shifting edges can widen that walk sooner.
    // That only omits rows. Pinning every such node (every field target)
    // would keep exponentially many witnesses in call-graph diamonds.
    if !g.affines.is_empty() {
        let mut values = vec![Vec::new(); g.count];
        for &(a, b) in &g.subtypes { values[a.0].push(b.0); }
        for a in &g.affines { values[a.base.0].push(a.result.0); }
        let mut reverse = vec![Vec::new(); g.count];
        for (a, successors) in values.iter().enumerate() {
            for &b in successors {
                reverse[b].push(a);
            }
        }
        let attached = || roots.iter().map(|n| n.0).chain(g.fields.iter().map(|&(_, _, t)| t.0));
        let entered = reachable(&values, attached());
        let leaves = reachable(&reverse, attached());
        let from_port = reachable(&values, roots.iter().map(|n| n.0));
        let to_port = reachable(&reverse, roots.iter().map(|n| n.0));
        let between_ports = |n: Node| from_port[n.0] && to_port[n.0];
        for affine in &g.affines {
            let on_path = entered[affine.base.0] && leaves[affine.result.0];
            for n in [affine.base, affine.result] {
                if on_path || between_ports(n) {
                    pins[n.0] = Some(n);
                }
            }
        }
        // Widening distinguishes entries and ranks in a cycle. Keep the
        // original value states even when the labels coincide.
        for cycle in components::callee_first(&values) {
            if cycle.len() > 1 || values[cycle[0]].contains(&cycle[0]) {
                for n in cycle {
                    pins[n] = Some(Node(n));
                }
            }
        }
    }
    if pins.iter().all(Option::is_some) { return identity(); }
    // A pin is already a singleton partition: it will never be refined.
    // Unpinned neighbors still see the pin's distinct color.
    let mut relations = vec![Vec::new(); g.count];
    let mut add_edge = |a: Node, b: Node, forward, backward| {
        if pins[a.0].is_none() { relations[a.0].push((forward, b)); }
        if pins[b.0].is_none() { relations[b.0].push((backward, a)); }
    };
    for &(a, b) in &g.subtypes {
        add_edge(a, b, Link::Sub(true), Link::Sub(false));
    }
    for &(base, field, target) in &g.fields {
        add_edge(base, target, Link::Field(true, field), Link::Field(false, field));
    }
    for a in &g.affines {
        add_edge(a.base, a.result,
            Link::Affine(true, a.delta, a.width, a.kind),
            Link::Affine(false, a.delta, a.width, a.kind));
    }
    for &(narrow, wide, tag) in &g.extensions {
        add_edge(narrow, wide, Link::Extension(true, tag), Link::Extension(false, tag));
    }
    let mut evidence = vec![0u32; g.count];
    for &(node, claim) in g.tag_origins.keys() {
        evidence[node.0] |= claim_bit(claim);
    }
    let keys = pins.into_iter().zip(evidence).zip(widths).enumerate()
        .map(|(i, key)| (key, relations[i].is_empty()));
    let colors = crate::partition::refine(keys, |i| relations[i].iter().copied());
    // Number by first original node, independently of worklist order.
    let mut ids = vec![None; g.count];
    let mut next = 0;
    colors.into_iter().map(|color| *ids[color].get_or_insert_with(|| {
        let id = Node(next);
        next += 1;
        id
    })).collect()
}

fn remap(g: Graph, v: &[Node]) -> Graph {
    if v.iter().enumerate().all(|(i, n)| i == n.0) { return g; }
    let mut out = Graph {
        count: v.iter().map(|n| n.0 + 1).max().unwrap_or(0),
        transfer_sites: g.transfer_sites,
        ..Graph::default()
    };
    for (a, b) in g.subtypes {
        out.flow(v[a.0], v[b.0]);
    }
    out.fields
        .extend(g.fields.into_iter().map(|(a, f, b)| (v[a.0], f, v[b.0])));
    out.requires
        .extend(g.requires.into_iter().map(|(a, t)| (v[a.0], t)));
    out.produces
        .extend(g.produces.into_iter().map(|(a, t)| (v[a.0], t)));
    out.affines
        .extend(g.affines.into_iter().map(|a| crate::model::Affine {
            base: v[a.base.0],
            result: v[a.result.0],
            ..a
        }));
    out.extensions.extend(
        g.extensions
            .into_iter()
            .map(|(narrow, wide, tag)| (v[narrow.0], v[wide.0], tag)),
    );
    for ((node, claim), origins) in g.tag_origins {
        out.tag_origins
            .entry((v[node.0], claim))
            .and_modify(|existing| {
                existing.merge(&origins);
            })
            .or_insert(origins);
    }
    if !out.transfer_sites.is_empty() {
        let retained: BTreeSet<_> = out.tag_origins.iter().filter(|((_, c), _)| c.tag == Tag::CodePointer)
            .flat_map(|(_, origins)| origins.iter().copied()).collect();
        out.transfer_sites.retain(|site, _| retained.contains(site));
    }
    for ((base, field, target), origins) in g.field_origins {
        out.field_origins
            .entry((v[base.0], field, v[target.0]))
            .and_modify(|existing| {
                existing.merge(&origins);
            })
            .or_insert(origins);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{model::AccessKind, solve};
    use ir_core::ast::RegId;

    #[test]
    fn projected_bounds_preserve_variance_without_using_shape_as_a_flow() -> Result<(), Box<dyn std::error::Error>> {
        for common_subtype in [false, true] {
            let mut raw = Graph::default();
            let a = raw.fresh();
            let b = raw.fresh();
            let local = raw.fresh();
            let transit = raw.fresh();
            if common_subtype {
                raw.flow(local, transit);
                raw.flow(transit, a);
                raw.flow(transit, b);
            } else {
                raw.flow(a, transit);
                raw.flow(b, transit);
                raw.flow(transit, local);
            }
            let interface = Signature {
                outputs: BTreeMap::from([(RegId(0), a), (RegId(1), b)]),
                ..Signature::default()
            };
            let Summary {
                graph: packed,
                signature,
                ..
            } = project(&raw, &solve::saturate(&raw)?, &interface, |_| None, 20)?;
            let mut graph = Graph::default();
            packed.append_to(&mut graph, 20)?;
            assert_eq!(graph.count, 3);
            let a = signature.outputs[&RegId(0)];
            let b = signature.outputs[&RegId(1)];
            let stored = graph.fresh();
            let loaded = graph.fresh();
            let store = Field {
                access: AccessKind::Store,
                offset: 4,
                width: Width::B32,
                big_endian: false,
            };
            let load = Field {
                access: AccessKind::Load,
                ..store
            };
            graph.field(a, store, stored);
            graph.field(b, load, loaded);
            graph.produce(stored, Tag::Signed);
            graph.require(loaded, Tag::Pointer);
            let types = solve::solve(&graph)?;
            assert!(types[a.0].field(&load).is_none());
            assert!(types[b.0].field(&store).is_none());
            let related = solve::solve_view(&graph, solve::FieldView::RelatedCandidate)?;
            assert!(related[a.0].field(&load).is_some());
            assert!(related[b.0].field(&store).is_some());
            assert_eq!(types[loaded.0].tags.contains(&Tag::Signed), common_subtype);
            assert_eq!(types[stored.0].tags.contains(&Tag::Pointer), common_subtype);
        }
        Ok(())
    }

    #[test]
    fn keeps_a_transit_hub_between_many_ports() -> Result<(), Box<dyn std::error::Error>> {
        const SIDE: usize = 40;
        let mut g = Graph::default();
        let v = g.fresh();
        let mut ports = vec![None; 1 + 2 * SIDE];
        let mut out = Graph::default();
        for i in 0..2 * SIDE {
            let n = g.fresh();
            if i < SIDE { g.flow(n, v) } else { g.flow(v, n) }
            ports[n.0] = Some(out.fresh());
        }
        project_subtypes_within(&g, &ports, &mut out, 1_000, 2 * SIDE)?;
        assert_eq!(out.subtypes.len(), 2 * SIDE);
        assert_eq!(out.count, 2 * SIDE + 1);
        let hub = Node(2 * SIDE);
        for i in 0..SIDE {
            assert!(out.subtypes.contains(&(Node(i), hub)));
            assert!(out.subtypes.contains(&(hub, Node(SIDE + i))));
        }
        // Fields supplied only by the caller: two ports above the retained hub
        // still meet, just as their original ports did before contraction.
        let store = Field { access: AccessKind::Store, offset: 4, width: Width::B32, big_endian: false };
        let load = Field { access: AccessKind::Load, ..store };
        for (graph, a, b) in [(&mut out, Node(SIDE), Node(SIDE+1)), (&mut g, Node(SIDE+1), Node(SIDE+2))] {
            let [stored, loaded] = std::array::from_fn(|_| graph.fresh());
            graph.field(a,store,stored);
            graph.field(b,load,loaded);
            graph.produce(stored,Tag::Signed);
            assert!(solve::solve(graph)?[loaded.0].tags.contains(&Tag::Signed));
        }
        Ok(())
    }

    #[test]
    fn shares_dead_end_offsets_but_not_affine_states_between_ports() {
        let affine = |base, result, delta| crate::model::Affine { base, result, delta, width: Width::B32, kind: AffineKind::Exact };
        // Ports B, D -> x, y -> A, C, where x and y are equal displacements of an
        // internal p: a caller joining A to B and C to D puts x and y on one cycle.
        let mut g = Graph::default();
        let [b, d, a, c, p, x, y] = std::array::from_fn(|_| g.fresh());
        for (from, to) in [(b, x), (d, x), (b, y), (d, y), (x, a), (x, c), (y, a), (y, c)] {
            g.flow(from, to);
        }
        g.affine(affine(p, x, 16));
        g.affine(affine(p, y, 16));
        // Two equal field-offset chains hanging off port B end in loads: no
        // caller edge can leave their displaced bases, so they may share.
        let load = Field { access: AccessKind::Load, offset: 0, width: Width::B8, big_endian: false };
        let [u, v, ut, vt] = std::array::from_fn(|_| g.fresh());
        g.affine(affine(b, u, 8));
        g.affine(affine(b, v, 8));
        g.field(u, load, ut);
        g.field(v, load, vt);
        let widths = vec![Some(Width::B32); g.count];
        let colors = share_witnesses(&g, &[b, d, a, c], &widths);
        assert_ne!(colors[x.0], colors[y.0]);
        assert_eq!(colors[u.0], colors[v.0]);
    }
}
