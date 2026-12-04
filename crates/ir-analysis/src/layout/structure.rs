use crate::model::{Field, Inferred, Node, SketchFields};
use ir_core::ast::Width;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Label {
    Field(Field),
    Indexed(i64, Field),
}

/// One row per shared sketch and distinct effective structural overlay.
/// Equal targets and witnesses on a label are independent concerns: two
/// raw targets can stand for the same scalar leaf in the structural graph.
pub(super) struct FixedRows<'a> {
    node_rows: Vec<usize>,
    representatives: Vec<Option<&'a Inferred>>,
}

type Overlay = (Option<*const SketchFields>, Vec<(Field, usize)>);

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum TargetSet {
    One(Node),
    Many(Vec<Node>),
}

impl TargetSet {
    fn new(raw: &BTreeSet<Node>, canonical: &[Node]) -> Self {
        // A shared label shadowed everywhere need not have been visited by
        // effective field validation. Keep its missing raw identity distinct.
        let mut targets = raw
            .iter()
            .map(|&target| canonical.get(target.0).copied().unwrap_or(target));
        let Some(first) = targets.next() else {
            return Self::Many(Vec::new());
        };
        let Some(second) = targets.find(|&target| target != first) else {
            return Self::One(first);
        };
        let mut unique = vec![first, second];
        unique.extend(targets);
        unique.sort_unstable();
        unique.dedup();
        Self::Many(unique)
    }
}

impl<'a> FixedRows<'a> {
    pub fn new(grounded: impl Iterator<Item = (bool, &'a Inferred)>, canonical: &[Node]) -> Self {
        let mut interned = BTreeMap::<Overlay, usize>::new();
        let mut shared_targets = BTreeMap::new();
        let mut target_sets = BTreeMap::new();
        let mut targets_id = |targets: &BTreeSet<Node>| {
            let next = target_sets.len();
            *target_sets
                .entry(TargetSet::new(targets, canonical))
                .or_insert(next)
        };
        let mut representatives = vec![None];
        let node_rows = grounded
            .map(|(pointer, ty)| {
                if !pointer {
                    return 0;
                }
                let shared = ty.inherited_fields();
                let identity = shared.map(Arc::as_ptr);
                let mut overrides = Vec::new();
                for (&field, targets) in &ty.own_fields().targets {
                    if let Some(default) = shared.and_then(|s| s.targets.get(&field)) {
                        if targets != default {
                            let own = targets_id(targets);
                            let inherited = *shared_targets
                                .entry((identity, field))
                                .or_insert_with(|| targets_id(default));
                            if own != inherited {
                                overrides.push((field, own));
                            }
                        }
                    } else {
                        overrides.push((field, targets_id(targets)));
                    }
                }
                if shared.is_none() && overrides.is_empty() {
                    return 0;
                }
                *interned
                    .entry((identity, overrides))
                    .or_insert_with(|| {
                        let row = representatives.len();
                        representatives.push(Some(ty));
                        row
                    })
            })
            .collect();
        Self {
            node_rows,
            representatives,
        }
    }

    pub fn row(&self, node: usize) -> usize {
        self.node_rows[node]
    }

    pub fn is_empty(&self, node: usize) -> bool {
        self.row(node) == 0
    }

    pub fn fields(&self, row: usize) -> impl Iterator<Item = (&'a Field, &'a BTreeSet<Node>)> {
        self.representatives[row].into_iter().flat_map(Inferred::fields)
    }

    pub fn field(&self, row: usize, field: &Field) -> Option<&'a BTreeSet<Node>> {
        self.representatives[row]?.field(field)
    }
}

pub(super) type Key = (Option<Width>, bool, Option<Node>);
type Edge = (Label, Node);
type Signature = Vec<(Label, usize)>;

/// Known-width non-opaque leaves have no successors, hence the same width
/// proves structural equivalence without inspecting any inherited map.
pub(super) fn canonical_targets(keys: &[Key]) -> Vec<Node> {
    let mut leaves = BTreeMap::new();
    keys.iter()
        .enumerate()
        .map(|(i, &(width, leaf, opaque))| {
            if leaf && opaque.is_none() {
                *leaves.entry(width).or_insert(Node(i))
            } else {
                Node(i)
            }
        })
        .collect()
}

/// Raw nodes with the same initial color and the same labeled outgoing
/// edges (up to known equivalent leaves) are already bisimilar. Refine this
/// quotient, not every inheritor. Raw nodes retain their displayed identities.
struct Quotient<'a> {
    fixed: &'a FixedRows<'a>,
    indexed: &'a [Vec<Edge>],
    vertices: Vec<(usize, Key)>,
    nodes: Vec<Node>,
}

impl<'a> Quotient<'a> {
    fn new(
        fixed: &'a FixedRows<'a>,
        indexed: &'a [Vec<Edge>],
        keys: impl Iterator<Item = Key>,
    ) -> Self {
        let mut interned = BTreeMap::<(Key, usize, &[Edge]), Node>::new();
        let mut vertices = Vec::new();
        let nodes = keys
            .enumerate()
            .map(|(i, key)| {
                let mut insert = || {
                    let vertex = Node(vertices.len());
                    vertices.push((i, key));
                    vertex
                };
                // Opaque leaves never share a color; retaining a map entry for them
                // could only grow the interner, not compact it.
                if key.2.is_some() {
                    return insert();
                }
                *interned
                    .entry((key, fixed.row(i), &indexed[i]))
                    .or_insert_with(insert)
            })
            .collect();
        Self {
            fixed,
            indexed,
            vertices,
            nodes,
        }
    }

    fn successors(&self, vertex: usize) -> impl Iterator<Item = Edge> + '_ {
        let (raw, _) = self.vertices[vertex];
        self.fixed
            .fields(self.fixed.row(raw))
            .flat_map(|(&field, targets)| {
                targets
                    .iter()
                    .map(move |&target| (Label::Field(field), target))
            })
            .chain(self.indexed[raw].iter().copied())
            .map(|(label, target)| (label, self.nodes[target.0]))
    }
}

pub(super) fn bisimulation(
    fixed: &FixedRows<'_>,
    indexed: &[Vec<Edge>],
    keys: impl Iterator<Item = Key>,
) -> Vec<usize> {
    let graph = Quotient::new(fixed, indexed, keys);
    let colors = refine(&graph);
    graph.nodes.into_iter().map(|node| colors[node.0]).collect()
}

#[derive(Default)]
struct Class {
    members: Vec<Node>,
    signature: Signature,
}

// Refine each class by the set of labeled successor classes (multiplicity is irrelevant).
// A split invalidates only predecessors of members whose colors changed. Retaining the
// largest member set under the old color bounds recolorings per node logarithmically.
fn refine(graph: &Quotient<'_>) -> Vec<usize> {
    let count = graph.vertices.len();
    let mut initial = BTreeMap::new();
    let mut classes = Vec::<Class>::new();
    let mut colors = Vec::with_capacity(count);
    let mut positions = Vec::with_capacity(count);
    for (i, &(_, key)) in graph.vertices.iter().enumerate() {
        let color = *initial.entry(key).or_insert_with(|| {
            let color = classes.len();
            classes.push(Class::default());
            color
        });
        colors.push(color);
        positions.push(classes[color].members.len());
        classes[color].members.push(Node(i));
    }
    drop(initial);
    let mut preds = vec![Vec::new(); count];
    let mut pending = vec![false; count];
    let mut dirty = vec![Vec::new(); classes.len()];
    let mut queue = VecDeque::new();
    for (i, &(_, (_, leaf, _))) in graph.vertices.iter().enumerate() {
        let color = colors[i];
        if leaf || classes[color].members.len() == 1 {
            continue;
        }
        for (_, target) in graph.successors(i) {
            // Multiple labels and raw targets can refer to the same vertex.
            let sources = &mut preds[target.0];
            if sources.last() != Some(&Node(i)) {
                sources.push(Node(i));
            }
        }
        pending[i] = true;
        if dirty[color].is_empty() {
            queue.push_back(color);
        }
        dirty[color].push(Node(i));
    }

    while let Some(color) = queue.pop_front() {
        let mut changes = BTreeMap::<Signature, Vec<Node>>::new();
        let mut unchanged = classes[color].members.len();
        for node in dirty[color].drain(..) {
            pending[node.0] = false;
            let mut signature: Signature = graph
                .successors(node.0)
                .map(|(label, target)| (label, colors[target.0]))
                .collect();
            signature.sort_unstable();
            signature.dedup();
            if signature != classes[color].signature {
                changes.entry(signature).or_default().push(node);
                unchanged -= 1;
            }
        }
        if changes.is_empty() {
            continue;
        }
        if unchanged == 0 && changes.len() == 1 {
            classes[color].signature = changes.into_keys().next().expect("one class signature");
            continue;
        }
        let first = classes.len();
        let keep = changes
            .values()
            .enumerate()
            .max_by_key(|(_, nodes)| nodes.len())
            .filter(|(_, nodes)| nodes.len() > unchanged)
            .map(|(i, _)| i);
        for nodes in changes.values() {
            for node in nodes {
                let at = positions[node.0];
                let members = &mut classes[color].members;
                members.swap_remove(at);
                if let Some(swapped) = members.get(at) {
                    positions[swapped.0] = at;
                }
            }
        }
        for (i, (signature, members)) in changes.into_iter().enumerate() {
            for (at, node) in members.iter().enumerate() {
                positions[node.0] = at;
            }
            let class = Class { signature, members };
            if keep == Some(i) {
                let previous = std::mem::replace(&mut classes[color], class);
                if !previous.members.is_empty() {
                    classes.push(previous);
                }
            } else {
                classes.push(class);
            }
        }
        dirty.resize_with(classes.len(), Vec::new);
        for (new_color, class) in classes.iter().enumerate().skip(first) {
            for node in &class.members {
                colors[node.0] = new_color;
            }
        }
        for class in &classes[first..] {
            for node in &class.members {
                for &pred in &preds[node.0] {
                    let pred_color = colors[pred.0];
                    if !pending[pred.0] && classes[pred_color].members.len() > 1 {
                        pending[pred.0] = true;
                        if dirty[pred_color].is_empty() {
                            queue.push_back(pred_color);
                        }
                        dirty[pred_color].push(pred);
                    }
                }
            }
        }
    }
    colors
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AccessKind, Graph, solve::solve};

    #[test]
    fn refinement_visits_shared_rows_and_matching_overrides_once() -> Result<(), String> {
        let mut graph = Graph::default();
        let [source, first, second] = std::array::from_fn(|_| graph.fresh());
        let load = |offset| Field {
            offset,
            width: Width::B32,
            access: AccessKind::Load,
            big_endian: false,
        };
        for i in 0..24 {
            graph.field(source, load(i * 4), first);
        }
        graph.field(source, load(0), second);
        let mut recipients = Vec::new();
        for i in 0..48 {
            let recipient = graph.fresh();
            graph.flow(source, recipient);
            match i % 3 {
                1 => {
                    let scalar_alias = graph.fresh();
                    graph.field(recipient, load(4), scalar_alias);
                }
                2 => graph.field(recipient, load(0), second),
                _ => {}
            }
            recipients.push(recipient);
        }
        let types = solve(&graph)?;
        assert_eq!(
            types[recipients[0].0].inheritance_key(),
            types[recipients[3].0].inheritance_key(),
        );
        assert!(types[recipients[0].0].inheritance_key().is_some());

        let keys: Vec<_> = types
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let width = if i == second.0 { Width::B16 } else { Width::B32 };
                (Some(width), ty.fields().next().is_none(), None)
            })
            .collect();
        let canon = canonical_targets(&keys);
        let fixed = FixedRows::new(types.iter().map(|ty| (true, ty)), &canon);
        assert_eq!(fixed.representatives.len(), 3); // empty sentinel and two fixed rows
        assert_eq!(fixed.row(source.0), fixed.row(recipients[0].0));
        assert_eq!(fixed.row(source.0), fixed.row(recipients[1].0));
        assert_ne!(fixed.row(source.0), fixed.row(recipients[2].0));

        let indexed = vec![vec![]; types.len()];
        let quotient = Quotient::new(&fixed, &indexed, keys.into_iter());
        assert_eq!(quotient.vertices.len(), 4);
        let distinct_edges = |source: Node| {
            quotient
                .successors(quotient.nodes[source.0].0)
                .collect::<BTreeSet<_>>()
                .len()
        };
        assert_eq!(distinct_edges(source), 25);
        assert_eq!(distinct_edges(recipients[2]), 24);
        let colors = refine(&quotient);
        for (i, node) in recipients.into_iter().enumerate() {
            assert_eq!(
                colors[quotient.nodes[node.0].0] == colors[quotient.nodes[source.0].0],
                i % 3 != 2,
            );
        }
        Ok(())
    }
}
