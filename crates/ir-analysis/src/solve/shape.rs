use super::{Projected, Subtypes};
use crate::model::{Field, Graph, Inferred, Node, Tag, Witnesses};
use std::{
    borrow::Cow,
    collections::{BTreeMap, btree_map::Entry},
};

pub(super) fn record(
    g: &Graph,
    subtypes: &Subtypes,
    projected: &Projected,
    types: &mut [Inferred],
) {
    let direct = || {
        g.fields
            .iter()
            .map(|observation| (observation, g.field_origins.get(observation)))
            .chain(
                projected
                    .direct
                    .iter()
                    .map(|(observation, origins)| (observation, Some(origins))),
            )
    };
    for (&(base, field, target), origins) in direct() {
        let ty = &mut types[base.0];
        ty.tags.insert(Tag::Pointer);
        ty.fields.entry(field).or_default().insert(target);
        if let Some(origins) = origins.filter(|set| !set.is_empty()) {
            match ty.field_origins.entry((field, target)) {
                Entry::Vacant(slot) => {
                    slot.insert(origins.clone());
                }
                Entry::Occupied(mut slot) => {
                    slot.get_mut().merge(origins);
                }
            }
        }
    }
    if subtypes.is_empty() && projected.inherited.is_empty() && projected.sketches.is_empty() {
        return;
    }

    // Subtyping inherits shape in both directions. Group exact observations only
    // within their solved weak component, then use them for absent labels. An own
    // field never receives another site's origins simply because their targets match.
    let mut components = Disjoint::new(g.count);
    for &(a, b) in subtypes {
        components.join(a.0, b.0);
    }
    type Targets<'a> = BTreeMap<Node, Option<Cow<'a, Witnesses>>>;
    let mut inherited: BTreeMap<usize, BTreeMap<Field, Targets<'_>>> = BTreeMap::new();
    let shape_only = projected.inherited.iter().chain(&projected.sketches);
    for (&(base, field, target), origins) in direct().chain(shape_only.map(|(o, w)| (o, Some(w)))) {
        let witnesses = inherited
            .entry(components.find(base.0))
            .or_default()
            .entry(field)
            .or_default()
            .entry(target)
            .or_default();
        if let Some(origins) = origins.filter(|set| !set.is_empty()) {
            match witnesses {
                Some(existing) if existing.as_ref() != origins => {
                    existing.to_mut().merge(origins);
                }
                Some(_) => {}
                None => *witnesses = Some(Cow::Borrowed(origins)),
            }
        }
    }
    for (node, ty) in types.iter_mut().enumerate() {
        if let Some(fields) = inherited.get(&components.find(node)) {
            for (&field, targets) in fields {
                if let Entry::Vacant(slot) = ty.fields.entry(field) {
                    slot.insert(targets.keys().copied().collect());
                    for (&target, origins) in targets {
                        if let Some(origins) = origins {
                            ty.field_origins
                                .insert((field, target), origins.as_ref().clone());
                        }
                    }
                }
            }
        }
    }
}

pub(crate) struct Disjoint {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl Disjoint {
    pub(crate) fn new(count: usize) -> Self {
        Self {
            parent: (0..count).collect(),
            size: vec![1; count],
        }
    }

    pub(crate) fn find(&mut self, mut n: usize) -> usize {
        while self.parent[n] != n {
            self.parent[n] = self.parent[self.parent[n]];
            n = self.parent[n];
        }
        n
    }

    pub(crate) fn join(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.find(a), self.find(b));
        if a != b {
            if self.size[a] < self.size[b] {
                std::mem::swap(&mut a, &mut b);
            }
            self.parent[b] = a;
            self.size[a] += self.size[b];
        }
    }
}
