use super::{FieldView, Projected, Subtypes};
use crate::{
    model::{Field, Graph, Inferred, Node, SketchFields, Tag, Witnesses},
    module::components::{Adjacency, try_for_each_callee_first},
};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    sync::Arc,
};

#[cfg(test)]
mod oracle;

struct ShapeBudget {
    limit: usize,
    remaining: usize,
}

impl ShapeBudget {
    fn charge(&mut self, slots: usize) -> Result<(), String> {
        self.remaining = self.remaining.checked_sub(slots).ok_or_else(|| {
            format!(
                "field sketch materialization exceeds analysis shape budget ({} target and provenance slots)",
                self.limit
            )
        })?;
        Ok(())
    }

    fn record(
        &mut self,
        fields: &mut SketchFields,
        field: Field,
        target: Node,
        origins: Option<&Witnesses>,
    ) -> Result<(), String> {
        let target_slots = usize::from(fields.targets.entry(field).or_default().insert(target));
        if let Some(origins) = origins.filter(|set| !set.is_empty()) {
            match fields.origins.entry((field, target)) {
                Entry::Occupied(mut slot) => {
                    let stored = slot.get_mut();
                    self.charge(target_slots + stored.added_origins(origins))?;
                    stored.merge(origins);
                }
                Entry::Vacant(slot) => {
                    self.charge(target_slots + 1 + origins.iter().len())?;
                    slot.insert(origins.clone());
                }
            }
        } else {
            self.charge(target_slots)?;
        }
        Ok(())
    }
}

pub(super) fn record(
    g: &Graph,
    subtypes: &Subtypes,
    projected: &Projected,
    types: &mut [Inferred],
    limit: usize,
    view: FieldView,
) -> Result<(), String> {
    let mut budget = ShapeBudget {
        limit,
        remaining: limit,
    };
    let direct = || {
        let mut origins = g.field_origins.iter();
        let mut next_origin = origins.next();
        let raw = g.fields.iter().map(move |observation| {
            // Both collections are in observation order. Advance once instead
            // of searching the provenance tree separately for each field.
            while let Some((key, witnesses)) = next_origin {
                match key.cmp(observation) {
                    Ordering::Less => next_origin = origins.next(),
                    Ordering::Equal => {
                        next_origin = origins.next();
                        return (observation, Some(witnesses));
                    }
                    Ordering::Greater => break,
                }
            }
            (observation, None)
        });
        raw.chain(
            projected
                .direct
                .iter()
                .map(|(observation, origins)| (observation, Some(origins))),
        )
    };
    let mut last_base = None;
    for (&(base, field, target), origins) in direct() {
        let ty = &mut types[base.0];
        budget.record(ty.own_fields_mut(), field, target, origins)?;
        if last_base != Some(base) {
            last_base = Some(base);
            ty.tags.insert(Tag::Pointer);
        }
    }
    if view == FieldView::Observed {
        return Ok(());
    }
    if view == FieldView::Required {
        // Only SuperField seeds belong here. In particular a sketch-only alignment
        // or logical word projection is not an exact-address observation.
        for (&(base, field, target), origins) in &projected.inherited {
            budget.record(types[base.0].own_fields_mut(), field, target, Some(origins))?;
        }
        return required(subtypes, types, &mut budget);
    }
    if subtypes.is_empty() && projected.inherited.is_empty() && projected.sketches.is_empty() {
        return Ok(());
    }

    // Exploratory candidates extend in both directions. Group exact observations only
    // within their solved weak component, then use them for absent labels. An own
    // field never receives another site's origins simply because their targets match.
    let mut components = Disjoint::new(types.len());
    for &(a, b) in subtypes {
        components.join(a.0, b.0);
    }
    // Closure hubs relay connectivity but are not members: sizes count graph nodes.
    let mut members = vec![0usize; types.len()];
    for n in 0..g.count {
        members[components.find(n)] += 1;
    }
    // Count distinct own labels first. Labels owned by the entire component
    // have no inherited storage, regardless of the number of source records.
    let mut own_labels = BTreeMap::new();
    for (n, ty) in types.iter().enumerate() {
        let own = &ty.own_fields().targets;
        if !own.is_empty() {
            let component = components.find(n);
            if members[component] > 1 {
                for &field in own.keys() {
                    *own_labels.entry((component, field)).or_insert(0) += 1;
                }
            }
        }
    }

    let mut inherited = BTreeMap::<usize, SketchFields>::new();
    let shape_only = projected.inherited.iter().chain(&projected.sketches);
    for (&(base, field, target), origins) in direct().chain(shape_only.map(|(o, w)| (o, Some(w)))) {
        let component = components.find(base.0);
        let size = members[component];
        let shadowed = if size == 1 {
            types[base.0].own_fields().targets.contains_key(&field)
        } else {
            own_labels.get(&(component, field)).copied().unwrap_or_default() == size
        };
        if !shadowed {
            // Charge distinct retained slots before inserting into the shared map,
            // not once per observation or once per recipient.
            if let Some(fields) = inherited.get_mut(&component) {
                budget.record(fields, field, target, origins)?;
            } else {
                let mut fields = SketchFields::default();
                budget.record(&mut fields, field, target, origins)?;
                inherited.insert(component, fields);
            }
        }
    }
    if !inherited.is_empty() {
        let inherited: BTreeMap<_, _> = inherited
            .into_iter()
            .map(|(component, fields)| (component, Arc::new(fields)))
            .collect();
        for (node, ty) in types.iter_mut().enumerate() {
            *ty.inherited_fields_mut() = inherited.get(&components.find(node)).cloned();
        }
    }
    Ok(())
}

/// Collapse mutual subtyping first; then every component's supertype sets are
/// final before it is visited. A transit node with one contributing successor
/// shares that successor's set instead of copying it at every step of a chain.
fn required(subtypes: &Subtypes, types: &mut [Inferred], budget: &mut ShapeBudget) -> Result<(), String> {
    for ty in &mut *types {
        ty.additive_fields = true;
    }
    if subtypes.is_empty() {
        return Ok(());
    }
    let supers = Adjacency::from_sorted(types.len(), subtypes.iter().map(|&(sub, sup)| (sub.0, sup.0)));
    let mut inherited_slots = vec![0; types.len()];
    let mut sources = Vec::new();
    try_for_each_callee_first(types.len(), |node| supers.of(node), |members| {
        // A component's internal edges have no published map yet.
        for &member in members {
            sources.extend(
                supers.of(member).iter().filter_map(|&to| {
                    Some((types[to].inherited_fields()?.clone(), inherited_slots[to]))
                }),
            );
            let own = types[member].own_fields_mut();
            if !own.targets.is_empty() {
                let slots = sketch_slots(own);
                sources.push((Arc::new(std::mem::take(own)), slots));
            }
        }
        sources.sort_unstable_by_key(|(fields, _)| Arc::as_ptr(fields));
        sources.dedup_by(|(a, _), (b, _)| Arc::ptr_eq(a, b));
        let (result, slots) = match sources.len() {
            0 => return Ok(()),
            1 => sources.pop().expect("one set"),
            _ => {
                let before = budget.remaining;
                let fields = merge_required(&mut sources, budget)?;
                (Arc::new(fields), before - budget.remaining)
            }
        };
        let (&last, rest) = members.split_last().expect("nonempty component");
        for &member in rest {
            *types[member].inherited_fields_mut() = Some(result.clone());
            inherited_slots[member] = slots;
        }
        *types[last].inherited_fields_mut() = Some(result);
        inherited_slots[last] = slots;
        Ok(())
    })
}

fn sketch_slots(fields: &SketchFields) -> usize {
    let targets = fields.targets.values().map(BTreeSet::len).sum::<usize>();
    let origins = fields.origins.values().map(|w| 1 + w.iter().len()).sum::<usize>();
    targets + origins
}

fn merge_required(
    sources: &mut Vec<(Arc<SketchFields>, usize)>,
    budget: &mut ShapeBudget,
) -> Result<SketchFields, String> {
    // Clone the largest tree directly rather than reinserting every entry.
    let (largest, _) = sources
        .iter()
        .enumerate()
        .max_by_key(|&(_, (_, slots))| *slots)
        .expect("at least two sources");
    let (largest, slots) = sources.swap_remove(largest);

    // Starting from an empty map charges for the retained target, provenance
    // entry and witnesses exactly once. Replacing a witness at the cap is free.
    // Shape recording stores provenance entries only for nonempty witness sets.
    budget.charge(slots)?;
    let mut fields = Arc::unwrap_or_clone(largest);
    for (source, _) in sources.drain(..) {
        for (&field, targets) in &source.targets {
            match fields.targets.entry(field) {
                Entry::Vacant(slot) => {
                    budget.charge(targets.len())?;
                    slot.insert(targets.clone());
                }
                Entry::Occupied(mut slot) => {
                    let stored = slot.get_mut();
                    for &target in targets {
                        if stored.insert(target) {
                            budget.charge(1)?;
                        }
                    }
                }
            }
        }
        for (&pair, origins) in &source.origins {
            match fields.origins.entry(pair) {
                Entry::Vacant(slot) => {
                    budget.charge(1 + origins.iter().len())?;
                    slot.insert(origins.clone());
                }
                Entry::Occupied(mut slot) => {
                    let stored = slot.get_mut();
                    let before = stored.iter().len();
                    if stored.merge(origins) {
                        budget.charge(stored.iter().len() - before)?;
                    }
                }
            }
        }
    }
    Ok(fields)
}

/// Union-find over `0..count` with path halving and union by size.
pub struct Disjoint {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl Disjoint {
    pub fn new(count: usize) -> Self {
        Self {
            parent: (0..count).collect(),
            size: vec![1; count],
        }
    }

    pub fn find(&mut self, mut n: usize) -> usize {
        while self.parent[n] != n {
            self.parent[n] = self.parent[self.parent[n]];
            n = self.parent[n];
        }
        n
    }

    pub fn join(&mut self, a: usize, b: usize) {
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
