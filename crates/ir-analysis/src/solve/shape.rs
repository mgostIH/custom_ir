use super::{FieldView, Projected, Subtypes};
use crate::model::{Field, Graph, Inferred, Node, SketchFields, Tag, Witnesses};
use std::{collections::BTreeMap, sync::Arc};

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
        let target_missing = fields
            .targets
            .get(&field)
            .is_none_or(|targets| !targets.contains(&target));
        let target_slots = usize::from(target_missing);
        if let Some(origins) = origins.filter(|set| !set.is_empty()) {
            match fields.origins.get_mut(&(field, target)) {
                Some(stored) => {
                    self.charge(target_slots + stored.added_origins(origins))?;
                    stored.merge(origins);
                }
                None => {
                    self.charge(target_slots + 1 + origins.iter().len())?;
                    let mut stored = Witnesses::default();
                    stored.merge(origins);
                    fields.origins.insert((field, target), stored);
                }
            }
        } else {
            self.charge(target_slots)?;
        }
        if target_missing {
            fields.targets.entry(field).or_default().insert(target);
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
        budget.record(ty.own_fields_mut(), field, target, origins)?;
        ty.tags.insert(Tag::Pointer);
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
    for ty in &mut *types { ty.additive_fields = true; }
    if subtypes.is_empty() { return Ok(()); }
    let mut supers = vec![Vec::new(); types.len()];
    for &(sub, sup) in subtypes { supers[sub.0].push(sup.0); }
    for members in crate::module::components::callee_first(&supers) {
        // A component's internal edges have no published map yet.
        let mut sources = Vec::new();
        for &member in &members {
            sources.extend(supers[member].iter().filter_map(|&to| types[to].inherited_fields().cloned()));
        }
        sources.sort_unstable_by_key(Arc::as_ptr);
        sources.dedup_by(|a, b| Arc::ptr_eq(a, b));
        for &member in &members {
            let own = types[member].own_fields_mut();
            if !own.targets.is_empty() { sources.push(Arc::new(std::mem::take(own))); }
        }
        let result = match sources.len() {
            0 => continue,
            1 => sources.pop().expect("one set"),
            _ => {
                let mut fields = SketchFields::default();
                for source in sources {
                    for (&field, targets) in &source.targets {
                        for &target in targets {
                            budget.record(&mut fields, field, target, source.origins.get(&(field, target)))?;
                        }
                    }
                }
                Arc::new(fields)
            }
        };
        for member in members { *types[member].inherited_fields_mut() = Some(result.clone()); }
    }
    Ok(())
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
