use super::Subtypes;
use crate::model::{AffineKind, Claim, Direction, Graph, Inferred, Node, Origin, Strength, Tag};
use std::collections::{BTreeMap, btree_map::Entry};

pub(super) fn propagate(g: &Graph, subtypes: &Subtypes, types: &mut [Inferred]) {
    let mut seeds = Vec::new();
    for (&(node, claim), origins) in &g.tag_origins {
        if origins.is_empty() {
            seeds.push((None, node, claim));
        } else {
            seeds.extend(origins.iter().map(|&origin| (Some(origin), node, claim)));
        }
    }
    // Raw programmatic inputs may provide directional tags without explicit claims.
    for (direction, tags) in [
        (Direction::Requires, &g.requires),
        (Direction::Produces, &g.produces),
    ] {
        for &(node, tag) in tags {
            let strong = Claim {
                direction,
                strength: Strength::Strong,
                tag,
            };
            let weak = Claim {
                strength: Strength::Weak,
                ..strong
            };
            if !g.tag_origins.contains_key(&(node, strong))
                && !g.tag_origins.contains_key(&(node, weak))
            {
                seeds.push((None, node, strong));
            }
        }
    }
    if seeds.is_empty() {
        return;
    }
    // Complete propagation of earlier origins before admitting later ones. Since
    // all edge filters depend only on the claim, an origin outside a node's cap
    // cannot survive at any successor through that node. Each retained origin
    // visits a node and its edges at most once, even in a recursive region.
    seeds.sort_unstable();
    let mut required = BTreeMap::<Node, Vec<Node>>::new();
    if seeds
        .iter()
        .any(|&(_, _, claim)| claim.direction == Direction::Requires)
    {
        for &(sub, sup) in subtypes {
            required.entry(sup).or_default().push(sub);
        }
    }
    let mut filtered = BTreeMap::<(Node, Tag), Vec<Node>>::new();
    for a in &g.affines {
        if a.kind != AffineKind::Alignment && a.base != a.result {
            filtered
                .entry((a.result, Tag::Pointer))
                .or_default()
                .push(a.base);
        }
    }
    for &(narrow, wide, tag) in &g.extensions {
        filtered.entry((wide, tag)).or_default().push(narrow);
    }
    let mut pending = Vec::new();
    for (origin, seed, claim) in seeds {
        let use_filtered = claim.direction == Direction::Requires
            && (claim.tag == Tag::Pointer
                || (claim.strength == Strength::Strong
                    && matches!(claim.tag, Tag::Signed | Tag::Unsigned)));
        pending.push(seed);
        while let Some(node) = pending.pop() {
            if record(&mut types[node.0], claim, origin) {
                match claim.direction {
                    Direction::Requires => {
                        if let Some(next) = required.get(&node) {
                            pending.extend(next);
                        }
                    }
                    Direction::Produces => pending.extend(
                        subtypes
                            .range((node, Node(0))..=(node, Node(usize::MAX)))
                            .map(|&(_, sup)| sup),
                    ),
                }
                if use_filtered && let Some(next) = filtered.get(&(node, claim.tag)) {
                    pending.extend(next);
                }
            }
        }
    }
}

fn record(ty: &mut Inferred, claim: Claim, origin: Option<Origin>) -> bool {
    match ty.evidence.entry(claim) {
        Entry::Vacant(slot) => {
            ty.tags.insert(claim.tag);
            let origins = slot.insert(Default::default());
            if let Some(origin) = origin {
                origins.insert(origin);
            }
            true
        }
        Entry::Occupied(mut slot) => origin.is_some_and(|origin| slot.get_mut().insert(origin)),
    }
}
