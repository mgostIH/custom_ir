use super::Subtypes;
use crate::model::{AffineKind, Claim, Direction, Graph, Inferred, Node, Origin, Strength, Tag, Witnesses};
use std::collections::{BTreeMap, btree_map::Entry};

pub(super) fn propagate(g: &Graph, subtypes: &Subtypes, types: &mut [Inferred]) {
    let mut seeds = Vec::new();
    for (&(node, claim), origins) in &g.tag_origins {
        if origins.is_empty() {
            seeds.push((None, node, claim));
        } else {
            seeds.extend(origins.iter().map(|origin| (Some(origin), node, claim)));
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
    let mut required = vec![Vec::new(); types.len()];
    let mut produced = vec![Vec::new(); types.len()];
    for &(sub, sup) in subtypes {
        required[sup.0].push(sub);
        produced[sub.0].push(sup);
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
    // Sharing is local to one propagation wave; do not retain all historical
    // unions. Every node starting with the same set gets the same Arc.
    let mut previous = None;
    let mut singleton = Witnesses::default();
    let mut unions = BTreeMap::<Witnesses, Witnesses>::new();
    for (origin, seed, claim) in seeds {
        if origin != previous {
            unions.clear();
            singleton = Witnesses::default();
            if let Some(&o) = origin { singleton.insert(o); }
            previous = origin;
        }
        let use_filtered = claim.direction == Direction::Requires
            && (claim.tag == Tag::Pointer
                || (claim.strength == Strength::Strong
                    && matches!(claim.tag, Tag::Signed | Tag::Unsigned)));
        pending.push(seed);
        while let Some(node) = pending.pop() {
            if record(&mut types[node.0], claim, origin.copied(), &singleton, &mut unions) {
                match claim.direction {
                    Direction::Requires => pending.extend(&required[node.0]),
                    Direction::Produces => pending.extend(&produced[node.0]),
                }
                if use_filtered && let Some(next) = filtered.get(&(node, claim.tag)) {
                    pending.extend(next);
                }
            }
        }
    }
}

fn record(ty: &mut Inferred, claim: Claim, origin: Option<Origin>, singleton: &Witnesses,
          unions: &mut BTreeMap<Witnesses, Witnesses>) -> bool {
    match ty.evidence.entry(claim) {
        Entry::Vacant(slot) => {
            ty.tags.insert(claim.tag);
            slot.insert(singleton.clone());
            true
        }
        Entry::Occupied(mut slot) => {
            let Some(origin) = origin else { return false; };
            let old = slot.get();
            // Seeds arrive in increasing origin order.
            if old.iter().len() == Witnesses::LIMIT || old.iter().last() == Some(&origin) { return false; }
            let next = if old.is_empty() { singleton } else {
                unions.entry(old.clone()).or_insert_with_key(|old| {
                    let mut next = old.clone();
                    next.insert(origin);
                    next
                })
            };
            *slot.get_mut() = next.clone();
            true
        }
    }
}
