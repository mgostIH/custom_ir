use super::AddressStep;
use crate::model::{Field, Graph, Node};
use ir_core::ast::Width;
use std::collections::BTreeMap;

// Even acyclic paths through joins can produce exponentially many distinct offsets.
const MAX_STATES: usize = 1_000_000;
const UNASSIGNED: usize = usize::MAX;

type Observation = (Node, Field, Node);

fn edges_from<T>(edges: &[(Node, T)], from: Node) -> impl Iterator<Item = &(Node, T)> {
    edges[edges.partition_point(|(n, _)| *n < from)..]
        .iter()
        .take_while(move |(n, _)| *n == from)
}

/// First pass of Kosaraju on the transpose of the projection graph. Starting only at
/// affine values excludes nodes that cannot lead backwards to any displacement.
fn finish_order(
    forward: &[(Node, Node)],
    seeds: impl Iterator<Item = Node>,
    count: usize,
) -> (Vec<Node>, Vec<bool>) {
    let mut order = Vec::new();
    let mut relevant = vec![false; count];
    let mut stack = Vec::new();
    for seed in seeds {
        if std::mem::replace(&mut relevant[seed.0], true) {
            continue;
        }
        stack.push((seed, edges_from(forward, seed)));
        while let Some((from, edges)) = stack.last_mut() {
            if let Some(&(_, to)) = edges.next() {
                if !std::mem::replace(&mut relevant[to.0], true) {
                    stack.push((to, edges_from(forward, to)));
                }
            } else {
                order.push(*from);
                stack.pop();
            }
        }
    }
    (order, relevant)
}

fn components(
    backward: &[AddressStep],
    order: Vec<Node>,
    relevant: &[bool],
) -> (Vec<usize>, Vec<usize>) {
    let mut component = vec![UNASSIGNED; relevant.len()];
    let mut budgets = Vec::new();
    let mut pending = Vec::new();
    for seed in order.into_iter().rev() {
        if component[seed.0] != UNASSIGNED {
            continue;
        }
        let id = budgets.len();
        component[seed.0] = id;
        pending.push(seed);
        let mut budget = 0;
        while let Some(from) = pending.pop() {
            for &(_, (to, offset, _)) in edges_from(backward, from) {
                if !relevant[to.0] {
                    continue;
                }
                if component[to.0] == UNASSIGNED {
                    component[to.0] = id;
                    pending.push(to);
                }
                if component[to.0] == id && offset != 0 {
                    budget += 1;
                }
            }
        }
        budgets.push(budget);
    }
    (component, budgets)
}

fn enqueue(
    pending: &mut Vec<(Observation, usize)>,
    visited: &mut BTreeMap<Observation, usize>,
    work_left: &mut usize,
    observation: Observation,
    spent: usize,
) -> Result<(), String> {
    let best = visited.entry(observation).or_insert(UNASSIGNED);
    // At the same node, a path spending less of its component's budget subsumes the other.
    if spent < *best {
        *best = spent;
        *work_left = work_left
            .checked_sub(1)
            .ok_or("affine field projection exceeds analysis state budget")?;
        pending.push((observation, spent));
    }
    Ok(())
}

pub(super) fn project(g: &mut Graph, origins: Vec<AddressStep>) -> Result<(), String> {
    if origins.is_empty() || g.fields.is_empty() {
        return Ok(());
    }
    let (order, relevant) = {
        let mut forward: Vec<_> = g
            .subtypes
            .iter()
            .copied()
            .chain(origins.iter().map(|&(n, (base, _, _))| (base, n)))
            .collect();
        forward.sort_unstable();
        finish_order(&forward, origins.iter().map(|&(n, _)| n), g.count)
    };
    if !g.fields.iter().any(|(n, _, _)| relevant[n.0]) {
        return Ok(());
    }
    // A field use travels backwards along value flow, never sideways through a common subtype
    // or supertype. Only an affine step emits a new observation, not ordinary shape inheritance.
    let mut backward: Vec<_> = g
        .subtypes
        .iter()
        .filter_map(|&(from, to)| relevant[from.0].then_some((to, (from, 0, Width::B64))))
        .chain(origins)
        .collect();
    backward.sort_unstable();
    let (component, budgets) = components(&backward, order, &relevant);
    let mut pending = Vec::new();
    let mut visited = BTreeMap::new();
    let mut work_left = MAX_STATES;
    for &observation in g.fields.iter().filter(|(n, _, _)| relevant[n.0]) {
        enqueue(&mut pending, &mut visited, &mut work_left, observation, 0)?;
    }
    while let Some((observation @ (from, field, target), spent)) = pending.pop() {
        if visited[&observation] != spent {
            continue;
        }
        let here = component[from.0];
        for &(_, (to, shift, width)) in edges_from(&backward, from) {
            let shifted = shift != 0;
            let there = component[to.0];
            let spent = if here == there {
                // Bound shifted hops in recursive/loop components by their affine edge count.
                // Ordinary flows are free, and acyclic call chains have no such depth limit.
                let spent = spent + usize::from(shifted);
                if spent > budgets[here] {
                    continue;
                }
                spent
            } else {
                0
            };
            let offset = if shifted {
                let extension = u32::from(64 - width.bits());
                field.offset.wrapping_add(shift).wrapping_shl(extension) >> extension
            } else {
                field.offset
            };
            let observation = (to, Field { offset, ..field }, target);
            if shifted {
                g.field(to, observation.1, target);
            }
            if there != UNASSIGNED {
                enqueue(
                    &mut pending,
                    &mut visited,
                    &mut work_left,
                    observation,
                    spent,
                )?;
            }
        }
    }
    Ok(())
}
