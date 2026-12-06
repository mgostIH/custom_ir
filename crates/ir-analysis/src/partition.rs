//! Stable partition by initial key and set of labeled successor classes.
use crate::Node;
use std::collections::{BTreeMap, VecDeque};

struct Class<L> {
    members: Vec<Node>,
    signature: Vec<(L, usize)>,
}
// Refine each class by the set of labeled successor classes (multiplicity is irrelevant).
// A split invalidates only predecessors of members whose colors changed. Retaining the
// largest member set under the old color bounds recolorings per node logarithmically.
pub(crate) fn refine<K: Ord, L: Ord, Edges: Iterator<Item = (L, Node)>>(
    keys: impl ExactSizeIterator<Item = (K, bool)>,
    successors: impl Fn(usize) -> Edges,
) -> Vec<usize> {
    let count = keys.len();
    let empty = || Class { members: Vec::new(), signature: Vec::new() };
    let mut leaves = Vec::with_capacity(count);
    let mut initial = BTreeMap::new();
    let mut classes = Vec::new();
    let mut colors = Vec::with_capacity(count);
    let mut positions = Vec::with_capacity(count);
    for (i, (key, leaf)) in keys.enumerate() {
        leaves.push(leaf);
        let color = *initial.entry(key).or_insert_with(|| {
            let color = classes.len();
            classes.push(empty());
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
    for (i, leaf) in leaves.into_iter().enumerate() {
        let color = colors[i];
        if leaf || classes[color].members.len() == 1 {
            continue;
        }
        for (_, target) in successors(i) {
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
        let mut changes = BTreeMap::<Vec<(L, usize)>, Vec<Node>>::new();
        let mut unchanged = classes[color].members.len();
        for node in dirty[color].drain(..) {
            pending[node.0] = false;
            let mut signature: Vec<_> = successors(node.0)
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
