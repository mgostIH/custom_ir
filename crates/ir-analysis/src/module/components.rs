/// Strongly connected components of caller -> callee edges, in callee-first order.
/// Both passes are iterative so a long call chain does not use the Rust stack.
pub fn callee_first(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let callees = |node: usize| edges[node].as_slice();
    let callers = transpose(edges.len(), callees);
    let mut components = Vec::new();
    walk(edges.len(), callees, |node| callers.of(node), |members| {
        components.push(std::mem::take(members));
        Ok::<(), std::convert::Infallible>(())
    })
    .unwrap();
    components.reverse();
    components
}

/// Visit callee components first, reusing the member buffer between visits.
pub(crate) fn try_for_each_callee_first<'a, E>(
    nodes: usize,
    edges: impl Fn(usize) -> &'a [usize],
    mut visit: impl FnMut(&[usize]) -> Result<(), E>,
) -> Result<(), E> {
    let callers = transpose(nodes, &edges);
    // Swapping the two passes reverses the order of the component graph.
    walk(nodes, |node| callers.of(node), edges, |members| visit(members))
}

pub(crate) struct Adjacency {
    offsets: Vec<usize>,
    neighbors: Vec<usize>,
}

impl Adjacency {
    /// Edges must be grouped in ascending source order.
    pub(crate) fn from_sorted(
        nodes: usize,
        edges: impl ExactSizeIterator<Item = (usize, usize)>,
    ) -> Self {
        let mut offsets = Vec::with_capacity(nodes + 1);
        let mut neighbors = Vec::with_capacity(edges.len());
        for (from, to) in edges {
            debug_assert!(offsets.len() <= from + 1);
            offsets.resize(from + 1, neighbors.len());
            neighbors.push(to);
        }
        offsets.resize(nodes + 1, neighbors.len());
        Self { offsets, neighbors }
    }

    pub(crate) fn of(&self, node: usize) -> &[usize] {
        &self.neighbors[self.offsets[node]..self.offsets[node + 1]]
    }
}

fn transpose<'a>(nodes: usize, edges: impl Fn(usize) -> &'a [usize]) -> Adjacency {
    let mut offsets = vec![0; nodes + 1];
    for node in 0..nodes {
        for &to in edges(node) {
            offsets[to] += 1;
        }
    }
    let mut len = 0;
    for offset in &mut offsets {
        len += *offset;
        *offset = len;
    }
    let mut neighbors = vec![0; len];
    // Fill each row backwards, moving its end offset to its start in place.
    for node in (0..nodes).rev() {
        for &to in edges(node) {
            offsets[to] -= 1;
            neighbors[offsets[to]] = node;
        }
    }
    Adjacency { offsets, neighbors }
}

fn walk<'a, 'b, E>(
    nodes: usize,
    forward: impl Fn(usize) -> &'a [usize],
    backward: impl Fn(usize) -> &'b [usize],
    mut visit: impl FnMut(&mut Vec<usize>) -> Result<(), E>,
) -> Result<(), E> {
    let mut seen = vec![false; nodes];
    let mut order = Vec::with_capacity(nodes);
    let mut stack = Vec::new();
    for root in 0..nodes {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        stack.push((root, forward(root).iter()));
        while let Some((node, next)) = stack.last_mut() {
            if let Some(&callee) = next.next() {
                if !std::mem::replace(&mut seen[callee], true) {
                    stack.push((callee, forward(callee).iter()));
                }
            } else {
                order.push(*node);
                stack.pop();
            }
        }
    }

    let mut members = Vec::new();
    let mut pending = Vec::new();
    seen.fill(false);
    for root in order.into_iter().rev() {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        members.reserve_exact(1);
        members.push(root);
        pending.push(root);
        while let Some(node) = pending.pop() {
            for &caller in backward(node) {
                if !std::mem::replace(&mut seen[caller], true) {
                    members.push(caller);
                    pending.push(caller);
                }
            }
        }
        visit(&mut members)?;
        members.clear();
    }
    Ok(())
}
