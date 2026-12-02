/// Strongly connected components of caller -> callee edges, in callee-first order.
/// Both passes are iterative so a long call chain does not use the Rust stack.
pub(super) fn callee_first(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut callers = vec![Vec::new(); edges.len()];
    for (caller, callees) in edges.iter().enumerate() {
        for &callee in callees {
            callers[callee].push(caller);
        }
    }

    let mut seen = vec![false; edges.len()];
    let mut order = Vec::with_capacity(edges.len());
    let mut stack = Vec::new();
    for root in 0..edges.len() {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        stack.push((root, edges[root].iter()));
        while let Some((node, next)) = stack.last_mut() {
            if let Some(&callee) = next.next() {
                if !std::mem::replace(&mut seen[callee], true) {
                    stack.push((callee, edges[callee].iter()));
                }
            } else {
                order.push(*node);
                stack.pop();
            }
        }
    }

    let mut components = Vec::new();
    let mut pending = Vec::new();
    seen.fill(false);
    for root in order.into_iter().rev() {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        let mut members = vec![root];
        pending.push(root);
        while let Some(node) = pending.pop() {
            for &caller in &callers[node] {
                if !std::mem::replace(&mut seen[caller], true) {
                    members.push(caller);
                    pending.push(caller);
                }
            }
        }
        components.push(members);
    }
    components.reverse();
    components
}
