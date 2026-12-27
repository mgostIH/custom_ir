use ir_core::ast::{BlockId, Function, Term};

pub(super) struct Cfg {
    pub pred: Vec<Vec<usize>>,
    dom: Dominators,
    post: Dominators,
    pub loops: Vec<Option<NaturalLoop>>,
}

pub(super) struct NaturalLoop {
    /// Sorted unique sources. Parallel arms retain distinct edges in the L1.
    pub latches: Vec<usize>,
    pub members: Vec<usize>,
}

impl Cfg {
    pub fn new(body: &Function) -> Self {
        Self::with_edges(body, |_, _| true)
    }

    pub fn with_edges(body: &Function, keep: impl Fn(usize, usize) -> bool) -> Self {
        let n = body.blocks.len();
        let mut pred = vec![vec![]; n];
        let succ: Vec<Vec<_>> = body
            .blocks
            .iter()
            .enumerate()
            .map(|(from, block)| {
                block
                    .term
                    .edges()
                    .enumerate()
                    .filter(|&(i, _)| keep(from, i))
                    .map(|(_, edge)| {
                        let to = index(edge.block);
                        pred[to].push(from);
                        to
                    })
                    .collect()
            })
            .collect();
        let dom = Dominators::new(&succ, &pred, 0);
        let mut reverse = pred.clone();
        let mut forward = succ;
        reverse.push(Vec::new());
        forward.push(Vec::new());
        for (i, edges) in forward[..n].iter().enumerate() {
            if edges.is_empty() {
                reverse[n].push(i);
            }
        }
        let mut reaches_exit = vec![false; n];
        let mut work = reverse[n].clone();
        while let Some(i) = work.pop() {
            if !std::mem::replace(&mut reaches_exit[i], true) {
                work.extend(&pred[i]);
            }
        }
        // A nonterminating sink is an exit for presentation, not evidence that
        // a real exit post-dominates branches into it.
        for (i, edges) in forward[..n].iter_mut().enumerate() {
            if edges.is_empty() || !reaches_exit[i] {
                edges.push(n);
                if !reaches_exit[i] {
                    reverse[n].push(i);
                }
            }
        }
        let post = Dominators::new(&reverse, &forward, n);
        let mut loops: Vec<_> = (0..n).map(|_| None).collect();
        let mut members = vec![usize::MAX; n];
        for (header, predecessors) in pred.iter().enumerate() {
            // Each predecessor list is already in block order. Walk the union
            // once, stopping at the header (including for a self backedge).
            let mut latches: Vec<_> = predecessors.iter().copied()
                .filter(|&p| dom.dominates(header, p)).collect();
            latches.dedup();
            if latches.is_empty() { continue; }
            let mut region = vec![header];
            members[header] = header;
            work.extend_from_slice(&latches);
            while let Some(i) = work.pop() {
                if members[i] != header && dom.dominates(header, i) {
                    members[i] = header;
                    region.push(i);
                    work.extend(&pred[i]);
                }
            }
            region.sort_unstable();
            loops[header] = Some(NaturalLoop { latches, members: region });
        }
        Self {
            pred,
            dom,
            post,
            loops,
        }
    }

    pub fn dominates(&self, a: usize, b: usize) -> bool {
        self.dom.dominates(a, b)
    }

    /// Preorder interval of a reachable block in the dominator tree.
    pub fn dominance_interval(&self, n: usize) -> Option<(usize, usize)> {
        let (start, end) = self.dom.interval[n];
        (start < end).then_some((start, end))
    }

    pub fn join(&self, block: usize) -> Option<usize> {
        self.post.parent[block].filter(|&j| j != block && j < self.pred.len())
    }

    /// A single-entry chain. Every incoming edge of a consumed block must be
    /// accounted for, including edges from unreachable blocks in the listing.
    pub fn chain(
        &self,
        body: &Function,
        from: usize,
        start: usize,
        end: usize,
    ) -> Option<Vec<usize>> {
        let mut previous = from;
        let mut n = start;
        let mut chain = Vec::new();
        while n != end {
            if n == 0
                || n == from
                || !self.dominates(from, n)
                || self.pred[n].as_slice() != [previous]
            {
                return None;
            }
            let edge = match &body.blocks[n].term {
                Term::Jump(edge)
                | Term::Call {
                    continuation: edge, ..
                } => edge,
                Term::BranchIf { .. }
                | Term::IndirectJump { .. }
                | Term::Return(_)
                | Term::TrapExit(_) => return None,
            };
            chain.push(n);
            previous = n;
            n = index(edge.block);
        }
        Some(chain)
    }
}

pub(super) fn index(id: BlockId) -> usize {
    id.0 as usize
}

struct Dominators {
    parent: Vec<Option<usize>>,
    interval: Vec<(usize, usize)>,
}

impl Dominators {
    fn new(succ: &[Vec<usize>], pred: &[Vec<usize>], root: usize) -> Self {
        let mut parent = vec![None; succ.len()];
        let mut interval = vec![(usize::MAX, 0); succ.len()];
        if root == succ.len() {
            return Self { parent, interval };
        }
        let mut postorder = Vec::with_capacity(succ.len());
        let mut seen = vec![false; succ.len()];
        seen[root] = true;
        let mut work = vec![(root, succ[root].iter())];
        while let Some((n, edges)) = work.last_mut() {
            if let Some(&next) = edges.next() {
                if !std::mem::replace(&mut seen[next], true) {
                    work.push((next, succ[next].iter()));
                }
            } else {
                postorder.push(*n);
                work.pop();
            }
        }
        let mut rank = vec![0; succ.len()];
        for (r, &n) in postorder.iter().enumerate() {
            rank[n] = r;
        }
        parent[root] = Some(root);
        loop {
            let mut changed = false;
            for &n in postorder.iter().rev().skip(1) {
                let mut parents = pred[n].iter().copied().filter(|&p| parent[p].is_some());
                let Some(mut a) = parents.next() else {
                    continue;
                };
                for mut b in parents {
                    while a != b {
                        if rank[a] < rank[b] {
                            a = parent[a].expect("visited dominator");
                        } else {
                            b = parent[b].expect("visited dominator");
                        }
                    }
                }
                changed |= parent[n].replace(a) != Some(a);
            }
            if !changed {
                break;
            }
        }
        let mut children = vec![vec![]; succ.len()];
        for (n, &p) in parent.iter().enumerate() {
            if let Some(p) = p.filter(|&p| p != n) {
                children[p].push(n);
            }
        }
        let mut clock = 0;
        let mut work = vec![(root, false)];
        while let Some((n, done)) = work.pop() {
            if done {
                interval[n].1 = clock;
            } else {
                interval[n].0 = clock;
                clock += 1;
                work.push((n, true));
                work.extend(children[n].iter().map(|&c| (c, false)));
            }
        }
        Self { parent, interval }
    }

    fn dominates(&self, a: usize, b: usize) -> bool {
        let (start, end) = self.interval[a];
        (start..end).contains(&self.interval[b].0)
    }
}
