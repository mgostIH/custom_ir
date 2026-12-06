//! Read-only control-flow structure shared by L0 and L1. Only blocks reachable
//! from block 0 through [`Term::edges`] participate. Block IDs index the input
//! function; the analysis neither verifies nor rewrites the IR.

use std::{collections::BTreeMap, ops::Range};

use ir_core::ast::{BlockId, Function, Term};

/// The innermost loop or acyclic region containing a reachable block.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RegionParent {
    Loop(BlockId),
    Acyclic(BlockId),
}

/// A nonlocal terminator or an out-of-loop call continuation. A call whose
/// continuation stays in the loop is not an exit; no interprocedural edge to
/// the callee is considered. Because these forms have at most one CFG
/// successor, they cannot actually leave a cyclic SCC: each block in a
/// cyclic SCC needs an internal successor.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum AbnormalExit {
    IndirectJump,
    TrapExit,
    Return,
    CallContinuation(BlockId),
}

/// A cyclic SCC (including singleton self-loops). Lists are sorted by block ID.
/// The loop's key in [`RegionTree::loops`] is its chosen header: the first
/// entry in reverse postorder with successors visited by ascending block ID.
/// Child SCCs are found after removing the internal edges to that header. The
/// header can then be omitted, since it cannot belong to a residual cycle.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoopRegion {
    /// Blocks with reachable incoming edges from outside the body. Block 0 is
    /// also an entry if present, via the implicit function entry edge.
    pub headers: Vec<BlockId>,
    pub body: Vec<BlockId>,
    /// Sources of edges inside the body to any of its headers.
    pub latches: Vec<BlockId>,
    /// Jump/branch edges leaving the body, as unique `(source, target)` pairs.
    pub normal_exits: Vec<(BlockId, BlockId)>,
    /// Abnormal exits, paired with their source block.
    pub abnormal_exits: Vec<(BlockId, AbnormalExit)>,
    /// Exactly when there is more than one entry block.
    pub irreducible: bool,
    /// Chosen headers of immediate children.
    pub children: Vec<BlockId>,
}

/// Reachable dominators and a partition into innermost loops and acyclic regions.
/// Maps and lists are sorted by block ID; derived `Debug` is deterministic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegionTree {
    /// `None` for entry block 0, with unreachable blocks absent from the map.
    pub immediate_dominators: BTreeMap<BlockId, Option<BlockId>>,
    pub loops: BTreeMap<BlockId, LoopRegion>,
    pub root_loops: Vec<BlockId>,
    /// Maximal sets of non-loop blocks containing an entry that dominates the
    /// entire set. Every reachable edge from outside a set into it must target
    /// that entry. Process the non-loop DAG in reverse postorder: a block joins
    /// an acyclic region exactly when all its predecessors belong to it;
    /// otherwise it starts a new region. Keys are the entries.
    pub acyclic_regions: BTreeMap<BlockId, Vec<BlockId>>,
    pub parents: BTreeMap<BlockId, RegionParent>,
    /// Targets of edges from at least two distinct innermost source parents,
    /// excluding edges whose target is still inside that parent. An edge from
    /// a nested loop counts only for its innermost loop, not for its ancestors.
    /// Call continuations count just like other CFG edges here.
    pub shared_exits: Vec<BlockId>,
    /// Targets with predecessors in at least two distinct innermost parents.
    /// Unlike `shared_exits`, one predecessor can share the target's parent;
    /// parallel edges from a single predecessor never suffice.
    pub cross_jumped_tails: Vec<BlockId>,
    // DFS intervals in the dominator tree, indexed by input block ID.
    dominance: Vec<Range<usize>>,
}

const UNSEEN: usize = usize::MAX - 1;
const NONE: usize = usize::MAX;

fn id(block: usize) -> BlockId {
    BlockId(block as u32)
}

/// Loop memberships the tree may retain over all nesting levels. Each level stores its
/// whole body and rescans it for children, so a deep nest costs the sum of its body
/// sizes (quadratic in the worst case, such as a bidirectional chain).
const MAX_LOOP_MEMBERS: usize = 1 << 22;

/// Predecessor and dominator-chain steps the immediate-dominator fixpoint may take
/// (quadratic in the worst case, such as a chain whose blocks all reach one exit).
const MAX_DOMINATOR_STEPS: usize = 1 << 26;

impl RegionTree {
    /// Build a region tree for structurally valid L0 or L1. An empty input has
    /// no regions; a nonempty input starts at block 0. Refuses inputs whose loop
    /// nest would retain more than [`MAX_LOOP_MEMBERS`] memberships, or whose
    /// dominators take more than [`MAX_DOMINATOR_STEPS`] steps.
    pub fn build(function: &Function) -> Result<Self, String> {
        let graph = Graph::new(function);
        let rank = graph.ranks();
        let (idom, dominance) = graph.dominators(&rank)?;
        let mut tree = Self {
            immediate_dominators: graph
                .rpo
                .iter()
                .map(|&block| (id(block), (block != 0).then(|| id(idom[block]))))
                .collect(),
            loops: BTreeMap::new(),
            root_loops: Vec::new(),
            acyclic_regions: BTreeMap::new(),
            parents: BTreeMap::new(),
            shared_exits: Vec::new(),
            cross_jumped_tails: Vec::new(),
            dominance,
        };
        let mut owners = vec![None; function.blocks.len()];
        tree.find_loops(function, &graph, &rank, &mut owners)?;
        tree.find_acyclic_regions(&graph, &mut owners);
        for (block, &owner) in owners.iter().enumerate() {
            let Some(owner) = owner else { continue };
            let owner_differs = |first: &mut Option<_>, candidate| match first {
                Some(previous) => *previous != candidate,
                None => {
                    *first = Some(candidate);
                    false
                }
            };
            let (mut pred_parent, mut exit_parent) = (None, None);
            let (mut cross, mut shared) = (false, false);
            for pred in graph.preds(block) {
                let pred_owner = owners[pred].expect("reachable predecessor has a parent");
                cross |= owner_differs(&mut pred_parent, pred_owner);
                if !shared {
                    let leaves_parent = match pred_owner {
                        RegionParent::Acyclic(_) => pred_owner != owner,
                        RegionParent::Loop(header) => {
                            pred_owner != owner
                                && tree.loops[&header].body.binary_search(&id(block)).is_err()
                        }
                    };
                    shared = leaves_parent && owner_differs(&mut exit_parent, pred_owner);
                }
                if cross && shared {
                    break;
                }
            }
            if cross {
                tree.cross_jumped_tails.push(id(block));
            }
            if shared {
                tree.shared_exits.push(id(block));
            }
            tree.parents.insert(id(block), owner);
        }
        Ok(tree)
    }

    /// Whether `dominator` dominates `block`, including reflexively on reachable
    /// blocks. Returns false if either block is unreachable or out of range.
    pub fn dominates(&self, dominator: BlockId, block: BlockId) -> bool {
        self.dominance
            .get(dominator.0 as usize)
            .zip(self.dominance.get(block.0 as usize))
            .is_some_and(|(dom, target)| dom.contains(&target.start) && !target.is_empty())
    }

    fn find_loops(
        &mut self,
        f: &Function,
        graph: &Graph,
        rank: &[usize],
        owners: &mut [Option<RegionParent>],
    ) -> Result<(), String> {
        let mut search = Tarjan::new(f.blocks.len());
        let roots = search.cyclic_components(graph, graph.rpo.iter().copied());
        let mut pending: Vec<_> = roots.into_iter().map(|body| (None, body)).collect();
        let mut in_body = vec![false; f.blocks.len()];
        let mut retained = 0usize;
        while let Some((parent, mut body)) = pending.pop() {
            retained += body.len();
            if retained > MAX_LOOP_MEMBERS {
                return Err(format!("loop nest exceeds {MAX_LOOP_MEMBERS} retained memberships"));
            }
            body.sort_unstable();
            for &block in &body {
                in_body[block] = true;
            }
            let headers: Vec<_> = body
                .iter()
                .copied()
                .filter(|&block| block == 0 || graph.preds(block).any(|p| !in_body[p]))
                .collect();
            let header = *headers
                .iter()
                .min_by_key(|&&b| rank[b])
                .expect("reachable SCC has an entry");
            let key = id(header);
            let mut latches = Vec::new();
            let mut normal_exits = Vec::new();
            let mut abnormal_exits = Vec::new();
            for &block in &body {
                let source = id(block);
                owners[block] = Some(RegionParent::Loop(key));
                if graph
                    .succs(block)
                    .iter()
                    .any(|to| headers.binary_search(to).is_ok())
                {
                    latches.push(source);
                }
                match &f.blocks[block].term {
                    Term::Jump(_) | Term::BranchIf { .. } => {
                        normal_exits.extend(
                            graph
                                .succs(block)
                                .iter()
                                .filter(|&&to| !in_body[to])
                                .map(|&to| (source, id(to))),
                        );
                    }
                    Term::Call { continuation, .. } => {
                        if !in_body[continuation.block.0 as usize] {
                            abnormal_exits
                                .push((source, AbnormalExit::CallContinuation(continuation.block)));
                        }
                    }
                    Term::IndirectJump { .. } => {
                        abnormal_exits.push((source, AbnormalExit::IndirectJump))
                    }
                    Term::TrapExit(_) => abnormal_exits.push((source, AbnormalExit::TrapExit)),
                    Term::Return(_) => abnormal_exits.push((source, AbnormalExit::Return)),
                }
            }
            for &block in &body {
                in_body[block] = false;
            }
            pending.extend(
                search
                    .cyclic_components(graph, body.iter().copied().filter(|&b| b != header))
                    .into_iter()
                    .map(|child| (Some(key), child)),
            );
            let irreducible = headers.len() > 1;
            self.loops.insert(
                key,
                LoopRegion {
                    headers: headers.into_iter().map(id).collect(),
                    body: body.into_iter().map(id).collect(),
                    latches,
                    normal_exits,
                    abnormal_exits,
                    irreducible,
                    children: Vec::new(),
                },
            );
            if let Some(parent) = parent {
                self.loops
                    .get_mut(&parent)
                    .expect("parent processed first")
                    .children
                    .push(key);
            } else {
                self.root_loops.push(key);
            }
        }
        self.root_loops.sort_unstable();
        for loop_ in self.loops.values_mut() {
            loop_.children.sort_unstable();
        }
        Ok(())
    }

    fn find_acyclic_regions(&mut self, graph: &Graph, owners: &mut [Option<RegionParent>]) {
        for &block in &graph.rpo {
            if owners[block].is_some() {
                continue;
            }
            let mut preds = graph.preds(block);
            let entry = if let Some(RegionParent::Acyclic(entry)) =
                preds.next().and_then(|p| owners[p])
                && preds.all(|p| owners[p] == Some(RegionParent::Acyclic(entry)))
            {
                entry
            } else {
                id(block)
            };
            owners[block] = Some(RegionParent::Acyclic(entry));
            self.acyclic_regions
                .entry(entry)
                .or_default()
                .push(id(block));
        }
        for blocks in self.acyclic_regions.values_mut() {
            blocks.sort_unstable();
        }
    }
}

struct Graph {
    offsets: Vec<usize>,
    successors: Vec<usize>,
    pred_head: Vec<usize>,
    incoming: Vec<(usize, usize)>, // (predecessor, next index)
    rpo: Vec<usize>,
}

impl Graph {
    fn new(f: &Function) -> Self {
        let n = f.blocks.len();
        let mut graph = Self {
            offsets: Vec::with_capacity(n + 1),
            successors: Vec::with_capacity(n),
            pred_head: vec![NONE; n],
            incoming: Vec::with_capacity(n),
            rpo: Vec::with_capacity(n),
        };
        for block in &f.blocks {
            let start = graph.successors.len();
            graph.offsets.push(start);
            graph
                .successors
                .extend(block.term.edges().map(|edge| edge.block.0 as usize));
            graph.successors[start..].sort_unstable();
            // A branch whose arms converge is one CFG edge for this analysis.
            if let [a, b] = graph.successors[start..]
                && a == b
            {
                graph.successors.pop();
            }
        }
        graph.offsets.push(graph.successors.len());
        if n == 0 {
            return graph;
        }
        let mut seen = vec![false; n];
        let mut stack = vec![(0, 0)];
        seen[0] = true;
        while let Some((block, edge)) = stack.last_mut() {
            let start = graph.offsets[*block];
            let end = graph.offsets[*block + 1];
            if start + *edge < end {
                let to = graph.successors[start + *edge];
                *edge += 1;
                graph.incoming.push((*block, graph.pred_head[to]));
                graph.pred_head[to] = graph.incoming.len() - 1;
                if !std::mem::replace(&mut seen[to], true) {
                    stack.push((to, 0));
                }
            } else {
                graph.rpo.push(*block);
                stack.pop();
            }
        }
        graph.rpo.reverse();
        graph
    }

    fn succs(&self, block: usize) -> &[usize] {
        &self.successors[self.offsets[block]..self.offsets[block + 1]]
    }

    fn preds(&self, block: usize) -> impl Iterator<Item = usize> {
        let mut at = self.pred_head[block];
        std::iter::from_fn(move || {
            let &(pred, next) = self.incoming.get(at)?;
            at = next;
            Some(pred)
        })
    }

    fn ranks(&self) -> Vec<usize> {
        let mut rank = vec![NONE; self.pred_head.len()];
        for (i, &block) in self.rpo.iter().enumerate() {
            rank[block] = i;
        }
        rank
    }

    fn dominators(&self, rank: &[usize]) -> Result<(Vec<usize>, Vec<Range<usize>>), String> {
        let n = self.pred_head.len();
        if n == 0 {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut steps = 0usize;
        let mut step = || {
            steps += 1;
            (steps <= MAX_DOMINATOR_STEPS).then_some(()).ok_or_else(|| format!("dominators exceed {MAX_DOMINATOR_STEPS} steps"))
        };
        // Cooper–Harvey–Kennedy: like value's budgeted analysis, intersect
        // known predecessor chains in RPO until immediate dominators stabilize.
        let mut idom = vec![NONE; n];
        idom[0] = 0;
        loop {
            let mut changed = false;
            for &block in &self.rpo[1..] {
                let mut known = self.preds(block).filter(|&pred| idom[pred] != NONE);
                let mut parent = known.next().expect("RPO provides a known predecessor");
                for mut pred in known {
                    step()?;
                    while pred != parent {
                        step()?;
                        if rank[pred] > rank[parent] {
                            pred = idom[pred];
                        } else {
                            parent = idom[parent];
                        }
                    }
                }
                changed |= idom[block] != parent;
                idom[block] = parent;
            }
            if !changed {
                break;
            }
        }
        let mut links = vec![[NONE; 2]; n]; // first child, next sibling
        for &block in &self.rpo[1..] {
            let parent = idom[block];
            links[block][1] = links[parent][0];
            links[parent][0] = block;
        }
        let mut ranges = vec![0..0; n];
        let (mut block, mut next) = (0, 0);
        'walk: loop {
            ranges[block].start = next;
            next += 1;
            let child = links[block][0];
            if child != NONE {
                block = child;
                continue;
            }
            loop {
                ranges[block].end = next;
                if block == 0 {
                    break 'walk;
                }
                let sibling = links[block][1];
                if sibling != NONE {
                    block = sibling;
                    break;
                }
                block = idom[block];
            }
        }
        Ok((idom, ranges))
    }
}

struct Tarjan {
    index: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    dfs: Vec<DfsFrame>,
}

struct DfsFrame {
    block: usize,
    next_edge: usize,
    low: usize,
}

impl Tarjan {
    fn new(n: usize) -> Self {
        Self {
            index: vec![NONE; n],
            on_stack: vec![false; n],
            stack: Vec::new(),
            dfs: Vec::new(),
        }
    }

    fn visit(&mut self, block: usize, index: &mut usize) {
        self.index[block] = *index;
        self.on_stack[block] = true;
        self.stack.push(block);
        self.dfs.push(DfsFrame {
            block,
            next_edge: 0,
            low: *index,
        });
        *index += 1;
    }

    fn cyclic_components(
        &mut self,
        graph: &Graph,
        blocks: impl Iterator<Item = usize> + Clone,
    ) -> Vec<Vec<usize>> {
        for block in blocks.clone() {
            self.index[block] = UNSEEN;
        }
        let mut components = Vec::new();
        let mut index = 0;
        for start in blocks.clone() {
            if self.index[start] != UNSEEN {
                continue;
            }
            self.visit(start, &mut index);
            while let Some(frame) = self.dfs.last_mut() {
                let block = frame.block;
                if let Some(&to) = graph.succs(block).get(frame.next_edge) {
                    frame.next_edge += 1;
                    if self.index[to] == UNSEEN {
                        self.visit(to, &mut index);
                    } else if self.on_stack[to] {
                        frame.low = frame.low.min(self.index[to]);
                    }
                    continue;
                }
                let low = frame.low;
                self.dfs.pop();
                if low == self.index[block] {
                    let last = self.stack.pop().expect("SCC root is on the stack");
                    self.on_stack[last] = false;
                    if last != block || graph.succs(block).contains(&block) {
                        let mut component = vec![last];
                        while component.last() != Some(&block) {
                            let member = self.stack.pop().expect("SCC root is on the stack");
                            self.on_stack[member] = false;
                            component.push(member);
                        }
                        components.push(component);
                    }
                }
                if let Some(parent) = self.dfs.last_mut() {
                    parent.low = parent.low.min(low);
                }
            }
        }
        for block in blocks {
            self.index[block] = NONE;
        }
        components
    }
}

#[cfg(test)]
mod tests;
