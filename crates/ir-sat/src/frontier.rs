//! Path exploration in control-flow order, so paths that reconverge merge into one
//! symbolic state instead of forking per branch.
//!
//! States wait in a frontier ordered by `(epoch, rank, next_inst, ..)`: `rank` is the
//! block's reverse-postorder position and `epoch` counts the back edges (edges to a block
//! of no greater rank) a state has taken. Every step moves a state to a strictly greater
//! key, so when a key is popped, every state that will reach that point in that epoch is
//! already there and merged. Both arms of a diamond inside a loop body stay in one epoch
//! and meet at the join before the back edge, however many blocks each arm has.
use std::collections::BTreeMap;

use ir_core::ast::{Function, Term};

/// Reverse-postorder rank of each block reachable from block 0; unreachable blocks rank
/// after every reachable one.
pub(crate) fn rpo_ranks(f: &Function) -> Vec<usize> {
    let n = f.blocks.len();
    let successors = |block: usize| -> Vec<usize> {
        match &f.blocks[block].term {
            Term::Jump(edge) => vec![edge.block.0 as usize],
            Term::BranchIf { yes, no, .. } => vec![yes.block.0 as usize, no.block.0 as usize],
            Term::Call { continuation, .. } => vec![continuation.block.0 as usize],
            Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => Vec::new(),
        }
    };
    let mut post = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    if n > 0 {
        seen[0] = true;
        let mut stack = vec![(0, successors(0), 0)];
        while let Some((block, succ, next)) = stack.last_mut() {
            if let Some(&to) = succ.get(*next) {
                *next += 1;
                if to < n && !seen[to] {
                    seen[to] = true;
                    stack.push((to, successors(to), 0));
                }
            } else {
                post.push(*block);
                stack.pop();
            }
        }
    }
    let mut rank = vec![n; n];
    for (i, &block) in post.iter().rev().enumerate() {
        rank[block] = i;
    }
    rank
}

/// Whether the edge `from -> to` is a back edge under `rank`.
pub(crate) fn back_edge(rank: &[usize], from: usize, to: usize) -> bool {
    rank[to] <= rank[from]
}

/// Waiting states by key; equal keys hold the states that could not be merged.
pub(crate) struct Frontier<K, C> {
    buckets: BTreeMap<K, Vec<C>>,
}

impl<K: Ord, C> Frontier<K, C> {
    pub(crate) fn new() -> Self {
        Self { buckets: BTreeMap::new() }
    }

    /// Queues `cursor` at `key`. `merge(queued, cursor)` folds the cursor into a queued
    /// one and returns `None`, or hands it back when the two are incompatible.
    pub(crate) fn insert(&mut self, key: K, cursor: C, mut merge: impl FnMut(&mut C, C) -> Option<C>) {
        let bucket = self.buckets.entry(key).or_default();
        let mut cursor = Some(cursor);
        for queued in bucket.iter_mut() {
            match cursor.take() {
                Some(c) => cursor = merge(queued, c),
                None => break,
            }
        }
        if let Some(c) = cursor {
            bucket.push(c);
        }
    }

    /// A state at the least key.
    pub(crate) fn pop(&mut self) -> Option<C> {
        let mut first = self.buckets.first_entry()?;
        let cursor = first.get_mut().pop();
        if first.get().is_empty() {
            first.remove();
        }
        cursor
    }
}
