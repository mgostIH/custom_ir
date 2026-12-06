//! Path exploration in control-flow order, so paths that reconverge merge into one
//! symbolic state instead of forking per branch.
//!
//! States wait in a frontier ordered by `(epoch, rank, next_inst, ..)`: `rank` is the
//! block's reverse-postorder position and `epoch` counts the back edges (edges to a block
//! of no greater rank) a state has taken. Every step moves a state to a strictly greater
//! key, so when a key is popped, every state that will reach that point in that epoch is
//! already there and merged. Both arms of a diamond inside a loop body stay in one epoch
//! and meet at the join before the back edge, however many blocks each arm has.
//!
//! A merged state keeps the block-entry count of each path it stands for ([`Depths`]),
//! so the block budget clips exactly the paths it would clip one at a time.
use std::collections::BTreeMap;

use ir_core::ast::{Function, Term};
use sat_smt::{Term as Formula, Terms};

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

/// Block entries along the paths one merged state stands for: each distinct count with a
/// condition that, within the state's path, holds exactly on the paths with that count.
#[derive(Clone)]
pub(crate) struct Depths(Vec<(usize, Formula)>);

impl Depths {
    /// Paths that all entered `count` blocks.
    pub(crate) fn new(s: &mut Terms, count: usize) -> Self {
        Self(vec![(count, s.tt())])
    }

    /// Every path enters one more block.
    pub(crate) fn step(&mut self) {
        for (count, _) in &mut self.0 {
            *count = count.saturating_add(1);
        }
    }

    /// Moves the part of `path` with more than `limit` entries into `clipped`. Returns
    /// whether any of the path remains.
    pub(crate) fn clip(&mut self, s: &mut Terms, limit: usize, path: &mut Formula, clipped: &mut Formula) -> bool {
        if self.0.iter().all(|&(count, _)| count <= limit) {
            return true;
        }
        let mut over = s.ff();
        self.0.retain(|&(count, at)| {
            let keep = count <= limit;
            if !keep {
                over = s.or2(over, at);
            }
            keep
        });
        let cut = s.and2(*path, over);
        *clipped = s.or2(*clipped, cut);
        if self.0.is_empty() {
            return false;
        }
        let within = s.not(over);
        *path = s.and2(*path, within);
        self.normalize(s);
        true
    }

    /// Folds in the counts of a state on a disjoint path; `ours` and `theirs` are the
    /// two paths before the merge.
    pub(crate) fn join(&mut self, s: &mut Terms, ours: Formula, theirs: Formula, other: Depths) {
        if let ([(a, _)], [(b, _)]) = (self.0.as_slice(), other.0.as_slice())
            && a == b
        {
            return;
        }
        let mut all: Vec<(usize, Formula)> = Vec::with_capacity(self.0.len() + other.0.len());
        for (count, at) in self.0.drain(..) {
            all.push((count, s.and2(at, ours)));
        }
        for (count, at) in other.0 {
            all.push((count, s.and2(at, theirs)));
        }
        all.sort_by_key(|&(count, _)| count);
        for (count, at) in all {
            match self.0.last_mut() {
                Some((last, cond)) if *last == count => *cond = s.or2(*cond, at),
                _ => self.0.push((count, at)),
            }
        }
        self.normalize(s);
    }

    /// A single count holds on the whole path.
    fn normalize(&mut self, s: &mut Terms) {
        if let [(_, at)] = self.0.as_mut_slice() {
            *at = s.tt();
        }
    }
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

    /// Queues a state without inspecting the other states at its key.
    pub(crate) fn push_unmerged(&mut self, key: K, cursor: C) {
        self.buckets.entry(key).or_default().push(cursor);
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
