use ir_core::ast::{BlockId, Edge, Function, Term};

use super::{Budget, Stop, unresolved_exit};

pub(super) struct Incoming<'f> {
    pub from: usize,
    // Distinguish the two edges of a BranchIf even when their destinations coincide.
    pub arm: usize,
    pub edge: &'f Edge,
}

pub(super) struct Plan<'f> {
    pub order: Vec<usize>,
    pub included: Vec<bool>,
    pub incoming: Vec<Vec<Incoming<'f>>>,
    /// No execution completes the site's block: it traps, or every walk to it passes a
    /// trapping block. `order` is then empty.
    pub vacuous: bool,
    /// `completes[b]`: some walk from entry reaches block `b`'s terminator without
    /// passing a trapping block (or `b` trapping itself).
    pub completes: Vec<bool>,
}

/// An exact return or a transfer whose continuation is unknown.
pub(super) fn ends_bypass(term: &Term, block: BlockId, calls: Option<&crate::receipt::PathPlan>) -> bool {
    matches!(term, Term::Return(_)) || unresolved_exit(term, block, calls).is_some()
}

impl<'f> Plan<'f> {
    /// `traps[b]`: block `b` always traps before its terminator, so its edges are
    /// never taken.
    pub fn new(
        f: &'f Function,
        target: &super::Target<'_>,
        max_blocks: usize,
        traps: &[bool],
        calls: Option<&crate::receipt::PathPlan>,
    ) -> Result<Self, Stop> {
        let at = target.block.0 as usize;
        let super::Target { bypass, first_visit, .. } = *target;
        let count = f.blocks.len();
        if at >= count {
            return Err(Stop::Unsupported);
        }
        if max_blocks == 0 {
            return Err(Stop::Limit(Budget::Blocks));
        }
        // A bypass cannot enter the observed block and still return without observing
        // its terminator; traps within that block do not count as normal returns.
        let avoids = |block| !bypass || block != at;
        // A first-visit witness stops on arrival. No edge leaving the target
        // can contribute, even a self edge. Never cut these edges for bounds.
        let follows = |block: usize| !traps[block] && (!first_visit || block != at)
            && (!bypass || calls.and_then(|p| p.site(BlockId(block as u32))).is_some()
                || !ends_bypass(&f.blocks[block].term, BlockId(block as u32), calls));
        let mut incoming = (0..count).map(|_| Vec::new()).collect::<Vec<_>>();
        for (from, body) in f.blocks.iter().enumerate() {
            if !avoids(from) || !follows(from) {
                continue;
            }
            for (arm, edge) in body.term.edges().enumerate() {
                if !avoids(edge.block.0 as usize) {
                    continue;
                }
                incoming
                    .get_mut(edge.block.0 as usize)
                    .ok_or(Stop::Unsupported)?
                    .push(Incoming { from, arm, edge });
            }
        }
        // The verifier requires every block to be reachable from entry, but not
        // without passing a trapping block.
        let mut reachable = vec![false; count];
        reachable[0] = avoids(0);
        let mut walk = if avoids(0) { vec![0] } else { Vec::new() };
        while let Some(block) = walk.pop() {
            if !follows(block) {
                continue;
            }
            for edge in f.blocks[block].term.edges() {
                let to = edge.block.0 as usize;
                if avoids(to) && !std::mem::replace(&mut reachable[to], true) {
                    walk.push(to);
                }
            }
        }
        let completes: Vec<bool> = reachable.iter().zip(traps).map(|(&reached, &trap)| reached && !trap).collect();
        let mut ancestors: Vec<_> = if bypass {
            f.blocks.iter().enumerate().filter_map(|(block, body)| {
                (completes[block] && ends_bypass(&body.term, BlockId(block as u32), calls)).then_some(block)
            }).take(max_blocks.saturating_add(1)).collect()
        } else if completes[at] {
            vec![at]
        } else {
            Vec::new()
        };
        if ancestors.len() > max_blocks {
            return Err(Stop::Limit(Budget::Blocks));
        }
        if ancestors.is_empty() {
            return Ok(Self { order: Vec::new(), included: vec![false; count], incoming, vacuous: true, completes });
        }

        // All reachable ancestors of the site are therefore on an entry-to-site walk,
        // including any backedges through the site itself. Never choose an arbitrary
        // predecessor or ignore one on account of depth, even if the remaining path
        // would still reach the site.
        let mut included = vec![false; count];
        for &block in &ancestors {
            included[block] = true;
        }
        let mut index = 0;
        while let Some(&block) = ancestors.get(index) {
            for pred in &incoming[block] {
                if reachable[pred.from] && !std::mem::replace(&mut included[pred.from], true) {
                    if ancestors.len() == max_blocks {
                        return Err(Stop::Limit(Budget::Blocks));
                    }
                    ancestors.push(pred.from);
                }
            }
            index += 1;
        }
        if !included[0] || incoming[0].iter().any(|pred| included[pred.from]) {
            return Err(if included[0] { Stop::Loop } else { Stop::Unsupported });
        }

        let mut pending = vec![0; count];
        for &block in &ancestors {
            pending[block] = incoming[block].iter().filter(|pred| included[pred.from]).count();
        }
        let mut order = Vec::with_capacity(ancestors.len());
        order.push(0);
        index = 0;
        while let Some(&block) = order.get(index) {
            if !follows(block) {
                index += 1;
                continue;
            }
            for edge in f.blocks[block].term.edges() {
                let to = edge.block.0 as usize;
                if included[to] {
                    pending[to] -= 1;
                    if pending[to] == 0 {
                        order.push(to);
                    }
                }
            }
            index += 1;
        }
        if order.len() != ancestors.len() {
            return Err(Stop::Loop);
        }
        Ok(Self {
            order,
            included,
            incoming,
            vacuous: false,
            completes,
        })
    }
}
