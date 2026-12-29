//! Recurrent-region recovery preserving distinct original CFG edge ordinals.
use std::collections::{BTreeMap, BTreeSet};

use ir_core::ast::{BlockId, Function};

use crate::region::{AbnormalExit, LoopRegion, RegionTree};

/// A single directed CFG edge retaining its terminator edge ordinal so parallel
/// edges (e.g., `BranchIf` where `yes` and `no` share a target) stay distinct.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct EdgeRef {
    pub from: BlockId,
    pub ordinal: usize,
    pub to: BlockId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecurrentRegion {
    pub header: BlockId,
    pub headers: Vec<BlockId>,
    pub body: Vec<BlockId>,
    pub latches: Vec<BlockId>,
    pub edges: Vec<EdgeRef>,
    pub back_edges: Vec<EdgeRef>,
    pub normal_exits: Vec<EdgeRef>,
    pub abnormal_exits: Vec<(BlockId, AbnormalExit)>,
    pub irreducible: bool,
    pub children: Vec<BlockId>,
    pub parallel_edge_pairs: usize,
}

impl RecurrentRegion {
    pub fn from_loop(header: BlockId, loop_reg: &LoopRegion, function: &Function) -> Self {
        let body_set: BTreeSet<BlockId> = loop_reg.body.iter().copied().collect();
        let header_set: BTreeSet<BlockId> = loop_reg.headers.iter().copied().collect();
        let mut edges = Vec::new();
        let mut back_edges = Vec::new();
        let mut normal_exits = Vec::new();
        let mut parallel_edge_pairs = 0usize;

        for &from in &loop_reg.body {
            let Some(block) = function.blocks.get(from.0 as usize) else {
                continue;
            };
            let mut seen_targets: BTreeMap<BlockId, usize> = BTreeMap::new();
            for (ordinal, edge) in block.term.edges().enumerate() {
                let eref = EdgeRef {
                    from,
                    ordinal,
                    to: edge.block,
                };
                *seen_targets.entry(edge.block).or_default() += 1;
                edges.push(eref);
                if body_set.contains(&edge.block) {
                    if header_set.contains(&edge.block) {
                        back_edges.push(eref);
                    }
                } else if !matches!(block.term, ir_core::ast::Term::Call { .. }) {
                    normal_exits.push(eref);
                }
            }
            for count in seen_targets.into_values() {
                if count > 1 {
                    parallel_edge_pairs += count - 1;
                }
            }
        }

        Self {
            header,
            headers: loop_reg.headers.clone(),
            body: loop_reg.body.clone(),
            latches: loop_reg.latches.clone(),
            edges,
            back_edges,
            normal_exits,
            abnormal_exits: loop_reg.abnormal_exits.clone(),
            irreducible: loop_reg.irreducible,
            children: loop_reg.children.clone(),
            parallel_edge_pairs,
        }
    }
}

/// Recovers all recurrent regions in deterministic header order after checking
/// intermediate CFG/SSA structure (without rejecting layout-bound `RequireConcrete`).
pub fn recover_regions(function: &Function) -> Result<(RegionTree, Vec<RecurrentRegion>), String> {
    ir_core::verify::check_structure(function)?;
    let tree = RegionTree::build(function)?;
    let regions = tree
        .loops
        .iter()
        .map(|(&header, loop_reg)| RecurrentRegion::from_loop(header, loop_reg, function))
        .collect();
    Ok((tree, regions))
}
