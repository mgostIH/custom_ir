//! Boundary/cut-set selection and residual-cycle verification.
use std::collections::{BTreeMap, BTreeSet};

use ir_core::{
    ast::BlockId,
    provenance::{Address, Provenance, Site},
};
use ir_passes::correspondence::{SiteMap, SiteStatus};

use super::region::RecurrentRegion;

/// Keeps the original IR/machine site distinct from any normalized analysis view.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct SiteOrigin {
    pub original: Site,
    pub analysis: Option<Site>,
    pub guest: Option<Address>,
}

impl SiteOrigin {
    pub fn from_maps(
        original: Site,
        origins: Option<&Provenance>,
        site_map: Option<&SiteMap>,
    ) -> Self {
        let analysis = site_map.and_then(|map| match map.get(original)? {
            SiteStatus::Preserved(s) | SiteStatus::Rewritten(s) => Some(s),
            SiteStatus::Folded | SiteStatus::Elided => None,
        });
        let guest = origins
            .and_then(|prov| prov.get(&original))
            .and_then(|bundle| bundle.first())
            .map(|inst| inst.address);
        Self {
            original,
            analysis,
            guest,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum BoundaryRole {
    LoopHeader,
    IrreducibleEntry,
    ResidualCycleCut,
    ExternalCut,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BoundaryCandidate {
    pub origin: SiteOrigin,
    pub block: BlockId,
    pub role: BoundaryRole,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CutSet {
    pub cuts: Vec<BoundaryCandidate>,
    pub complete: bool,
    pub residual_cycle: Option<Vec<BlockId>>,
}

/// Checks whether removing `cut_blocks` breaks every cycle strictly inside `region.body`.
pub fn find_residual_cycle(region: &RecurrentRegion, cut_blocks: &BTreeSet<BlockId>) -> Option<Vec<BlockId>> {
    let body_set: BTreeSet<BlockId> = region.body.iter().copied().collect();
    let mut adj: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for edge in &region.edges {
        if body_set.contains(&edge.to) && !cut_blocks.contains(&edge.from) && !cut_blocks.contains(&edge.to) {
            adj.entry(edge.from).or_default().push(edge.to);
        }
    }
    // 0 = unvisited, 1 = on stack, 2 = finished.
    let mut color: BTreeMap<BlockId, u8> = BTreeMap::new();
    let mut stack: Vec<BlockId> = Vec::new();
    let mut iter_stack: Vec<(BlockId, usize)> = Vec::new();

    for &start in &region.body {
        if cut_blocks.contains(&start) || color.contains_key(&start) {
            continue;
        }
        color.insert(start, 1);
        stack.push(start);
        iter_stack.push((start, 0));
        while let Some((node, idx)) = iter_stack.last_mut() {
            let cur = *node;
            let next_opt = adj.get(&cur).and_then(|list| list.get(*idx).copied());
            match next_opt {
                Some(next) => {
                    *idx += 1;
                    match color.get(&next).copied().unwrap_or(0) {
                        0 => {
                            color.insert(next, 1);
                            stack.push(next);
                            iter_stack.push((next, 0));
                        }
                        1 => {
                            let pos = stack.iter().position(|&b| b == next).unwrap_or(0);
                            return Some(stack[pos..].to_vec());
                        }
                        _ => {}
                    }
                }
                None => {
                    color.insert(cur, 2);
                    stack.pop();
                    iter_stack.pop();
                }
            }
        }
    }
    None
}

/// Validates a caller-supplied cut set without mutating it.
pub fn verify_cut_set(
    region: &RecurrentRegion,
    cut_blocks: &[BlockId],
    origins: Option<&Provenance>,
    site_map: Option<&SiteMap>,
) -> CutSet {
    let header_set: BTreeSet<BlockId> = region.headers.iter().copied().collect();
    let mut unique: BTreeSet<BlockId> = BTreeSet::new();
    let mut cuts = Vec::new();
    for &block in cut_blocks {
        if !unique.insert(block) {
            continue;
        }
        let role = if header_set.contains(&block) {
            if region.irreducible {
                BoundaryRole::IrreducibleEntry
            } else {
                BoundaryRole::LoopHeader
            }
        } else {
            BoundaryRole::ExternalCut
        };
        cuts.push(BoundaryCandidate {
            origin: SiteOrigin::from_maps(Site::Term(block), origins, site_map),
            block,
            role,
        });
    }
    let residual_cycle = find_residual_cycle(region, &unique);
    CutSet {
        cuts,
        complete: residual_cycle.is_none(),
        residual_cycle,
    }
}

/// Selects a deterministic cut set starting from all region entries and cutting
/// any remaining internal cycle (e.g., nested loops or irreducible sub-cycles).
pub fn select_cuts(
    region: &RecurrentRegion,
    origins: Option<&Provenance>,
    site_map: Option<&SiteMap>,
) -> CutSet {
    let mut cut_set: BTreeSet<BlockId> = region.headers.iter().copied().collect();
    let mut cuts: Vec<BoundaryCandidate> = region
        .headers
        .iter()
        .map(|&block| BoundaryCandidate {
            origin: SiteOrigin::from_maps(Site::Term(block), origins, site_map),
            block,
            role: if region.irreducible {
                BoundaryRole::IrreducibleEntry
            } else {
                BoundaryRole::LoopHeader
            },
        })
        .collect();

    let limit = region.body.len();
    for _ in 0..limit {
        let Some(cycle) = find_residual_cycle(region, &cut_set) else {
            return CutSet {
                cuts,
                complete: true,
                residual_cycle: None,
            };
        };
        let Some(&pick) = cycle.iter().min() else {
            break;
        };
        if !cut_set.insert(pick) {
            break;
        }
        cuts.push(BoundaryCandidate {
            origin: SiteOrigin::from_maps(Site::Term(pick), origins, site_map),
            block: pick,
            role: BoundaryRole::ResidualCycleCut,
        });
    }
    let residual_cycle = find_residual_cycle(region, &cut_set);
    CutSet {
        cuts,
        complete: residual_cycle.is_none(),
        residual_cycle,
    }
}
