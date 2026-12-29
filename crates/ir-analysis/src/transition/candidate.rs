//! Top-level solver-independent transition candidate analysis.
use ir_core::{
    ast::{BlockId, Function},
    provenance::Provenance,
};
use ir_passes::correspondence::SiteMap;

use crate::region::RegionTree;

use super::{
    boundary::{CutSet, select_cuts},
    coordinate::{Coordinate, classify_coordinates},
    effect::{EffectSummary, collect_effects},
    recurrence::{RecurrenceHint, recover_recurrences},
    region::{RecurrentRegion, recover_regions},
};

/// Purely structural transition candidate. Carries NO theorem authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionCandidate {
    pub header: BlockId,
    pub region: RecurrentRegion,
    pub cuts: CutSet,
    pub coordinates: Vec<Coordinate>,
    pub recurrences: Vec<RecurrenceHint>,
    pub effects: EffectSummary,
    pub max_consumption_width: u32,
    pub has_unresolved_call: bool,
    pub has_opaque_effect: bool,
    pub irreducible: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionReport {
    pub tree: RegionTree,
    pub candidates: Vec<TransitionCandidate>,
}

/// Analyzes all recurrent regions of `function` without invoking any solver.
pub fn analyze_transitions(
    function: &Function,
    origins: Option<&Provenance>,
    site_map: Option<&SiteMap>,
) -> Result<TransitionReport, String> {
    let (tree, regions) = recover_regions(function)?;
    let values = crate::value::analyze_structural(function).ok();
    let mut candidates = Vec::with_capacity(regions.len());
    for region in regions {
        let cuts = select_cuts(&region, origins, site_map);
        let recurrences = recover_recurrences(function, &region, values.as_ref());
        let coordinates = classify_coordinates(function, &region, &recurrences);
        let effects = collect_effects(function, &region, origins, site_map);
        let max_consumption_width = recurrences
            .iter()
            .map(|r| r.consumption_width)
            .max()
            .unwrap_or(1);
        let has_unresolved_call = !effects.calls.is_empty();
        let has_opaque_effect = effects.has_opaque_effect;
        let irreducible = region.irreducible;
        candidates.push(TransitionCandidate {
            header: region.header,
            region,
            cuts,
            coordinates,
            recurrences,
            effects,
            max_consumption_width,
            has_unresolved_call,
            has_opaque_effect,
            irreducible,
        });
    }
    Ok(TransitionReport { tree, candidates })
}
