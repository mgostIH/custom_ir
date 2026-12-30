//! Stage 2 observed-cell Horn feature partition and conflict-driven
//! feature refinement (§4a.10, §5.18).
//!
//! Only cells actually populated by retained concrete points are instantiated;
//! unseen feature keys remain unclassified (`None`). Reachable coverage checks
//! explicitly reject unclassified reachable states.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::dfa::StateId;
use super::ice::{
    BitSet, FeatureId, IceConstraint, IceConstraintId, IceConstraintStore, IceError, PhaseKey,
    PointId,
};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CellId(pub u32);

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FeatureKey {
    pub bits: Vec<bool>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HornConfig {
    pub enforce_functional: bool,
    pub max_cells: usize,
    pub max_work: usize,
}

impl Default for HornConfig {
    fn default() -> Self {
        Self {
            enforce_functional: true,
            max_cells: 4096,
            max_work: 262_144,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HornReason {
    MustContain {
        constraint: IceConstraintId,
        point: PointId,
    },
    Implication {
        constraint: IceConstraintId,
        from_phase: PhaseKey,
        from_cell: CellId,
        from_class: StateId,
        src_point: PointId,
        dst_point: PointId,
        parent_node: usize,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HornStep {
    pub phase: PhaseKey,
    pub cell: CellId,
    pub class: StateId,
    pub reason: HornReason,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HornConflictKind {
    Forbidden {
        forbidden: IceConstraintId,
        point: PointId,
        class: StateId,
    },
    ExcludedDestination {
        constraint: IceConstraintId,
        exclusion: IceConstraintId,
        point: PointId,
        class: StateId,
    },
    NonFunctionalCollision {
        existing_class: StateId,
        new_class: StateId,
        existing_chain: Vec<HornStep>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HornConflict {
    pub phase: PhaseKey,
    pub cell: CellId,
    pub kind: HornConflictKind,
    pub derivation: Vec<HornStep>,
    pub conflicting_points: Vec<PointId>,
    /// Linear-size witness groups keyed by `(phase, cell)` containing only the
    /// concrete points actually involved in the conflict derivation (no
    /// uninvolved bystanders, no quadratic pair materialization).
    pub same_cell_groups: Vec<Vec<PointId>>,
}

/// Least-model membership table over observed feature cells only.
/// Any feature signature not present in `cells` is intentionally unclassified.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HornPartition {
    pub features: Vec<FeatureId>,
    cells: BTreeMap<(PhaseKey, FeatureKey), CellId>,
    cell_points: BTreeMap<(PhaseKey, CellId), Vec<PointId>>,
    cell_classes: BTreeMap<(PhaseKey, CellId), BTreeSet<StateId>>,
    point_cell: BTreeMap<PointId, (PhaseKey, CellId)>,
}

impl HornPartition {
    /// Mixes partition structure deterministically without `Debug` formatting.
    pub(crate) fn mix_hash(&self, h: &mut u64) {
        let mix_u8 = |h: &mut u64, b: u8| {
            *h ^= u64::from(b);
            *h = h.wrapping_mul(0x0100_0000_01b3);
        };
        let mix_u64 = |h: &mut u64, v: u64| {
            for b in v.to_le_bytes() {
                mix_u8(h, b);
            }
        };
        mix_u64(h, self.features.len() as u64);
        for fid in &self.features {
            mix_u64(h, u64::from(fid.0));
        }
        mix_u64(h, self.cells.len() as u64);
        for ((phase, key), cid) in &self.cells {
            mix_u64(h, phase.0);
            mix_u64(h, key.bits.len() as u64);
            for &bit in &key.bits {
                mix_u8(h, u8::from(bit));
            }
            mix_u64(h, u64::from(cid.0));
        }
        mix_u64(h, self.cell_classes.len() as u64);
        for ((phase, cid), classes) in &self.cell_classes {
            mix_u64(h, phase.0);
            mix_u64(h, u64::from(cid.0));
            mix_u64(h, classes.len() as u64);
            for cls in classes {
                mix_u64(h, u64::from(cls.0));
            }
        }
    }

    pub fn cell_count(&self) -> usize {
        self.cells.len()
    }

    pub fn cell_of_point(&self, point: PointId) -> Option<(PhaseKey, CellId)> {
        self.point_cell.get(&point).copied()
    }

    pub fn classes_for_key(&self, phase: PhaseKey, key: &FeatureKey) -> Option<&BTreeSet<StateId>> {
        let cid = self.cells.get(&(phase, key.clone()))?;
        self.cell_classes.get(&(phase, *cid))
    }

    /// Returns the unique assigned class for `(phase, key)` when present and
    /// unambiguous; returns `None` for unseen or unclassified cells.
    pub fn classify_unique(&self, phase: PhaseKey, key: &FeatureKey) -> Option<StateId> {
        let classes = self.classes_for_key(phase, key)?;
        if classes.len() == 1 {
            classes.iter().next().copied()
        } else {
            None
        }
    }

    /// Fails coverage if any reachable `(phase, key)` lands in an unseen,
    /// empty, or ambiguous (multi-class) cell.
    pub fn check_reachable_coverage(&self, reachable: &[(PhaseKey, FeatureKey)]) -> Result<(), usize> {
        for (idx, (phase, key)) in reachable.iter().enumerate() {
            if self.classify_unique(*phase, key).is_none() {
                return Err(idx);
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HornOutcome {
    Consistent {
        partition: HornPartition,
        work: usize,
    },
    ExcludedConflict {
        constraint: IceConstraintId,
        exclusion: IceConstraintId,
        point: PointId,
        class: StateId,
        phase: PhaseKey,
        /// Populated when the excluded destination was reached through a
        /// recoverable cell collision so widening can try separating the cell.
        recoverable: Option<HornConflict>,
        work: usize,
    },
    Conflict {
        conflict: HornConflict,
        work: usize,
    },
    BudgetExhausted {
        reason: &'static str,
        work: usize,
    },
}

fn feature_key_for_point(
    features: &[FeatureId],
    feature_evals: &[BitSet],
    point: PointId,
) -> FeatureKey {
    let bits = features
        .iter()
        .map(|fid| feature_evals[fid.0 as usize].get(point.0 as usize))
        .collect();
    FeatureKey { bits }
}

/// Computes the deterministic least-model Horn closure over the feature cells
/// observed among `store.points()` using `active_features`.
pub fn solve_horn_partition(
    store: &IceConstraintStore,
    active_features: &[FeatureId],
    feature_evals: &[BitSet],
    config: HornConfig,
) -> Result<HornOutcome, IceError> {
    let num_points = store.points().len();
    if feature_evals.len() > store.limits().max_features
        || active_features.len() > store.limits().max_features
    {
        return Err(IceError::CapacityExceeded("feature count exceeds limit"));
    }

    let mut work = 0usize;
    let charge = |work: &mut usize, n: usize| -> bool {
        *work = work.saturating_add(n);
        *work <= config.max_work
    };

    if !charge(&mut work, feature_evals.len().saturating_add(active_features.len())) {
        return Ok(HornOutcome::BudgetExhausted {
            reason: "horn feature validation work exhausted",
            work,
        });
    }
    for eval in feature_evals {
        if eval.len_bits() != num_points {
            return Err(IceError::MalformedClassifier);
        }
    }
    for fid in active_features {
        if (fid.0 as usize) >= feature_evals.len() {
            return Err(IceError::MalformedClassifier);
        }
    }

    let mut cells: BTreeMap<(PhaseKey, FeatureKey), CellId> = BTreeMap::new();
    let mut cell_points: BTreeMap<(PhaseKey, CellId), Vec<PointId>> = BTreeMap::new();
    let mut point_cell: BTreeMap<PointId, (PhaseKey, CellId)> = BTreeMap::new();
    let mut next_cell_by_phase: BTreeMap<PhaseKey, u32> = BTreeMap::new();

    for pt in store.points() {
        if !charge(&mut work, active_features.len().saturating_add(1)) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn partition build work exhausted",
                work,
            });
        }
        let key = feature_key_for_point(active_features, feature_evals, pt.id);
        let cid = if let Some(&existing) = cells.get(&(pt.phase, key.clone())) {
            existing
        } else {
            if cells.len() >= config.max_cells {
                return Ok(HornOutcome::BudgetExhausted {
                    reason: "horn observed-cell limit exceeded",
                    work,
                });
            }
            let counter = next_cell_by_phase.entry(pt.phase).or_insert(0);
            let id = CellId(*counter);
            *counter = counter
                .checked_add(1)
                .ok_or(IceError::CapacityExceeded("cell ID overflow"))?;
            cells.insert((pt.phase, key), id);
            id
        };
        cell_points.entry((pt.phase, cid)).or_default().push(pt.id);
        point_cell.insert(pt.id, (pt.phase, cid));
    }

    let mut excluded: BTreeMap<PointId, IceConstraintId> = BTreeMap::new();
    for stored in store.iter_active_exclusions() {
        if !charge(&mut work, 1) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn exclusion indexing work exhausted",
                work,
            });
        }
        if let IceConstraint::MayExclude { point, exclusion } = &stored.constraint
            && let Some(pt) = store.point(*point)
        {
            let key = exclusion.key();
            if key.phase_id == pt.phase.0
                && key.domain_id == store.domain_id()
                && pt.exclusion_predicate == Some(key.predicate_id)
                && exclusion.invariant_epoch() == store.invariant_epoch()
            {
                excluded.entry(*point).or_insert(stored.id);
            }
        }
    }

    // Keep Forbidden enforced conservatively even if a point carries MayExclude.
    let mut forbidden: BTreeMap<(PhaseKey, CellId, StateId), (IceConstraintId, PointId)> =
        BTreeMap::new();
    for stored in store.iter_active_forbidden() {
        if !charge(&mut work, 1) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn forbidden indexing work exhausted",
                work,
            });
        }
        if let IceConstraint::Forbidden { point, class, .. } = stored.constraint
            && let Some(&(phase, cid)) = point_cell.get(&point)
        {
            forbidden
                .entry((phase, cid, class))
                .or_insert((stored.id, point));
        }
    }

    struct HornOutEdge {
        constraint: IceConstraintId,
        dst_phase: PhaseKey,
        dst_cell: CellId,
        dst_class: StateId,
        src_point: PointId,
        dst_point: PointId,
    }
    let mut edges_by_src: BTreeMap<(PhaseKey, CellId, StateId), Vec<HornOutEdge>> =
        BTreeMap::new();
    for stored in store.iter_active_implications() {
        if !charge(&mut work, 1) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn implication indexing work exhausted",
                work,
            });
        }
        if let IceConstraint::Implies(edge) = stored.constraint
            && !excluded.contains_key(&edge.source)
            && let (Some(&(sp, sc)), Some(&(dp, dc))) =
                (point_cell.get(&edge.source), point_cell.get(&edge.destination))
        {
            edges_by_src
                .entry((sp, sc, edge.source_class))
                .or_default()
                .push(HornOutEdge {
                    constraint: stored.id,
                    dst_phase: dp,
                    dst_cell: dc,
                    dst_class: edge.destination_class,
                    src_point: edge.source,
                    dst_point: edge.destination,
                });
        }
    }

    let mut nodes: Vec<HornStep> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut assigned: BTreeMap<(PhaseKey, CellId, StateId), usize> = BTreeMap::new();
    let mut cell_classes: BTreeMap<(PhaseKey, CellId), BTreeSet<StateId>> = BTreeMap::new();
    // Track concrete points responsible for activating each cell fact so conflict
    // reports identify the exact colliding retained points.
    let mut cell_witness_points: BTreeMap<(PhaseKey, CellId, StateId), BTreeSet<PointId>> =
        BTreeMap::new();

    for stored in store.iter_active_must() {
        if !charge(&mut work, 1) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn seed work exhausted",
                work,
            });
        }
        if let IceConstraint::MustContain { point, class, .. } = stored.constraint
            && let Some(&(phase, cid)) = point_cell.get(&point)
        {
            if let Some(&excl_id) = excluded.get(&point) {
                return Ok(HornOutcome::ExcludedConflict {
                    constraint: stored.id,
                    exclusion: excl_id,
                    point,
                    class,
                    phase,
                    recoverable: None,
                    work,
                });
            }
            let node_idx = nodes.len();
            nodes.push(HornStep {
                phase,
                cell: cid,
                class,
                reason: HornReason::MustContain {
                    constraint: stored.id,
                    point,
                },
            });
            queue.push_back(node_idx);
        }
    }

    while let Some(node_idx) = queue.pop_front() {
        if !charge(&mut work, 1) {
            return Ok(HornOutcome::BudgetExhausted {
                reason: "horn closure work exhausted",
                work,
            });
        }
        let step = nodes[node_idx].clone();
        if assigned.contains_key(&(step.phase, step.cell, step.class)) {
            continue;
        }
        let mut cur_points: BTreeSet<PointId> = BTreeSet::new();
        match step.reason {
            HornReason::MustContain { point, .. } => {
                cur_points.insert(point);
            }
            HornReason::Implication {
                src_point,
                dst_point,
                ..
            } => {
                cur_points.insert(src_point);
                cur_points.insert(dst_point);
            }
        }
        if let Some(all_in_cell) = cell_points.get(&(step.phase, step.cell)) {
            if !charge(&mut work, all_in_cell.len()) {
                return Ok(HornOutcome::BudgetExhausted {
                    reason: "horn cell-witness collection work exhausted",
                    work,
                });
            }
            for &p in all_in_cell {
                cur_points.insert(p);
            }
        }

        if let Some(&(forb_id, forb_pt)) = forbidden.get(&(step.phase, step.cell, step.class)) {
            let derivation = reconstruct_horn_chain(&nodes, node_idx);
            let mut points_set = cur_points;
            points_set.insert(forb_pt);
            for s in &derivation {
                if !collect_horn_step_points(
                    s,
                    &cell_points,
                    &mut points_set,
                    &mut work,
                    config.max_work,
                ) {
                    return Ok(HornOutcome::BudgetExhausted {
                        reason: "horn conflict witness collection work exhausted",
                        work,
                    });
                }
            }
            let same_cell_groups = collect_same_cell_groups(
                &derivation,
                &[],
                Some((step.phase, step.cell, forb_pt)),
                &point_cell,
                &mut work,
                config.max_work,
            );
            let Some(same_cell_groups) = same_cell_groups else {
                return Ok(HornOutcome::BudgetExhausted {
                    reason: "horn conflict witness group work exhausted",
                    work,
                });
            };
            return Ok(HornOutcome::Conflict {
                conflict: HornConflict {
                    phase: step.phase,
                    cell: step.cell,
                    kind: HornConflictKind::Forbidden {
                        forbidden: forb_id,
                        point: forb_pt,
                        class: step.class,
                    },
                    derivation,
                    conflicting_points: points_set.into_iter().collect(),
                    same_cell_groups,
                },
                work,
            });
        }

        if config.enforce_functional
            && let Some(existing) = cell_classes.get(&(step.phase, step.cell))
            && let Some(&other_class) = existing.iter().find(|&&c| c != step.class)
        {
            let other_node = assigned[&(step.phase, step.cell, other_class)];
            let existing_chain = reconstruct_horn_chain(&nodes, other_node);
            let derivation = reconstruct_horn_chain(&nodes, node_idx);
            let mut points_set = cur_points;
            if let Some(prev_pts) = cell_witness_points.get(&(step.phase, step.cell, other_class)) {
                if !charge(&mut work, prev_pts.len()) {
                    return Ok(HornOutcome::BudgetExhausted {
                        reason: "horn collision witness collection work exhausted",
                        work,
                    });
                }
                points_set.extend(prev_pts.iter().copied());
            }
            for s in existing_chain.iter().chain(derivation.iter()) {
                if !collect_horn_step_points(
                    s,
                    &cell_points,
                    &mut points_set,
                    &mut work,
                    config.max_work,
                ) {
                    return Ok(HornOutcome::BudgetExhausted {
                        reason: "horn collision witness collection work exhausted",
                        work,
                    });
                }
            }
            let Some(same_cell_groups) = collect_same_cell_groups(
                &derivation,
                &existing_chain,
                None,
                &point_cell,
                &mut work,
                config.max_work,
            ) else {
                return Ok(HornOutcome::BudgetExhausted {
                    reason: "horn conflict witness group work exhausted",
                    work,
                });
            };
            return Ok(HornOutcome::Conflict {
                conflict: HornConflict {
                    phase: step.phase,
                    cell: step.cell,
                    kind: HornConflictKind::NonFunctionalCollision {
                        existing_class: other_class,
                        new_class: step.class,
                        existing_chain,
                    },
                    derivation,
                    conflicting_points: points_set.into_iter().collect(),
                    same_cell_groups,
                },
                work,
            });
        }

        assigned.insert((step.phase, step.cell, step.class), node_idx);
        cell_classes
            .entry((step.phase, step.cell))
            .or_default()
            .insert(step.class);
        cell_witness_points
            .entry((step.phase, step.cell, step.class))
            .or_default()
            .extend(cur_points.iter().copied());

        if let Some(outs) = edges_by_src.get(&(step.phase, step.cell, step.class)) {
            for out in outs {
                if !charge(&mut work, 1) {
                    return Ok(HornOutcome::BudgetExhausted {
                        reason: "horn edge propagation work exhausted",
                        work,
                    });
                }
                if let Some(&excl_id) = excluded.get(&out.dst_point) {
                    let derivation = reconstruct_horn_chain(&nodes, node_idx);
                    let Some(same_cell_groups) = collect_same_cell_groups(
                        &derivation,
                        &[],
                        Some((step.phase, step.cell, out.src_point)),
                        &point_cell,
                        &mut work,
                        config.max_work,
                    ) else {
                        return Ok(HornOutcome::BudgetExhausted {
                            reason: "horn exclusion conflict witness group work exhausted",
                            work,
                        });
                    };
                    let recoverable = if same_cell_groups.is_empty() {
                        None
                    } else {
                        let mut points_set = cur_points;
                        points_set.insert(out.src_point);
                        points_set.insert(out.dst_point);
                        for s in &derivation {
                            if !collect_horn_step_points(
                                s,
                                &cell_points,
                                &mut points_set,
                                &mut work,
                                config.max_work,
                            ) {
                                return Ok(HornOutcome::BudgetExhausted {
                                    reason: "horn exclusion witness collection work exhausted",
                                    work,
                                });
                            }
                        }
                        Some(HornConflict {
                            phase: step.phase,
                            cell: step.cell,
                            kind: HornConflictKind::ExcludedDestination {
                                constraint: out.constraint,
                                exclusion: excl_id,
                                point: out.dst_point,
                                class: out.dst_class,
                            },
                            derivation,
                            conflicting_points: points_set.into_iter().collect(),
                            same_cell_groups,
                        })
                    };
                    return Ok(HornOutcome::ExcludedConflict {
                        constraint: out.constraint,
                        exclusion: excl_id,
                        point: out.dst_point,
                        class: out.dst_class,
                        phase: out.dst_phase,
                        recoverable,
                        work,
                    });
                }
                if !assigned.contains_key(&(out.dst_phase, out.dst_cell, out.dst_class)) {
                    let next_idx = nodes.len();
                    nodes.push(HornStep {
                        phase: out.dst_phase,
                        cell: out.dst_cell,
                        class: out.dst_class,
                        reason: HornReason::Implication {
                            constraint: out.constraint,
                            from_phase: step.phase,
                            from_cell: step.cell,
                            from_class: step.class,
                            src_point: out.src_point,
                            dst_point: out.dst_point,
                            parent_node: node_idx,
                        },
                    });
                    queue.push_back(next_idx);
                }
            }
        }
    }

    Ok(HornOutcome::Consistent {
        partition: HornPartition {
            features: active_features.to_vec(),
            cells,
            cell_points,
            cell_classes,
            point_cell,
        },
        work,
    })
}

/// Picks the lowest-index unused feature that splits a derivation-witness group
/// in `conflict.same_cell_groups` in linear time (never picking cross-phase or
/// bystander-only separators).
pub fn select_separating_feature(
    conflict: &HornConflict,
    active_features: &[FeatureId],
    feature_evals: &[BitSet],
) -> Option<FeatureId> {
    let mut unlimited = usize::MAX;
    select_separating_feature_with_work(conflict, active_features, feature_evals, &mut unlimited)
        .flatten()
}

/// Budgeted variant of [`select_separating_feature`]. Returns `None` if
/// `remaining_work` was exhausted while scanning features or witness groups.
pub fn select_separating_feature_with_work(
    conflict: &HornConflict,
    active_features: &[FeatureId],
    feature_evals: &[BitSet],
    remaining_work: &mut usize,
) -> Option<Option<FeatureId>> {
    let charge = |rem: &mut usize, cost: usize| -> bool {
        if *rem < cost {
            *rem = 0;
            false
        } else {
            *rem -= cost;
            true
        }
    };
    if !charge(remaining_work, active_features.len().saturating_add(1)) {
        return None;
    }
    let used: BTreeSet<FeatureId> = active_features.iter().copied().collect();
    if conflict.same_cell_groups.is_empty() {
        return Some(None);
    }
    for (idx, eval) in feature_evals.iter().enumerate() {
        if !charge(remaining_work, 1) {
            return None;
        }
        let Ok(raw_id) = u32::try_from(idx) else {
            return Some(None);
        };
        let fid = FeatureId(raw_id);
        if used.contains(&fid) {
            continue;
        }
        let mut splits_group = false;
        for group in &conflict.same_cell_groups {
            if !charge(remaining_work, 1) {
                return None;
            }
            let Some(&first_pt) = group.first() else {
                continue;
            };
            let first = eval.get(first_pt.0 as usize);
            for &p in group.iter().skip(1) {
                if !charge(remaining_work, 1) {
                    return None;
                }
                if eval.get(p.0 as usize) != first {
                    splits_group = true;
                    break;
                }
            }
            if splits_group {
                break;
            }
        }
        if splits_group {
            return Some(Some(fid));
        }
    }
    Some(None)
}

fn collect_same_cell_groups(
    chain_a: &[HornStep],
    chain_b: &[HornStep],
    extra: Option<(PhaseKey, CellId, PointId)>,
    point_cell: &BTreeMap<PointId, (PhaseKey, CellId)>,
    work: &mut usize,
    max_work: usize,
) -> Option<Vec<Vec<PointId>>> {
    // Emit ONLY critical same-cell pairs (where a chain transitions from one
    // point to a different implication source inside the same cell, or where
    // two competing chains collide in a cell). Concrete contradictions with no
    // cell join return an empty vec rather than inventing a spurious separator.
    let mut critical: BTreeSet<(PointId, PointId)> = BTreeSet::new();
    let mut add_critical_pair = |a: PointId, b: PointId, work: &mut usize| -> bool {
        *work = work.saturating_add(1);
        if *work > max_work {
            return false;
        }
        if a != b
            && let (Some(&ka), Some(&kb)) = (point_cell.get(&a), point_cell.get(&b))
            && ka == kb
        {
            let pair = if a < b { (a, b) } else { (b, a) };
            critical.insert(pair);
        }
        true
    };
    let active_pt = |step: &HornStep| match step.reason {
        HornReason::MustContain { point, .. } => point,
        HornReason::Implication { dst_point, .. } => dst_point,
    };
    for chain in [chain_a, chain_b] {
        for (i, step) in chain.iter().enumerate() {
            if let HornReason::Implication { src_point, .. } = step.reason
                && i > 0
            {
                let prev = active_pt(&chain[i - 1]);
                if !add_critical_pair(prev, src_point, work) {
                    return None;
                }
            }
        }
    }
    if let (Some(last_a), Some(last_b)) = (chain_a.last(), chain_b.last())
        && !add_critical_pair(active_pt(last_a), active_pt(last_b), work)
    {
        return None;
    }
    if let (Some((_p, _c, forb_pt)), Some(last_a)) = (extra, chain_a.last())
        && !add_critical_pair(active_pt(last_a), forb_pt, work)
    {
        return None;
    }
    Some(critical.into_iter().map(|(a, b)| vec![a, b]).collect())
}

fn collect_horn_step_points(
    step: &HornStep,
    cell_points: &BTreeMap<(PhaseKey, CellId), Vec<PointId>>,
    out: &mut BTreeSet<PointId>,
    work: &mut usize,
    max_work: usize,
) -> bool {
    *work = work.saturating_add(1);
    if *work > max_work {
        return false;
    }
    match step.reason {
        HornReason::MustContain { point, .. } => {
            out.insert(point);
        }
        HornReason::Implication {
            src_point,
            dst_point,
            ..
        } => {
            out.insert(src_point);
            out.insert(dst_point);
        }
    }
    if let Some(pts) = cell_points.get(&(step.phase, step.cell)) {
        *work = work.saturating_add(pts.len());
        if *work > max_work {
            return false;
        }
        out.extend(pts.iter().copied());
    }
    true
}

fn reconstruct_horn_chain(nodes: &[HornStep], end: usize) -> Vec<HornStep> {
    let mut chain = Vec::new();
    let mut cur = Some(end);
    let mut seen = BTreeSet::new();
    while let Some(idx) = cur {
        if !seen.insert(idx) {
            break;
        }
        let step = nodes[idx].clone();
        cur = match step.reason {
            HornReason::MustContain { .. } => None,
            HornReason::Implication { parent_node, .. } => Some(parent_node),
        };
        chain.push(step);
    }
    chain.reverse();
    // Remap `parent_node` indices into the compacted linear chain.
    for (i, step) in chain.iter_mut().enumerate() {
        if let HornReason::Implication { parent_node, .. } = &mut step.reason {
            *parent_node = i.saturating_sub(1);
        }
    }
    chain
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::discovery::ice::{
        ContextKey, DfaIdentity, IceEdge, IceLimits, InputBlockId, PointOrigin, TransitionEvidence,
    };
    use crate::discovery::reachability::{ExclusionProof, PhaseDomainKey};

    #[test]
    fn may_exclude_triggers_excluded_conflict_skips_source_and_keeps_forbidden() {
        let phase = PhaseKey(7);
        let dfa = DfaIdentity {
            spec_id: 1,
            content_hash: 7,
        };
        let excl = ExclusionProof::from_checked_digest(
            PhaseDomainKey {
                phase_id: phase.0,
                domain_id: 1,
                predicate_id: 1,
            },
            [3; 32],
        );

        // MustContain + MayExclude => ExcludedConflict.
        let mut s1 = IceConstraintStore::new(dfa, 1, 2, IceLimits::default()).expect("ok");
        let st1 = s1.current_stamp();
        let p0 = s1
            .add_point(phase, Some(1), &[0], &[], Some(true), PointOrigin::EntryReplay(1))
            .expect("ok");
        s1.add_constraint(
            st1,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
        s1.add_constraint(
            st1,
            IceConstraint::MayExclude {
                point: p0,
                exclusion: excl.clone(),
            },
        )
        .expect("ok");
        assert!(matches!(
            solve_horn_partition(&s1, &[], &[], HornConfig::default()).expect("ok"),
            HornOutcome::ExcludedConflict { point, .. } if point == p0
        ));

        // Excluded edge.source merged into a cell with a live MustContain point must not fire.
        let mut s2 = IceConstraintStore::new(dfa, 1, 2, IceLimits::default()).expect("ok");
        let st2 = s2.current_stamp();
        let live = s2
            .add_point(phase, None, &[1], &[], Some(true), PointOrigin::EntryReplay(1))
            .expect("ok");
        let src_excl = s2
            .add_point(phase, Some(1), &[2], &[], None, PointOrigin::CutReplay(2))
            .expect("ok");
        let dst = s2
            .add_point(phase, None, &[3], &[], Some(false), PointOrigin::CutReplay(3))
            .expect("ok");
        s2.add_constraint(
            st2,
            IceConstraint::MustContain {
                point: live,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
        s2.add_constraint(
            st2,
            IceConstraint::MayExclude {
                point: src_excl,
                exclusion: excl.clone(),
            },
        )
        .expect("ok");
        s2.add_constraint(
            st2,
            IceConstraint::Implies(IceEdge {
                source: src_excl,
                destination: dst,
                input: InputBlockId(1),
                source_class: StateId(0),
                destination_class: StateId(1),
                guard_context: ContextKey(0),
                transition_evidence: TransitionEvidence::Established { step_id: 5 },
            }),
        )
        .expect("ok");
        s2.add_constraint(
            st2,
            IceConstraint::Forbidden {
                point: dst,
                class: StateId(1),
                reason: "excluded source must not fire",
            },
        )
        .expect("ok");
        assert!(matches!(
            solve_horn_partition(&s2, &[], &[], HornConfig::default()).expect("ok"),
            HornOutcome::Consistent { .. }
        ));

        // Forbidden remains enforced conservatively even if marked MayExclude:
        // live point shares the cell with pf (Forbidden + MayExclude).
        let mut s3 = IceConstraintStore::new(dfa, 1, 2, IceLimits::default()).expect("ok");
        let st3 = s3.current_stamp();
        let p_live = s3
            .add_point(phase, None, &[4], &[], Some(true), PointOrigin::EntryReplay(1))
            .expect("ok");
        let pf = s3
            .add_point(phase, Some(1), &[5], &[], Some(false), PointOrigin::CutReplay(2))
            .expect("ok");
        s3.add_constraint(
            st3,
            IceConstraint::MustContain {
                point: p_live,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
        s3.add_constraint(
            st3,
            IceConstraint::Forbidden {
                point: pf,
                class: StateId(0),
                reason: "keep forbidden",
            },
        )
        .expect("ok");
        s3.add_constraint(
            st3,
            IceConstraint::MayExclude {
                point: pf,
                exclusion: excl,
            },
        )
        .expect("ok");
        assert!(matches!(
            solve_horn_partition(&s3, &[], &[], HornConfig::default()).expect("ok"),
            HornOutcome::Conflict {
                conflict: HornConflict {
                    kind: HornConflictKind::Forbidden { .. },
                    ..
                },
                ..
            }
        ));
    }

    #[test]
    fn excluded_destination_raises_conflict_in_stage1_and_horn() {
        let phase = PhaseKey(9);
        let dfa = DfaIdentity {
            spec_id: 1,
            content_hash: 90,
        };
        let mut store = IceConstraintStore::new(dfa, 3, 2, IceLimits::default()).expect("ok");
        let st = store.current_stamp();
        let a = store
            .add_point(phase, None, &[1], &[], Some(true), PointOrigin::EntryReplay(1))
            .expect("ok");
        let b = store
            .add_point(phase, Some(5), &[2], &[], None, PointOrigin::CutReplay(2))
            .expect("ok");
        let excl = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: phase.0,
                domain_id: 3,
                predicate_id: 5,
            },
            [9; 32],
            store.invariant_epoch(),
        );
        let imp_id = store
            .add_constraint(
                st,
                IceConstraint::Implies(IceEdge {
                    source: a,
                    destination: b,
                    input: InputBlockId(1),
                    source_class: StateId(0),
                    destination_class: StateId(1),
                    guard_context: ContextKey(0),
                    transition_evidence: TransitionEvidence::Established { step_id: 42 },
                }),
            )
            .expect("ok");
        store
            .add_constraint(
                st,
                IceConstraint::MustContain {
                    point: a,
                    class: StateId(0),
                    evidence_id: 1,
                },
            )
            .expect("ok");
        store
            .add_constraint(
                st,
                IceConstraint::MayExclude {
                    point: b,
                    exclusion: excl,
                },
            )
            .expect("ok");

        let cls = vec![Some(StateId(0)), Some(StateId(1))];
        assert!(matches!(
            store.stage1_close(&cls, &[]).expect("ok"),
            crate::discovery::ice::Stage1Outcome::ExcludedConflict {
                constraint,
                point,
                class,
                ..
            } if constraint == imp_id && point == b && class == StateId(1)
        ));
        assert!(matches!(
            solve_horn_partition(&store, &[], &[], HornConfig::default()).expect("ok"),
            HornOutcome::ExcludedConflict {
                constraint,
                point,
                class,
                recoverable: None,
                ..
            } if constraint == imp_id && point == b && class == StateId(1)
        ));
    }

    #[test]
    fn excluded_destination_via_source_cell_collision_is_recoverable_by_widening() {
        use crate::discovery::refinement::{RefinementConfig, refine_with_horn_and_widening};
        use crate::discovery::vocabulary::{GrammarTier, WideningLimits};

        let phase = PhaseKey(21);
        let dfa = DfaIdentity {
            spec_id: 1,
            content_hash: 22,
        };
        let mut store = IceConstraintStore::new(dfa, 5, 2, IceLimits::default()).expect("ok");
        let st = store.current_stamp();
        let seed = store
            .add_point(phase, None, &[0, 0], &[], Some(true), PointOrigin::EntryReplay(1))
            .expect("ok");
        let src = store
            .add_point(phase, None, &[0, 1], &[], None, PointOrigin::CutReplay(2))
            .expect("ok");
        let dst = store
            .add_point(phase, Some(7), &[1, 0], &[], None, PointOrigin::CutReplay(3))
            .expect("ok");
        let excl = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: phase.0,
                domain_id: 5,
                predicate_id: 7,
            },
            [4; 32],
            store.invariant_epoch(),
        );
        store
            .add_constraint(
                st,
                IceConstraint::MustContain {
                    point: seed,
                    class: StateId(0),
                    evidence_id: 1,
                },
            )
            .expect("ok");
        store
            .add_constraint(
                st,
                IceConstraint::Implies(IceEdge {
                    source: src,
                    destination: dst,
                    input: InputBlockId(1),
                    source_class: StateId(0),
                    destination_class: StateId(1),
                    guard_context: ContextKey(0),
                    transition_evidence: TransitionEvidence::Established { step_id: 1 },
                }),
            )
            .expect("ok");
        store
            .add_constraint(
                st,
                IceConstraint::MayExclude {
                    point: dst,
                    exclusion: excl,
                },
            )
            .expect("ok");

        // Without features, seed and src collide so Horn emits recoverable ExcludedConflict.
        assert!(matches!(
            solve_horn_partition(&store, &[], &[], HornConfig::default()).expect("ok"),
            HornOutcome::ExcludedConflict {
                recoverable: Some(_),
                ..
            }
        ));
        let cfg = RefinementConfig {
            horn: HornConfig::default(),
            widening: WideningLimits {
                max_tier: GrammarTier::G0,
                max_slots: 2,
                max_import_bits: 0,
                max_candidates: 8,
                max_reps_per_signature: 1,
                max_combinator_atoms: 4,
            },
            max_feature_additions: 1,
        };
        assert!(
            refine_with_horn_and_widening(&store, &[], &[], &[], cfg)
                .expect("ok")
                .is_ok()
        );
    }
}
