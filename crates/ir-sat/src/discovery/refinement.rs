//! Unified relational refinement pipeline combining Stage 1 conjunctive
//! closure, Stage 2 observed-cell Horn feature partitioning, and Stage 3
//! bounded grammar widening (`G0..G5`) (§4a.10, §5.18).

use std::collections::BTreeMap;

use super::dfa::StateId;
use super::horn::{
    FeatureKey, HornConfig, HornConflict, HornOutcome, HornPartition, HornStep,
    select_separating_feature_with_work, solve_horn_partition,
};
use super::ice::{
    BitSet, DerivationStep, DfaIdentity, FeatureId, IceConstraintId, IceConstraintStore, IceError,
    PhaseKey, PointId, Stage1Outcome,
};
use super::vocabulary::{MAX_EXPR_DEPTH, PredicateExpr, VocabularyCatalog, WideningLimits};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RelationMode {
    ConjunctiveFixed {
        classifier: Vec<Option<StateId>>,
        feature_evals: Vec<BitSet>,
        kept_predicates: BTreeMap<(PhaseKey, StateId), Vec<FeatureId>>,
        accepted_memberships: usize,
    },
    HornPartition {
        partition: HornPartition,
        feature_exprs: Vec<PredicateExpr>,
    },
}

/// Candidate relation proposed by ICE refinement. This is a proposal for the
/// semantic proof kernel, never a self-certified theorem. Unclassified cells
/// always map to bottom (no match).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateRelation {
    pub dfa: DfaIdentity,
    pub invariant_epoch: u64,
    pub suffix_epoch: u64,
    pub mode: RelationMode,
    pub unclassified_is_bottom: bool,
}

impl CandidateRelation {
    /// Deterministic FNV-1a 64-bit digest binding a checklist to this exact relation.
    pub fn digest(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mix_u8 = |h: &mut u64, b: u8| {
            *h ^= u64::from(b);
            *h = h.wrapping_mul(0x0100_0000_01b3);
        };
        let mix_u64 = |h: &mut u64, v: u64| {
            for b in v.to_le_bytes() {
                mix_u8(h, b);
            }
        };
        mix_u64(&mut h, self.dfa.spec_id);
        mix_u64(&mut h, self.dfa.content_hash);
        mix_u64(&mut h, self.invariant_epoch);
        mix_u64(&mut h, self.suffix_epoch);
        mix_u8(&mut h, u8::from(self.unclassified_is_bottom));
        match &self.mode {
            RelationMode::ConjunctiveFixed {
                classifier,
                feature_evals,
                kept_predicates,
                accepted_memberships,
            } => {
                mix_u8(&mut h, 1);
                mix_u64(&mut h, classifier.len() as u64);
                for &entry in classifier {
                    match entry {
                        None => mix_u8(&mut h, 0),
                        Some(st) => {
                            mix_u8(&mut h, 1);
                            mix_u64(&mut h, u64::from(st.0));
                        }
                    }
                }
                mix_u64(&mut h, feature_evals.len() as u64);
                for bs in feature_evals {
                    mix_u64(&mut h, bs.len_bits() as u64);
                    for bit in 0..bs.len_bits() {
                        mix_u8(&mut h, u8::from(bs.get(bit)));
                    }
                }
                mix_u64(&mut h, *accepted_memberships as u64);
                mix_u64(&mut h, kept_predicates.len() as u64);
                for ((phase, state), fids) in kept_predicates {
                    mix_u64(&mut h, phase.0);
                    mix_u64(&mut h, u64::from(state.0));
                    mix_u64(&mut h, fids.len() as u64);
                    for fid in fids {
                        mix_u64(&mut h, u64::from(fid.0));
                    }
                }
            }
            RelationMode::HornPartition {
                partition,
                feature_exprs,
            } => {
                mix_u8(&mut h, 2);
                partition.mix_hash(&mut h);
                mix_u64(&mut h, feature_exprs.len() as u64);
                for expr in feature_exprs {
                    expr.mix_hash(&mut h);
                }
            }
        }
        h
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DiscoveryBlocker {
    ClassifierConflict {
        constraint: IceConstraintId,
        point: PointId,
        class: StateId,
        phase: PhaseKey,
    },
    Stage1ForbiddenConflict {
        forbidden: IceConstraintId,
        phase: PhaseKey,
        point: PointId,
        class: StateId,
        derivation: Vec<DerivationStep>,
    },
    ExcludedConflict {
        constraint: IceConstraintId,
        exclusion: IceConstraintId,
        phase: PhaseKey,
        point: PointId,
        class: StateId,
    },
    InsufficientVocabulary {
        phase: PhaseKey,
        conflicting_points: Vec<PointId>,
        implication_chain: Vec<HornStep>,
        competing_chain: Vec<HornStep>,
        attempted_features: Vec<FeatureId>,
        catalog_truncated: bool,
    },
    UnclassifiedReachable {
        index: usize,
        phase: PhaseKey,
        key: FeatureKey,
    },
    BudgetExceeded {
        component: &'static str,
        reason: &'static str,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefinementConfig {
    pub horn: HornConfig,
    pub widening: WideningLimits,
    pub max_feature_additions: usize,
}

impl Default for RefinementConfig {
    fn default() -> Self {
        Self {
            horn: HornConfig::default(),
            widening: WideningLimits::default(),
            max_feature_additions: 32,
        }
    }
}

/// Runs Stage 1 conjunctive closure over a fixed classifier and returns either
/// a candidate supporting relation or a structured failure.
pub fn refine_stage1(
    store: &IceConstraintStore,
    classifier: &[Option<StateId>],
    feature_evals: &[BitSet],
) -> Result<Result<CandidateRelation, DiscoveryBlocker>, IceError> {
    refine_stage1_with_work(store, classifier, feature_evals, store.limits().max_work)
        .map(|(res, _)| res)
}

/// Runs Stage 1 conjunctive closure bounded by `max_work.min(store.limits().max_work)`
/// and returns both the outcome and the exact measured work count.
pub fn refine_stage1_with_work(
    store: &IceConstraintStore,
    classifier: &[Option<StateId>],
    feature_evals: &[BitSet],
    max_work: usize,
) -> Result<(Result<CandidateRelation, DiscoveryBlocker>, usize), IceError> {
    let (res, work) = refine_stage1_measured(store, classifier, feature_evals, max_work);
    res.map(|inner| (inner, work))
}

/// Internal variant returning accumulated measured work even on validation
/// errors (`StateOutOfRange` / `MalformedClassifier`).
pub(crate) fn refine_stage1_measured(
    store: &IceConstraintStore,
    classifier: &[Option<StateId>],
    feature_evals: &[BitSet],
    max_work: usize,
) -> (
    Result<Result<CandidateRelation, DiscoveryBlocker>, IceError>,
    usize,
) {
    let (outcome_res, work) = store.stage1_close_measured(classifier, feature_evals, max_work);
    let outcome = match outcome_res {
        Ok(outcome) => outcome,
        Err(err) => return (Err(err), work),
    };
    let res = match outcome {
        Stage1Outcome::Closed {
            kept_predicates,
            accepted_memberships,
            ..
        } => Ok(CandidateRelation {
            dfa: store.dfa(),
            invariant_epoch: store.invariant_epoch(),
            suffix_epoch: store.suffix_epoch(),
            mode: RelationMode::ConjunctiveFixed {
                classifier: classifier.to_vec(),
                feature_evals: feature_evals.to_vec(),
                kept_predicates,
                accepted_memberships,
            },
            unclassified_is_bottom: true,
        }),
        Stage1Outcome::ClassifierConflict {
            constraint,
            point,
            class,
            phase,
        } => Err(DiscoveryBlocker::ClassifierConflict {
            constraint,
            point,
            class,
            phase,
        }),
        Stage1Outcome::ExcludedConflict {
            constraint,
            exclusion,
            point,
            class,
            phase,
        } => Err(DiscoveryBlocker::ExcludedConflict {
            constraint,
            exclusion,
            phase,
            point,
            class,
        }),
        Stage1Outcome::ForbiddenConflict {
            forbidden,
            point,
            class,
            derivation,
        } => {
            let phase = store.point(point).map_or(PhaseKey(0), |p| p.phase);
            Err(DiscoveryBlocker::Stage1ForbiddenConflict {
                forbidden,
                phase,
                point,
                class,
                derivation,
            })
        }
        Stage1Outcome::BudgetExhausted { .. } => Err(DiscoveryBlocker::BudgetExceeded {
            component: "ice_stage1",
            reason: "stage 1 work budget exhausted",
        }),
    };
    (Ok(res), work)
}

/// Runs Stage 2 observed-cell Horn partitioning backed by Stage 3 bounded
/// grammar widening (`G0..G5`). On every conflict, chooses the lowest-cost
/// unused predicate separating conflicting concrete points, rebuilds the
/// partition from retained raw points, and replays the exact raw constraints.
///
/// If `reachable_states` is non-empty, every reachable concrete state is
/// checked against the final observed-cell partition; any unclassified
/// reachable state returns `DiscoveryBlocker::UnclassifiedReachable`.
pub fn refine_with_horn_and_widening(
    store: &IceConstraintStore,
    initial_features: &[PredicateExpr],
    extra_byte_values: &[u8],
    reachable_states: &[(PhaseKey, &[u8], &[u8])],
    config: RefinementConfig,
) -> Result<Result<CandidateRelation, DiscoveryBlocker>, IceError> {
    refine_with_horn_and_widening_with_work(
        store,
        initial_features,
        extra_byte_values,
        reachable_states,
        config,
    )
    .map(|(res, _)| res)
}

/// Runs [`refine_with_horn_and_widening`] and returns the exact measured work
/// consumed across vocabulary enumeration, feature evaluation, Horn solving,
/// widening, and reachable coverage checks.
pub fn refine_with_horn_and_widening_with_work(
    store: &IceConstraintStore,
    initial_features: &[PredicateExpr],
    extra_byte_values: &[u8],
    reachable_states: &[(PhaseKey, &[u8], &[u8])],
    config: RefinementConfig,
) -> Result<(Result<CandidateRelation, DiscoveryBlocker>, usize), IceError> {
    let (res, used) = refine_with_horn_and_widening_measured(
        store,
        initial_features,
        extra_byte_values,
        reachable_states,
        config,
    );
    res.map(|inner| (inner, used))
}

/// Internal variant returning accumulated measured work even when an `Err(IceError)`
/// (such as `ExpressionDepthExceeded`) is raised after inspecting predicates.
pub(crate) fn refine_with_horn_and_widening_measured(
    store: &IceConstraintStore,
    initial_features: &[PredicateExpr],
    extra_byte_values: &[u8],
    reachable_states: &[(PhaseKey, &[u8], &[u8])],
    config: RefinementConfig,
) -> (
    Result<Result<CandidateRelation, DiscoveryBlocker>, IceError>,
    usize,
) {
    let mut remaining_work = config.horn.max_work;
    let res = refine_with_horn_and_widening_inner(
        store,
        initial_features,
        extra_byte_values,
        reachable_states,
        config,
        &mut remaining_work,
    );
    let used = config.horn.max_work.saturating_sub(remaining_work);
    (res, used)
}

fn refine_with_horn_and_widening_inner(
    store: &IceConstraintStore,
    initial_features: &[PredicateExpr],
    extra_byte_values: &[u8],
    reachable_states: &[(PhaseKey, &[u8], &[u8])],
    config: RefinementConfig,
    remaining_work: &mut usize,
) -> Result<Result<CandidateRelation, DiscoveryBlocker>, IceError> {
    if initial_features.len() > store.limits().max_features {
        return Err(IceError::CapacityExceeded("initial feature count exceeds limit"));
    }
    let charge_work = |rem: &mut usize, cost: usize| -> bool {
        if *rem < cost {
            *rem = 0;
            false
        } else {
            *rem -= cost;
            true
        }
    };

    let mut feature_costs: Vec<usize> = Vec::with_capacity(initial_features.len());
    for expr in initial_features {
        let Some((depth, nodes)) = expr.depth_and_cost_bounded(*remaining_work) else {
            *remaining_work = 0;
            return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                component: "ice_vocabulary",
                reason: "initial feature inspection work exhausted",
            }));
        };
        if !charge_work(remaining_work, nodes) {
            return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                component: "ice_vocabulary",
                reason: "initial feature inspection work exhausted",
            }));
        }
        if depth > MAX_EXPR_DEPTH {
            return Err(IceError::ExpressionDepthExceeded);
        }
        feature_costs.push(nodes);
    }
    let mut catalog = VocabularyCatalog::new(config.widening);
    if !catalog.populate_with_work(store.points(), extra_byte_values, remaining_work) {
        return Ok(Err(DiscoveryBlocker::BudgetExceeded {
            component: "ice_vocabulary",
            reason: "grammar enumeration work exhausted",
        }));
    }
    let catalog_truncated = catalog.is_truncated();

    let retained = catalog.retained_ordered();
    if !charge_work(remaining_work, retained.len()) {
        return Ok(Err(DiscoveryBlocker::BudgetExceeded {
            component: "ice_vocabulary",
            reason: "vocabulary merge work exhausted",
        }));
    }
    let mut feature_exprs: Vec<PredicateExpr> = initial_features.to_vec();
    for expr in retained {
        if feature_exprs.len() >= store.limits().max_features {
            break;
        }
        let expr_cost = expr.node_cost();
        let mut duplicate = false;
        for existing in &feature_exprs {
            if !charge_work(remaining_work, expr_cost) {
                return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                    component: "ice_vocabulary",
                    reason: "vocabulary merge work exhausted",
                }));
            }
            if existing == &expr {
                duplicate = true;
                break;
            }
        }
        if !duplicate {
            feature_costs.push(expr_cost);
            feature_exprs.push(expr);
        }
    }

    let mut feature_evals: Vec<BitSet> = Vec::with_capacity(feature_exprs.len());
    for (expr, &cost) in feature_exprs.iter().zip(feature_costs.iter()) {
        let eval_work = 1usize.saturating_add(store.points().len().saturating_mul(cost));
        if !charge_work(remaining_work, eval_work) {
            return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                component: "ice_vocabulary",
                reason: "initial feature evaluation work exhausted",
            }));
        }
        feature_evals.push(expr.eval_all(store.points()));
    }

    let mut active: Vec<FeatureId> = Vec::with_capacity(initial_features.len());
    for i in 0..initial_features.len().min(feature_exprs.len()) {
        active.push(FeatureId(
            u32::try_from(i)
                .map_err(|_| IceError::CapacityExceeded("feature ID overflow"))?,
        ));
    }
    let mut attempted: Vec<FeatureId> = active.clone();

    for step in 0..=config.max_feature_additions {
        let horn_cfg = HornConfig {
            max_work: *remaining_work,
            ..config.horn
        };
        match solve_horn_partition(store, &active, &feature_evals, horn_cfg)? {
            HornOutcome::Consistent { partition, work } => {
                *remaining_work = remaining_work.saturating_sub(work);
                let per_state_cost = active
                    .iter()
                    .fold(1usize, |acc, fid| acc.saturating_add(feature_costs[fid.0 as usize]));
                for (_, machine, imports) in reachable_states {
                    let state_work = per_state_cost
                        .saturating_add(machine.len())
                        .saturating_add(imports.len());
                    if !charge_work(remaining_work, state_work) {
                        return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                            component: "ice_horn",
                            reason: "reachable coverage check work exhausted",
                        }));
                    }
                }
                // Reuse `HornPartition::check_reachable_coverage` so multi-class
                // and unseen reachable cells are both rejected identically.
                let keys: Vec<(PhaseKey, FeatureKey)> = reachable_states
                    .iter()
                    .map(|(phase, machine, imports)| {
                        let pt = super::ice::ConcretePoint {
                            id: PointId(0),
                            phase: *phase,
                            exclusion_predicate: None,
                            machine: (*machine).into(),
                            imports: (*imports).into(),
                            observation: None,
                            origin: super::ice::PointOrigin::EntryReplay(0),
                        };
                        let key = FeatureKey {
                            bits: active
                                .iter()
                                .map(|fid| feature_exprs[fid.0 as usize].eval_point(&pt))
                                .collect(),
                        };
                        (*phase, key)
                    })
                    .collect();
                if let Err(idx) = partition.check_reachable_coverage(&keys) {
                    let (phase, key) = keys[idx].clone();
                    return Ok(Err(DiscoveryBlocker::UnclassifiedReachable {
                        index: idx,
                        phase,
                        key,
                    }));
                }
                return Ok(Ok(CandidateRelation {
                    dfa: store.dfa(),
                    invariant_epoch: store.invariant_epoch(),
                    suffix_epoch: store.suffix_epoch(),
                    mode: RelationMode::HornPartition {
                        partition,
                        feature_exprs,
                    },
                    unclassified_is_bottom: true,
                }));
            }
            HornOutcome::Conflict { conflict, work } => {
                *remaining_work = remaining_work.saturating_sub(work);
                let Some(next_opt) = select_separating_feature_with_work(
                    &conflict,
                    &active,
                    &feature_evals,
                    remaining_work,
                ) else {
                    return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                        component: "ice_widening",
                        reason: "separator selection work exhausted",
                    }));
                };
                let Some(next_fid) = next_opt else {
                    return Ok(Err(blocker_from_conflict(
                        conflict,
                        attempted,
                        catalog_truncated,
                    )));
                };
                if step >= config.max_feature_additions {
                    return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                        component: "ice_widening",
                        reason: "feature addition limit exhausted with unused separator remaining",
                    }));
                }
                active.push(next_fid);
                attempted.push(next_fid);
            }
            HornOutcome::ExcludedConflict {
                constraint,
                exclusion,
                point,
                class,
                phase,
                recoverable,
                work,
            } => {
                *remaining_work = remaining_work.saturating_sub(work);
                if let Some(conflict) = recoverable {
                    let Some(next_opt) = select_separating_feature_with_work(
                        &conflict,
                        &active,
                        &feature_evals,
                        remaining_work,
                    ) else {
                        return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                            component: "ice_widening",
                            reason: "separator selection work exhausted",
                        }));
                    };
                    if let Some(next_fid) = next_opt {
                        if step >= config.max_feature_additions {
                            return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                                component: "ice_widening",
                                reason:
                                    "feature addition limit exhausted with unused separator remaining",
                            }));
                        }
                        active.push(next_fid);
                        attempted.push(next_fid);
                        continue;
                    }
                }
                return Ok(Err(DiscoveryBlocker::ExcludedConflict {
                    constraint,
                    exclusion,
                    phase,
                    point,
                    class,
                }));
            }
            HornOutcome::BudgetExhausted { reason, work } => {
                *remaining_work = remaining_work.saturating_sub(work);
                return Ok(Err(DiscoveryBlocker::BudgetExceeded {
                    component: "ice_horn",
                    reason,
                }));
            }
        }
    }

    Ok(Err(DiscoveryBlocker::BudgetExceeded {
        component: "ice_widening",
        reason: "feature addition limit exhausted",
    }))
}

fn blocker_from_conflict(
    conflict: HornConflict,
    attempted_features: Vec<FeatureId>,
    catalog_truncated: bool,
) -> DiscoveryBlocker {
    let competing_chain = match conflict.kind {
        super::horn::HornConflictKind::NonFunctionalCollision { existing_chain, .. } => {
            existing_chain
        }
        super::horn::HornConflictKind::Forbidden { .. }
        | super::horn::HornConflictKind::ExcludedDestination { .. } => Vec::new(),
    };
    DiscoveryBlocker::InsufficientVocabulary {
        phase: conflict.phase,
        conflicting_points: conflict.conflicting_points,
        implication_chain: conflict.derivation,
        competing_chain,
        attempted_features,
        catalog_truncated,
    }
}
