//! Wave 2 engine hook bridging `ir-sdk::blind::driver` (`D..F1`) to `ir-sat`'s
//! composable blind discovery engines (`+R`, `+I`, `+Adaptive`, `S0/S1/S2`).
//!
//! Contains zero family names, specification predicates, polynomials, lookup
//! tables, or PC hints. Never fabricates `PortableTheorem` without standalone
//! `ir-cert-check` acceptance.

use std::time::Instant;

use arch_common::{hex_bytes, sha256};
use ir_sat::{
    compare::{IoDifferential, IoPlacement},
    discovery::{
        BlindEngineConfig, BlindEngineContext, BlindEngineStatus, DfaIdentity, EvidenceKey,
        ExperimentScope, IceConstraint, IceConstraintStore, IceHornInput, IceLimits,
        LearningBudget, MembershipOutcome, ObservationKey, PhaseKey, PointOrigin, PredicateExpr,
        ProblemId, RefinementConfig, ResidualInput, ScopedEvidenceBus,
        SharingMode as EngineSharingMode, UndefinedReason, dfa::StateId, run_advanced_engines,
    },
};

use crate::blind::{
    arms_abc::{is_replay_budget_error, make_witness, with_contract},
    driver::{BlindEngineHook, BlindHookContext, BlindHookOutcome, BlindHookResult},
    manifest::SharingMode,
    spec::{BlindMilestone, IncompleteReason, TheoremScope},
};

const HOOK_STEPS_PER_RUN: usize = 200_000;
const HOOK_MAX_QUERIES: usize = 512;
const HOOK_BUS_MAX_RECORDS: usize = 4_096;
const HOOK_BUS_MAX_BYTES: usize = 2 * 1024 * 1024;
const REPLAY_RESERVE_UNITS: u64 = 3;
const SEED_BYTES: [u8; 4] = [0x00, 0x01, 0x7f, 0xff];

/// Default composable Wave 2 engine hook for Arms `D, E, F, E0, E1, F0, F1`.
#[derive(Default)]
pub struct AdvancedEngineHook;

impl AdvancedEngineHook {
    pub const fn new() -> Self {
        Self
    }
}

fn map_sharing(mode: SharingMode) -> EngineSharingMode {
    match mode {
        SharingMode::S0 => EngineSharingMode::S0Private,
        SharingMode::S1 => EngineSharingMode::S1Default,
        SharingMode::S2 => EngineSharingMode::S2Scoped,
    }
}

fn domain_key(min_len: u64, max_len: Option<u64>) -> u64 {
    let hi = max_len.unwrap_or(u64::MAX);
    let tag = u64::from(max_len.is_some());
    min_len
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .rotate_left(17)
        ^ hi.wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ tag.wrapping_mul(0x94d0_49bb_1331_11eb)
}

fn image_pair_hash(ctx: &BlindHookContext<'_>) -> [u8; 32] {
    let min_b = ctx.spec.min_len.to_le_bytes();
    let max_b = ctx.spec.max_len.unwrap_or(u64::MAX).to_le_bytes();
    let tag = [u8::from(ctx.spec.max_len.is_some())];
    sha256::digest_parts([
        ctx.admitted.sides[0].sha256.as_bytes(),
        b":",
        ctx.admitted.sides[1].sha256.as_bytes(),
        b":",
        min_b.as_slice(),
        tag.as_slice(),
        max_b.as_slice(),
    ])
}

fn map_engine_reason(reason: &str) -> IncompleteReason {
    match reason {
        "wall_budget_exhausted" | "zero_wall_budget" => IncompleteReason::Timeout,
        "query_budget_exhausted"
        | "work_budget_exhausted"
        | "budget_exhausted"
        | "continuation_budget_exhausted"
        | "scheduler_exhausted"
        | "ice_stage1_budget_exhausted"
        | "ice_horn_budget_exhausted"
        | "correlation_budget_exhausted"
        | "residual_budget_exceeded"
        | "zero_work_budget" => IncompleteReason::SolverBudget,
        "ice_horn_widening_blocked"
        | "ice_horn_conflict"
        | "ice_horn_excluded_conflict"
        | "ice_stage1_blocked" => IncompleteReason::InsufficientVocabulary,
        "undefined_membership" => IncompleteReason::ReplayInconclusive,
        "evidence_store_error"
        | "scope_domain_mismatch"
        | "scheduler_error"
        | "scheduler_init_error"
        | "scheduler_enqueue_error"
        | "duplicate_work_unit"
        | "ice_stage1_error"
        | "ice_horn_error"
        | "ice_horn_widening_error"
        | "correlation_failed" => IncompleteReason::DriverFailed,
        _ => IncompleteReason::NoApplicableTheory,
    }
}

fn empty_result(
    reason: IncompleteReason,
    notes: String,
    wall_seconds: f64,
    work_units: u64,
) -> BlindHookResult {
    BlindHookResult {
        outcome: BlindHookOutcome::Incomplete {
            reason,
            first_failed_milestone: "verify".to_owned(),
            notes,
        },
        extra_milestones: vec![BlindMilestone {
            name: "verify".to_owned(),
            wall_seconds,
            work_units,
        }],
        extra_membership_queries: 0,
        extra_sat_gates: 0,
        extra_cdcl_ticks: 0,
        extra_checker_work: 0,
        extra_inconclusive_replays: 0,
        extra_unsupported_replays: 0,
        extra_budget_exhausted_replays: 0,
        extra_out_of_domain_models: 0,
    }
}

fn build_scoped_bus(
    sharing: EngineSharingMode,
    key: EvidenceKey,
    scope: ExperimentScope,
) -> Option<ScopedEvidenceBus> {
    if !matches!(sharing, EngineSharingMode::S2Scoped) {
        return None;
    }
    ScopedEvidenceBus::new(key, scope, HOOK_BUS_MAX_RECORDS, HOOK_BUS_MAX_BYTES).ok()
}

/// Deterministic, domain-respecting byte probes for seeding observations (zero family hints).
fn legal_seed_inputs(min_len: u64, max_len: Option<u64>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let Ok(lo) = usize::try_from(min_len) else {
        return out;
    };
    if lo > 256 {
        return out;
    }
    let hi = max_len
        .and_then(|m| usize::try_from(m).ok())
        .unwrap_or(lo.saturating_add(4))
        .min(lo.saturating_add(4))
        .min(256);
    for len in lo..=hi {
        if len == 0 {
            out.push(Vec::new());
            continue;
        }
        for &b in &SEED_BYTES {
            out.push(vec![b; len]);
        }
        if out.len() >= 12 {
            break;
        }
    }
    out
}

/// Generic byte-level predicate basis derived solely from input slot 0 (no task hints).
fn generic_features(has_input_byte: bool) -> Vec<PredicateExpr> {
    if !has_input_byte {
        return Vec::new();
    }
    vec![
        PredicateExpr::ByteZero { slot: 0 },
        PredicateExpr::ByteMaskNonZero { slot: 0, mask: 1 },
        PredicateExpr::ByteGe {
            slot: 0,
            threshold: 0x80,
        },
    ]
}

fn run_with_optional_ice<'a>(
    config: &BlindEngineConfig,
    key: EvidenceKey,
    scope: ExperimentScope,
    shared_bus: Option<&'a mut ScopedEvidenceBus>,
    residual: Option<ResidualInput<'a>>,
    ice: Option<(&'a IceConstraintStore, &'a [PredicateExpr], RefinementConfig)>,
) -> ir_sat::discovery::BlindEngineReport {
    let ice_horn = ice.map(|(store, initial_features, refinement_config)| IceHornInput {
        store,
        stage1_classifier: None,
        stage1_feature_evals: &[],
        initial_features,
        extra_byte_values: &SEED_BYTES,
        reachable_states: &[],
        refinement_config,
        correlation: None,
    });
    run_advanced_engines(
        config,
        BlindEngineContext {
            key,
            scope,
            shared_bus,
            residual,
            ice_horn,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    )
}

impl BlindEngineHook for AdvancedEngineHook {
    fn run(&mut self, ctx: &BlindHookContext<'_>) -> BlindHookResult {
        let t0 = Instant::now();
        let now = Instant::now();
        if now >= ctx.deadline {
            return empty_result(
                IncompleteReason::Timeout,
                "deadline reached before Wave 2 discovery engines".to_owned(),
                t0.elapsed().as_secs_f64(),
                0,
            );
        }
        if ctx.remaining_work_units == 0 {
            return empty_result(
                IncompleteReason::SolverBudget,
                "no remaining work units for Wave 2 discovery engines".to_owned(),
                t0.elapsed().as_secs_f64(),
                0,
            );
        }

        let remaining_ms = ctx
            .deadline
            .saturating_duration_since(now)
            .as_millis()
            .min(u64::MAX as u128) as u64;
        if remaining_ms == 0 {
            return empty_result(
                IncompleteReason::Timeout,
                "sub-millisecond remaining deadline before Wave 2 engines".to_owned(),
                t0.elapsed().as_secs_f64(),
                0,
            );
        }

        // Reserve 3 units for driver.rs's independent witness replay when possible.
        let engine_work = if ctx.remaining_work_units > REPLAY_RESERVE_UNITS {
            ctx.remaining_work_units.saturating_sub(REPLAY_RESERVE_UNITS)
        } else {
            ctx.remaining_work_units
        };
        let sharing = map_sharing(ctx.manifest.sharing);
        let max_queries = usize::try_from((engine_work / 8).min(HOOK_MAX_QUERIES as u64))
            .unwrap_or(HOOK_MAX_QUERIES);
        let base_config = BlindEngineConfig {
            residual_lstar: ctx.manifest.residual_lstar,
            ice_horn: ctx.manifest.ice_horn,
            adaptive_scheduler: ctx.manifest.adaptive_scheduler,
            sharing,
            max_work_units: engine_work,
            max_queries,
            max_wall_ms: remaining_ms,
        };

        let dom_id = domain_key(ctx.spec.min_len, ctx.spec.max_len);
        let pair_hash = image_pair_hash(ctx);
        let hash_prefix = u64::from_le_bytes([
            pair_hash[0],
            pair_hash[1],
            pair_hash[2],
            pair_hash[3],
            pair_hash[4],
            pair_hash[5],
            pair_hash[6],
            pair_hash[7],
        ]);
        let key = EvidenceKey::new(pair_hash, dom_id, 0);
        let entry0 = ctx.admitted.sides[0].entry_pc;
        let entry1 = ctx.admitted.sides[1].entry_pc;
        let scope = ExperimentScope {
            problem: ProblemId(dom_id ^ entry0 ^ entry1.rotate_left(19)),
            entry: entry0,
            memory: 1,
            environment: 1,
            domain: dom_id,
            phase: PhaseKey(0),
            observation: ObservationKey(1),
        };
        let mut bus = build_scoped_bus(sharing, key, scope);
        let mut ice_store = if base_config.ice_horn {
            let dfa = DfaIdentity {
                spec_id: dom_id,
                content_hash: hash_prefix,
            };
            IceConstraintStore::new(dfa, dom_id, 2, IceLimits::default()).ok()
        } else {
            None
        };
        let refinement_config = RefinementConfig::default();

        let funcs = [
            ctx.admitted.sides[0].program.original().function(),
            ctx.admitted.sides[1].program.original().function(),
        ];
        let ranges = [
            ctx.admitted.sides[0].readonly_ranges.as_slice(),
            ctx.admitted.sides[1].readonly_ranges.as_slice(),
        ];
        let domain = ctx.domain;
        let placement: IoPlacement = ctx.placement;
        let deadline = ctx.deadline;

        let mut found_witness = None;
        let mut budget_errs = 0u64;
        let mut other_errs = 0u64;
        let mut saw_replay_budget = false;
        let mut saw_domain_skip = false;
        let mut executed_replays = 0u64;
        let mut seed_work = 0u64;
        let mut has_input_byte = false;
        let mut seeded_points = 0usize;

        let report_res = with_contract(domain, ranges, |contract| {
            let diff_opt = if base_config.residual_lstar || base_config.ice_horn {
                IoDifferential::new(funcs, contract, placement).ok()
            } else {
                None
            };

            // Pass 1: seed ICE/Horn with real legal-length observations (and
            // cover `min_len > 0` domains without stalling on `b""`).
            let seeds = if base_config.ice_horn || (base_config.residual_lstar && !domain.admits_length(0)) {
                legal_seed_inputs(ctx.spec.min_len, ctx.spec.max_len)
            } else {
                Vec::new()
            };
            let mut seed_budget = engine_work / 4;
            for (idx, word) in seeds.iter().enumerate() {
                if Instant::now() >= deadline || seed_budget == 0 {
                    break;
                }
                let Some(diff) = diff_opt.as_ref() else {
                    break;
                };
                seed_budget = seed_budget.saturating_sub(1);
                seed_work = seed_work.saturating_add(1);
                executed_replays = executed_replays.saturating_add(1);
                match diff.replay(word, HOOK_STEPS_PER_RUN) {
                    Ok(replay) => {
                        for trial in &replay.trials {
                            if let Err(msg) = trial {
                                if is_replay_budget_error(msg) {
                                    budget_errs = budget_errs.saturating_add(1);
                                    saw_replay_budget = true;
                                } else {
                                    other_errs = other_errs.saturating_add(1);
                                }
                            }
                        }
                        if replay.refutes() {
                            if let Ok(w) = make_witness(ctx.spec, word, &replay) {
                                found_witness = Some(w);
                                break;
                            }
                        } else if let Some(store) = ice_store.as_mut() {
                            let machine = if word.is_empty() {
                                &[0u8][..]
                            } else {
                                has_input_byte = true;
                                word.as_slice()
                            };
                            if let Ok(pid) = store.add_point(
                                PhaseKey(0),
                                None,
                                machine,
                                &[],
                                Some(true),
                                PointOrigin::EntryReplay(idx as u64),
                            ) {
                                let stamp = store.current_stamp();
                                let _ = store.add_constraint(
                                    stamp,
                                    IceConstraint::MustContain {
                                        point: pid,
                                        class: StateId(0),
                                        evidence_id: idx as u64,
                                    },
                                );
                                seeded_points = seeded_points.saturating_add(1);
                            }
                        }
                    }
                    Err(err) => {
                        if is_replay_budget_error(&err) {
                            budget_errs = budget_errs.saturating_add(1);
                            saw_replay_budget = true;
                        } else {
                            other_errs = other_errs.saturating_add(1);
                        }
                    }
                }
            }

            let features = generic_features(has_input_byte && seeded_points > 0);
            let rem_work = engine_work.saturating_sub(seed_work);
            let run_r = base_config.residual_lstar
                && domain.admits_length(0)
                && found_witness.is_none()
                && rem_work > 0;
            if base_config.residual_lstar && !domain.admits_length(0) {
                saw_domain_skip = true;
            }
            let rem_ms = deadline
                .saturating_duration_since(Instant::now())
                .as_millis()
                .min(u64::MAX as u128) as u64;

            // Keep two-pass intra-task execution when S2Scoped shares between +R and +I.
            let two_pass = run_r
                && base_config.ice_horn
                && matches!(sharing, EngineSharingMode::S2Scoped)
                && rem_work >= 2;
            let mut total_metrics_work = seed_work;
            let mut total_queries = executed_replays as usize;
            let mut total_gates = 0u64;
            let mut total_ticks = 0u64;
            let mut total_suffixes = 0usize;
            let mut total_preds = 0usize;
            let mut total_batches = 0usize;
            let mut final_status = BlindEngineStatus::Incomplete {
                reason: "unverified_candidate",
                detail: "no checked live equivalence proof produced".to_owned(),
            };

            if found_witness.is_none() && rem_work > 0 && rem_ms > 0 {
                let mut eval_oracle = |word: &[u8]| -> MembershipOutcome {
                    // Short-circuit immediately once a concrete divergence is found.
                    if found_witness.is_some() {
                        return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
                    }
                    if Instant::now() >= deadline {
                        return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
                    }
                    if !domain.admits_length(word.len() as u64) {
                        saw_domain_skip = true;
                        return MembershipOutcome::Undefined(UndefinedReason::MissingEnvironment);
                    }
                    let Some(diff) = diff_opt.as_ref() else {
                        return MembershipOutcome::Undefined(UndefinedReason::MissingEnvironment);
                    };
                    executed_replays = executed_replays.saturating_add(1);
                    match diff.replay(word, HOOK_STEPS_PER_RUN) {
                        Ok(replay) => {
                            let mut saw_budget = false;
                            let mut saw_other = false;
                            for trial in &replay.trials {
                                if let Err(msg) = trial {
                                    if is_replay_budget_error(msg) {
                                        budget_errs = budget_errs.saturating_add(1);
                                        saw_budget = true;
                                        saw_replay_budget = true;
                                    } else {
                                        other_errs = other_errs.saturating_add(1);
                                        saw_other = true;
                                    }
                                }
                            }
                            if replay.refutes() {
                                if found_witness.is_none()
                                    && let Ok(w) = make_witness(ctx.spec, word, &replay)
                                {
                                    found_witness = Some(w);
                                }
                                MembershipOutcome::Rejected
                            } else if saw_budget {
                                MembershipOutcome::Undefined(UndefinedReason::FuelExhausted)
                            } else if saw_other {
                                MembershipOutcome::Undefined(UndefinedReason::ReplayFailure)
                            } else {
                                MembershipOutcome::Accepted
                            }
                        }
                        Err(err) => {
                            if is_replay_budget_error(&err) {
                                budget_errs = budget_errs.saturating_add(1);
                                saw_replay_budget = true;
                                MembershipOutcome::Undefined(UndefinedReason::FuelExhausted)
                            } else {
                                other_errs = other_errs.saturating_add(1);
                                MembershipOutcome::Undefined(UndefinedReason::ReplayFailure)
                            }
                        }
                    }
                };
                let learning_budget = LearningBudget {
                    max_membership_cells: max_queries.saturating_add(1),
                    ..LearningBudget::default()
                };

                if two_pass {
                    let pass1_work = rem_work / 2;
                    let cfg1 = BlindEngineConfig {
                        residual_lstar: true,
                        ice_horn: false,
                        max_work_units: pass1_work,
                        max_wall_ms: rem_ms,
                        ..base_config
                    };
                    let rep1 = run_with_optional_ice(
                        &cfg1,
                        key,
                        scope,
                        bus.as_mut(),
                        Some(ResidualInput {
                            oracle: &mut eval_oracle,
                            counterexamples: &[],
                            learning_budget,
                            continuation: None,
                        }),
                        None,
                    );
                    total_metrics_work = total_metrics_work.saturating_add(rep1.metrics.work_units);
                    total_queries = total_queries.saturating_add(rep1.metrics.membership_queries);
                    total_gates = total_gates.saturating_add(rep1.metrics.sat_gates);
                    total_ticks = total_ticks.saturating_add(rep1.metrics.cdcl_ticks);
                    total_suffixes = total_suffixes.max(rep1.discovered_suffixes);
                    total_batches = total_batches.saturating_add(rep1.scheduler_batches);
                    final_status = rep1.status;

                    let rem2_work = rem_work.saturating_sub(rep1.metrics.work_units);
                    let rem2_ms = deadline
                        .saturating_duration_since(Instant::now())
                        .as_millis()
                        .min(u64::MAX as u128) as u64;
                    if found_witness.is_none() && rem2_work > 0 && rem2_ms > 0 {
                        let cfg2 = BlindEngineConfig {
                            residual_lstar: false,
                            ice_horn: true,
                            max_work_units: rem2_work,
                            max_wall_ms: rem2_ms,
                            ..base_config
                        };
                        let rep2 = run_with_optional_ice(
                            &cfg2,
                            key,
                            scope,
                            bus.as_mut(),
                            None,
                            ice_store
                                .as_ref()
                                .map(|s| (s, features.as_slice(), refinement_config)),
                        );
                        total_metrics_work =
                            total_metrics_work.saturating_add(rep2.metrics.work_units);
                        total_queries =
                            total_queries.saturating_add(rep2.metrics.membership_queries);
                        total_gates = total_gates.saturating_add(rep2.metrics.sat_gates);
                        total_ticks = total_ticks.saturating_add(rep2.metrics.cdcl_ticks);
                        total_preds = total_preds.max(rep2.learned_predicates);
                        total_batches = total_batches.saturating_add(rep2.scheduler_batches);
                        if !matches!(rep2.status, BlindEngineStatus::Incomplete { .. })
                            || matches!(
                                final_status,
                                BlindEngineStatus::Incomplete {
                                    reason: "unverified_candidate",
                                    ..
                                }
                            )
                        {
                            final_status = rep2.status;
                        }
                    }
                } else {
                    let cfg = BlindEngineConfig {
                        residual_lstar: run_r,
                        max_work_units: rem_work,
                        max_wall_ms: rem_ms,
                        ..base_config
                    };
                    let residual = if run_r {
                        Some(ResidualInput {
                            oracle: &mut eval_oracle,
                            counterexamples: &[],
                            learning_budget,
                            continuation: None,
                        })
                    } else {
                        None
                    };
                    let rep = run_with_optional_ice(
                        &cfg,
                        key,
                        scope,
                        bus.as_mut(),
                        residual,
                        ice_store
                            .as_ref()
                            .map(|s| (s, features.as_slice(), refinement_config)),
                    );
                    total_metrics_work = total_metrics_work.saturating_add(rep.metrics.work_units);
                    total_queries = total_queries.saturating_add(rep.metrics.membership_queries);
                    total_gates = total_gates.saturating_add(rep.metrics.sat_gates);
                    total_ticks = total_ticks.saturating_add(rep.metrics.cdcl_ticks);
                    total_suffixes = total_suffixes.max(rep.discovered_suffixes);
                    total_preds = total_preds.max(rep.learned_predicates);
                    total_batches = total_batches.saturating_add(rep.scheduler_batches);
                    final_status = rep.status;
                }
            }

            (
                final_status,
                total_metrics_work,
                total_queries,
                total_gates,
                total_ticks,
                total_suffixes,
                total_preds,
                total_batches,
            )
        });

        let wall_seconds = t0.elapsed().as_secs_f64();
        let (
            status,
            work_raw,
            base_queries_usize,
            base_gates,
            base_ticks,
            suffixes,
            preds,
            batches,
        ) = match report_res {
            Ok(tuple) => tuple,
            Err(err) => {
                return empty_result(
                    IncompleteReason::DriverFailed,
                    format!("contract construction failed in Wave 2 hook: {err}"),
                    wall_seconds,
                    1,
                );
            }
        };

        let work_units = work_raw.max(1);
        let extra_milestones = vec![BlindMilestone {
            name: "verify".to_owned(),
            wall_seconds,
            work_units,
        }];
        let base_queries = base_queries_usize as u64;

        if let Some(witness) = found_witness {
            let hex_len = witness.input_bytes_hex.len();
            return BlindHookResult {
                outcome: BlindHookOutcome::ReplayedDifference {
                    witness,
                    notes: format!(
                        "arm {} discovery found concrete witness ({} bytes)",
                        ctx.arm,
                        hex_len / 2
                    ),
                },
                extra_milestones,
                extra_membership_queries: base_queries,
                extra_sat_gates: base_gates,
                extra_cdcl_ticks: base_ticks,
                extra_checker_work: 0,
                extra_inconclusive_replays: other_errs,
                extra_unsupported_replays: 0,
                extra_budget_exhausted_replays: budget_errs,
                extra_out_of_domain_models: 0,
            };
        }

        let outcome = match status {
            BlindEngineStatus::ProvedLive { summary } => BlindHookOutcome::LiveTheoremOnly {
                theorem_scope: TheoremScope::PortableMachine,
                evidence_bytes: serde_json::to_vec(&serde_json::json!({
                    "schema": "w7_live_kernel_evidence_v1",
                    "arm_stage": ctx.arm.as_str(),
                    "task_id": ctx.spec.task_id,
                    "domain_min_len": ctx.spec.min_len,
                    "domain_max_len": ctx.spec.max_len,
                    "summary": summary,
                    "pair_sha256": hex_bytes(&pair_hash),
                    "sat_gates": base_gates,
                }))
                .unwrap_or_else(|_| b"{}".to_vec()),
                notes: format!(
                    "arm {} proved equivalence live; standalone export_v2 certificate not produced",
                    ctx.arm
                ),
            },
            BlindEngineStatus::ProvedLiveConditional { premise, .. } => {
                BlindHookOutcome::Incomplete {
                    reason: IncompleteReason::UnsupportedEnvironment,
                    first_failed_milestone: "verify".to_owned(),
                    notes: format!(
                        "arm {} refused conditional live theorem under premise {premise}",
                        ctx.arm
                    ),
                }
            }
            BlindEngineStatus::Incomplete { reason, detail } => {
                let mapped = if saw_replay_budget && reason == "query_budget_exhausted" {
                    IncompleteReason::ReplayBudget
                } else if saw_domain_skip
                    && (executed_replays == 0 || (reason == "undefined_membership" && other_errs == 0))
                {
                    IncompleteReason::NoApplicableTheory
                } else {
                    map_engine_reason(reason)
                };
                BlindHookOutcome::Incomplete {
                    reason: mapped,
                    first_failed_milestone: "verify".to_owned(),
                    notes: format!(
                        "arm {} ({reason}): {detail} (seeded={seeded_points}, suffixes={suffixes}, predicates={preds}, batches={batches})",
                        ctx.arm
                    ),
                }
            }
        };

        BlindHookResult {
            outcome,
            extra_milestones,
            extra_membership_queries: base_queries,
            extra_sat_gates: base_gates,
            extra_cdcl_ticks: base_ticks,
            extra_checker_work: 0,
            extra_inconclusive_replays: other_errs,
            extra_unsupported_replays: 0,
            extra_budget_exhausted_replays: budget_errs,
            extra_out_of_domain_models: 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_key_distinguishes_unbounded_from_u64_max_and_seeds_respect_domain() {
        assert_ne!(domain_key(0, None), domain_key(0, Some(u64::MAX)));
        assert_eq!(legal_seed_inputs(0, Some(0)), vec![Vec::<u8>::new()]);
        let min2 = legal_seed_inputs(2, Some(3));
        assert!(!min2.is_empty());
        assert!(min2.iter().all(|w| (2..=3).contains(&w.len())));
        assert_eq!(map_engine_reason("scheduler_exhausted"), IncompleteReason::SolverBudget);
        assert_eq!(map_engine_reason("ice_horn_error"), IncompleteReason::DriverFailed);
    }
}
