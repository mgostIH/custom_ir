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
        ExperimentScope, IceConstraintStore, IceHornInput, IceLimits, LearningBudget,
        MembershipOutcome, ObservationKey, PhaseKey, ProblemId, RefinementConfig, ResidualInput,
        ScopedEvidenceBus, SharingMode as EngineSharingMode, UndefinedReason,
        run_advanced_engines,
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
    min_len
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .rotate_left(17)
        ^ hi.wrapping_mul(0xbf58_476d_1ce4_e5b9)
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

fn run_with_optional_ice<'a>(
    config: &BlindEngineConfig,
    key: EvidenceKey,
    scope: ExperimentScope,
    shared_bus: Option<&'a mut ScopedEvidenceBus>,
    residual: Option<ResidualInput<'a>>,
    ice_store: Option<&'a IceConstraintStore>,
    refinement_config: RefinementConfig,
) -> ir_sat::discovery::BlindEngineReport {
    let ice_horn = ice_store.map(|store| IceHornInput {
        store,
        stage1_classifier: None,
        stage1_feature_evals: &[],
        initial_features: &[],
        extra_byte_values: &[],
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
        let config = BlindEngineConfig {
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
        let ice_store = if config.ice_horn {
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

        let report_res = with_contract(domain, ranges, |contract| {
            let diff_opt = if config.residual_lstar {
                IoDifferential::new(funcs, contract, placement).ok()
            } else {
                None
            };
            let mut oracle = |word: &[u8]| -> MembershipOutcome {
                if Instant::now() >= deadline {
                    return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
                }
                if !domain.admits_length(word.len() as u64) {
                    return MembershipOutcome::Undefined(UndefinedReason::MissingEnvironment);
                }
                let Some(diff) = diff_opt.as_ref() else {
                    return MembershipOutcome::Undefined(UndefinedReason::MissingEnvironment);
                };
                match diff.replay(word, HOOK_STEPS_PER_RUN) {
                    Ok(replay) => {
                        let mut saw_budget = false;
                        let mut saw_other = false;
                        for trial in &replay.trials {
                            if let Err(msg) = trial {
                                if is_replay_budget_error(msg) {
                                    budget_errs = budget_errs.saturating_add(1);
                                    saw_budget = true;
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
            let residual = if config.residual_lstar {
                Some(ResidualInput {
                    oracle: &mut oracle,
                    counterexamples: &[],
                    learning_budget,
                    continuation: None,
                })
            } else {
                None
            };
            run_with_optional_ice(
                &config,
                key,
                scope,
                bus.as_mut(),
                residual,
                ice_store.as_ref(),
                refinement_config,
            )
        });

        let wall_seconds = t0.elapsed().as_secs_f64();
        let report = match report_res {
            Ok(report) => report,
            Err(err) => {
                return empty_result(
                    IncompleteReason::DriverFailed,
                    format!("contract construction failed in Wave 2 hook: {err}"),
                    wall_seconds,
                    1,
                );
            }
        };

        let work_units = report.metrics.work_units.max(1);
        let extra_milestones = vec![BlindMilestone {
            name: "verify".to_owned(),
            wall_seconds,
            work_units,
        }];
        let base_queries = report.metrics.membership_queries as u64;
        let base_gates = report.metrics.sat_gates;
        let base_ticks = report.metrics.cdcl_ticks;

        if let Some(witness) = found_witness {
            let hex_len = witness.input_bytes_hex.len();
            let note = format!(
                "arm {} residual discovery found concrete witness ({} bytes)",
                ctx.arm,
                hex_len / 2
            );
            return BlindHookResult {
                outcome: BlindHookOutcome::ReplayedDifference {
                    witness,
                    notes: note,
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

        let outcome = match report.status {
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
            BlindEngineStatus::Incomplete { reason, detail } => BlindHookOutcome::Incomplete {
                reason: map_engine_reason(reason),
                first_failed_milestone: "verify".to_owned(),
                notes: format!(
                    "arm {} ({reason}): {detail} (suffixes={}, predicates={}, batches={})",
                    ctx.arm,
                    report.discovered_suffixes,
                    report.learned_predicates,
                    report.scheduler_batches
                ),
            },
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
