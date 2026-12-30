//! Deterministic blind-equivalence driver state machine and Wave 2 engine hook interface.

use std::{
    path::Path,
    time::{Duration, Instant},
};

use ir_sat::{
    compare::{DisjointIoDomain, IoPlacement},
    discovery::blind_export::{ExportClassification, PacketGrade, verify_packet_standalone},
    proof::export_v2::symbolic::{Packet, Standalone},
};

use crate::blind::{
    arms_abc::{
        AdmittedPair, AlgebraSummary, ReplayCheck, StageInput, StageOutcome, StageStats,
        TransitionSummary, admit_pair, algebra_incomplete_note, analyze_pair_transitions,
        lift_pair, run_arm_a_core, run_arm_b_core, run_arm_c_probes,
        verify_replay_witness_detailed,
    },
    manifest::{ArmManifest, arm_manifest},
    spec::{
        BlindArm, BlindMilestone, BlindOutcome, BlindSubmission, BlindTaskSpec, BlindWitness,
        IncompleteReason, MAX_CERTIFICATE_BYTES, TheoremScope,
        publish_certificate_atomic_for_inputs, validate_witness_against_spec,
    },
};

/// Upper bound on hook-supplied discrepancy hex length before decoding (matches `corpus.py`).
const MAX_WITNESS_HEX_LEN: usize = 131_072;

/// Context handed to a Wave 2 engine hook implementing Arms `D..F1`.
pub struct BlindHookContext<'a> {
    pub spec: &'a BlindTaskSpec,
    pub arm: BlindArm,
    pub manifest: ArmManifest,
    pub domain: DisjointIoDomain,
    pub placement: IoPlacement,
    pub admitted: &'a AdmittedPair,
    pub transitions: Option<&'a [TransitionSummary; 2]>,
    pub algebra: Option<&'a AlgebraSummary>,
    pub deadline: Instant,
    pub remaining_work_units: u64,
}

/// Decision returned by a Wave 2 engine hook.
pub enum BlindHookOutcome {
    PortableTheorem {
        theorem_scope: TheoremScope,
        certificate_bytes: Vec<u8>,
        notes: String,
    },
    LiveTheoremOnly {
        theorem_scope: TheoremScope,
        evidence_bytes: Vec<u8>,
        notes: String,
    },
    ReplayedDifference {
        witness: BlindWitness,
        notes: String,
    },
    Incomplete {
        reason: IncompleteReason,
        first_failed_milestone: String,
        notes: String,
    },
}

/// Outcome plus resource accounting returned by a Wave 2 engine hook.
pub struct BlindHookResult {
    pub outcome: BlindHookOutcome,
    pub extra_milestones: Vec<BlindMilestone>,
    pub extra_membership_queries: u64,
    pub extra_sat_gates: u64,
    pub extra_cdcl_ticks: u64,
    pub extra_checker_work: u64,
    pub extra_inconclusive_replays: u64,
    pub extra_unsupported_replays: u64,
    pub extra_budget_exhausted_replays: u64,
    pub extra_out_of_domain_models: u64,
}

/// Extension point for Wave 2 Arms `D, E, F, E0, E1, F0, F1`.
pub trait BlindEngineHook {
    fn run(&mut self, ctx: &BlindHookContext<'_>) -> BlindHookResult;
}

struct DriverState {
    started: Instant,
    deadline: Instant,
    max_work_units: u64,
    sub: BlindSubmission,
}

fn theorem_scope_allowed(requires_total: bool, scope: TheoremScope) -> bool {
    if requires_total {
        matches!(
            scope,
            TheoremScope::PortableMachine | TheoremScope::PortableOriginalIr
        )
    } else {
        matches!(
            scope,
            TheoremScope::PortableMachine
                | TheoremScope::PortableOriginalIr
                | TheoremScope::PartialCorrectness
        )
    }
}

impl DriverState {
    fn new(spec: &BlindTaskSpec, arm: BlindArm) -> Self {
        let started = Instant::now();
        let timeout = Duration::try_from_secs_f64(spec.max_wall_s).unwrap_or(Duration::ZERO);
        let deadline = started.checked_add(timeout).unwrap_or(started);
        Self {
            started,
            deadline,
            max_work_units: spec.max_work_units,
            sub: BlindSubmission::base(spec, arm),
        }
    }

    fn remaining_work(&self) -> u64 {
        self.max_work_units.saturating_sub(self.sub.metrics.work_units)
    }

    fn out_of_work(&self) -> bool {
        self.remaining_work() == 0
    }

    fn push_milestone(&mut self, name: impl Into<String>, wall_seconds: f64, work_units: u64) {
        let clamped_wall = if wall_seconds.is_finite() && wall_seconds >= 0.0 {
            wall_seconds
        } else {
            0.0
        };
        self.sub.milestones.push(BlindMilestone {
            name: name.into(),
            wall_seconds: clamped_wall,
            work_units,
        });
        self.sub.metrics.work_units = self.sub.metrics.work_units.saturating_add(work_units);
    }

    fn timed_out(&self) -> bool {
        Instant::now() >= self.deadline
    }

    fn finalize(mut self) -> BlindSubmission {
        let elapsed = self.started.elapsed().as_secs_f64();
        self.sub.metrics.wall_seconds = if elapsed.is_finite() && elapsed >= 0.0 {
            elapsed
        } else {
            0.0
        };
        self.sub
    }

    fn finish_incomplete(
        mut self,
        reason: IncompleteReason,
        milestone: impl Into<String>,
        notes: impl Into<String>,
    ) -> BlindSubmission {
        self.sub.claimed_outcome = BlindOutcome::Incomplete;
        self.sub.proof_origin = "none".to_owned();
        self.sub.theorem_scope = None;
        self.sub.witness = None;
        self.sub.incomplete_reason = Some(reason);
        self.sub.first_failed_milestone = Some(milestone.into());
        self.sub.notes = notes.into();
        self.finalize()
    }

    fn finish_stage(
        mut self,
        spec: &BlindTaskSpec,
        outcome: StageOutcome,
        extra_protected: &[&Path],
    ) -> BlindSubmission {
        match outcome {
            StageOutcome::LiveTheorem {
                theorem_scope,
                evidence_bytes,
                notes,
            } => {
                if !theorem_scope_allowed(spec.requires_total, theorem_scope) {
                    return self.finish_incomplete(
                        IncompleteReason::CheckerUnsupported,
                        "verify",
                        "disallowed theorem_scope for task termination contract",
                    );
                }
                let Some(cache_dir) = &spec.cache_dir else {
                    return self.finish_incomplete(
                        IncompleteReason::CertificateBudget,
                        "missing_cache_dir",
                        "cannot emit live_theorem_only without cache_dir for evidence persistence",
                    );
                };
                if evidence_bytes.is_empty() {
                    return self.finish_incomplete(
                        IncompleteReason::CertificateBudget,
                        "export",
                        "refusing live_theorem_only with empty evidence bytes",
                    );
                }
                let mut protected = Vec::with_capacity(2 + extra_protected.len());
                protected.push(spec.subjects[0].path.as_path());
                protected.push(spec.subjects[1].path.as_path());
                protected.extend_from_slice(extra_protected);
                let published =
                    match publish_certificate_atomic_for_inputs(cache_dir, &evidence_bytes, &protected)
                    {
                        Ok(published) => published,
                        Err(err) => {
                            return self.finish_incomplete(
                                IncompleteReason::CertificateBudget,
                                "export",
                                format!("failed to persist live evidence: {err}"),
                            );
                        }
                    };
                if self.timed_out() {
                    published.rollback();
                    return self.finish_incomplete(
                        IncompleteReason::Timeout,
                        "export",
                        "deadline reached after persisting live evidence",
                    );
                }
                self.sub.claimed_outcome = BlindOutcome::LiveTheoremOnly;
                self.sub.proof_origin = "live_kernel".to_owned();
                self.sub.theorem_scope = Some(theorem_scope);
                self.sub.first_failed_milestone = Some("export".to_owned());
                self.sub.metrics.certificate_bytes = evidence_bytes.len() as u64;
                self.sub.certificate_path = Some(published.relative_path().to_owned());
                self.sub.notes = notes;
                self.finalize()
            }
            StageOutcome::ReplayedDifference { witness, notes } => {
                if let Err(err) = validate_witness_against_spec(spec, &witness) {
                    self.sub.metrics.out_of_domain_models =
                        self.sub.metrics.out_of_domain_models.saturating_add(1);
                    return self.finish_incomplete(
                        IncompleteReason::ReplayInconclusive,
                        "replay",
                        format!("witness rejected by contract validator: {err}"),
                    );
                }
                if self.timed_out() {
                    return self.finish_incomplete(
                        IncompleteReason::Timeout,
                        "replay",
                        "deadline reached after witness validation",
                    );
                }
                self.sub.claimed_outcome = BlindOutcome::ReplayedDifference;
                self.sub.proof_origin = "none".to_owned();
                self.sub.witness = Some(witness);
                self.sub.notes = notes;
                self.finalize()
            }
            StageOutcome::Incomplete {
                reason,
                milestone,
                notes,
            } => self.finish_incomplete(reason, milestone, notes),
        }
    }
}

/// Run the deterministic blind-equivalence driver without an external Wave 2 engine hook.
pub fn run_blind_equiv(spec: &BlindTaskSpec, arm: BlindArm) -> BlindSubmission {
    run_blind_equiv_with_hook(spec, arm, None)
}

/// Run the deterministic blind-equivalence driver with an optional Wave 2 engine hook.
/// Passing no standalone checker ensures unchecked hooks can never promote
/// `PortableTheorem` with `proof_origin = "independent_checker"`.
pub fn run_blind_equiv_with_hook(
    spec: &BlindTaskSpec,
    arm: BlindArm,
    hook: Option<&mut dyn BlindEngineHook>,
) -> BlindSubmission {
    run_blind_equiv_with_hook_and_checker(spec, arm, hook, None)
}

/// Run the deterministic blind-equivalence driver with an optional Wave 2 engine
/// hook and an optional trusted `(expected_problem, standalone_checker)` pair.
///
/// Only `TheoremScope::PortableMachine` verified via `PacketGrade::Machine`
/// against the caller-supplied `expected_problem` can produce `PortableTheorem`.
/// `Standalone` executes synchronously without a hard internal timeout; this
/// driver checks `timed_out()` before and after verification and debits
/// `checker_work` against aggregate `work_units`.
pub fn run_blind_equiv_with_hook_and_checker(
    spec: &BlindTaskSpec,
    arm: BlindArm,
    hook: Option<&mut dyn BlindEngineHook>,
    trusted_verifier: Option<(&[u8], &Standalone)>,
) -> BlindSubmission {
    run_blind_equiv_with_protected(spec, arm, hook, trusted_verifier, &[])
}

/// Same as [`run_blind_equiv_with_hook_and_checker`], additionally refusing to
/// overwrite any path in `extra_protected` (such as `public_task.json`).
pub fn run_blind_equiv_with_protected(
    spec: &BlindTaskSpec,
    arm: BlindArm,
    hook: Option<&mut dyn BlindEngineHook>,
    trusted_verifier: Option<(&[u8], &Standalone)>,
    extra_protected: &[&Path],
) -> BlindSubmission {
    let manifest = arm_manifest(arm);
    let mut state = DriverState::new(spec, arm);

    if let Err(err) = spec.validate() {
        state.push_milestone("admit", state.started.elapsed().as_secs_f64(), 1);
        return state.finish_incomplete(
            IncompleteReason::UnsupportedEnvironment,
            "admit",
            format!("invalid task specification: {err}"),
        );
    }

    // 1. Admit (separate timing and budget accounting).
    let admit_t0 = Instant::now();
    let (raw_pair, admit_work) = match admit_pair(spec) {
        Ok(tuple) => tuple,
        Err(fail) => {
            state.push_milestone(
                fail.milestone,
                admit_t0.elapsed().as_secs_f64(),
                fail.work_units.max(1),
            );
            return state.finish_incomplete(fail.reason, fail.milestone, fail.detail);
        }
    };
    state.push_milestone("admit", admit_t0.elapsed().as_secs_f64(), admit_work.max(1));

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "recover",
            "deadline reached after admission",
        );
    }
    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "recover",
            "work unit budget exhausted after admission",
        );
    }

    // 2. Recover / Lift (separate timing and budget accounting).
    let recover_t0 = Instant::now();
    let (admitted, recover_work) = match lift_pair(spec, raw_pair) {
        Ok(tuple) => tuple,
        Err(fail) => {
            state.push_milestone(
                fail.milestone,
                recover_t0.elapsed().as_secs_f64(),
                fail.work_units.max(1),
            );
            return state.finish_incomplete(fail.reason, fail.milestone, fail.detail);
        }
    };
    state.push_milestone(
        "recover",
        recover_t0.elapsed().as_secs_f64(),
        recover_work.max(1),
    );

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "generate",
            "deadline reached after lifting",
        );
    }
    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "probe",
            "work unit budget exhausted before differential probe",
        );
    }

    let functions = [
        admitted.sides[0].program.original().function(),
        admitted.sides[1].program.original().function(),
    ];
    let ranges = [
        admitted.sides[0].readonly_ranges.as_slice(),
        admitted.sides[1].readonly_ranges.as_slice(),
    ];
    let stage_input = StageInput {
        spec,
        functions,
        domain: admitted.domain,
        ranges,
        placement: admitted.placement,
    };

    // 3–4. Generate & Probe (Arm A baseline runs for every arm).
    let probe_t0 = Instant::now();
    let (outcome_a, stats_a) = run_arm_a_core(&stage_input, state.deadline, state.remaining_work());
    state.sub.metrics.membership_queries = state
        .sub
        .metrics
        .membership_queries
        .saturating_add(stats_a.membership_queries);
    state.sub.metrics.sat_gates = state.sub.metrics.sat_gates.saturating_add(stats_a.sat_gates);
    state.sub.metrics.inconclusive_replays = state
        .sub
        .metrics
        .inconclusive_replays
        .saturating_add(stats_a.inconclusive_replays);
    state.sub.metrics.budget_exhausted_replays = state
        .sub
        .metrics
        .budget_exhausted_replays
        .saturating_add(stats_a.budget_exhausted_replays);
    state.sub.metrics.out_of_domain_models = state
        .sub
        .metrics
        .out_of_domain_models
        .saturating_add(stats_a.out_of_domain_models);
    state.push_milestone(
        "probe",
        probe_t0.elapsed().as_secs_f64(),
        stats_a.work_units.max(1),
    );

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "probe",
            "deadline reached during Arm A",
        );
    }
    if state.sub.metrics.work_units > state.max_work_units {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "probe",
            "work unit budget exceeded during Arm A",
        );
    }
    if matches!(
        outcome_a,
        StageOutcome::ReplayedDifference { .. } | StageOutcome::LiveTheorem { .. }
    ) || !manifest.transition
    {
        return state.finish_stage(spec, outcome_a, extra_protected);
    }

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "fit",
            "deadline reached before transition recovery",
        );
    }
    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "fit",
            "work unit budget exhausted before transition recovery",
        );
    }

    // 5. Fit: structural transition recovery (`+T`).
    let fit_t0 = Instant::now();
    let transitions = match analyze_pair_transitions(functions) {
        Ok(t) => t,
        Err(fail) => {
            state.push_milestone(
                fail.milestone,
                fit_t0.elapsed().as_secs_f64(),
                fail.work_units.max(1),
            );
            return state.finish_incomplete(fail.reason, fail.milestone, fail.detail);
        }
    };
    let trans_work = transitions[0]
        .work_units
        .saturating_add(transitions[1].work_units)
        .max(1);
    state.push_milestone("fit", fit_t0.elapsed().as_secs_f64(), trans_work);

    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "construct",
            "work unit budget exhausted before transition equivalence check",
        );
    }

    // 6–7. Construct & Check (Arm B total lockstep/stream check).
    let check_t0 = Instant::now();
    let (outcome_b, stats_b) = run_arm_b_core(
        &stage_input,
        &transitions,
        Some(&admitted),
        state.deadline,
        state.remaining_work(),
    );
    state.sub.metrics.membership_queries = state
        .sub
        .metrics
        .membership_queries
        .saturating_add(stats_b.membership_queries);
    state.sub.metrics.sat_gates = state.sub.metrics.sat_gates.saturating_add(stats_b.sat_gates);
    state.sub.metrics.inconclusive_replays = state
        .sub
        .metrics
        .inconclusive_replays
        .saturating_add(stats_b.inconclusive_replays);
    state.sub.metrics.budget_exhausted_replays = state
        .sub
        .metrics
        .budget_exhausted_replays
        .saturating_add(stats_b.budget_exhausted_replays);
    state.sub.metrics.out_of_domain_models = state
        .sub
        .metrics
        .out_of_domain_models
        .saturating_add(stats_b.out_of_domain_models);
    state.push_milestone(
        "construct",
        check_t0.elapsed().as_secs_f64(),
        stats_b.work_units.max(1),
    );

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "construct",
            "deadline reached during Arm B",
        );
    }
    if state.sub.metrics.work_units > state.max_work_units {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "construct",
            "work unit budget exceeded during Arm B",
        );
    }
    if matches!(
        outcome_b,
        StageOutcome::ReplayedDifference { .. } | StageOutcome::LiveTheorem { .. }
    ) || !manifest.algebra
    {
        return state.finish_stage(spec, outcome_b, extra_protected);
    }

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "probe",
            "deadline reached before algebraic probes",
        );
    }
    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::AlgebraBudget,
            "check",
            "work unit budget exhausted before algebraic probes",
        );
    }

    // 8. Generic algebraic probes (`+L`).
    let alg_t0 = Instant::now();
    let (algebra, alg_witness, stats_c, alg_budget_or_time) =
        run_arm_c_probes(&stage_input, state.deadline, state.remaining_work());
    state.sub.metrics.membership_queries = state
        .sub
        .metrics
        .membership_queries
        .saturating_add(stats_c.membership_queries);
    state.sub.metrics.inconclusive_replays = state
        .sub
        .metrics
        .inconclusive_replays
        .saturating_add(stats_c.inconclusive_replays);
    state.push_milestone(
        "check",
        alg_t0.elapsed().as_secs_f64(),
        stats_c.work_units.max(1),
    );

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "check",
            "deadline reached during Arm C probes",
        );
    }
    if state.sub.metrics.work_units > state.max_work_units {
        return state.finish_incomplete(
            IncompleteReason::AlgebraBudget,
            "check",
            "work unit budget exceeded during Arm C probes",
        );
    }
    if let Some(witness) = alg_witness {
        return state.finish_stage(
            spec,
            StageOutcome::ReplayedDifference {
                witness,
                notes: "arm C algebraic probe found replayed difference".to_owned(),
            },
            extra_protected,
        );
    }

    if !manifest.requires_engine_hook() {
        let reason = if alg_budget_or_time {
            IncompleteReason::AlgebraBudget
        } else {
            IncompleteReason::NoApplicableTheory
        };
        return state.finish_incomplete(reason, "construct", algebra_incomplete_note(&algebra));
    }

    // Arms D, E, F, E0, E1, F0, F1 delegate to Wave 2 hook when installed.
    let Some(engine_hook) = hook else {
        let reason = if alg_budget_or_time {
            IncompleteReason::AlgebraBudget
        } else {
            IncompleteReason::NoApplicableTheory
        };
        return state.finish_incomplete(
            reason,
            "engine_hook_pending",
            format!(
                "arm {} requires Wave 2 engine hook; {}",
                arm,
                algebra_incomplete_note(&algebra)
            ),
        );
    };

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "replay",
            "deadline reached before Wave 2 engine hook",
        );
    }
    if state.out_of_work() {
        return state.finish_incomplete(
            IncompleteReason::SolverBudget,
            "verify",
            "work unit budget exhausted before Wave 2 engine hook",
        );
    }

    let remaining_for_hook = state.remaining_work();
    let hook_ctx = BlindHookContext {
        spec,
        arm,
        manifest,
        domain: admitted.domain,
        placement: admitted.placement,
        admitted: &admitted,
        transitions: Some(&transitions),
        algebra: Some(&algebra),
        deadline: state.deadline,
        remaining_work_units: remaining_for_hook,
    };
    let hook_t0 = Instant::now();
    let result = engine_hook.run(&hook_ctx);
    let hook_wall = hook_t0.elapsed().as_secs_f64();

    let hook_work: Option<u64> = if result.extra_milestones.is_empty() {
        Some(1)
    } else {
        result
            .extra_milestones
            .iter()
            .try_fold(0u64, |acc, m| acc.checked_add(m.work_units))
    };
    if result.extra_milestones.is_empty() {
        state.push_milestone("verify", hook_wall, 1);
    } else {
        for m in result.extra_milestones {
            state.push_milestone(m.name, m.wall_seconds, m.work_units);
        }
    }
    state.sub.metrics.membership_queries = state
        .sub
        .metrics
        .membership_queries
        .saturating_add(result.extra_membership_queries);
    state.sub.metrics.sat_gates = state
        .sub
        .metrics
        .sat_gates
        .saturating_add(result.extra_sat_gates);
    state.sub.metrics.cdcl_ticks = state
        .sub
        .metrics
        .cdcl_ticks
        .saturating_add(result.extra_cdcl_ticks);
    state.sub.metrics.checker_work = state
        .sub
        .metrics
        .checker_work
        .saturating_add(result.extra_checker_work);
    state.sub.metrics.inconclusive_replays = state
        .sub
        .metrics
        .inconclusive_replays
        .saturating_add(result.extra_inconclusive_replays);
    state.sub.metrics.unsupported_replays = state
        .sub
        .metrics
        .unsupported_replays
        .saturating_add(result.extra_unsupported_replays);
    state.sub.metrics.budget_exhausted_replays = state
        .sub
        .metrics
        .budget_exhausted_replays
        .saturating_add(result.extra_budget_exhausted_replays);
    state.sub.metrics.out_of_domain_models = state
        .sub
        .metrics
        .out_of_domain_models
        .saturating_add(result.extra_out_of_domain_models);

    match hook_work {
        None => {
            return state.finish_incomplete(
                IncompleteReason::SolverBudget,
                "verify",
                "hook work units overflowed u64",
            );
        }
        Some(used) if used > remaining_for_hook => {
            return state.finish_incomplete(
                IncompleteReason::SolverBudget,
                "verify",
                format!("hook exceeded remaining work budget ({used} > {remaining_for_hook})"),
            );
        }
        Some(0)
            if (result.extra_membership_queries
                | result.extra_sat_gates
                | result.extra_cdcl_ticks
                | result.extra_checker_work
                | result.extra_inconclusive_replays
                | result.extra_unsupported_replays
                | result.extra_budget_exhausted_replays
                | result.extra_out_of_domain_models)
                > 0 =>
        {
            return state.finish_incomplete(
                IncompleteReason::SolverBudget,
                "verify",
                "hook reported zero milestone work with non-zero resource counters",
            );
        }
        Some(_) => {}
    }

    if state.timed_out() {
        return state.finish_incomplete(
            IncompleteReason::Timeout,
            "verify",
            "deadline reached during Wave 2 engine hook",
        );
    }

    match result.outcome {
        BlindHookOutcome::PortableTheorem {
            theorem_scope,
            certificate_bytes,
            notes,
        } => {
            if !theorem_scope_allowed(spec.requires_total, theorem_scope) {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook returned disallowed theorem_scope for task termination contract",
                );
            }
            if certificate_bytes.is_empty() {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook returned portable_theorem with empty certificate bytes",
                );
            }
            let Some(cache_dir) = &spec.cache_dir else {
                return state.finish_incomplete(
                    IncompleteReason::CertificateBudget,
                    "missing_cache_dir",
                    "cannot emit portable_theorem without cache_dir for certificate persistence",
                );
            };
            let Some((trusted_expected, standalone)) = trusted_verifier else {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook portable_theorem lacks trusted expected problem and standalone verifier",
                );
            };
            if theorem_scope != TheoremScope::PortableMachine {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook portable_theorem requires TheoremScope::PortableMachine verified under lifted grade",
                );
            }
            if certificate_bytes.len() > MAX_CERTIFICATE_BYTES {
                return state.finish_incomplete(
                    IncompleteReason::CertificateBudget,
                    "export",
                    format!(
                        "hook portable certificate exceeds {MAX_CERTIFICATE_BYTES}-byte limit"
                    ),
                );
            }
            let frame_len = certificate_bytes.len() as u64;
            if state.remaining_work() < frame_len {
                return state.finish_incomplete(
                    IncompleteReason::SolverBudget,
                    "verify",
                    "insufficient remaining work budget to run standalone checker",
                );
            }
            let Some((expected, cert)) = parse_framed_packet(&certificate_bytes) else {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook portable_theorem is not a valid framed symbolic packet",
                );
            };
            if expected != trusted_expected {
                return state.finish_incomplete(
                    IncompleteReason::CheckerUnsupported,
                    "verify",
                    "hook portable_theorem expected problem does not match admitted task",
                );
            }
            let packet = Packet {
                expected: expected.to_vec(),
                certificate: cert.to_vec(),
            };
            state.sub.metrics.checker_work = state
                .sub
                .metrics
                .checker_work
                .saturating_add(frame_len);
            let checker_t0 = Instant::now();
            let verdict = verify_packet_standalone(
                PacketGrade::Machine,
                &packet,
                Some(standalone),
                MAX_CERTIFICATE_BYTES,
            );
            state.push_milestone("checker", checker_t0.elapsed().as_secs_f64(), frame_len);
            match verdict {
                ExportClassification::PortableMachine { .. } => {}
                ExportClassification::PortableMath { .. } => {
                    return state.finish_incomplete(
                        IncompleteReason::CheckerUnsupported,
                        "verify",
                        "unexpected mathematical grade for machine equivalence certificate",
                    );
                }
                ExportClassification::LiveTheoremOnly { reason } => {
                    return state.finish_incomplete(
                        IncompleteReason::CheckerUnsupported,
                        "verify",
                        format!("standalone checker rejected hook certificate: {reason}"),
                    );
                }
            }
            if state.timed_out() {
                return state.finish_incomplete(
                    IncompleteReason::Timeout,
                    "verify",
                    "deadline reached during standalone verification",
                );
            }
            let mut protected = Vec::with_capacity(2 + extra_protected.len());
            protected.push(spec.subjects[0].path.as_path());
            protected.push(spec.subjects[1].path.as_path());
            protected.extend_from_slice(extra_protected);
            let published = match publish_certificate_atomic_for_inputs(
                cache_dir,
                &certificate_bytes,
                &protected,
            ) {
                Ok(published) => published,
                Err(err) => {
                    return state.finish_incomplete(
                        IncompleteReason::CertificateBudget,
                        "export",
                        format!("failed to persist portable certificate: {err}"),
                    );
                }
            };
            if state.timed_out() {
                published.rollback();
                return state.finish_incomplete(
                    IncompleteReason::Timeout,
                    "export",
                    "deadline reached after persisting portable certificate",
                );
            }
            state.sub.claimed_outcome = BlindOutcome::PortableTheorem;
            state.sub.proof_origin = "independent_checker".to_owned();
            state.sub.theorem_scope = Some(theorem_scope);
            state.sub.metrics.certificate_bytes = certificate_bytes.len() as u64;
            state.sub.certificate_path = Some(published.relative_path().to_owned());
            state.sub.notes = notes;
            state.finalize()
        }
        BlindHookOutcome::LiveTheoremOnly {
            theorem_scope,
            evidence_bytes,
            notes,
        } => state.finish_stage(
            spec,
            StageOutcome::LiveTheorem {
                theorem_scope,
                evidence_bytes,
                notes,
            },
            extra_protected,
        ),
        BlindHookOutcome::ReplayedDifference { witness, notes } => {
            if witness.input_bytes_hex.len() >= MAX_WITNESS_HEX_LEN {
                state.sub.metrics.budget_exhausted_replays =
                    state.sub.metrics.budget_exhausted_replays.saturating_add(1);
                return state.finish_incomplete(
                    IncompleteReason::ReplayBudget,
                    "replay",
                    "hook witness hex exceeds replay size limit",
                );
            }
            if let Err(err) = validate_witness_against_spec(spec, &witness) {
                state.sub.metrics.out_of_domain_models =
                    state.sub.metrics.out_of_domain_models.saturating_add(1);
                return state.finish_incomplete(
                    IncompleteReason::ReplayInconclusive,
                    "replay",
                    format!("hook witness rejected by contract validator: {err}"),
                );
            }
            if state.remaining_work() < 3 {
                state.sub.metrics.budget_exhausted_replays =
                    state.sub.metrics.budget_exhausted_replays.saturating_add(1);
                return state.finish_incomplete(
                    IncompleteReason::ReplayBudget,
                    "replay",
                    "insufficient remaining work units to replay hook witness",
                );
            }
            let Some(bytes) = decode_hex_bytes(&witness.input_bytes_hex) else {
                return state.finish_incomplete(
                    IncompleteReason::ReplayInconclusive,
                    "replay",
                    "hook witness hex failed to decode",
                );
            };
            let replay_t0 = Instant::now();
            let mut replay_stats = StageStats::default();
            let check =
                verify_replay_witness_detailed(&stage_input, &bytes, 200_000, &mut replay_stats);
            state.sub.metrics.membership_queries = state
                .sub
                .metrics
                .membership_queries
                .saturating_add(replay_stats.membership_queries);
            state.sub.metrics.inconclusive_replays = state
                .sub
                .metrics
                .inconclusive_replays
                .saturating_add(replay_stats.inconclusive_replays);
            state.sub.metrics.budget_exhausted_replays = state
                .sub
                .metrics
                .budget_exhausted_replays
                .saturating_add(replay_stats.budget_exhausted_replays);
            state.sub.metrics.out_of_domain_models = state
                .sub
                .metrics
                .out_of_domain_models
                .saturating_add(replay_stats.out_of_domain_models);
            state.push_milestone(
                "replay",
                replay_t0.elapsed().as_secs_f64(),
                replay_stats.work_units.max(1),
            );
            if state.timed_out() {
                return state.finish_incomplete(
                    IncompleteReason::Timeout,
                    "replay",
                    "deadline reached while replaying hook witness",
                );
            }
            let replayed_witness = match check {
                ReplayCheck::Refuted(w) => w,
                ReplayCheck::BudgetExhausted => {
                    return state.finish_incomplete(
                        IncompleteReason::ReplayBudget,
                        "replay",
                        "hook witness replay hit execution budget",
                    );
                }
                ReplayCheck::Inconclusive => {
                    return state.finish_incomplete(
                        IncompleteReason::ReplayInconclusive,
                        "replay",
                        "hook witness failed independent multi-fill replay",
                    );
                }
            };
            state.finish_stage(
                spec,
                StageOutcome::ReplayedDifference {
                    witness: replayed_witness,
                    notes,
                },
                extra_protected,
            )
        }
        BlindHookOutcome::Incomplete {
            reason,
            first_failed_milestone,
            notes,
        } => state.finish_incomplete(reason, first_failed_milestone, notes),
    }
}

fn parse_framed_packet(framed: &[u8]) -> Option<(&[u8], &[u8])> {
    if framed.len() < 8 {
        return None;
    }
    let expected_len = usize::try_from(u64::from_le_bytes(framed[..8].try_into().ok()?)).ok()?;
    let rest = &framed[8..];
    if expected_len == 0 || expected_len >= rest.len() {
        return None;
    }
    let (expected, certificate) = rest.split_at(expected_len);
    Some((expected, certificate))
}

fn decode_hex_bytes(hex: &str) -> Option<Vec<u8>> {
    if !hex.len().is_multiple_of(2) {
        return None;
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bytes = hex.as_bytes();
    for pair in bytes.as_chunks::<2>().0 {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::parse_framed_packet;

    #[test]
    fn parse_framed_packet_enforces_header_and_nonempty_sections() {
        assert_eq!(parse_framed_packet(&[]), None);
        assert_eq!(parse_framed_packet(&0u64.to_le_bytes()), None);
        let mut empty_exp = Vec::new();
        empty_exp.extend_from_slice(&0u64.to_le_bytes());
        empty_exp.extend_from_slice(b"cert");
        assert_eq!(parse_framed_packet(&empty_exp), None);
        let mut empty_cert = Vec::new();
        empty_cert.extend_from_slice(&3u64.to_le_bytes());
        empty_cert.extend_from_slice(b"exp");
        assert_eq!(parse_framed_packet(&empty_cert), None);
        let mut valid = Vec::new();
        valid.extend_from_slice(&3u64.to_le_bytes());
        valid.extend_from_slice(b"exp");
        valid.extend_from_slice(b"cert");
        assert_eq!(
            parse_framed_packet(&valid),
            Some((b"exp".as_slice(), b"cert".as_slice()))
        );
    }
}
