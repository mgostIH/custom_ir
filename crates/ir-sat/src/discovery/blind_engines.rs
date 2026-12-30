//! Composable discovery engine orchestration (`+R`, `+I`, `+Adaptive`, `S0/S1/S2`).
//!
//! Engines remain strictly untrusted proposal generators: an unchecked
//! observation table, candidate relation, or diagnostic ranking never yields
//! [`BlindEngineStatus::ProvedLive`]. Only a genuine checked equivalence
//! obligation (for example `compare_stream` returning `Verdict::Equivalent`)
//! can produce `ProvedLive`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Instant;

use ir_core::ast::Function;
use ir_core::provenance::Address;
use sat_smt::Solver;

use crate::compare::{Contract, DisjointIoDomain, StreamSchedule, Verdict, compare_stream};
use crate::equiv::RamLimits;
use crate::proof::AttemptBudget;
use crate::receipt::Program;

use super::continuation::{ContinuationInterface, ContinuationMemory};
use super::correlation::{FailureSignature, FeatureColumn, rank_features};
use super::dfa::StateId;
use super::distinction::distinguishing_suffix;
use super::evidence_bus::{
    Epochs, Evidence, EvidenceError, EvidenceId, EvidenceStore, EvidenceView, ExperimentScope,
    Retention,
};
use super::fingerprints::Algebra;
use super::horn::{HornOutcome, solve_horn_partition};
use super::ice::{BitSet, FeatureId, IceConstraintStore, PhaseKey};
use super::membership::{MembershipCache, MembershipOutcome, ResetKey, UndefinedReason};
use super::observation_table::{LearningBudget, LearningOutcome, ObservationTable};
use super::portfolio::{CandidateKey, LawFailure};
use super::refinement::{
    RefinementConfig, RelationMode, refine_stage1, refine_with_horn_and_widening,
};
use super::scheduler::{
    AttemptKey, BatchProfile, Disposition, FamilyId, Pool, Progress, Resource, Scheduler, Stage,
    Stop, Work, WorkId, WorkResult, WorkUnit,
};
use super::suffix::FinishCompiler;
use super::vocabulary::PredicateExpr;

const DEFAULT_BUS_MAX_RECORDS: usize = 8192;
const DEFAULT_BUS_MAX_BYTES: usize = 4 * 1024 * 1024;
const FAMILY_RESIDUAL: FamilyId = FamilyId(0);
const FAMILY_ICE_HORN: FamilyId = FamilyId(1);
const FAMILY_VERIFICATION: FamilyId = FamilyId(2);
const FAMILY_PROBE_BASE: u32 = 16;

/// Cross-engine / cross-task evidence sharing policy.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SharingMode {
    /// Fresh isolated per-engine scratch store; zero cross-engine reuse.
    S0Private,
    /// Task-local store scoped to a single orchestration call.
    #[default]
    S1Default,
    /// Shared store keyed strictly by `(image_hash, domain, epoch)` and scope,
    /// with checked invalidation on image, domain, scope, or epoch change.
    S2Scoped,
}

/// Composable flags and strict budgets for advanced discovery engines.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BlindEngineConfig {
    pub residual_lstar: bool,
    pub ice_horn: bool,
    pub adaptive_scheduler: bool,
    pub sharing: SharingMode,
    pub max_work_units: u64,
    pub max_queries: usize,
    pub max_wall_ms: u64,
}

impl Default for BlindEngineConfig {
    fn default() -> Self {
        Self {
            residual_lstar: false,
            ice_horn: false,
            adaptive_scheduler: false,
            sharing: SharingMode::S1Default,
            max_work_units: 65_536,
            max_queries: 8_192,
            max_wall_ms: 5_000,
        }
    }
}

/// Observed resource and outcome counters (including failed attempts).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct BlindEngineMetrics {
    pub work_units: u64,
    pub membership_queries: usize,
    pub sat_gates: u64,
    pub cdcl_ticks: u64,
    pub evidence_hits: usize,
    pub evidence_invalidations: usize,
    pub failed_attempts: usize,
}

/// Honest outcome of running the configured discovery engines.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BlindEngineStatus {
    /// A real checked proof obligation succeeded live in this run.
    ProvedLive { summary: String },
    /// No checked proof obligation closed the task.
    Incomplete {
        reason: &'static str,
        detail: String,
    },
}

/// Structured report returned by [`run_advanced_engines`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlindEngineReport {
    pub status: BlindEngineStatus,
    pub metrics: BlindEngineMetrics,
    pub milestones: Vec<(&'static str, u64)>,
    pub discovered_suffixes: usize,
    pub learned_predicates: usize,
    pub scheduler_batches: usize,
}

/// Strict cache key for [`SharingMode::S2Scoped`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EvidenceKey {
    pub image_hash: [u8; 32],
    pub domain: u64,
    pub epoch: u64,
}

impl EvidenceKey {
    pub const fn new(image_hash: [u8; 32], domain: u64, epoch: u64) -> Self {
        Self {
            image_hash,
            domain,
            epoch,
        }
    }

    fn epochs(self, dfa: Option<super::ice::DfaIdentity>) -> Epochs {
        Epochs {
            dfa,
            invariant: self.epoch,
            suffix: self.epoch,
            coordinates: self.epoch,
        }
    }
}

/// Task-scoped `EvidenceStore` wrapper enforcing checked invalidation on
/// `(image_hash, domain, epoch)` or `ExperimentScope` changes.
pub struct ScopedEvidenceBus {
    key: EvidenceKey,
    scope: ExperimentScope,
    epochs: Epochs,
    max_records: usize,
    max_bytes: usize,
    store: EvidenceStore,
}

impl ScopedEvidenceBus {
    pub fn new(
        key: EvidenceKey,
        scope: ExperimentScope,
        max_records: usize,
        max_bytes: usize,
    ) -> Result<Self, EvidenceError> {
        if scope.domain != key.domain {
            return Err(EvidenceError::WrongScope);
        }
        let epochs = key.epochs(None);
        let store = EvidenceStore::new(scope, epochs, max_records, max_bytes)?;
        Ok(Self {
            key,
            scope,
            epochs,
            max_records,
            max_bytes,
            store,
        })
    }

    pub fn key(&self) -> EvidenceKey {
        self.key
    }

    pub fn scope(&self) -> ExperimentScope {
        self.scope
    }

    pub fn epochs(&self) -> Epochs {
        self.epochs
    }

    pub fn len(&self) -> usize {
        self.store.view().len()
    }

    pub fn is_empty(&self) -> bool {
        self.store.view().is_empty()
    }

    pub fn store(&self) -> &EvidenceStore {
        &self.store
    }

    pub fn store_mut(&mut self) -> &mut EvidenceStore {
        &mut self.store
    }

    /// Synchronizes this bus with `(key, scope)`, invalidating stale records.
    ///
    /// - Any change to `image_hash`, `domain`, or `scope`, or any decrease in
    ///   `epoch`, discards the entire store so zero records can cross tasks,
    ///   images, or domains.
    /// - A strictly increasing `epoch` with unchanged `(image_hash, domain, scope)`
    ///   advances epochs via `EvidenceStore::advance`, transitively dropping
    ///   epoch-bound signatures, projections, classifications, and exclusions.
    pub fn sync(&mut self, key: EvidenceKey, scope: ExperimentScope) -> usize {
        if scope.domain != key.domain {
            let dropped = self.store.view().len();
            if let Ok(fresh) = EvidenceStore::new(scope, key.epochs(None), self.max_records, self.max_bytes)
            {
                self.store = fresh;
                self.key = key;
                self.scope = scope;
                self.epochs = key.epochs(None);
                return dropped;
            }
            return 0;
        }
        if self.key.image_hash != key.image_hash
            || self.key.domain != key.domain
            || self.scope != scope
            || key.epoch < self.key.epoch
        {
            let dropped = self.store.view().len();
            let target_epochs = key.epochs(None);
            if let Ok(fresh) =
                EvidenceStore::new(scope, target_epochs, self.max_records, self.max_bytes)
            {
                self.store = fresh;
                self.key = key;
                self.scope = scope;
                self.epochs = target_epochs;
                return dropped;
            }
            return 0;
        }
        if key.epoch > self.key.epoch {
            let target_epochs = key.epochs(self.epochs.dfa);
            match self.store.advance(target_epochs) {
                Ok(stale) => {
                    self.key = key;
                    self.epochs = target_epochs;
                    return stale.len();
                }
                Err(_) => {
                    let dropped = self.store.view().len();
                    let fresh_epochs = key.epochs(None);
                    if let Ok(fresh) =
                        EvidenceStore::new(scope, fresh_epochs, self.max_records, self.max_bytes)
                    {
                        self.store = fresh;
                        self.key = key;
                        self.epochs = fresh_epochs;
                        return dropped;
                    }
                    return 0;
                }
            }
        }
        0
    }
}

/// Optional 3-arg ABI-driven continuation compilation input (`FinishCompiler`).
pub struct ContinuationSpec<'a> {
    pub program: &'a Program,
    pub cut_address: Address,
    pub memory: ContinuationMemory<'a>,
    pub output_pointer: u64,
    pub domain: DisjointIoDomain,
    pub suffix_limit: u16,
    pub attempt_budget: AttemptBudget,
    pub suffixes: &'a [Vec<u8>],
}

/// Inputs for the residual language discovery engine (`+R`).
pub struct ResidualInput<'a> {
    pub oracle: &'a mut dyn FnMut(&[u8]) -> MembershipOutcome,
    pub counterexamples: &'a [Vec<u8>],
    pub learning_budget: LearningBudget,
    pub continuation: Option<ContinuationSpec<'a>>,
}

/// Optional structural failure correlation input for ICE/Horn (`+I`).
pub struct CorrelationInput<'a> {
    pub categories: &'a [u32],
    pub columns: &'a [FeatureColumn],
    pub failures: &'a [LawFailure],
    pub algebra: Algebra,
    pub work_limit: usize,
}

/// Inputs for the ICE/Horn refinement engine (`+I`).
pub struct IceHornInput<'a> {
    pub store: &'a IceConstraintStore,
    pub stage1_classifier: Option<&'a [Option<StateId>]>,
    pub stage1_feature_evals: &'a [BitSet],
    pub initial_features: &'a [PredicateExpr],
    pub extra_byte_values: &'a [u8],
    pub reachable_states: &'a [(PhaseKey, &'a [u8], &'a [u8])],
    pub refinement_config: RefinementConfig,
    pub correlation: Option<CorrelationInput<'a>>,
}

/// Checked live equivalence obligation for `compare_stream`.
pub struct StreamObligation<'a> {
    pub scalar: &'a Function,
    pub wide: &'a Function,
    pub contract: &'a Contract<'a>,
    pub schedule: &'a StreamSchedule,
    pub limits: RamLimits,
}

/// Extra scheduled work item for multi-family scheduler runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScheduledProbe {
    pub family: FamilyId,
    pub candidate: CandidateKey,
    pub stage: Stage,
    pub complexity: u32,
    pub cost: u64,
    pub failed: bool,
    pub progress: Option<Progress>,
}

/// All inputs for one invocation of [`run_advanced_engines`].
pub struct BlindEngineContext<'a> {
    pub key: EvidenceKey,
    pub scope: ExperimentScope,
    pub shared_bus: Option<&'a mut ScopedEvidenceBus>,
    pub residual: Option<ResidualInput<'a>>,
    pub ice_horn: Option<IceHornInput<'a>>,
    pub stream_obligation: Option<StreamObligation<'a>>,
    pub scheduled_probes: Vec<ScheduledProbe>,
}

struct EngineState<'a> {
    start: Instant,
    config: &'a BlindEngineConfig,
    scope: ExperimentScope,
    epochs: Epochs,
    metrics: BlindEngineMetrics,
    milestones: Vec<(&'static str, u64)>,
    discovered_suffixes: usize,
    learned_predicates: usize,
    scheduler_batches: usize,
    stop_reason: Option<(&'static str, String)>,
    proved_summary: Option<String>,
    deferred_memberships: Vec<(Box<[u8]>, bool)>,
    deferred_failures: Vec<LawFailure>,
    ice_horn: Option<IceHornInput<'a>>,
    stream_obligation: Option<StreamObligation<'a>>,
}

impl<'a> EngineState<'a> {
    fn elapsed_ms(&self) -> u64 {
        u64::try_from(self.start.elapsed().as_millis()).unwrap_or(u64::MAX)
    }

    fn wall_exceeded(&self) -> bool {
        self.start.elapsed().as_millis() >= u128::from(self.config.max_wall_ms)
    }

    fn work_exceeded(&self) -> bool {
        self.metrics.work_units >= self.config.max_work_units
    }

    fn milestone(&mut self, name: &'static str) {
        self.milestones.push((name, self.elapsed_ms()));
    }

    fn note_failure(&mut self, reason: &'static str, detail: String, cost: u64) {
        self.metrics.failed_attempts = self.metrics.failed_attempts.saturating_add(1);
        self.metrics.work_units = self.metrics.work_units.saturating_add(cost);
        if self.stop_reason.is_none() {
            self.stop_reason = Some((reason, detail));
        }
    }

    fn charge_work(&mut self, units: u64) -> bool {
        self.metrics.work_units = self.metrics.work_units.saturating_add(units);
        if self.work_exceeded() {
            if self.stop_reason.is_none() {
                self.stop_reason = Some((
                    "work_budget_exhausted",
                    format!(
                        "work units {} reached limit {}",
                        self.metrics.work_units, self.config.max_work_units
                    ),
                ));
            }
            false
        } else if self.wall_exceeded() {
            if self.stop_reason.is_none() {
                self.stop_reason = Some((
                    "wall_budget_exhausted",
                    format!("elapsed time reached {} ms", self.config.max_wall_ms),
                ));
            }
            false
        } else {
            true
        }
    }

    fn remaining_work(&self) -> u64 {
        self.config
            .max_work_units
            .saturating_sub(self.metrics.work_units)
    }
}

fn load_cached_memberships(view: EvidenceView<'_>, suffix_epoch: u64) -> BTreeMap<Box<[u8]>, bool> {
    let mut cached = BTreeMap::new();
    for (_, ev) in view.records() {
        if let Evidence::Signature {
            word,
            suffix_epoch: ev_epoch,
            values,
        } = ev
            && *ev_epoch == suffix_epoch
            && let Some(raw_word) = view.replay_input(*word)
            && values.len() == 1
            && let Some(&bit) = values.first()
            && bit <= 1
        {
            cached.insert(raw_word.into(), bit == 1);
        }
    }
    cached
}

fn record_cached_membership(
    store: &mut EvidenceStore,
    word_ids: &mut BTreeMap<Box<[u8]>, EvidenceId>,
    word: &[u8],
    accepted: bool,
    suffix_epoch: u64,
) {
    let word_id = if let Some(&id) = word_ids.get(word) {
        id
    } else {
        let Ok(adm) = store.insert(Evidence::Word(Arc::from(word)), Retention::Reusable) else {
            return;
        };
        word_ids.insert(word.into(), adm.id);
        adm.id
    };
    let _ = store.insert(
        Evidence::Signature {
            word: word_id,
            suffix_epoch,
            values: Arc::from([u8::from(accepted)]),
        },
        Retention::Reusable,
    );
}

fn flush_deferred_evidence(
    store: &mut EvidenceStore,
    suffix_epoch: u64,
    memberships: Vec<(Box<[u8]>, bool)>,
    failures: Vec<LawFailure>,
) {
    let mut word_ids: BTreeMap<Box<[u8]>, EvidenceId> = BTreeMap::new();
    for (word, accepted) in memberships {
        record_cached_membership(store, &mut word_ids, &word, accepted, suffix_epoch);
    }
    let scope = store.view().scope();
    for failure in failures {
        if failure.scope() == scope {
            let _ = store.insert(Evidence::Failure(Box::new(failure)), Retention::Reusable);
        }
    }
}

fn run_residual_step(
    state: &mut EngineState<'_>,
    mut input: ResidualInput<'_>,
    view: EvidenceView<'_>,
    reuse_store: bool,
) -> (Disposition, Option<Progress>) {
    if state.wall_exceeded() {
        state.note_failure("wall_budget_exhausted", "wall budget exhausted before residual pass".into(), 1);
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    if state.work_exceeded() {
        state.note_failure("work_budget_exhausted", "work budget exhausted before residual pass".into(), 0);
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    if state.config.max_queries == 0 {
        state.note_failure("query_budget_exhausted", "zero membership query budget".into(), 1);
        return (Disposition::Exhausted(Resource::MembershipQueries), None);
    }

    let suffix_epoch = state.epochs.suffix;
    let seeded_map = if reuse_store {
        load_cached_memberships(view, suffix_epoch)
    } else {
        BTreeMap::new()
    };
    let mut local_memo: BTreeMap<Box<[u8]>, bool> = if reuse_store {
        state.deferred_memberships.iter().cloned().collect()
    } else {
        BTreeMap::new()
    };
    let max_cells = input
        .learning_budget
        .max_membership_cells
        .min(state.config.max_queries.saturating_add(seeded_map.len()));
    let budget = LearningBudget {
        max_membership_cells: max_cells,
        ..input.learning_budget
    };
    let cache = MembershipCache::new(
        state.scope.problem,
        ResetKey(state.scope.environment),
        state.scope.observation,
        max_cells.max(1),
    );
    let mut table = ObservationTable::new(cache, budget);
    let mut budget_stop: Option<&'static str> = None;
    let start = state.start;
    let max_wall_ms = state.config.max_wall_ms;
    let max_work_units = state.config.max_work_units;
    let max_queries = state.config.max_queries;
    let mut work_units = state.metrics.work_units;
    let mut queries = state.metrics.membership_queries;
    let mut hits = state.metrics.evidence_hits;
    let mut new_memberships: Vec<(Box<[u8]>, bool)> = Vec::new();

    let mut progress_event = None;
    let mut discovered_set: BTreeSet<Vec<u8>> = BTreeSet::new();

    let (outcome, cex_failed, extra_work) = {
        let mut guarded_oracle = |word: &[u8]| -> MembershipOutcome {
            if work_units >= max_work_units {
                budget_stop.get_or_insert("work_budget_exhausted");
                return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
            }
            if start.elapsed().as_millis() >= u128::from(max_wall_ms) {
                budget_stop.get_or_insert("wall_budget_exhausted");
                return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
            }
            work_units = work_units.saturating_add(1);
            if let Some(&accepted) = seeded_map.get(word) {
                hits = hits.saturating_add(1);
                return if accepted {
                    MembershipOutcome::Accepted
                } else {
                    MembershipOutcome::Rejected
                };
            }
            if let Some(&accepted) = local_memo.get(word) {
                return if accepted {
                    MembershipOutcome::Accepted
                } else {
                    MembershipOutcome::Rejected
                };
            }
            if queries >= max_queries {
                budget_stop.get_or_insert("query_budget_exhausted");
                return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
            }
            queries = queries.saturating_add(1);
            let answer = (input.oracle)(word);
            if reuse_store && let Some(accepted) = answer.as_bool() {
                let boxed: Box<[u8]> = word.into();
                new_memberships.push((boxed.clone(), accepted));
                local_memo.insert(boxed, accepted);
            }
            answer
        };

        let mut outcome = table.build_hypothesis(&mut guarded_oracle);
        let mut cex_failures = 0usize;
        let mut extra_work = 0u64;
        if let LearningOutcome::Candidate(mut dfa) = outcome.clone() {
            for cex in input.counterexamples {
                if cex.is_empty() {
                    cex_failures = cex_failures.saturating_add(1);
                    extra_work = extra_work.saturating_add(1);
                    continue;
                }
                let actual = guarded_oracle(cex);
                let Some(expected_acc) = actual.as_bool() else {
                    cex_failures = cex_failures.saturating_add(1);
                    break;
                };
                if dfa.accepts(cex) == Some(expected_acc) {
                    continue;
                }
                if let Err(stop) = table.add_counterexample(cex) {
                    outcome = stop;
                    cex_failures = cex_failures.saturating_add(1);
                    break;
                }
                match table.build_hypothesis(&mut guarded_oracle) {
                    LearningOutcome::Candidate(next_dfa) => {
                        dfa = next_dfa;
                        outcome = LearningOutcome::Candidate(dfa.clone());
                    }
                    stop @ (LearningOutcome::UndefinedMembership { .. }
                    | LearningOutcome::BudgetExceeded(_)) => {
                        outcome = stop;
                        cex_failures = cex_failures.saturating_add(1);
                        break;
                    }
                }
            }
        }
        (outcome, cex_failures, extra_work)
    };

    state.metrics.work_units = work_units.saturating_add(extra_work);
    state.metrics.membership_queries = queries;
    state.metrics.evidence_hits = hits;
    state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(cex_failed);
    if reuse_store {
        state.deferred_memberships.extend(new_memberships);
    }

    for &sid in table.suffixes() {
        if let Some(bytes) = table.arena.get(sid)
            && !bytes.is_empty()
        {
            discovered_set.insert(bytes.to_vec());
        }
    }

    let disposition = match outcome {
        LearningOutcome::Candidate(dfa) => {
            let n = dfa.state_count();
            'pairs: for i in 0..n {
                for j in (i + 1)..n {
                    if !state.charge_work(1) {
                        break 'pairs;
                    }
                    if let (Ok(li), Ok(rj)) = (u32::try_from(i), u32::try_from(j))
                        && let Some(word) = distinguishing_suffix(&dfa, StateId(li), StateId(rj))
                        && !word.is_empty()
                    {
                        discovered_set.insert(word);
                    }
                }
            }
            if !discovered_set.is_empty() {
                progress_event = Some(Progress::Distinction(discovered_set.len() as u64));
            }
            state.milestone("residual_lstar_candidate");
            Disposition::Finished
        }
        LearningOutcome::UndefinedMembership { reason, .. } => {
            let label = budget_stop.unwrap_or(match reason {
                UndefinedReason::FuelExhausted => "query_budget_exhausted",
                UndefinedReason::ReplayFailure
                | UndefinedReason::UnsupportedInstruction
                | UndefinedReason::FaultingRead
                | UndefinedReason::MissingEnvironment => "undefined_membership",
            });
            state.note_failure(label, format!("residual learning halted: {label} ({reason:?})"), 1);
            state.milestone("residual_lstar_incomplete");
            Disposition::Exhausted(if label == "query_budget_exhausted" {
                Resource::MembershipQueries
            } else {
                Resource::ConcreteSteps
            })
        }
        LearningOutcome::BudgetExceeded(detail) => {
            let label = if state.metrics.membership_queries >= state.config.max_queries
                && detail == "max_membership_cells limit"
            {
                "query_budget_exhausted"
            } else {
                "residual_budget_exceeded"
            };
            state.note_failure(label, detail.to_string(), 1);
            state.milestone("residual_lstar_budget_exhausted");
            Disposition::Exhausted(if label == "query_budget_exhausted" {
                Resource::MembershipQueries
            } else {
                Resource::ConcreteSteps
            })
        }
    };

    state.discovered_suffixes = state.discovered_suffixes.max(discovered_set.len());

    // Optional 3-arg ABI-driven continuation compilation via FinishCompiler.
    if let Some(cont) = input.continuation.take() {
        run_continuation_step(state, cont);
    }

    (disposition, progress_event)
}

fn run_continuation_step(state: &mut EngineState<'_>, mut cont: ContinuationSpec<'_>) {
    if !state.charge_work(1) {
        state.note_failure("budget_exhausted", "budget exhausted before continuation compile".into(), 0);
        return;
    }
    let mut solver = Solver::new();
    let before_gates = solver.stats().gates;
    let before_ticks = solver.stats().cdcl_ticks;
    let iface = match ContinuationInterface::recover_io(
        cont.program,
        cont.cut_address,
        cont.memory,
        cont.output_pointer,
        cont.domain,
        cont.suffix_limit,
        &mut cont.attempt_budget,
    ) {
        Ok(iface) => iface,
        Err(err) => {
            state.note_failure(
                "continuation_recover_failed",
                format!("continuation recovery failed: {err:?}"),
                1,
            );
            return;
        }
    };
    let mut compiler = match FinishCompiler::new(iface, &mut solver, &mut cont.attempt_budget) {
        Ok(compiler) => compiler,
        Err(err) => {
            state.note_failure(
                "continuation_init_failed",
                format!("finish compiler init failed: {err:?}"),
                1,
            );
            return;
        }
    };
    let mut ok_count = 0usize;
    if cont.suffixes.is_empty() {
        match compiler.compile(0) {
            Ok(_) => ok_count = 1,
            Err(err) => state.note_failure(
                "continuation_compile_failed",
                format!("continuation compile(0) failed: {err:?}"),
                1,
            ),
        }
    } else {
        for suffix in cont.suffixes {
            if !state.charge_work(1) {
                break;
            }
            match compiler.specialize(suffix) {
                Ok(_) => ok_count = ok_count.saturating_add(1),
                Err(err) => state.note_failure(
                    "continuation_specialize_failed",
                    format!("continuation specialize failed: {err:?}"),
                    1,
                ),
            }
        }
    }
    let stats = compiler.solver().stats();
    state.metrics.sat_gates = state
        .metrics
        .sat_gates
        .saturating_add(stats.gates.saturating_sub(before_gates));
    state.metrics.cdcl_ticks = state
        .metrics
        .cdcl_ticks
        .saturating_add(stats.cdcl_ticks.saturating_sub(before_ticks));
    if ok_count > 0 {
        state.milestone("continuation_compiled");
    }
}

fn run_ice_horn_step(
    state: &mut EngineState<'_>,
    reuse_store: bool,
) -> (Disposition, Option<Progress>) {
    let Some(input) = state.ice_horn.take() else {
        return (Disposition::Unsupported, None);
    };
    if !state.charge_work(1) {
        state.note_failure("work_budget_exhausted", "budget exhausted before ICE/Horn pass".into(), 0);
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }

    let mut progress_event = None;
    let mut had_failure = false;

    // 1. Optional Stage 1 conjunctive supporting-invariant closure.
    if let Some(classifier) = input.stage1_classifier {
        let est_cost = (input.store.points().len() as u64).max(1);
        if !state.charge_work(est_cost) {
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        match refine_stage1(input.store, classifier, input.stage1_feature_evals) {
            Ok(Ok(candidate)) => {
                if let RelationMode::ConjunctiveFixed {
                    kept_predicates, ..
                } = candidate.mode
                {
                    let count: usize = kept_predicates.values().map(Vec::len).sum();
                    state.learned_predicates = state.learned_predicates.max(count);
                }
                state.milestone("ice_stage1_candidate");
            }
            Ok(Err(blocker)) => {
                had_failure = true;
                state.note_failure("ice_stage1_blocked", format!("{blocker:?}"), 1);
                state.milestone("ice_stage1_blocked");
            }
            Err(err) => {
                had_failure = true;
                state.note_failure("ice_stage1_error", format!("{err:?}"), 1);
            }
        }
    }

    // 2. Direct observed-cell Horn partition check over initial features.
    let evals: Vec<BitSet> = input
        .initial_features
        .iter()
        .map(|expr| expr.eval_all(input.store.points()))
        .collect();
    let active: Vec<FeatureId> = (0..input.initial_features.len())
        .filter_map(|i| u32::try_from(i).ok().map(FeatureId))
        .collect();
    let rem_work = usize::try_from(state.remaining_work()).unwrap_or(usize::MAX);
    let horn_cfg = super::horn::HornConfig {
        max_work: input.refinement_config.horn.max_work.min(rem_work),
        ..input.refinement_config.horn
    };
    let mut needs_widening = false;
    let mut unresolved_horn_reason: Option<(&'static str, String)> = None;
    match solve_horn_partition(input.store, &active, &evals, horn_cfg) {
        Ok(HornOutcome::Consistent { partition, work }) => {
            state.charge_work(work as u64);
            state.learned_predicates = state.learned_predicates.max(partition.features.len());
            state.milestone("ice_horn_consistent");
        }
        Ok(HornOutcome::Conflict { work, .. }) => {
            had_failure = true;
            needs_widening = true;
            // Charge the failed initial partition permanently even if widening later resolves it.
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            state.metrics.work_units = state.metrics.work_units.saturating_add((work as u64).max(1));
            unresolved_horn_reason = Some((
                "ice_horn_conflict",
                "initial feature partition produced Horn conflict".into(),
            ));
            state.milestone("ice_horn_conflict");
        }
        Ok(HornOutcome::ExcludedConflict { work, .. }) => {
            had_failure = true;
            needs_widening = true;
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            state.metrics.work_units = state.metrics.work_units.saturating_add((work as u64).max(1));
            unresolved_horn_reason = Some((
                "ice_horn_excluded_conflict",
                "initial Horn partition reached excluded destination".into(),
            ));
            state.milestone("ice_horn_conflict");
        }
        Ok(HornOutcome::BudgetExhausted { reason, work }) => {
            state.note_failure(
                "ice_horn_budget_exhausted",
                reason.to_string(),
                (work as u64).max(1),
            );
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        Err(err) => {
            state.note_failure("ice_horn_error", format!("{err:?}"), 1);
            return (Disposition::Refuted, None);
        }
    }

    // 3. Bounded grammar widening when initial features are insufficient.
    if needs_widening || !input.reachable_states.is_empty() {
        let rem = usize::try_from(state.remaining_work()).unwrap_or(usize::MAX);
        if rem > 0 {
            let mut widen_cfg = input.refinement_config;
            widen_cfg.horn.max_work = widen_cfg.horn.max_work.min(rem);
            match refine_with_horn_and_widening(
                input.store,
                input.initial_features,
                input.extra_byte_values,
                input.reachable_states,
                widen_cfg,
            ) {
                Ok(Ok(candidate)) => {
                    if let RelationMode::HornPartition { partition, .. } = candidate.mode {
                        let learned = partition.features.len();
                        state.learned_predicates = state.learned_predicates.max(learned);
                        if learned > active.len() {
                            progress_event = Some(Progress::ResolvedConflict(learned as u64));
                        }
                    }
                    state.milestone("ice_horn_widened_candidate");
                    had_failure = false;
                    unresolved_horn_reason = None;
                }
                Ok(Err(blocker)) => {
                    had_failure = true;
                    unresolved_horn_reason = None;
                    state.note_failure("ice_horn_widening_blocked", format!("{blocker:?}"), 1);
                    state.milestone("ice_horn_widening_blocked");
                }
                Err(err) => {
                    had_failure = true;
                    unresolved_horn_reason = None;
                    state.note_failure("ice_horn_widening_error", format!("{err:?}"), 1);
                }
            }
        }
    }
    if let Some((reason, detail)) = unresolved_horn_reason
        && state.stop_reason.is_none()
    {
        state.stop_reason = Some((reason, detail));
    }

    // 4. Optional structural diagnostic correlation (`FailureSignature` / `rank_features`).
    if let Some(corr) = input.correlation {
        let sig_cost = corr.failures.len() as u64;
        if state.charge_work(sig_cost) {
            let mut extreme_count = 0usize;
            for failure in corr.failures {
                let sig = FailureSignature::of(failure);
                if sig.touches_extreme {
                    extreme_count = extreme_count.saturating_add(1);
                }
                if reuse_store && failure.scope() == state.scope {
                    state.deferred_failures.push(failure.clone());
                }
            }
            let corr_work = corr
                .work_limit
                .min(usize::try_from(state.remaining_work()).unwrap_or(usize::MAX));
            match rank_features(corr.categories, corr.columns, corr_work) {
                Ok(scores) => {
                    if let Some(top) = scores.first() {
                        let _remedy = top.feature.remedy(corr.algebra);
                        state.milestone("diagnostic_correlation_ranked");
                    } else if extreme_count > 0 {
                        state.milestone("diagnostic_signatures_recorded");
                    }
                    state.charge_work(corr.categories.len().saturating_add(corr.columns.len()) as u64);
                }
                Err(err) => {
                    had_failure = true;
                    state.note_failure("correlation_failed", format!("{err:?}"), 1);
                }
            }
        }
    }

    let disposition = if had_failure {
        Disposition::Refuted
    } else {
        Disposition::Finished
    };
    (disposition, progress_event)
}

fn run_stream_obligation_step(state: &mut EngineState<'_>) -> (Disposition, Option<Progress>) {
    let Some(obl) = state.stream_obligation.take() else {
        return (Disposition::Unsupported, None);
    };
    if !state.charge_work(1) {
        state.note_failure("work_budget_exhausted", "budget exhausted before stream check".into(), 0);
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    let (verdict, stats) =
        compare_stream(obl.scalar, obl.wide, obl.contract, obl.schedule, obl.limits);
    state.metrics.sat_gates = state.metrics.sat_gates.saturating_add(stats.gates);
    let check_work = stats
        .whole_reads
        .saturating_add(stats.affine_checks)
        .saturating_add(stats.affine_reads)
        .max(1);
    state.metrics.work_units = state.metrics.work_units.saturating_add(check_work);

    match verdict {
        Verdict::Equivalent(_) => {
            state.proved_summary = Some(format!(
                "compare_stream proved live equivalence (gates={}, whole_reads={}, affine_checks={})",
                stats.gates, stats.whole_reads, stats.affine_checks
            ));
            state.milestone("stream_proved_live");
            (Disposition::Finished, Some(Progress::ClosedObligation(1)))
        }
        Verdict::Divergent(div) => {
            state.note_failure("stream_divergent", format!("{div:?}"), 0);
            state.milestone("stream_divergent");
            (Disposition::Refuted, None)
        }
        Verdict::Unknown { kind, reason } => {
            state.note_failure(kind, reason, 0);
            state.milestone("stream_unknown");
            (Disposition::Unsupported, None)
        }
    }
}

fn build_scheduler_profile(
    config: &BlindEngineConfig,
    max_store_bytes: u64,
    existing_bytes: u64,
) -> (Work, BatchProfile) {
    let work_cap = config.max_work_units.max(1);
    let query_cap = config.max_queries as u64;
    let byte_cap = max_store_bytes.max(existing_bytes).max(1024);
    let limit = Work::all(work_cap)
        .with(Resource::ConcreteSteps, config.max_work_units)
        .with(Resource::CheckerWork, config.max_work_units)
        .with(Resource::MembershipQueries, query_cap)
        .with(Resource::RetainedStateBytes, byte_cap);

    let (explore_every, reserves) = if config.adaptive_scheduler {
        // Reserve 1/8 per pool (sum <= 1/2) so replay and certification keep
        // protected floors while leaving headroom for active search pools.
        let step_floor = config.max_work_units / 8;
        let query_floor = query_cap / 8;
        let floor = Work::ZERO
            .with(Resource::ConcreteSteps, step_floor)
            .with(Resource::CheckerWork, step_floor)
            .with(Resource::MembershipQueries, query_floor);
        (4, [floor; 4])
    } else {
        // Fixed deterministic round-robin with no adaptive utility ranking.
        (1, [Work::ZERO; 4])
    };

    let quantum = Work::all(work_cap)
        .with(Resource::ConcreteSteps, config.max_work_units.max(1))
        .with(Resource::CheckerWork, config.max_work_units.max(1))
        .with(Resource::MembershipQueries, query_cap.max(1))
        .with(Resource::RetainedStateBytes, byte_cap);

    let profile = BatchProfile {
        batch_size: 1,
        worker_stack_bytes: None,
        max_epochs: 1024,
        max_items: 1024,
        max_dependencies: 8,
        quantum,
        explore_every,
        reserves,
    };
    (limit, profile)
}

fn stage_pool(stage: Stage) -> Pool {
    match stage {
        Stage::RefineInvariant | Stage::CompileContinuation | Stage::CheckObligation(_) => {
            Pool::Closure
        }
        Stage::ReplayCounterexample => Pool::Replay,
        Stage::ProduceCertificate | Stage::CheckCertificate => Pool::Certification,
        Stage::RecoverTransition
        | Stage::SelectCoordinates
        | Stage::GenerateProbes
        | Stage::ExecuteProbes
        | Stage::FitCandidate => Pool::Falsification,
    }
}

fn unit_allowance(config: &BlindEngineConfig, limit: Work, pool: Pool) -> Work {
    // Keep allowance strictly within the pool's available budget under reserves.
    let step_cap = if config.adaptive_scheduler {
        config
            .max_work_units
            .saturating_sub(3 * (config.max_work_units / 8))
    } else {
        config.max_work_units
    };
    let query_cap = if config.adaptive_scheduler {
        (config.max_queries as u64).saturating_sub(3 * ((config.max_queries as u64) / 8))
    } else {
        config.max_queries as u64
    };
    let allowance = Work::ZERO
        .with(Resource::ConcreteSteps, step_cap.max(1).min(limit.get(Resource::ConcreteSteps)))
        .with(Resource::CheckerWork, step_cap.max(1).min(limit.get(Resource::CheckerWork)))
        .with(Resource::MembershipQueries, query_cap.min(limit.get(Resource::MembershipQueries)));
    let _ = pool;
    allowance
}

#[derive(Clone, Copy)]
enum TaskKind {
    ResidualSettled {
        steps: u64,
        queries: u64,
        disposition: Disposition,
        progress: Option<Progress>,
    },
    IceHorn,
    StreamObligation,
    Probe {
        cost: u64,
        failed: bool,
        progress: Option<Progress>,
    },
}

fn run_single_isolated_unit(
    config: &BlindEngineConfig,
    scope: ExperimentScope,
    epochs: Epochs,
    unit: WorkUnit,
    kind: TaskKind,
    state: &mut EngineState<'_>,
) {
    let Ok(mut scratch) =
        EvidenceStore::new(scope, epochs, DEFAULT_BUS_MAX_RECORDS, DEFAULT_BUS_MAX_BYTES)
    else {
        state.note_failure("evidence_store_error", "failed to allocate scratch store".into(), 1);
        return;
    };
    let (limit, profile) = build_scheduler_profile(config, DEFAULT_BUS_MAX_BYTES as u64, 0);
    let Ok(mut scheduler) = Scheduler::new(limit, profile) else {
        state.note_failure("scheduler_init_error", "failed to initialize scheduler".into(), 1);
        return;
    };
    if let Err(err) = scheduler.enqueue(unit) {
        state.note_failure("scheduler_enqueue_error", format!("{err:?}"), 1);
        return;
    }
    let state_cell = std::sync::Mutex::new(state);
    let report = scheduler.run(&mut scratch, 1, |u, _view| {
        let Ok(mut guard) = state_cell.lock() else {
            return WorkResult {
                spent: Work::ZERO,
                disposition: Disposition::Unsupported,
                progress: None,
                evidence: None,
                continuation: None,
            };
        };
        let before_work = guard.metrics.work_units;
        let before_queries = guard.metrics.membership_queries;
        let (disposition, progress, spent_override) = match kind {
            TaskKind::ResidualSettled {
                steps,
                queries,
                disposition,
                progress,
            } => (disposition, progress, Some((steps, queries))),
            TaskKind::IceHorn => {
                let (d, p) = run_ice_horn_step(*guard, false);
                (d, p, None)
            }
            TaskKind::StreamObligation => {
                let (d, p) = run_stream_obligation_step(*guard);
                (d, p, None)
            }
            TaskKind::Probe { cost, failed, progress } => {
                let disp = if !guard.charge_work(cost) {
                    Disposition::Exhausted(Resource::ConcreteSteps)
                } else if failed {
                    guard.note_failure("probe_failed", "scheduled probe failed".into(), 0);
                    Disposition::Refuted
                } else {
                    Disposition::Finished
                };
                (disp, progress, None)
            }
        };
        let (dw, dq) = spent_override.unwrap_or_else(|| {
            (
                guard.metrics.work_units.saturating_sub(before_work),
                guard.metrics.membership_queries.saturating_sub(before_queries) as u64,
            )
        });
        let spent = Work::ZERO
            .with(Resource::ConcreteSteps, dw.min(u.allowance.get(Resource::ConcreteSteps)))
            .with(Resource::MembershipQueries, dq.min(u.allowance.get(Resource::MembershipQueries)));
        WorkResult {
            spent,
            disposition,
            progress,
            evidence: None,
            continuation: None,
        }
    });
    if let Ok(mut guard) = state_cell.lock() {
        guard.scheduler_batches = guard.scheduler_batches.saturating_add(report.epochs.len());
        if let Stop::Exhausted { limit, .. } = report.stop
            && guard.stop_reason.is_none()
        {
            guard.note_failure("scheduler_exhausted", format!("{limit:?}"), 0);
        }
    }
    // `scratch` is dropped here: zero cross-engine evidence reuse in `S0Private`.
}

/// Runs the requested composable discovery engines under strict budgets.
///
/// Guarantees:
/// - Zero panics on empty or zero-budget inputs.
/// - `S0Private` never reads or writes `ctx.shared_bus` and isolates each engine
///   in a fresh disposable `EvidenceStore`.
/// - `S2Scoped` checks `(image_hash, domain, epoch)` and `ExperimentScope`,
///   invalidating stale entries before reuse.
/// - Failed attempts, rejected candidates, and exhausted retries are charged to
///   `metrics.work_units` and `metrics.failed_attempts`.
/// - `BlindEngineStatus::ProvedLive` is returned strictly when a real checked
///   live obligation (`stream_obligation`) succeeds with `Verdict::Equivalent`.
pub fn run_advanced_engines(
    config: &BlindEngineConfig,
    ctx: BlindEngineContext<'_>,
) -> BlindEngineReport {
    let start = Instant::now();
    let mut metrics = BlindEngineMetrics::default();
    let mut milestones = Vec::new();

    if ctx.scope.domain != ctx.key.domain {
        metrics.failed_attempts = 1;
        return BlindEngineReport {
            status: BlindEngineStatus::Incomplete {
                reason: "scope_domain_mismatch",
                detail: format!(
                    "experiment scope domain {} != evidence key domain {}",
                    ctx.scope.domain, ctx.key.domain
                ),
            },
            metrics,
            milestones,
            discovered_suffixes: 0,
            learned_predicates: 0,
            scheduler_batches: 0,
        };
    }

    if config.max_work_units == 0 || config.max_wall_ms == 0 {
        metrics.failed_attempts = 1;
        return BlindEngineReport {
            status: BlindEngineStatus::Incomplete {
                reason: if config.max_work_units == 0 {
                    "zero_work_budget"
                } else {
                    "zero_wall_budget"
                },
                detail: "non-positive execution budget".into(),
            },
            metrics,
            milestones,
            discovered_suffixes: 0,
            learned_predicates: 0,
            scheduler_batches: 0,
        };
    }

    let epochs = ctx.key.epochs(None);
    let mut local_store: Option<EvidenceStore> = None;
    let mut shared_bus = match config.sharing {
        SharingMode::S0Private | SharingMode::S1Default => None,
        SharingMode::S2Scoped => ctx.shared_bus,
    };
    if let Some(bus) = shared_bus.as_deref_mut() {
        let dropped = bus.sync(ctx.key, ctx.scope);
        metrics.evidence_invalidations = metrics.evidence_invalidations.saturating_add(dropped);
        if dropped > 0 {
            milestones.push(("evidence_invalidated", 0));
        }
    } else if matches!(config.sharing, SharingMode::S1Default | SharingMode::S2Scoped) {
        match EvidenceStore::new(
            ctx.scope,
            epochs,
            DEFAULT_BUS_MAX_RECORDS,
            DEFAULT_BUS_MAX_BYTES,
        ) {
            Ok(store) => local_store = Some(store),
            Err(err) => {
                metrics.failed_attempts = 1;
                return BlindEngineReport {
                    status: BlindEngineStatus::Incomplete {
                        reason: "evidence_store_error",
                        detail: format!("{err:?}"),
                    },
                    metrics,
                    milestones,
                    discovered_suffixes: 0,
                    learned_predicates: 0,
                    scheduler_batches: 0,
                };
            }
        }
    }

    let residual_input = ctx.residual;
    let mut state = EngineState {
        start,
        config,
        scope: ctx.scope,
        epochs,
        metrics,
        milestones,
        discovered_suffixes: 0,
        learned_predicates: 0,
        scheduler_batches: 0,
        stop_reason: None,
        proved_summary: None,
        deferred_memberships: Vec::new(),
        deferred_failures: Vec::new(),
        ice_horn: ctx.ice_horn,
        stream_obligation: ctx.stream_obligation,
    };

    let mut tasks: Vec<(WorkUnit, TaskKind)> = Vec::new();
    let mut next_id = 0u64;
    let existing_bytes = shared_bus
        .as_deref()
        .map_or(0, |b| b.store().retained_bytes() as u64);
    let (limit, profile) =
        build_scheduler_profile(config, DEFAULT_BUS_MAX_BYTES as u64, existing_bytes);
    let probe_count = ctx.scheduled_probes.len();
    let total_tasks = usize::from(config.residual_lstar && residual_input.is_some())
        + usize::from(config.ice_horn && state.ice_horn.is_some())
        + usize::from(state.stream_obligation.is_some())
        + probe_count;

    let mut push_task = |family: FamilyId,
                         candidate: u64,
                         stage: Stage,
                         complexity: u32,
                         kind: TaskKind| {
        let pool = stage_pool(stage);
        let base_allowance = unit_allowance(config, limit, pool);
        let allowance = match kind {
            TaskKind::ResidualSettled { steps, queries, .. } => Work::ZERO
                .with(
                    Resource::ConcreteSteps,
                    steps.min(base_allowance.get(Resource::ConcreteSteps)),
                )
                .with(
                    Resource::MembershipQueries,
                    queries.min(base_allowance.get(Resource::MembershipQueries)),
                ),
            TaskKind::Probe { cost, .. } => Work::ZERO.with(
                Resource::ConcreteSteps,
                cost.min(base_allowance.get(Resource::ConcreteSteps)),
            ),
            TaskKind::IceHorn | TaskKind::StreamObligation => {
                let div = total_tasks.max(1) as u64;
                Work::ZERO
                    .with(
                        Resource::ConcreteSteps,
                        (base_allowance.get(Resource::ConcreteSteps) / div).max(1),
                    )
                    .with(
                        Resource::CheckerWork,
                        (base_allowance.get(Resource::CheckerWork) / div).max(1),
                    )
                    .with(
                        Resource::MembershipQueries,
                        base_allowance.get(Resource::MembershipQueries) / div,
                    )
            }
        };
        let unit = WorkUnit {
            id: WorkId(next_id),
            attempt: AttemptKey {
                transition: next_id,
                candidate: CandidateKey(candidate),
                context: super::ice::ContextKey(ctx.key.domain),
                strategy: u64::from(config.adaptive_scheduler),
                budget_class: u32::from(config.residual_lstar)
                    | (u32::from(config.ice_horn) << 1),
            },
            family,
            stage,
            dependencies: Box::new([]),
            allowance,
            complexity,
        };
        next_id = next_id.saturating_add(1);
        tasks.push((unit, kind));
    };

    if config.residual_lstar
        && let Some(input) = residual_input
    {
        let before_work = state.metrics.work_units;
        let before_queries = state.metrics.membership_queries;
        let (disposition, progress) = if matches!(config.sharing, SharingMode::S0Private) {
            if let Ok(scratch) =
                EvidenceStore::new(ctx.scope, epochs, DEFAULT_BUS_MAX_RECORDS, DEFAULT_BUS_MAX_BYTES)
            {
                run_residual_step(&mut state, input, scratch.view(), false)
            } else {
                state.note_failure(
                    "evidence_store_error",
                    "failed to allocate scratch store".into(),
                    1,
                );
                (Disposition::Unsupported, None)
            }
        } else {
            let view_opt = shared_bus
                .as_deref()
                .map(|b| b.store().view())
                .or_else(|| local_store.as_ref().map(EvidenceStore::view));
            if let Some(view) = view_opt {
                run_residual_step(&mut state, input, view, true)
            } else {
                state.note_failure(
                    "evidence_store_error",
                    "missing task-scoped evidence store".into(),
                    1,
                );
                (Disposition::Unsupported, None)
            }
        };
        let steps = state.metrics.work_units.saturating_sub(before_work);
        let queries = state.metrics.membership_queries.saturating_sub(before_queries) as u64;
        push_task(
            FAMILY_RESIDUAL,
            1,
            Stage::GenerateProbes,
            1,
            TaskKind::ResidualSettled {
                steps,
                queries,
                disposition,
                progress,
            },
        );
    }
    if config.ice_horn && state.ice_horn.is_some() {
        push_task(
            FAMILY_ICE_HORN,
            2,
            Stage::RefineInvariant,
            1,
            TaskKind::IceHorn,
        );
    }
    for (idx, probe) in ctx.scheduled_probes.into_iter().enumerate() {
        let fam = if probe.family.0 < FAMILY_PROBE_BASE {
            FamilyId(FAMILY_PROBE_BASE.saturating_add(probe.family.0))
        } else {
            probe.family
        };
        push_task(
            fam,
            probe.candidate.0.saturating_add(idx as u64 + 100),
            probe.stage,
            probe.complexity,
            TaskKind::Probe {
                cost: probe.cost,
                failed: probe.failed,
                progress: probe.progress,
            },
        );
    }
    if state.stream_obligation.is_some() {
        push_task(
            FAMILY_VERIFICATION,
            3,
            Stage::CheckObligation(1),
            1,
            TaskKind::StreamObligation,
        );
    }

    if matches!(config.sharing, SharingMode::S0Private) {
        for (unit, kind) in tasks {
            run_single_isolated_unit(config, ctx.scope, epochs, unit, kind, &mut state);
        }
    } else {
        let store_opt = if let Some(bus) = shared_bus {
            Some(bus.store_mut())
        } else {
            local_store.as_mut()
        };
        if let Some(store) = store_opt {
            match Scheduler::new(limit, profile) {
                Ok(mut scheduler) => {
                    let mut kinds: BTreeMap<WorkId, TaskKind> = BTreeMap::new();
                    for (unit, kind) in tasks {
                        let id = unit.id;
                        match scheduler.enqueue(unit) {
                            Ok(true) => {
                                kinds.insert(id, kind);
                            }
                            Ok(false) => {
                                state.note_failure(
                                    "duplicate_work_unit",
                                    "scheduler rejected duplicate attempt".into(),
                                    1,
                                );
                            }
                            Err(err) => {
                                state.note_failure(
                                    "scheduler_enqueue_error",
                                    format!("{err:?}"),
                                    1,
                                );
                            }
                        }
                    }
                    let state_cell = std::sync::Mutex::new(&mut state);
                    let report = scheduler.run(store, 1, |unit, _view| {
                        let Ok(mut guard) = state_cell.lock() else {
                            return WorkResult {
                                spent: Work::ZERO,
                                disposition: Disposition::Unsupported,
                                progress: None,
                                evidence: None,
                                continuation: None,
                            };
                        };
                        let Some(&kind) = kinds.get(&unit.id) else {
                            return WorkResult::finished(Work::ZERO);
                        };
                        let before_work = guard.metrics.work_units;
                        let before_queries = guard.metrics.membership_queries;
                        let (disposition, progress, spent_override) = match kind {
                            TaskKind::ResidualSettled {
                                steps,
                                queries,
                                disposition,
                                progress,
                            } => (disposition, progress, Some((steps, queries))),
                            TaskKind::IceHorn => {
                                let (d, p) = run_ice_horn_step(*guard, true);
                                (d, p, None)
                            }
                            TaskKind::StreamObligation => {
                                let (d, p) = run_stream_obligation_step(*guard);
                                (d, p, None)
                            }
                            TaskKind::Probe { cost, failed, progress } => {
                                let disp = if !guard.charge_work(cost) {
                                    Disposition::Exhausted(Resource::ConcreteSteps)
                                } else if failed {
                                    guard.note_failure(
                                        "probe_failed",
                                        "scheduled probe failed".into(),
                                        0,
                                    );
                                    Disposition::Refuted
                                } else {
                                    Disposition::Finished
                                };
                                (disp, progress, None)
                            }
                        };
                        let (dw, dq) = spent_override.unwrap_or_else(|| {
                            (
                                guard.metrics.work_units.saturating_sub(before_work),
                                guard
                                    .metrics
                                    .membership_queries
                                    .saturating_sub(before_queries) as u64,
                            )
                        });
                        let spent = Work::ZERO
                            .with(
                                Resource::ConcreteSteps,
                                dw.min(unit.allowance.get(Resource::ConcreteSteps)),
                            )
                            .with(
                                Resource::MembershipQueries,
                                dq.min(unit.allowance.get(Resource::MembershipQueries)),
                            );
                        WorkResult {
                            spent,
                            disposition,
                            progress,
                            evidence: None,
                            continuation: None,
                        }
                    });
                    if let Ok(mut guard) = state_cell.lock() {
                        guard.scheduler_batches =
                            guard.scheduler_batches.saturating_add(report.epochs.len());
                        if let Stop::Exhausted { limit, .. } = report.stop
                            && guard.stop_reason.is_none()
                        {
                            guard.note_failure("scheduler_exhausted", format!("{limit:?}"), 0);
                        }
                    }
                    let memberships = std::mem::take(&mut state.deferred_memberships);
                    let failures = std::mem::take(&mut state.deferred_failures);
                    flush_deferred_evidence(store, state.epochs.suffix, memberships, failures);
                }
                Err(err) => {
                    state.note_failure("scheduler_init_error", format!("{err:?}"), 1);
                }
            }
        }
    }

    let status = if let Some(summary) = state.proved_summary {
        BlindEngineStatus::ProvedLive { summary }
    } else if let Some((reason, detail)) = state.stop_reason {
        BlindEngineStatus::Incomplete { reason, detail }
    } else if config.residual_lstar || config.ice_horn {
        BlindEngineStatus::Incomplete {
            reason: "unverified_candidate",
            detail: "discovery engines produced no checked live equivalence proof".into(),
        }
    } else {
        BlindEngineStatus::Incomplete {
            reason: "no_live_obligation",
            detail: "no checked live equivalence obligation was provided".into(),
        }
    };

    BlindEngineReport {
        status,
        metrics: state.metrics,
        milestones: state.milestones,
        discovered_suffixes: state.discovered_suffixes,
        learned_predicates: state.learned_predicates,
        scheduler_batches: state.scheduler_batches,
    }
}

/// Runs a pure multi-family batch through `discovery::scheduler::Scheduler`
/// and returns the ordered dispatch trace (`Vec<FamilyId>`) plus ledger usage.
///
/// Used to exercise and verify the 1/4 exploration reserve and protected pool
/// floors in adaptive mode versus fixed round-robin scheduling.
pub fn run_scheduler_probes(
    config: &BlindEngineConfig,
    key: EvidenceKey,
    scope: ExperimentScope,
    probes: &[ScheduledProbe],
) -> (Vec<FamilyId>, usize, BlindEngineMetrics, Stop) {
    let mut metrics = BlindEngineMetrics::default();
    if probes.is_empty() || config.max_work_units == 0 {
        if config.max_work_units == 0 {
            metrics.failed_attempts = 1;
        }
        return (Vec::new(), 0, metrics, Stop::Drained);
    }
    let Ok(mut store) = EvidenceStore::new(
        scope,
        key.epochs(None),
        DEFAULT_BUS_MAX_RECORDS,
        DEFAULT_BUS_MAX_BYTES,
    ) else {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Error(super::scheduler::ScheduleError::InvalidProfile),
        );
    };
    let (limit, profile) = build_scheduler_profile(config, DEFAULT_BUS_MAX_BYTES as u64, 0);
    let Ok(mut scheduler) = Scheduler::new(limit, profile) else {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Error(super::scheduler::ScheduleError::InvalidProfile),
        );
    };
    let mut meta: BTreeMap<WorkId, ScheduledProbe> = BTreeMap::new();
    for (idx, &probe) in probes.iter().enumerate() {
        let id = WorkId(idx as u64);
        let pool = stage_pool(probe.stage);
        let max_pool = unit_allowance(config, limit, pool);
        let allowance = Work::ZERO.with(
            Resource::ConcreteSteps,
            probe.cost.min(max_pool.get(Resource::ConcreteSteps)),
        );
        let unit = WorkUnit {
            id,
            attempt: AttemptKey {
                transition: idx as u64,
                candidate: probe.candidate,
                context: super::ice::ContextKey(key.domain),
                strategy: u64::from(config.adaptive_scheduler),
                budget_class: 0,
            },
            family: probe.family,
            stage: probe.stage,
            dependencies: Box::new([]),
            allowance,
            complexity: probe.complexity,
        };
        if let Ok(true) = scheduler.enqueue(unit) {
            meta.insert(id, probe);
        }
    }
    let dispatch = std::sync::Mutex::new((Vec::new(), metrics));
    let report = scheduler.run(&mut store, 1, |unit, _| {
        let Some(&probe) = meta.get(&unit.id) else {
            return WorkResult::finished(Work::ZERO);
        };
        let (disp, spent_steps) = if let Ok(mut guard) = dispatch.lock() {
            guard.0.push(probe.family);
            guard.1.work_units = guard.1.work_units.saturating_add(probe.cost);
            if probe.failed {
                guard.1.failed_attempts = guard.1.failed_attempts.saturating_add(1);
            }
            let capped = probe.cost.min(unit.allowance.get(Resource::ConcreteSteps));
            let d = if probe.cost > unit.allowance.get(Resource::ConcreteSteps) {
                Disposition::Exhausted(Resource::ConcreteSteps)
            } else if probe.failed {
                Disposition::Refuted
            } else {
                Disposition::Finished
            };
            (d, capped)
        } else {
            (Disposition::Unsupported, 0)
        };
        WorkResult {
            spent: Work::ZERO.with(Resource::ConcreteSteps, spent_steps),
            disposition: disp,
            progress: probe.progress,
            evidence: None,
            continuation: None,
        }
    });
    let (order, final_metrics) = dispatch.into_inner().unwrap_or_default();
    (order, report.epochs.len(), final_metrics, report.stop)
}
