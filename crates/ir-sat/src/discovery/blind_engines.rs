//! Composable discovery engine orchestration (`+R`, `+I`, `+Adaptive`, `S0/S1/S2`).
//!
//! Engines remain strictly untrusted proposal generators: an unchecked
//! observation table, candidate relation, or diagnostic ranking never yields
//! [`BlindEngineStatus::ProvedLive`]. Only a genuine checked equivalence
//! obligation (for example `compare_stream` returning an unconditional
//! `Verdict::Equivalent`) can produce `ProvedLive`; conditional equivalences
//! are reported explicitly as [`BlindEngineStatus::ProvedLiveConditional`].

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::Instant;

use ir_core::ast::Function;
use ir_core::provenance::Address;
use sat_smt::Solver;

use crate::compare::{Contract, DisjointIoDomain, Proof, StreamSchedule, Verdict, compare_stream};
use crate::equiv::RamLimits;
use crate::proof::{AttemptBudget, Peaks, Work as ProofWork};
use crate::receipt::Program;

use super::continuation::{ContinuationInterface, ContinuationMemory, FinishError};
use super::correlation::{CorrelationError, FailureSignature, FeatureColumn, rank_features};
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
    DiscoveryBlocker, RefinementConfig, RelationMode, refine_stage1_measured,
    refine_with_horn_and_widening_measured,
};
use super::scheduler::{
    AttemptKey, BatchProfile, Disposition, FamilyId, Limit, Pool, Progress, Resource,
    ScheduleError, Scheduler, Stage, Stop, Work, WorkId, WorkResult, WorkUnit,
};
use super::suffix::FinishCompiler;
use super::vocabulary::PredicateExpr;

const DEFAULT_BUS_MAX_RECORDS: usize = 8192;
const DEFAULT_BUS_MAX_BYTES: usize = 4 * 1024 * 1024;
const FAMILY_RESIDUAL: FamilyId = FamilyId(0);
const FAMILY_ICE_HORN: FamilyId = FamilyId(1);
const FAMILY_VERIFICATION: FamilyId = FamilyId(2);
/// High bit partitioning caller probe families from internal engine families (`0..3`).
const PROBE_FAMILY_TAG: u32 = 1 << 31;

/// Cross-engine / cross-task evidence sharing policy.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SharingMode {
    /// Fresh isolated per-engine scratch view; zero cross-engine reuse.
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
    /// A real checked proof obligation succeeded unconditionally live in this run.
    ProvedLive { summary: String },
    /// A real checked proof obligation succeeded live under an explicit premise.
    ProvedLiveConditional { summary: String, premise: String },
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

    pub(crate) fn store_mut(&mut self) -> &mut EvidenceStore {
        &mut self.store
    }

    fn store_matches_metadata(&self) -> bool {
        self.key.domain == self.scope.domain && self.store.view().scope() == self.scope
    }

    /// Synchronizes this bus with `(key, scope)`, invalidating stale records.
    ///
    /// - Rejects `scope.domain != key.domain` with `Err(EvidenceError::WrongScope)`.
    /// - Propagates any `EvidenceStore::new` allocation/ID failure instead of
    ///   silently retaining stale records.
    /// - Detects any mismatch between wrapper metadata and underlying store scope
    ///   (or any change to `image_hash`, `domain`, `scope`, or `epoch` regression)
    ///   and replaces the store so zero records can cross tasks, images, or domains.
    /// - A strictly increasing `epoch` with unchanged `(image_hash, domain, scope)`
    ///   advances epochs via `EvidenceStore::advance`, transitively dropping
    ///   epoch-bound signatures, projections, classifications, and exclusions.
    pub fn sync(
        &mut self,
        key: EvidenceKey,
        scope: ExperimentScope,
    ) -> Result<usize, EvidenceError> {
        if scope.domain != key.domain {
            return Err(EvidenceError::WrongScope);
        }
        if !self.store_matches_metadata()
            || self.key.image_hash != key.image_hash
            || self.key.domain != key.domain
            || self.scope != scope
            || key.epoch < self.key.epoch
        {
            let dropped = self.store.view().len();
            let target_epochs = key.epochs(None);
            let fresh =
                EvidenceStore::new(scope, target_epochs, self.max_records, self.max_bytes)?;
            self.store = fresh;
            self.key = key;
            self.scope = scope;
            self.epochs = target_epochs;
            return Ok(dropped);
        }
        if key.epoch > self.key.epoch {
            let target_epochs = key.epochs(self.epochs.dfa);
            match self.store.advance(target_epochs) {
                Ok(stale) => {
                    self.key = key;
                    self.epochs = target_epochs;
                    return Ok(stale.len());
                }
                Err(_) => {
                    let dropped = self.store.view().len();
                    let fresh_epochs = key.epochs(None);
                    let fresh =
                        EvidenceStore::new(scope, fresh_epochs, self.max_records, self.max_bytes)?;
                    self.store = fresh;
                    self.key = key;
                    self.scope = scope;
                    self.epochs = fresh_epochs;
                    return Ok(dropped);
                }
            }
        }
        Ok(0)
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
    pub attempt_budget: &'a mut AttemptBudget,
    pub suffixes: &'a [Vec<u8>],
}

/// Inputs for the residual language discovery engine (`+R`).
pub struct ResidualInput<'a> {
    pub oracle: &'a mut (dyn FnMut(&[u8]) -> MembershipOutcome + Send),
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

struct EngineState<'c, 'a> {
    start: Instant,
    config: &'c BlindEngineConfig,
    scope: ExperimentScope,
    epochs: Epochs,
    metrics: BlindEngineMetrics,
    milestones: Vec<(&'static str, u64)>,
    discovered_suffixes: usize,
    learned_predicates: usize,
    scheduler_batches: usize,
    stop_reason: Option<(&'static str, String)>,
    proved_summary: Option<String>,
    proved_conditional: Option<(String, String)>,
    deferred_memberships: Vec<(Box<[u8]>, bool)>,
    deferred_failures: Vec<LawFailure>,
    residual: Option<ResidualInput<'a>>,
    ice_horn: Option<IceHornInput<'a>>,
    stream_obligation: Option<StreamObligation<'a>>,
}

impl EngineState<'_, '_> {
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

    fn remaining_work(&self) -> u64 {
        self.config
            .max_work_units
            .saturating_sub(self.metrics.work_units)
    }

    fn remaining_queries(&self) -> usize {
        self.config
            .max_queries
            .saturating_sub(self.metrics.membership_queries)
    }

    /// Charges up to `remaining_work()` so exhaustion failures never push
    /// `work_units` past `max_work_units`, while always counting the failure.
    fn note_failure(&mut self, reason: &'static str, detail: String, cost: u64) {
        self.metrics.failed_attempts = self.metrics.failed_attempts.saturating_add(1);
        let charge = cost.min(self.remaining_work());
        self.metrics.work_units = self.metrics.work_units.saturating_add(charge);
        if self.stop_reason.is_none() {
            self.stop_reason = Some((reason, detail));
        }
    }

    fn charge_work_within(&mut self, units: u64, unit_rem: &mut u64) -> bool {
        if self.wall_exceeded() {
            if self.stop_reason.is_none() {
                self.stop_reason = Some((
                    "wall_budget_exhausted",
                    format!("elapsed time reached {} ms", self.config.max_wall_ms),
                ));
            }
            return false;
        }
        self.settle_work_within(units, unit_rem)
    }

    /// Post-execution settlement: always records completed work up to remaining
    /// budget even when `wall_exceeded()` is already true, then returns `false`
    /// if either the work budget or wall deadline expired.
    fn settle_work_within(&mut self, units: u64, unit_rem: &mut u64) -> bool {
        let max_allowed = (*unit_rem).min(self.remaining_work());
        let charge = units.min(max_allowed);
        *unit_rem = unit_rem.saturating_sub(charge);
        self.metrics.work_units = self.metrics.work_units.saturating_add(charge);
        if units > max_allowed {
            if self.stop_reason.is_none() {
                self.stop_reason = Some((
                    "work_budget_exhausted",
                    format!(
                        "work units {} reached limit {}",
                        self.metrics.work_units, self.config.max_work_units
                    ),
                ));
            }
            return false;
        }
        if self.wall_exceeded() {
            if self.stop_reason.is_none() {
                self.stop_reason = Some((
                    "wall_budget_exhausted",
                    format!("elapsed time reached {} ms", self.config.max_wall_ms),
                ));
            }
            return false;
        }
        true
    }
}

fn load_cached_memberships(
    state: &mut EngineState<'_, '_>,
    view: EvidenceView<'_>,
    suffix_epoch: u64,
    unit_rem: &mut u64,
) -> (BTreeMap<Box<[u8]>, bool>, bool) {
    let mut cached = BTreeMap::new();
    for (_, ev) in view.records() {
        if !state.charge_work_within(1, unit_rem) {
            return (cached, false);
        }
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
    (cached, true)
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

fn map_probe_family(family: FamilyId) -> Option<FamilyId> {
    (family.0 < PROBE_FAMILY_TAG).then_some(FamilyId(family.0 | PROBE_FAMILY_TAG))
}

fn admissible_probe_total(
    probes: &[ScheduledProbe],
    pool_cap_base: u64,
    global_cap: u64,
) -> u64 {
    let mut probe_total = 0u64;
    for probe in probes {
        if map_probe_family(probe.family).is_none() {
            continue;
        }
        if probe.cost <= pool_cap_base
            && probe.cost <= global_cap
            && let Some(next) = probe_total.checked_add(probe.cost)
            && next <= pool_cap_base
        {
            probe_total = next;
        }
    }
    probe_total
}

fn proof_work_units(w: ProofWork) -> u64 {
    // Sum independent counters; omit `gf2_packed_work` (subset of `linear_work`).
    w.ir_steps
        .saturating_add(w.cfg_edges)
        .saturating_add(w.merge_cells)
        .saturating_add(w.expression_nodes)
        .saturating_add(w.normalized_bits)
        .saturating_add(w.packed_words)
        .saturating_add(w.algebra_work)
        .saturating_add(w.sat_gates)
        .saturating_add(w.cdcl_ticks)
        .saturating_add(w.exhaustive_points)
        .saturating_add(w.linear_work)
        .saturating_add(w.experiments)
        .saturating_add(w.replay_steps)
        .saturating_add(w.certificate_bytes)
        .saturating_add(w.checker_work)
}

struct OracleMeter {
    start: Instant,
    max_wall_ms: u64,
    max_work_units: u64,
    max_queries: usize,
    unit_query_allowance: usize,
    unit_rem: u64,
    work_units: u64,
    queries: usize,
    local_queries: usize,
    hits: usize,
    budget_stop: Option<&'static str>,
    max_word_len: usize,
    max_word_bytes: usize,
    word_bytes_used: usize,
    seeded_map: BTreeMap<Box<[u8]>, bool>,
    local_memo: BTreeMap<Box<[u8]>, bool>,
    new_memberships: Vec<(Box<[u8]>, bool)>,
    reuse_store: bool,
}

impl OracleMeter {
    fn check_word_len(&mut self, word: &[u8]) -> bool {
        if word.len() > self.max_word_len {
            self.budget_stop.get_or_insert("residual_budget_exceeded");
            return false;
        }
        true
    }

    fn check_retention_bytes(&mut self, word: &[u8]) -> bool {
        match self.word_bytes_used.checked_add(word.len()) {
            Some(next) if next <= self.max_word_bytes => true,
            _ => {
                self.budget_stop.get_or_insert("residual_budget_exceeded");
                false
            }
        }
    }

    fn wall_exceeded(&self) -> bool {
        self.start.elapsed().as_millis() >= u128::from(self.max_wall_ms)
    }

    fn work_exhausted(&self) -> bool {
        self.work_units >= self.max_work_units || self.unit_rem == 0
    }

    fn charge_empty_cex(&mut self) {
        self.work_units = self.work_units.saturating_add(1);
        self.unit_rem = self.unit_rem.saturating_sub(1);
    }

    fn query(
        &mut self,
        word: &[u8],
        oracle: &mut (dyn FnMut(&[u8]) -> MembershipOutcome + Send),
    ) -> MembershipOutcome {
        if self.work_exhausted() {
            self.budget_stop.get_or_insert("work_budget_exhausted");
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        if self.wall_exceeded() {
            self.budget_stop.get_or_insert("wall_budget_exhausted");
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        self.work_units = self.work_units.saturating_add(1);
        self.unit_rem = self.unit_rem.saturating_sub(1);
        if let Some(&accepted) = self.seeded_map.get(word) {
            self.hits = self.hits.saturating_add(1);
            return if accepted {
                MembershipOutcome::Accepted
            } else {
                MembershipOutcome::Rejected
            };
        }
        if !self.check_word_len(word) {
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        if let Some(&accepted) = self.local_memo.get(word) {
            return if accepted {
                MembershipOutcome::Accepted
            } else {
                MembershipOutcome::Rejected
            };
        }
        if self.reuse_store && !self.check_retention_bytes(word) {
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        if self.queries >= self.max_queries || self.local_queries >= self.unit_query_allowance {
            self.budget_stop.get_or_insert("query_budget_exhausted");
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        self.queries = self.queries.saturating_add(1);
        self.local_queries = self.local_queries.saturating_add(1);
        let answer = oracle(word);
        // Check deadline immediately after oracle returns so a final cache miss
        // that crosses `max_wall_ms` never completes as `Finished`.
        if self.wall_exceeded() {
            self.budget_stop.get_or_insert("wall_budget_exhausted");
            return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
        }
        if self.reuse_store && let Some(accepted) = answer.as_bool() {
            if let Some(next_bytes) = self.word_bytes_used.checked_add(word.len())
                && next_bytes <= self.max_word_bytes
            {
                self.word_bytes_used = next_bytes;
                let boxed: Box<[u8]> = word.into();
                self.new_memberships.push((boxed.clone(), accepted));
                self.local_memo.insert(boxed, accepted);
            } else {
                self.budget_stop.get_or_insert("residual_budget_exceeded");
                return MembershipOutcome::Undefined(UndefinedReason::FuelExhausted);
            }
        }
        answer
    }
}

fn run_residual_step(
    state: &mut EngineState<'_, '_>,
    view: EvidenceView<'_>,
    reuse_store: bool,
    unit_step_allowance: u64,
    unit_query_allowance: usize,
) -> (Disposition, Option<Progress>) {
    let Some(mut input) = state.residual.take() else {
        return (Disposition::Unsupported, None);
    };
    let mut unit_rem = unit_step_allowance;
    if state.wall_exceeded() {
        state.note_failure(
            "wall_budget_exhausted",
            "wall budget exhausted before residual pass".into(),
            0,
        );
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    if state.work_exceeded() || unit_rem == 0 {
        state.note_failure(
            "work_budget_exhausted",
            "work budget exhausted before residual pass".into(),
            0,
        );
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    if state.config.max_queries == 0 || unit_query_allowance == 0 {
        state.note_failure(
            "query_budget_exhausted",
            "zero membership query budget for residual pass".into(),
            0,
        );
        state.milestone("residual_lstar_query_budget_zero");
        // Do not return `Exhausted(MembershipQueries)` so non-query engines still run.
        return (Disposition::Unsupported, None);
    }

    let suffix_epoch = state.epochs.suffix;
    let (seeded_map, scan_ok) = if reuse_store {
        load_cached_memberships(state, view, suffix_epoch, &mut unit_rem)
    } else {
        (BTreeMap::new(), true)
    };
    if !scan_ok {
        state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
        state.milestone("residual_lstar_budget_exhausted");
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }

    let local_memo: BTreeMap<Box<[u8]>, bool> = if reuse_store {
        state.deferred_memberships.iter().cloned().collect()
    } else {
        BTreeMap::new()
    };
    let query_cap = state.remaining_queries().min(unit_query_allowance);
    let max_cells = input
        .learning_budget
        .max_membership_cells
        .min(query_cap.saturating_add(seeded_map.len()));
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
    let word_bytes_used = local_memo
        .keys()
        .fold(0usize, |acc, k| acc.saturating_add(k.len()));
    let mut meter = OracleMeter {
        start: state.start,
        max_wall_ms: state.config.max_wall_ms,
        max_work_units: state.config.max_work_units,
        max_queries: state.config.max_queries,
        unit_query_allowance,
        unit_rem,
        work_units: state.metrics.work_units,
        queries: state.metrics.membership_queries,
        local_queries: 0,
        hits: state.metrics.evidence_hits,
        budget_stop: None,
        max_word_len: input.learning_budget.max_word_len,
        max_word_bytes: input.learning_budget.max_word_bytes,
        word_bytes_used,
        seeded_map,
        local_memo,
        new_memberships: Vec::new(),
        reuse_store,
    };
    let mut progress_event = None;
    let mut discovered_set: BTreeSet<Vec<u8>> = BTreeSet::new();

    let mut outcome = table.build_hypothesis(&mut |word| meter.query(word, input.oracle));
    let mut cex_failures = 0usize;
    if !meter.wall_exceeded() && meter.budget_stop != Some("wall_budget_exhausted") {
        if let LearningOutcome::Candidate(mut dfa) = outcome.clone() {
            for cex in input.counterexamples {
                if meter.wall_exceeded() {
                    meter.budget_stop.get_or_insert("wall_budget_exhausted");
                    outcome = LearningOutcome::UndefinedMembership {
                        word: Vec::new(),
                        reason: UndefinedReason::FuelExhausted,
                    };
                    break;
                }
                if meter.work_exhausted() {
                    meter.budget_stop.get_or_insert("work_budget_exhausted");
                    outcome = LearningOutcome::UndefinedMembership {
                        word: Vec::new(),
                        reason: UndefinedReason::FuelExhausted,
                    };
                    break;
                }
                if cex.is_empty() {
                    meter.charge_empty_cex();
                    cex_failures = cex_failures.saturating_add(1);
                    continue;
                }
                if !meter.check_word_len(cex) {
                    outcome = LearningOutcome::BudgetExceeded("max_word_len/max_word_bytes limit");
                    break;
                }
                let actual = meter.query(cex, input.oracle);
                let expected_acc = match actual {
                    MembershipOutcome::Accepted => true,
                    MembershipOutcome::Rejected => false,
                    MembershipOutcome::Undefined(reason) => {
                        outcome = LearningOutcome::UndefinedMembership {
                            word: cex.clone(),
                            reason,
                        };
                        break;
                    }
                };
                if dfa.accepts(cex) == Some(expected_acc) {
                    continue;
                }
                if let Err(stop) = table.add_counterexample(cex) {
                    outcome = stop;
                    break;
                }
                match table.build_hypothesis(&mut |word| meter.query(word, input.oracle)) {
                    LearningOutcome::Candidate(next_dfa) => {
                        dfa = next_dfa;
                        outcome = LearningOutcome::Candidate(dfa.clone());
                    }
                    stop @ (LearningOutcome::UndefinedMembership { .. }
                    | LearningOutcome::BudgetExceeded(_)) => {
                        outcome = stop;
                        break;
                    }
                }
            }
        }
    } else {
        meter.budget_stop.get_or_insert("wall_budget_exhausted");
        outcome = LearningOutcome::UndefinedMembership {
            word: Vec::new(),
            reason: UndefinedReason::FuelExhausted,
        };
    }

    unit_rem = meter.unit_rem;
    state.metrics.work_units = meter.work_units;
    state.metrics.membership_queries = meter.queries;
    state.metrics.evidence_hits = meter.hits;
    state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(cex_failures);
    if reuse_store {
        state.deferred_memberships.extend(meter.new_memberships);
    }

    if state.wall_exceeded() || meter.budget_stop == Some("wall_budget_exhausted") {
        state.note_failure(
            "wall_budget_exhausted",
            format!("elapsed time reached {} ms", state.config.max_wall_ms),
            0,
        );
        state.milestone("residual_lstar_budget_exhausted");
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }

    let local_queries = meter.local_queries;
    let budget_stop = meter.budget_stop;

    for &sid in table.suffixes() {
        if let Some(bytes) = table.arena.get(sid)
            && !bytes.is_empty()
        {
            discovered_set.insert(bytes.to_vec());
        }
    }

    let mut disposition = match outcome {
        LearningOutcome::Candidate(dfa) => {
            let n = dfa.state_count();
            let mut exhausted = false;
            'pairs: for i in 0..n {
                for j in (i + 1)..n {
                    if !state.charge_work_within(1, &mut unit_rem) {
                        exhausted = true;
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
            if exhausted {
                state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                state.milestone("residual_lstar_budget_exhausted");
                Disposition::Exhausted(Resource::ConcreteSteps)
            } else if budget_stop == Some("residual_budget_exceeded") {
                state.note_failure(
                    "residual_budget_exceeded",
                    "residual word retention limit reached".into(),
                    0,
                );
                state.milestone("residual_lstar_budget_exhausted");
                Disposition::Exhausted(Resource::ConcreteSteps)
            } else if state.wall_exceeded() {
                state.note_failure(
                    "wall_budget_exhausted",
                    format!("elapsed time reached {} ms", state.config.max_wall_ms),
                    0,
                );
                state.milestone("residual_lstar_budget_exhausted");
                Disposition::Exhausted(Resource::ConcreteSteps)
            } else {
                if !discovered_set.is_empty() {
                    progress_event = Some(Progress::Distinction(discovered_set.len() as u64));
                }
                state.milestone("residual_lstar_candidate");
                Disposition::Finished
            }
        }
        LearningOutcome::UndefinedMembership { reason, .. } => {
            let label = budget_stop.unwrap_or(match reason {
                UndefinedReason::FuelExhausted => "query_budget_exhausted",
                UndefinedReason::ReplayFailure
                | UndefinedReason::UnsupportedInstruction
                | UndefinedReason::FaultingRead
                | UndefinedReason::MissingEnvironment => "undefined_membership",
            });
            state.note_failure(
                label,
                format!("residual learning halted: {label} ({reason:?})"),
                0,
            );
            state.milestone("residual_lstar_incomplete");
            if label == "query_budget_exhausted" {
                // Keep non-query engines running when only query budget stopped +R.
                Disposition::Unsupported
            } else {
                Disposition::Exhausted(Resource::ConcreteSteps)
            }
        }
        LearningOutcome::BudgetExceeded(detail) => {
            let label = if (state.metrics.membership_queries >= state.config.max_queries
                || local_queries >= unit_query_allowance)
                && detail == "max_membership_cells limit"
            {
                "query_budget_exhausted"
            } else {
                "residual_budget_exceeded"
            };
            state.note_failure(label, detail.to_string(), 0);
            state.milestone("residual_lstar_budget_exhausted");
            if label == "query_budget_exhausted" {
                Disposition::Unsupported
            } else {
                Disposition::Exhausted(Resource::ConcreteSteps)
            }
        }
    };

    state.discovered_suffixes = state.discovered_suffixes.max(discovered_set.len());

    // Optional 3-arg ABI-driven continuation compilation via FinishCompiler.
    if let Some(cont) = input.continuation.take() {
        let cont_disp = run_continuation_step(state, cont, &mut unit_rem);
        if matches!(cont_disp, Disposition::Exhausted(_)) {
            disposition = cont_disp;
        }
    }

    (disposition, progress_event)
}

fn finish_error_is_exhausted(err: &FinishError) -> bool {
    matches!(
        err,
        FinishError::Exhausted(_)
            | FinishError::Solver(
                sat_smt::Reason::TickLimit
                    | sat_smt::Reason::RefinementLimit
                    | sat_smt::Reason::GateLimit
                    | sat_smt::Reason::TermLimit
            )
    )
}

fn uniform_proof_work(cap: u64) -> ProofWork {
    ProofWork {
        ir_steps: cap,
        cfg_edges: cap,
        merge_cells: cap,
        expression_nodes: cap,
        normalized_bits: cap,
        packed_words: cap,
        algebra_work: cap,
        sat_gates: cap,
        cdcl_ticks: cap,
        exhaustive_points: cap,
        linear_work: cap,
        gf2_packed_work: cap,
        experiments: cap,
        replay_steps: cap,
        certificate_bytes: cap,
        checker_work: cap,
    }
}

fn continuation_stage_ready(
    state: &mut EngineState<'_, '_>,
    unit_rem: &mut u64,
    stage: &str,
) -> bool {
    if state.wall_exceeded() {
        state.note_failure(
            "wall_budget_exhausted",
            format!("wall budget exhausted before {stage}"),
            0,
        );
        return false;
    }
    if *unit_rem == 0 || state.remaining_work() == 0 {
        state.note_failure(
            "budget_exhausted",
            format!("budget exhausted before {stage}"),
            0,
        );
        return false;
    }
    true
}

fn run_continuation_step(
    state: &mut EngineState<'_, '_>,
    cont: ContinuationSpec<'_>,
    unit_rem: &mut u64,
) -> Disposition {
    if !continuation_stage_ready(state, unit_rem, "continuation compile") {
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    if cont
        .attempt_budget
        .cancellation()
        .load(Ordering::Relaxed)
    {
        state.note_failure(
            "continuation_cancelled",
            "caller continuation budget is cancelled".into(),
            0,
        );
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    if cont.attempt_budget.remaining_score() == 0 {
        state.note_failure(
            "continuation_budget_exhausted",
            "caller continuation budget has zero remaining score".into(),
            0,
        );
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    if let Err(exh) = cont
        .attempt_budget
        .reserve(ProofWork::default(), Peaks::default())
    {
        state.note_failure(
            "continuation_budget_exhausted",
            format!("caller continuation budget exhausted: {exh:?}"),
            0,
        );
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    if !state.charge_work_within(1, unit_rem) {
        state.note_failure(
            "budget_exhausted",
            "budget exhausted before continuation compile".into(),
            0,
        );
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }

    // Stage 1: recover_io capped to current remaining allowance.
    if !continuation_stage_ready(state, unit_rem, "continuation recover_io") {
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    let recover_rem = (*unit_rem).min(state.remaining_work());
    let recover_res = cont.attempt_budget.run_capped(
        uniform_proof_work(recover_rem),
        recover_rem.saturating_mul(4),
        |capped| {
            ContinuationInterface::recover_io(
                cont.program,
                cont.cut_address,
                cont.memory,
                cont.output_pointer,
                cont.domain,
                cont.suffix_limit,
                capped,
            )
        },
    );
    let iface = match recover_res {
        Ok((Ok(iface), delta)) => {
            if !state.settle_work_within(proof_work_units(delta), unit_rem) {
                state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                return Disposition::Exhausted(Resource::ConcreteSteps);
            }
            iface
        }
        Ok((Err(err), delta)) => {
            let budget_ok = state.settle_work_within(proof_work_units(delta), unit_rem);
            let is_exh = finish_error_is_exhausted(&err) || !budget_ok;
            state.note_failure(
                if is_exh {
                    "continuation_budget_exhausted"
                } else {
                    "continuation_recover_failed"
                },
                format!("continuation recovery failed: {err:?}"),
                0,
            );
            return if is_exh {
                Disposition::Exhausted(Resource::ConcreteSteps)
            } else {
                Disposition::Refuted
            };
        }
        Err(exh) => {
            state.note_failure(
                "continuation_budget_exhausted",
                format!("caller continuation budget exhausted: {exh:?}"),
                0,
            );
            return Disposition::Exhausted(Resource::ConcreteSteps);
        }
    };

    // Stage 2: FinishCompiler + compile/specialize capped to refreshed post-recovery budget.
    if !continuation_stage_ready(state, unit_rem, "finish compiler init") {
        return Disposition::Exhausted(Resource::ConcreteSteps);
    }
    let step_rem = (*unit_rem).min(state.remaining_work());
    let work_cap = uniform_proof_work(step_rem);
    let score_cap = step_rem.saturating_mul(4);
    let mut solver = Solver::new();
    let before_gates = solver.stats().gates;
    let before_ticks = solver.stats().cdcl_ticks;
    let capped_res = cont.attempt_budget.run_capped(work_cap, score_cap, |capped| {
        let mut accounted = ProofWork::default();
        let mut terminal_failure_recorded = false;
        let mut settle_delta = |state: &mut EngineState<'_, '_>,
                                unit_rem: &mut u64,
                                capped: &AttemptBudget|
         -> bool {
            let delta = capped.spent().delta_since(accounted);
            accounted = capped.spent();
            state.settle_work_within(proof_work_units(delta), unit_rem)
        };

        let mut compiler = match FinishCompiler::new(iface, &mut solver, capped) {
            Ok(compiler) => compiler,
            Err(err) => {
                let budget_ok = settle_delta(state, unit_rem, capped);
                let is_exh = finish_error_is_exhausted(&err) || !budget_ok;
                state.note_failure(
                    if is_exh {
                        "continuation_budget_exhausted"
                    } else {
                        "continuation_init_failed"
                    },
                    format!("finish compiler init failed: {err:?}"),
                    0,
                );
                return if is_exh {
                    Disposition::Exhausted(Resource::ConcreteSteps)
                } else {
                    Disposition::Refuted
                };
            }
        };
        if !settle_delta(state, unit_rem, compiler.budget) {
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            return Disposition::Exhausted(Resource::ConcreteSteps);
        }

        let mut ok_count = 0usize;
        let mut had_non_exhausted_err = false;
        let mut exhausted = false;
        if cont.suffixes.is_empty() {
            if !continuation_stage_ready(state, unit_rem, "continuation compile(0)") {
                exhausted = true;
                terminal_failure_recorded = true;
            } else {
                let mut compile_failed = false;
                match compiler.compile(0) {
                    Ok(_) => ok_count = 1,
                    Err(err) => {
                        compile_failed = true;
                        if finish_error_is_exhausted(&err) {
                            exhausted = true;
                            terminal_failure_recorded = true;
                        } else {
                            had_non_exhausted_err = true;
                        }
                        state.note_failure(
                            if finish_error_is_exhausted(&err) {
                                "continuation_budget_exhausted"
                            } else {
                                "continuation_compile_failed"
                            },
                            format!("continuation compile(0) failed: {err:?}"),
                            0,
                        );
                    }
                }
                if !settle_delta(state, unit_rem, compiler.budget) {
                    if !compile_failed && !terminal_failure_recorded {
                        state.metrics.failed_attempts =
                            state.metrics.failed_attempts.saturating_add(1);
                    }
                    terminal_failure_recorded = true;
                    exhausted = true;
                }
            }
        } else {
            for suffix in cont.suffixes {
                if !continuation_stage_ready(state, unit_rem, "continuation specialize") {
                    exhausted = true;
                    terminal_failure_recorded = true;
                    break;
                }
                if !state.charge_work_within(1, unit_rem) {
                    state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                    exhausted = true;
                    terminal_failure_recorded = true;
                    break;
                }
                // Re-check after debiting per-suffix overhead so specialize never runs at 0 left.
                if !continuation_stage_ready(state, unit_rem, "continuation specialize") {
                    exhausted = true;
                    terminal_failure_recorded = true;
                    break;
                }
                let mut suffix_failed = false;
                match compiler.specialize(suffix) {
                    Ok(_) => ok_count = ok_count.saturating_add(1),
                    Err(err) => {
                        suffix_failed = true;
                        if finish_error_is_exhausted(&err) {
                            exhausted = true;
                            terminal_failure_recorded = true;
                            state.note_failure(
                                "continuation_budget_exhausted",
                                format!("continuation specialize failed: {err:?}"),
                                0,
                            );
                        } else {
                            had_non_exhausted_err = true;
                            state.note_failure(
                                "continuation_specialize_failed",
                                format!("continuation specialize failed: {err:?}"),
                                0,
                            );
                        }
                    }
                }
                if !settle_delta(state, unit_rem, compiler.budget) {
                    if !suffix_failed && !terminal_failure_recorded {
                        state.metrics.failed_attempts =
                            state.metrics.failed_attempts.saturating_add(1);
                    }
                    terminal_failure_recorded = true;
                    exhausted = true;
                    break;
                }
                if exhausted {
                    break;
                }
            }
        }

        drop(compiler);
        // `proof_work_units` already includes `sat_gates` charged inside `AttemptBudget::query_inner`.
        if !settle_delta(state, unit_rem, capped) {
            if !terminal_failure_recorded {
                state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                terminal_failure_recorded = true;
            }
            exhausted = true;
        }
        if state.wall_exceeded() {
            if !terminal_failure_recorded {
                state.note_failure(
                    "wall_budget_exhausted",
                    "wall budget exhausted during continuation compile".into(),
                    0,
                );
            }
            return Disposition::Exhausted(Resource::ConcreteSteps);
        }
        if exhausted {
            return Disposition::Exhausted(Resource::ConcreteSteps);
        }
        if ok_count > 0 && !had_non_exhausted_err {
            state.milestone("continuation_compiled");
            Disposition::Finished
        } else {
            Disposition::Refuted
        }
    });

    let stats = solver.stats();
    state.metrics.sat_gates = state
        .metrics
        .sat_gates
        .saturating_add(stats.gates.saturating_sub(before_gates));
    state.metrics.cdcl_ticks = state
        .metrics
        .cdcl_ticks
        .saturating_add(stats.cdcl_ticks.saturating_sub(before_ticks));

    match capped_res {
        Ok((disp, _delta)) => disp,
        Err(exh) => {
            state.note_failure(
                "continuation_budget_exhausted",
                format!("caller continuation budget exhausted: {exh:?}"),
                0,
            );
            Disposition::Exhausted(Resource::ConcreteSteps)
        }
    }
}

fn run_ice_horn_step(
    state: &mut EngineState<'_, '_>,
    reuse_store: bool,
    unit_step_allowance: u64,
) -> (Disposition, Option<Progress>) {
    let Some(input) = state.ice_horn.take() else {
        return (Disposition::Unsupported, None);
    };
    let mut unit_rem = unit_step_allowance;
    if !state.charge_work_within(1, &mut unit_rem) {
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }

    let mut progress_event = None;
    let mut had_failure = false;

    // 1. Optional Stage 1 conjunctive supporting-invariant closure (bounded by unit budget).
    if let Some(classifier) = input.stage1_classifier {
        let rem_stage1 = usize::try_from(unit_rem.min(state.remaining_work())).unwrap_or(usize::MAX);
        let (res, work) = refine_stage1_measured(
            input.store,
            classifier,
            input.stage1_feature_evals,
            rem_stage1,
        );
        match res {
            Ok(inner) => {
                if let Err(DiscoveryBlocker::BudgetExceeded { component, reason }) = &inner {
                    state.note_failure(
                        "ice_stage1_budget_exhausted",
                        format!("{component}: {reason}"),
                        0,
                    );
                    let _ = state.settle_work_within(work as u64, &mut unit_rem);
                    state.milestone("ice_stage1_budget_exhausted");
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                }
                let debit_ok = state.settle_work_within(work as u64, &mut unit_rem);
                match inner {
                    Ok(candidate) => {
                        if !debit_ok {
                            state.metrics.failed_attempts =
                                state.metrics.failed_attempts.saturating_add(1);
                            state.milestone("ice_stage1_budget_exhausted");
                            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                        }
                        if let RelationMode::ConjunctiveFixed {
                            kept_predicates, ..
                        } = candidate.mode
                        {
                            let count: usize = kept_predicates.values().map(Vec::len).sum();
                            state.learned_predicates = state.learned_predicates.max(count);
                        }
                        state.milestone("ice_stage1_candidate");
                    }
                    Err(DiscoveryBlocker::BudgetExceeded { .. }) => {
                        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                    }
                    Err(blocker) => {
                        had_failure = true;
                        state.note_failure("ice_stage1_blocked", format!("{blocker:?}"), 0);
                        state.milestone("ice_stage1_blocked");
                        if !debit_ok {
                            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                        }
                    }
                }
            }
            Err(err) => {
                had_failure = true;
                state.note_failure("ice_stage1_error", format!("{err:?}"), 0);
                if !state.settle_work_within(work as u64, &mut unit_rem) {
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                }
            }
        }
        if state.wall_exceeded() {
            state.note_failure(
                "wall_budget_exhausted",
                "wall budget exhausted after stage 1 closure".into(),
                0,
            );
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
    }

    // 2. Evaluate initial features under strict per-unit and global work budget.
    let mut evals: Vec<BitSet> = Vec::with_capacity(input.initial_features.len());
    let actual_points = input.store.points().len() as u64;
    for expr in input.initial_features {
        let eval_rem = usize::try_from(unit_rem.min(state.remaining_work())).unwrap_or(usize::MAX);
        let Some((_depth, nodes)) = expr.depth_and_cost_bounded(eval_rem) else {
            state.note_failure(
                "ice_horn_budget_exhausted",
                "initial feature inspection work exhausted".into(),
                0,
            );
            let _ = state.settle_work_within(eval_rem as u64, &mut unit_rem);
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        };
        let nodes_u64 = nodes as u64;
        // Settle completed inspection visits immediately before admitting `eval_all`.
        if !state.settle_work_within(nodes_u64, &mut unit_rem) {
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        let eval_cost = nodes_u64.saturating_mul(actual_points);
        if eval_cost > 0 && !state.charge_work_within(eval_cost, &mut unit_rem) {
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        evals.push(expr.eval_all(input.store.points()));
    }
    let active: Vec<FeatureId> = (0..input.initial_features.len())
        .filter_map(|i| u32::try_from(i).ok().map(FeatureId))
        .collect();
    let rem_work = usize::try_from(unit_rem.min(state.remaining_work())).unwrap_or(usize::MAX);
    let horn_cfg = super::horn::HornConfig {
        max_work: input.refinement_config.horn.max_work.min(rem_work),
        ..input.refinement_config.horn
    };
    let mut needs_widening = false;
    let mut unresolved_horn_reason: Option<(&'static str, String)> = None;
    match solve_horn_partition(input.store, &active, &evals, horn_cfg) {
        Ok(HornOutcome::Consistent { partition, work }) => {
            if !state.settle_work_within(work as u64, &mut unit_rem) {
                state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                state.milestone("ice_horn_budget_exhausted");
                return (Disposition::Exhausted(Resource::ConcreteSteps), None);
            }
            state.learned_predicates = state.learned_predicates.max(partition.features.len());
            state.milestone("ice_horn_consistent");
        }
        Ok(HornOutcome::Conflict { work, .. }) => {
            had_failure = true;
            needs_widening = true;
            state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
            if !state.settle_work_within((work as u64).max(1), &mut unit_rem) {
                state.milestone("ice_horn_budget_exhausted");
                return (Disposition::Exhausted(Resource::ConcreteSteps), None);
            }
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
            if !state.settle_work_within((work as u64).max(1), &mut unit_rem) {
                state.milestone("ice_horn_budget_exhausted");
                return (Disposition::Exhausted(Resource::ConcreteSteps), None);
            }
            unresolved_horn_reason = Some((
                "ice_horn_excluded_conflict",
                "initial Horn partition reached excluded destination".into(),
            ));
            state.milestone("ice_horn_conflict");
        }
        Ok(HornOutcome::BudgetExhausted { reason, work }) => {
            state.note_failure("ice_horn_budget_exhausted", reason.to_string(), 0);
            let _ = state.settle_work_within((work as u64).max(1), &mut unit_rem);
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        Err(err) => {
            state.note_failure("ice_horn_error", format!("{err:?}"), 0);
            return (Disposition::Refuted, None);
        }
    }

    // 3. Bounded grammar widening (or reachable-state coverage check).
    if needs_widening || !input.reachable_states.is_empty() {
        let rem = usize::try_from(unit_rem.min(state.remaining_work())).unwrap_or(usize::MAX);
        if rem == 0 {
            state.note_failure(
                "ice_horn_budget_exhausted",
                "no remaining work budget for widening or reachable coverage check".into(),
                0,
            );
            state.milestone("ice_horn_budget_exhausted");
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        if state.wall_exceeded() {
            state.note_failure(
                "wall_budget_exhausted",
                "wall budget exhausted before widening".into(),
                0,
            );
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
        let mut widen_cfg = input.refinement_config;
        widen_cfg.horn.max_work = widen_cfg.horn.max_work.min(rem);
        let (res, work) = refine_with_horn_and_widening_measured(
            input.store,
            input.initial_features,
            input.extra_byte_values,
            input.reachable_states,
            widen_cfg,
        );
        match res {
            Ok(inner) => {
                if let Err(DiscoveryBlocker::BudgetExceeded { component, reason }) = &inner {
                    state.note_failure(
                        "ice_horn_budget_exhausted",
                        format!("{component}: {reason}"),
                        0,
                    );
                    let _ = state.settle_work_within(work as u64, &mut unit_rem);
                    state.milestone("ice_horn_budget_exhausted");
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                }
                let debit_ok = state.settle_work_within(work as u64, &mut unit_rem);
                match inner {
                    Ok(candidate) => {
                        if !debit_ok {
                            state.metrics.failed_attempts =
                                state.metrics.failed_attempts.saturating_add(1);
                            state.milestone("ice_horn_budget_exhausted");
                            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                        }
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
                    Err(DiscoveryBlocker::BudgetExceeded { .. }) => {
                        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                    }
                    Err(blocker) => {
                        had_failure = true;
                        unresolved_horn_reason = None;
                        state.note_failure("ice_horn_widening_blocked", format!("{blocker:?}"), 0);
                        state.milestone("ice_horn_widening_blocked");
                        if !debit_ok {
                            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                        }
                    }
                }
            }
            Err(err) => {
                had_failure = true;
                unresolved_horn_reason = None;
                state.note_failure("ice_horn_widening_error", format!("{err:?}"), 0);
                if !state.settle_work_within((work as u64).max(1), &mut unit_rem) {
                    state.milestone("ice_horn_budget_exhausted");
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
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
        if !state.charge_work_within(sig_cost, &mut unit_rem) {
            return (Disposition::Exhausted(Resource::ConcreteSteps), None);
        }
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
        let corr_rem = usize::try_from(unit_rem.min(state.remaining_work())).unwrap_or(usize::MAX);
        let corr_work = corr.work_limit.min(corr_rem);
        // Worst-case work charged inside `rank_features`: 2*N + C + N*C.
        let worst_case_corr = corr
            .categories
            .len()
            .saturating_mul(2usize.saturating_add(corr.columns.len()))
            .saturating_add(corr.columns.len());
        match rank_features(corr.categories, corr.columns, corr_work) {
            Ok(scores) => {
                let charge = worst_case_corr.min(corr_work) as u64;
                if !state.settle_work_within(charge, &mut unit_rem) {
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
                }
                if let Some(top) = scores.first() {
                    let _remedy = top.feature.remedy(corr.algebra);
                    state.milestone("diagnostic_correlation_ranked");
                } else if extreme_count > 0 {
                    state.milestone("diagnostic_signatures_recorded");
                }
            }
            Err(CorrelationError::WorkLimit) => {
                state.note_failure(
                    "correlation_budget_exhausted",
                    "diagnostic correlation work limit exceeded".into(),
                    0,
                );
                let _ = state.settle_work_within(corr_work as u64, &mut unit_rem);
                return (Disposition::Exhausted(Resource::ConcreteSteps), None);
            }
            Err(err) => {
                had_failure = true;
                state.note_failure("correlation_failed", format!("{err:?}"), 0);
                if !state.settle_work_within(corr_work as u64, &mut unit_rem) {
                    return (Disposition::Exhausted(Resource::ConcreteSteps), None);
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

fn collect_proof_premises(proof: &Proof, out: &mut Vec<String>) {
    match proof {
        Proof::Conditional { premise, proof } => {
            out.push(format!("{:?}", premise.key()));
            collect_proof_premises(proof, out);
        }
        Proof::Complete
        | Proof::Specialized { .. }
        | Proof::Lockstep { .. }
        | Proof::PhasedLockstep { .. } => {}
    }
}

fn record_stream_verdict(
    state: &mut EngineState<'_, '_>,
    verdict: Verdict,
    stats: crate::compare::CompareStats,
    budget_ok: bool,
) -> (Disposition, Option<Progress>) {
    match verdict {
        Verdict::Equivalent(proof) => {
            if !budget_ok {
                state.metrics.failed_attempts = state.metrics.failed_attempts.saturating_add(1);
                state.milestone("stream_budget_exhausted");
                return (Disposition::Exhausted(Resource::ConcreteSteps), None);
            }
            let mut premises = Vec::new();
            collect_proof_premises(&proof, &mut premises);
            let summary = format!(
                "compare_stream proved live equivalence (gates={}, whole_reads={}, affine_checks={})",
                stats.gates, stats.whole_reads, stats.affine_checks
            );
            if premises.is_empty() {
                state.proved_summary = Some(summary);
                state.milestone("stream_proved_live");
            } else {
                state.proved_conditional = Some((summary, premises.join(", ")));
                state.milestone("stream_proved_live_conditional");
            }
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
            if kind == "budget" || !budget_ok {
                (Disposition::Exhausted(Resource::ConcreteSteps), None)
            } else {
                (Disposition::Unsupported, None)
            }
        }
    }
}

fn run_stream_obligation_step(
    state: &mut EngineState<'_, '_>,
    unit_step_allowance: u64,
) -> (Disposition, Option<Progress>) {
    let Some(obl) = state.stream_obligation.take() else {
        return (Disposition::Unsupported, None);
    };
    let mut unit_rem = unit_step_allowance;
    if !state.charge_work_within(1, &mut unit_rem) {
        return (Disposition::Exhausted(Resource::ConcreteSteps), None);
    }
    let step_rem = unit_rem.min(state.remaining_work());
    let limit_usize = usize::try_from(step_rem).unwrap_or(usize::MAX);
    let bounded_limits = RamLimits {
        max_blocks: obl.limits.max_blocks.min(limit_usize),
        max_states: obl.limits.max_states.min(limit_usize),
        max_ticks: obl.limits.max_ticks.min(step_rem),
        max_gates: obl.limits.max_gates.min(step_rem),
    };
    let (verdict, stats) = compare_stream(
        obl.scalar,
        obl.wide,
        obl.contract,
        obl.schedule,
        bounded_limits,
    );
    state.metrics.sat_gates = state.metrics.sat_gates.saturating_add(stats.gates);
    let check_work = stats
        .gates
        .saturating_add(stats.whole_reads)
        .saturating_add(stats.affine_checks)
        .saturating_add(stats.affine_reads)
        .max(1);
    let budget_ok = state.settle_work_within(check_work, &mut unit_rem);
    record_stream_verdict(state, verdict, stats, budget_ok)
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

fn pool_budget_cap(config: &BlindEngineConfig, limit: Work, _pool: Pool) -> Work {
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
    Work::ZERO
        .with(
            Resource::ConcreteSteps,
            step_cap.max(1).min(limit.get(Resource::ConcreteSteps)),
        )
        .with(
            Resource::CheckerWork,
            step_cap.max(1).min(limit.get(Resource::CheckerWork)),
        )
        .with(
            Resource::MembershipQueries,
            query_cap.min(limit.get(Resource::MembershipQueries)),
        )
}

#[derive(Clone, Copy)]
enum TaskKind {
    Residual,
    IceHorn,
    StreamObligation,
    Probe {
        cost: u64,
        failed: bool,
        progress: Option<Progress>,
    },
}

/// Runs the requested composable discovery engines under strict budgets.
///
/// Guarantees:
/// - Zero panics on empty or zero-budget inputs.
/// - `S0Private`, `S1Default`, and `S2Scoped` all execute inside the shared
///   `Scheduler::run` loop (preserving adaptive utility ranking, the 1/4
///   exploration reserve, pool floors, and early stop on exhaustion).
/// - `S0Private` never reads or writes `ctx.shared_bus` and isolates every
///   engine step to a fresh empty private `EvidenceView`.
/// - `S2Scoped` validates `(image_hash, domain, epoch)` and `ExperimentScope`
///   via `ScopedEvidenceBus::sync`, failing closed on errors.
/// - Failed attempts, rejected candidates, and exhausted retries are charged
///   honestly without pushing `work_units` above `max_work_units`.
/// - `ProvedLive` requires an unconditional `Verdict::Equivalent`; conditional
///   equivalences surface explicitly as `ProvedLiveConditional`.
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
    let is_private = matches!(config.sharing, SharingMode::S0Private);
    let mut local_store: Option<EvidenceStore> = None;
    let mut shared_bus = match config.sharing {
        SharingMode::S0Private | SharingMode::S1Default => None,
        SharingMode::S2Scoped => ctx.shared_bus,
    };
    if let Some(bus) = shared_bus.as_deref_mut() {
        match bus.sync(ctx.key, ctx.scope) {
            Ok(dropped) => {
                metrics.evidence_invalidations =
                    metrics.evidence_invalidations.saturating_add(dropped);
                if dropped > 0 {
                    milestones.push(("evidence_invalidated", 0));
                }
            }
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
    } else {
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
        proved_conditional: None,
        deferred_memberships: Vec::new(),
        deferred_failures: Vec::new(),
        residual: ctx.residual,
        ice_horn: ctx.ice_horn,
        stream_obligation: ctx.stream_obligation,
    };

    let existing_bytes = shared_bus
        .as_deref()
        .map_or(0, |b| b.store().retained_bytes() as u64);
    let (limit, profile) =
        build_scheduler_profile(config, DEFAULT_BUS_MAX_BYTES as u64, existing_bytes);

    let has_residual = config.residual_lstar && state.residual.is_some();
    let has_ice = config.ice_horn && state.ice_horn.is_some();
    let has_stream = state.stream_obligation.is_some();
    let pool_cap_base = if config.adaptive_scheduler {
        config
            .max_work_units
            .saturating_sub(3 * (config.max_work_units / 8))
    } else {
        config.max_work_units
    };
    // Validate reserved family IDs before sizing `probe_total`, and use
    // `checked_add` so rejected or overflowing probes never shrink heavy engines.
    let mut valid_probes: Vec<(usize, FamilyId, ScheduledProbe)> = Vec::new();
    for (idx, probe) in ctx.scheduled_probes.into_iter().enumerate() {
        let Some(mapped) = map_probe_family(probe.family) else {
            state.note_failure(
                "reserved_family_id",
                format!("probe family {} uses reserved high bit", probe.family.0),
                0,
            );
            continue;
        };
        valid_probes.push((idx, mapped, probe));
    }
    let valid_slice: Vec<ScheduledProbe> = valid_probes.iter().map(|&(_, _, p)| p).collect();
    let probe_total = admissible_probe_total(&valid_slice, pool_cap_base, config.max_work_units);
    let residual_runs_queries = has_residual && config.max_queries > 0;
    let heavy_count = (usize::from(residual_runs_queries)
        + usize::from(has_ice)
        + usize::from(has_stream))
    .max(1) as u64;

    let mut tasks: Vec<(WorkUnit, TaskKind)> = Vec::new();
    let mut next_id = 0u64;
    let mut push_task = |family: FamilyId,
                         candidate: u64,
                         stage: Stage,
                         complexity: u32,
                         kind: TaskKind| {
        let pool = stage_pool(stage);
        let base = pool_budget_cap(config, limit, pool);
        let non_probe_steps = base.get(Resource::ConcreteSteps).saturating_sub(probe_total);
        let allowance = match kind {
            TaskKind::Probe { cost, .. } => {
                Work::ZERO.with(Resource::ConcreteSteps, cost)
            }
            TaskKind::Residual if !residual_runs_queries => Work::ZERO
                .with(Resource::ConcreteSteps, 1.min(base.get(Resource::ConcreteSteps)))
                .with(Resource::MembershipQueries, 0),
            TaskKind::Residual => Work::ZERO
                .with(
                    Resource::ConcreteSteps,
                    (non_probe_steps / heavy_count).max(1),
                )
                .with(
                    Resource::MembershipQueries,
                    base.get(Resource::MembershipQueries),
                ),
            TaskKind::IceHorn | TaskKind::StreamObligation => {
                let steps = (non_probe_steps / heavy_count).max(1);
                Work::ZERO
                    .with(Resource::ConcreteSteps, steps)
                    .with(Resource::CheckerWork, steps)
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

    if has_residual {
        push_task(
            FAMILY_RESIDUAL,
            1,
            Stage::GenerateProbes,
            1,
            TaskKind::Residual,
        );
    }
    if has_ice {
        push_task(
            FAMILY_ICE_HORN,
            2,
            Stage::RefineInvariant,
            1,
            TaskKind::IceHorn,
        );
    }
    for (idx, fam, probe) in valid_probes {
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
    if has_stream {
        push_task(
            FAMILY_VERIFICATION,
            3,
            Stage::CheckObligation(1),
            1,
            TaskKind::StreamObligation,
        );
    }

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
                                0,
                            );
                        }
                        Err(err) => {
                            state.note_failure(
                                "scheduler_enqueue_error",
                                format!("{err:?}"),
                                0,
                            );
                        }
                    }
                }
                let state_cell = std::sync::Mutex::new(&mut state);
                let report = scheduler.run(store, 1, |unit, view| {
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
                    let unit_steps = unit.allowance.get(Resource::ConcreteSteps);
                    let unit_queries =
                        usize::try_from(unit.allowance.get(Resource::MembershipQueries))
                            .unwrap_or(usize::MAX);
                    let (disposition, progress) = match kind {
                        TaskKind::Residual => {
                            if is_private {
                                match EvidenceStore::new(
                                    ctx.scope,
                                    epochs,
                                    DEFAULT_BUS_MAX_RECORDS,
                                    DEFAULT_BUS_MAX_BYTES,
                                ) {
                                    Ok(empty) => run_residual_step(
                                        *guard,
                                        empty.view(),
                                        false,
                                        unit_steps,
                                        unit_queries,
                                    ),
                                    Err(err) => {
                                        guard.note_failure(
                                            "evidence_store_error",
                                            format!("{err:?}"),
                                            0,
                                        );
                                        (Disposition::Unsupported, None)
                                    }
                                }
                            } else {
                                run_residual_step(*guard, view, true, unit_steps, unit_queries)
                            }
                        }
                        TaskKind::IceHorn => run_ice_horn_step(*guard, !is_private, unit_steps),
                        TaskKind::StreamObligation => {
                            run_stream_obligation_step(*guard, unit_steps)
                        }
                        TaskKind::Probe {
                            cost,
                            failed,
                            progress,
                        } => {
                            let mut rem = unit_steps;
                            let disp = if cost > unit_steps {
                                guard.note_failure(
                                    "work_budget_exhausted",
                                    format!("probe cost {cost} exceeds unit allowance {unit_steps}"),
                                    0,
                                );
                                Disposition::Exhausted(Resource::ConcreteSteps)
                            } else if !guard.charge_work_within(cost, &mut rem) {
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
                            (disp, progress)
                        }
                    };
                    // Report actual `spent` without clamping to allowance.
                    let dw = guard.metrics.work_units.saturating_sub(before_work);
                    let dq = guard
                        .metrics
                        .membership_queries
                        .saturating_sub(before_queries) as u64;
                    let spent = Work::ZERO
                        .with(Resource::ConcreteSteps, dw)
                        .with(Resource::MembershipQueries, dq);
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
                    if let Stop::Error(err) = report.stop
                        && guard.stop_reason.is_none()
                    {
                        guard.note_failure("scheduler_error", format!("{err:?}"), 0);
                    }
                }
                if !is_private {
                    let memberships = std::mem::take(&mut state.deferred_memberships);
                    let failures = std::mem::take(&mut state.deferred_failures);
                    flush_deferred_evidence(store, state.epochs.suffix, memberships, failures);
                }
            }
            Err(err) => {
                state.note_failure("scheduler_init_error", format!("{err:?}"), 0);
            }
        }
    }

    let status = if let Some(summary) = state.proved_summary {
        BlindEngineStatus::ProvedLive { summary }
    } else if let Some((summary, premise)) = state.proved_conditional {
        BlindEngineStatus::ProvedLiveConditional { summary, premise }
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
    let start = Instant::now();
    let mut metrics = BlindEngineMetrics::default();
    if scope.domain != key.domain {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Error(ScheduleError::InvalidEvidence(EvidenceError::WrongScope)),
        );
    }
    if probes.is_empty() {
        return (Vec::new(), 0, metrics, Stop::Drained);
    }
    if config.max_work_units == 0 {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Exhausted {
                unit: Some(WorkId(0)),
                limit: Limit::Resource(Resource::ConcreteSteps),
            },
        );
    }
    if config.max_wall_ms == 0 {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Exhausted {
                unit: Some(WorkId(0)),
                limit: Limit::Epochs,
            },
        );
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
            Stop::Error(ScheduleError::InvalidProfile),
        );
    };
    let (limit, profile) = build_scheduler_profile(config, DEFAULT_BUS_MAX_BYTES as u64, 0);
    let Ok(mut scheduler) = Scheduler::new(limit, profile) else {
        metrics.failed_attempts = 1;
        return (
            Vec::new(),
            0,
            metrics,
            Stop::Error(ScheduleError::InvalidProfile),
        );
    };
    let mut meta: BTreeMap<WorkId, ScheduledProbe> = BTreeMap::new();
    for (idx, &probe) in probes.iter().enumerate() {
        let id = WorkId(idx as u64);
        let allowance = Work::ZERO.with(Resource::ConcreteSteps, probe.cost);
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
        match scheduler.enqueue(unit) {
            Ok(true) => {
                meta.insert(id, probe);
            }
            Ok(false) => {
                metrics.failed_attempts = metrics.failed_attempts.saturating_add(1);
                return (
                    Vec::new(),
                    0,
                    metrics,
                    Stop::Error(ScheduleError::DuplicateId(id)),
                );
            }
            Err(err) => {
                metrics.failed_attempts = metrics.failed_attempts.saturating_add(1);
                return (Vec::new(), 0, metrics, Stop::Error(err));
            }
        }
    }
    let max_wall_ms = config.max_wall_ms;
    let max_work_units = config.max_work_units;
    let dispatch = std::sync::Mutex::new((Vec::new(), metrics));
    let report = scheduler.run(&mut store, 1, |unit, _| {
        let Some(&probe) = meta.get(&unit.id) else {
            return WorkResult::finished(Work::ZERO);
        };
        let (disp, spent_steps) = if let Ok(mut guard) = dispatch.lock() {
            guard.0.push(probe.family);
            if start.elapsed().as_millis() >= u128::from(max_wall_ms)
                || probe.cost > unit.allowance.get(Resource::ConcreteSteps)
                || guard.1.work_units.saturating_add(probe.cost) > max_work_units
            {
                guard.1.failed_attempts = guard.1.failed_attempts.saturating_add(1);
                (Disposition::Exhausted(Resource::ConcreteSteps), 0)
            } else {
                guard.1.work_units = guard.1.work_units.saturating_add(probe.cost);
                if probe.failed {
                    guard.1.failed_attempts = guard.1.failed_attempts.saturating_add(1);
                    (Disposition::Refuted, probe.cost)
                } else {
                    (Disposition::Finished, probe.cost)
                }
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compare::CompareStats;
    use crate::discovery::{ObservationKey, ProblemId};
    use crate::receipt::PremiseId;

    fn dummy_state(config: &BlindEngineConfig) -> EngineState<'_, '_> {
        let scope = ExperimentScope {
            problem: ProblemId(1),
            entry: 0,
            memory: 0,
            environment: 0,
            domain: 1,
            phase: PhaseKey(0),
            observation: ObservationKey(0),
        };
        EngineState {
            start: Instant::now(),
            config,
            scope,
            epochs: Epochs::default(),
            metrics: BlindEngineMetrics::default(),
            milestones: Vec::new(),
            discovered_suffixes: 0,
            learned_predicates: 0,
            scheduler_batches: 0,
            stop_reason: None,
            proved_summary: None,
            proved_conditional: None,
            deferred_memberships: Vec::new(),
            deferred_failures: Vec::new(),
            residual: None,
            ice_horn: None,
            stream_obligation: None,
        }
    }

    #[test]
    fn conditional_equivalence_never_reports_unconditional_proved_live() {
        let cfg = BlindEngineConfig::default();
        let mut st = dummy_state(&cfg);
        let cond = Verdict::Equivalent(Proof::Conditional {
            premise: PremiseId::default_mxcsr(),
            proof: Box::new(Proof::Complete),
        });
        let (disp, _) = record_stream_verdict(&mut st, cond, CompareStats::default(), true);
        assert_eq!(disp, Disposition::Finished);
        assert!(st.proved_summary.is_none());
        assert!(st.proved_conditional.is_some());
        assert!(st
            .milestones
            .iter()
            .any(|(m, _)| *m == "stream_proved_live_conditional"));

        let mut st_ok = dummy_state(&cfg);
        let uncond = Verdict::Equivalent(Proof::Complete);
        let (disp_ok, _) =
            record_stream_verdict(&mut st_ok, uncond, CompareStats::default(), true);
        assert_eq!(disp_ok, Disposition::Finished);
        assert!(st_ok.proved_summary.is_some());
        assert!(st_ok.proved_conditional.is_none());
    }

    #[test]
    fn scoped_evidence_bus_sync_replaces_mismatched_store() {
        let key_a = EvidenceKey::new([0xAAu8; 32], 1, 0);
        let scope_a = ExperimentScope {
            problem: ProblemId(1),
            entry: 0,
            memory: 0,
            environment: 0,
            domain: 1,
            phase: PhaseKey(0),
            observation: ObservationKey(0),
        };
        let scope_b = ExperimentScope {
            domain: 99,
            ..scope_a
        };
        let mut bus = ScopedEvidenceBus::new(key_a, scope_a, 16, 4096).expect("bus");
        let mut foreign =
            EvidenceStore::new(scope_b, Epochs::default(), 16, 4096).expect("foreign");
        foreign
            .insert(Evidence::Word(Arc::from(&b"xy"[..])), Retention::Reusable)
            .expect("insert foreign");
        bus.store = foreign;
        let dropped = bus.sync(key_a, scope_a).expect("sync resets mismatch");
        assert_eq!(dropped, 1);
        assert!(bus.is_empty());
        assert_eq!(bus.store().view().scope(), scope_a);
    }

    #[test]
    fn continuation_preserves_cancelled_zero_and_tight_caller_budget() {
        use crate::discovery::continuation::PaddingPolicy;
        use crate::receipt::MachineKind;
        use ir_core::ast::ContextId;

        let func = ir_core::text::parse("fn @f() -> bv8 { entry: ret 0:bv8 }").expect("parse");
        let addr = Address {
            context: ContextId(1),
            pc: 0x1000,
        };
        let program = Program::supplied(
            addr,
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            func,
        )
        .expect("program");
        let domain = DisjointIoDomain::new(0, Some(8)).expect("domain");
        let memory = ContinuationMemory {
            cursor: 0x10_000,
            stack_pointer: 0x20_000,
            return_slot: 0x20_008,
            return_pc: 0x30_000,
            readonly: &[],
            padding: PaddingPolicy::NoExtraReads,
        };
        let cfg = BlindEngineConfig {
            max_work_units: 64,
            max_queries: 0,
            max_wall_ms: 5_000,
            ..BlindEngineConfig::default()
        };

        // 1. Cancelled caller budget refuses to execute and returns Exhausted.
        let mut cancelled = AttemptBudget::new(ProofWork::UNLIMITED, u64::MAX);
        cancelled.cancellation().store(true, Ordering::Relaxed);
        let mut st = dummy_state(&cfg);
        let mut rem = 32u64;
        let disp = run_continuation_step(
            &mut st,
            ContinuationSpec {
                program: &program,
                cut_address: addr,
                memory,
                output_pointer: 0x40_000,
                domain,
                suffix_limit: 4,
                attempt_budget: &mut cancelled,
                suffixes: &[],
            },
            &mut rem,
        );
        assert_eq!(disp, Disposition::Exhausted(Resource::ConcreteSteps));
        assert_eq!(st.metrics.work_units, 0);
        assert_eq!(
            st.stop_reason.as_ref().map(|(r, _)| *r),
            Some("continuation_cancelled")
        );

        // 2. Already-exhausted caller budget refuses to execute and returns Exhausted.
        let mut zero = AttemptBudget::new(ProofWork::default(), 0);
        let _ = zero.charge_batch(ProofWork {
            checker_work: 1,
            ..ProofWork::default()
        });
        let mut st_zero = dummy_state(&cfg);
        let mut rem_zero = 32u64;
        let disp_zero = run_continuation_step(
            &mut st_zero,
            ContinuationSpec {
                program: &program,
                cut_address: addr,
                memory,
                output_pointer: 0x40_000,
                domain,
                suffix_limit: 4,
                attempt_budget: &mut zero,
                suffixes: &[],
            },
            &mut rem_zero,
        );
        assert_eq!(disp_zero, Disposition::Exhausted(Resource::ConcreteSteps));
        assert_eq!(st_zero.metrics.work_units, 0);
        assert_eq!(
            st_zero.stop_reason.as_ref().map(|(r, _)| *r),
            Some("continuation_budget_exhausted")
        );

        // 3. Tight caller budget is passed through directly (never discarded) and
        // `FinishError::Exhausted` / `Solver` classify as Exhausted rather than Refuted.
        assert!(finish_error_is_exhausted(&FinishError::Exhausted(
            crate::proof::Exhaustion::Cancelled
        )));
        assert!(finish_error_is_exhausted(&FinishError::Solver(
            sat_smt::Reason::TickLimit
        )));
        assert!(!finish_error_is_exhausted(&FinishError::InvalidCut));
        assert!(!finish_error_is_exhausted(&FinishError::Solver(
            sat_smt::Reason::Internal("boom".into())
        )));
        assert!(!finish_error_is_exhausted(&FinishError::Solver(
            sat_smt::Reason::Incomplete("incomplete".into())
        )));

        // 4. Nested `AttemptBudget::run_capped` intersects generous caller budget
        // with step cap and merges delta + max peaks back on return.
        let mut parent = AttemptBudget::new(ProofWork::UNLIMITED, u64::MAX);
        parent
            .reserve(
                ProofWork {
                    checker_work: 5,
                    ..ProofWork::default()
                },
                Peaks {
                    live_nodes: 3,
                    retained_bytes: 10,
                },
            )
            .expect("prior reserve");
        let (inner_err, delta) = parent
            .run_capped(
                ProofWork {
                    sat_gates: 2,
                    checker_work: 4,
                    ..ProofWork::default()
                },
                12,
                |child| {
                    child
                        .reserve(
                            ProofWork {
                                sat_gates: 2,
                                ..ProofWork::default()
                            },
                            Peaks {
                                live_nodes: 9,
                                retained_bytes: 7,
                            },
                        )
                        .expect("fits in child cap");
                    // Exceeding capped sat_gates=2 must fail inside child even though parent is UNLIMITED.
                    child.reserve(
                        ProofWork {
                            sat_gates: 1,
                            ..ProofWork::default()
                        },
                        Peaks::default(),
                    )
                },
            )
            .expect("run_capped returns merged delta");
        assert!(inner_err.is_err());
        assert_eq!(delta.sat_gates, 2);
        assert_eq!(proof_work_units(delta), 2); // sat_gates counted once
        assert_eq!(parent.spent().checker_work, 5);
        assert_eq!(parent.spent().sat_gates, 2);
        assert_eq!(parent.peaks().live_nodes, 9);
        assert_eq!(parent.peaks().retained_bytes, 10);

        // 5. Unused zero-limit caller budget refuses before running continuation.
        let mut unused_zero = AttemptBudget::new(ProofWork::default(), 0);
        let mut st_uz = dummy_state(&cfg);
        let mut rem_uz = 32u64;
        let disp_uz = run_continuation_step(
            &mut st_uz,
            ContinuationSpec {
                program: &program,
                cut_address: addr,
                memory,
                output_pointer: 0x40_000,
                domain,
                suffix_limit: 4,
                attempt_budget: &mut unused_zero,
                suffixes: &[],
            },
            &mut rem_uz,
        );
        assert_eq!(disp_uz, Disposition::Exhausted(Resource::ConcreteSteps));
        assert_eq!(st_uz.metrics.work_units, 0);
        assert_eq!(
            st_uz.stop_reason.as_ref().map(|(r, _)| *r),
            Some("continuation_budget_exhausted")
        );

        let mut tight = AttemptBudget::new(
            ProofWork {
                checker_work: 1,
                ..ProofWork::default()
            },
            16,
        );
        let mut st_tight = dummy_state(&cfg);
        let mut rem_tight = 32u64;
        let disp_tight = run_continuation_step(
            &mut st_tight,
            ContinuationSpec {
                program: &program,
                cut_address: addr,
                memory,
                output_pointer: 0x40_000,
                domain,
                suffix_limit: 4,
                attempt_budget: &mut tight,
                suffixes: &[],
            },
            &mut rem_tight,
        );
        assert_eq!(disp_tight, Disposition::Refuted);
        assert_eq!(st_tight.metrics.work_units, 1u64.saturating_add(tight.spent().checker_work));
        assert_eq!(rem_tight, 32 - st_tight.metrics.work_units);
    }

    #[test]
    fn probe_family_bijection_and_checked_admissible_sum() {
        assert_ne!(
            map_probe_family(FamilyId(0)),
            map_probe_family(FamilyId(16))
        );
        assert_ne!(map_probe_family(FamilyId(0)), Some(FAMILY_RESIDUAL));
        assert_ne!(map_probe_family(FamilyId(1)), Some(FAMILY_ICE_HORN));
        assert_ne!(map_probe_family(FamilyId(2)), Some(FAMILY_VERIFICATION));
        assert_eq!(map_probe_family(FamilyId(PROBE_FAMILY_TAG)), None);

        let probes = [
            ScheduledProbe {
                family: FamilyId(0),
                candidate: CandidateKey(1),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: 2,
                failed: false,
                progress: None,
            },
            ScheduledProbe {
                family: FamilyId(16),
                candidate: CandidateKey(2),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: u64::MAX,
                failed: false,
                progress: None,
            },
            ScheduledProbe {
                family: FamilyId(PROBE_FAMILY_TAG),
                candidate: CandidateKey(3),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: 100,
                failed: false,
                progress: None,
            },
        ];
        // Under u64::MAX cap, `2 + u64::MAX` overflows `checked_add` and rejects `u64::MAX`.
        assert_eq!(admissible_probe_total(&probes, u64::MAX, u64::MAX), 2);
    }

    #[test]
    fn run_capped_panic_unwinds_and_settles_child_spend() {
        let mut parent = AttemptBudget::new(ProofWork::UNLIMITED, u64::MAX);
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = parent.run_capped(
                ProofWork {
                    checker_work: 10,
                    ..ProofWork::default()
                },
                40,
                |child| {
                    child
                        .reserve(
                            ProofWork {
                                checker_work: 7,
                                ..ProofWork::default()
                            },
                            Peaks {
                                live_nodes: 13,
                                retained_bytes: 29,
                            },
                        )
                        .expect("reserve");
                    panic!("simulated unwind");
                },
            );
        }));
        assert!(res.is_err());
        assert_eq!(parent.spent().checker_work, 7);
        assert_eq!(parent.peaks().live_nodes, 13);
        assert_eq!(parent.peaks().retained_bytes, 29);
    }

    #[test]
    fn stage1_zero_work_settlement_after_wall_and_depth_error_accounting() {
        use super::super::ice::{DfaIdentity, IceConstraint, IceLimits, PointOrigin};
        use super::super::refinement::refine_with_horn_and_widening_measured;

        let dfa = DfaIdentity {
            spec_id: 3,
            content_hash: 0x33,
        };
        let mut store = IceConstraintStore::new(dfa, 1, 2, IceLimits::default()).expect("store");
        let p0 = store
            .add_point(
                PhaseKey(0),
                None,
                &[0],
                &[],
                Some(true),
                PointOrigin::EntryReplay(1),
            )
            .expect("p0");
        store
            .add_constraint(
                store.current_stamp(),
                IceConstraint::MustContain {
                    point: p0,
                    class: StateId(0),
                    evidence_id: 1,
                },
            )
            .expect("must");
        let (outcome, work) = store
            .stage1_close_with_work(&[Some(StateId(0))], &[], 0)
            .expect("zero max_work");
        assert_eq!(work, 0);
        assert_eq!(
            outcome,
            super::super::ice::Stage1Outcome::BudgetExhausted { work: 0 }
        );

        // Post-execution settlement still debits completed work even after wall deadline expired.
        let expired_cfg = BlindEngineConfig {
            max_work_units: 100,
            max_wall_ms: 0,
            ..BlindEngineConfig::default()
        };
        let mut st = dummy_state(&expired_cfg);
        let mut rem = 50u64;
        assert!(!st.charge_work_within(7, &mut rem));
        assert_eq!(st.metrics.work_units, 0);
        assert!(!st.settle_work_within(7, &mut rem));
        assert_eq!(st.metrics.work_units, 7);
        assert_eq!(rem, 43);

        // Continuation stage guard stops cleanly before FinishCompiler when unit_rem hits zero.
        let mut zero_rem = 0u64;
        let ok_cfg = BlindEngineConfig::default();
        let mut st_ok = dummy_state(&ok_cfg);
        assert!(!continuation_stage_ready(
            &mut st_ok,
            &mut zero_rem,
            "finish compiler init"
        ));
        assert_eq!(st_ok.metrics.failed_attempts, 1);

        // Stage 2 depth_and_cost_bounded failure debits eval_rem.
        let mut deep = PredicateExpr::ByteZero { slot: 0 };
        for _ in 0..40 {
            deep = PredicateExpr::Not(Box::new(deep));
        }
        let tiny_cfg = BlindEngineConfig {
            ice_horn: true,
            max_work_units: 5,
            max_wall_ms: 5_000,
            ..BlindEngineConfig::default()
        };
        let mut st_ice = dummy_state(&tiny_cfg);
        st_ice.ice_horn = Some(IceHornInput {
            store: &store,
            stage1_classifier: None,
            stage1_feature_evals: &[],
            initial_features: std::slice::from_ref(&deep),
            extra_byte_values: &[],
            reachable_states: &[],
            refinement_config: RefinementConfig::default(),
            correlation: None,
        });
        let (disp, _) = run_ice_horn_step(&mut st_ice, false, 5);
        assert_eq!(disp, Disposition::Exhausted(Resource::ConcreteSteps));
        assert_eq!(st_ice.metrics.work_units, 5);
        assert_eq!(st_ice.metrics.failed_attempts, 1);

        // Stage 3 retains accumulated measured work even when ExpressionDepthExceeded is raised.
        let (res, used) = refine_with_horn_and_widening_measured(
            &store,
            &[deep],
            &[],
            &[],
            RefinementConfig::default(),
        );
        assert!(matches!(
            res,
            Err(super::super::ice::IceError::ExpressionDepthExceeded)
        ));
        assert!(used > 0);

        // Stage 1 validation error path retains measured work rather than discarding it.
        let (err_res, err_work) = refine_stage1_measured(&store, &[Some(StateId(9))], &[], 100);
        assert!(matches!(
            err_res,
            Err(super::super::ice::IceError::StateOutOfRange(StateId(9)))
        ));
        assert_eq!(err_work, 1);

        // Empty-store Stage 2 charges only inspection `nodes` (no artificial `.max(1)` point floor).
        let empty_store = IceConstraintStore::new(dfa, 1, 2, IceLimits::default()).expect("empty");
        let empty_cfg = BlindEngineConfig {
            ice_horn: true,
            max_work_units: 100,
            max_wall_ms: 5_000,
            ..BlindEngineConfig::default()
        };
        let mut st_empty = dummy_state(&empty_cfg);
        let empty_features = [PredicateExpr::ByteZero { slot: 0 }];
        st_empty.ice_horn = Some(IceHornInput {
            store: &empty_store,
            stage1_classifier: None,
            stage1_feature_evals: &[],
            initial_features: &empty_features,
            extra_byte_values: &[],
            reachable_states: &[],
            refinement_config: RefinementConfig::default(),
            correlation: None,
        });
        let (empty_disp, _) = run_ice_horn_step(&mut st_empty, false, 100);
        assert_eq!(empty_disp, Disposition::Finished);
        // 1 (entry) + 1 (inspection node; 0 points * 1 = 0) + 2 (Horn: 1 eval + 1 active).
        assert_eq!(st_empty.metrics.work_units, 4);
    }

    #[test]
    fn memo_hit_at_exact_max_word_bytes_succeeds_without_new_retention() {
        let store = EvidenceStore::new(
            ExperimentScope {
                problem: ProblemId(1),
                entry: 0x1000,
                memory: 1,
                environment: 1,
                domain: 1,
                phase: PhaseKey(0),
                observation: ObservationKey(1),
            },
            Epochs::default(),
            64,
            4096,
        )
        .expect("store");
        let mut oracle = |_w: &[u8]| MembershipOutcome::Rejected;
        let cfg = BlindEngineConfig {
            residual_lstar: true,
            max_work_units: 512,
            max_queries: 512,
            max_wall_ms: 5_000,
            ..BlindEngineConfig::default()
        };
        let mut state = EngineState {
            start: Instant::now(),
            config: &cfg,
            scope: store.view().scope(),
            epochs: Epochs::default(),
            metrics: BlindEngineMetrics::default(),
            milestones: Vec::new(),
            discovered_suffixes: 0,
            learned_predicates: 0,
            scheduler_batches: 0,
            stop_reason: None,
            proved_summary: None,
            proved_conditional: None,
            deferred_memberships: Vec::new(),
            deferred_failures: Vec::new(),
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &[vec![0u8]],
                learning_budget: LearningBudget {
                    max_word_bytes: 256,
                    ..LearningBudget::default()
                },
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
        };
        let (disp, _) = run_residual_step(&mut state, store.view(), true, 512, 512);
        assert_eq!(disp, Disposition::Finished);
        assert!(state.stop_reason.is_none());
    }
}
