//! Bounded adaptive search (§4d.9). Worker count changes execution only. Each
//! logical epoch reads one immutable evidence view, reserves disjoint envelopes
//! and publishes results in WorkId order, never in completion order.
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::OnceLock,
    thread,
};

use super::{
    ContextKey,
    evidence_bus::{
        Evidence, EvidenceError, EvidenceId, EvidenceStore, EvidenceView, FailureKey, Retention,
    },
    portfolio::{CandidateKey, DiscoveryReport},
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(usize)]
pub enum Resource {
    AnalysisEdges,
    TransitionNodes,
    ConcreteSteps,
    MembershipQueries,
    RetainedStateBytes,
    FeatureWordOps,
    NormalizationWork,
    AlgebraWork,
    SatGates,
    CdclTicks,
    ProofNodes,
    CertificateBytes,
    CheckerWork,
}

impl Resource {
    pub const ALL: [Self; 13] = [
        Self::AnalysisEdges,
        Self::TransitionNodes,
        Self::ConcreteSteps,
        Self::MembershipQueries,
        Self::RetainedStateBytes,
        Self::FeatureWordOps,
        Self::NormalizationWork,
        Self::AlgebraWork,
        Self::SatGates,
        Self::CdclTicks,
        Self::ProofNodes,
        Self::CertificateBytes,
        Self::CheckerWork,
    ];
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Work([u64; Resource::ALL.len()]);

impl Work {
    pub const ZERO: Self = Self::all(0);

    pub const fn all(value: u64) -> Self {
        Self([value; Resource::ALL.len()])
    }

    pub const fn with(mut self, dimension: Resource, value: u64) -> Self {
        self.0[dimension as usize] = value;
        self
    }

    pub const fn get(self, dimension: Resource) -> u64 {
        self.0[dimension as usize]
    }

    fn exceeds(self, cap: Self) -> Option<Resource> {
        Resource::ALL
            .into_iter()
            .find(|&r| self.get(r) > cap.get(r))
    }

    fn normalized(self, quantum: Self) -> u64 {
        Resource::ALL
            .into_iter()
            .map(|r| {
                let units = u128::from(self.get(r)) * 1024;
                units.div_ceil(u128::from(quantum.get(r).max(1))).min(1024) as u64
            })
            .sum()
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(usize)]
pub enum Pool {
    Falsification,
    Closure,
    Replay,
    Certification,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Stage {
    RecoverTransition,
    SelectCoordinates,
    GenerateProbes,
    ExecuteProbes,
    FitCandidate,
    CompileContinuation,
    RefineInvariant,
    CheckObligation(u64),
    ReplayCounterexample,
    ProduceCertificate,
    CheckCertificate,
}

impl Stage {
    fn pool(self) -> Pool {
        match self {
            Self::RecoverTransition
            | Self::SelectCoordinates
            | Self::GenerateProbes
            | Self::ExecuteProbes
            | Self::FitCandidate => Pool::Falsification,
            Self::CompileContinuation | Self::RefineInvariant | Self::CheckObligation(_) => {
                Pool::Closure
            }
            Self::ReplayCounterexample => Pool::Replay,
            Self::ProduceCertificate | Self::CheckCertificate => Pool::Certification,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Ledger {
    pub limit: Work,
    pub cumulative: Work,
    pub live_bytes: u64,
    pub high_water_bytes: u64,
    /// Missing seed history makes failure novelty uncertain, not work infeasible.
    pub novelty_seed_skipped: bool,
    held: [Work; 4],
    reserved: [Work; 4],
}

impl Ledger {
    fn new(limit: Work, held: [Work; 4]) -> Result<Self, Resource> {
        for r in Resource::ALL {
            let total: u128 = held.iter().map(|w| u128::from(w.get(r))).sum();
            if total > u128::from(limit.get(r)) {
                return Err(r);
            }
        }
        Ok(Self {
            limit,
            held,
            reserved: [Work::ZERO; 4],
            cumulative: Work::ZERO,
            live_bytes: 0,
            high_water_bytes: 0,
            novelty_seed_skipped: false,
        })
    }

    pub fn reserved(&self, r: Resource) -> u64 {
        self.reserved.iter().map(|w| w.get(r)).sum()
    }

    pub fn remaining(&self, r: Resource) -> u64 {
        let used = if r == Resource::RetainedStateBytes {
            self.live_bytes
        } else {
            self.cumulative.get(r)
        };
        self.limit
            .get(r)
            .saturating_sub(used)
            .saturating_sub(self.reserved(r))
    }

    /// A pool may use its own floor. Unowned allocations, such as seed keys
    /// for preloaded evidence, must leave every pool's floor intact.
    fn available(&self, r: Resource, owner: Option<Pool>) -> u64 {
        let mut available = self.remaining(r);
        for (p, reserve) in self.held.iter().enumerate() {
            if Some(p) != owner.map(|pool| pool as usize) {
                available = available
                    .saturating_sub(reserve.get(r).saturating_sub(self.reserved[p].get(r)));
            }
        }
        available
    }

    fn fits(&self, unit: &WorkUnit, quantum: Work) -> Result<(), Resource> {
        if let Some(r) = unit.allowance.exceeds(quantum) {
            return Err(r);
        }
        let owner = Some(unit.stage.pool());
        for r in Resource::ALL {
            if unit.allowance.get(r) > self.available(r, owner) {
                return Err(r);
            }
        }
        Ok(())
    }

    fn reserve(&mut self, unit: &WorkUnit) {
        let bucket = &mut self.reserved[unit.stage.pool() as usize];
        for r in Resource::ALL {
            // fits() checked every component before any component was modified.
            bucket.0[r as usize] += unit.allowance.get(r);
        }
    }

    fn release(&mut self, unit: &WorkUnit) {
        let bucket = &mut self.reserved[unit.stage.pool() as usize];
        for r in Resource::ALL {
            bucket.0[r as usize] -= unit.allowance.get(r);
        }
    }

    fn settle(&mut self, unit: &WorkUnit, spent: Work) {
        self.release(unit);
        let pool = unit.stage.pool() as usize;
        for r in Resource::ALL {
            let idx = r as usize;
            if r != Resource::RetainedStateBytes {
                self.held[pool].0[idx] = self.held[pool].get(r).saturating_sub(spent.get(r));
            }
            self.cumulative.0[idx] = self.cumulative.get(r).saturating_add(spent.get(r));
        }
    }

    fn charge_key(&mut self, additional: u64, unpublished: u64) {
        let memory = Resource::RetainedStateBytes as usize;
        self.cumulative.0[memory] = self.cumulative.0[memory].saturating_add(additional);
        self.live_bytes += KEY_BYTES;
        self.high_water_bytes = self
            .high_water_bytes
            .max(self.live_bytes.saturating_add(unpublished));
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct WorkId(pub u64);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FamilyId(pub u32);

/// The problem, image, phase and environment are fixed by the attempt's
/// EvidenceStore. A change to this key must describe a different proof attempt.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct AttemptKey {
    pub transition: u64,
    pub candidate: CandidateKey,
    pub context: ContextKey,
    pub strategy: u64,
    pub budget_class: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WorkUnit {
    pub id: WorkId,
    pub attempt: AttemptKey,
    pub family: FamilyId,
    pub stage: Stage,
    pub dependencies: Box<[WorkId]>,
    pub allowance: Work,
    pub complexity: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Disposition {
    Finished,
    Refuted,
    Unsupported,
    Exhausted(Resource),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Progress {
    Distinction(u64),
    ResolvedConflict(u64),
    ClosedObligation(u64),
}

/// At most one evidence record and one continuation per quantum. A continuation
/// is scheduled only in the next epoch and must have a new attempt fingerprint.
pub struct WorkResult {
    pub spent: Work,
    pub disposition: Disposition,
    pub progress: Option<Progress>,
    pub evidence: Option<(Evidence, Retention)>,
    pub continuation: Option<WorkUnit>,
}

impl WorkResult {
    fn evidence_bytes(&self) -> u64 {
        self.evidence.as_ref().map_or(0, |(evidence, _)| {
            u64::try_from(evidence.bytes()).unwrap_or(u64::MAX)
        })
    }

    pub fn finished(spent: Work) -> Self {
        Self {
            spent,
            disposition: Disposition::Finished,
            progress: None,
            evidence: None,
            continuation: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BatchProfile {
    pub batch_size: usize,
    /// Optional stack reservation for each physical worker, independent of the logical batch.
    pub worker_stack_bytes: Option<usize>,
    pub max_epochs: usize,
    pub max_items: usize,
    pub max_dependencies: usize,
    /// Resource envelope of *one* normalized slot, including exploration.
    pub quantum: Work,
    /// Zero disables exploration; the default reserves every fourth quantum.
    pub explore_every: usize,
    /// Protected resource floors, indexed by Pool.
    pub reserves: [Work; 4],
}

impl Default for BatchProfile {
    fn default() -> Self {
        Self {
            batch_size: 4,
            worker_stack_bytes: None,
            max_epochs: 256,
            max_items: 1024,
            max_dependencies: 32,
            quantum: Work::all(1 << 20),
            explore_every: 4,
            reserves: [Work::ZERO; 4],
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Limit {
    Resource(Resource),
    Epochs,
    WorkItems,
    Dependencies,
    EvidenceRecords,
    EvidenceBytes,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScheduleError {
    InvalidProfile,
    WorkerSpawn(std::io::ErrorKind),
    DuplicateId(WorkId),
    MissingDependency(WorkId),
    InvalidEvidence(EvidenceError),
    Overrun(WorkId, Resource),
    Limit(Limit),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stop {
    Drained,
    Blocked(WorkId),
    Exhausted { unit: Option<WorkId>, limit: Limit },
    Error(ScheduleError),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Epoch {
    pub dispatched: Vec<WorkId>,
    pub committed: Vec<(WorkId, Disposition)>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FamilyProgress {
    pub reusable_failures: u64,
    pub eliminated_candidates: u64,
    pub closed_obligations: u64,
    pub distinctions: u64,
    pub resolved_conflicts: u64,
    window: VecDeque<(u64, u64)>,
}

impl FamilyProgress {
    fn record(&mut self, event: Option<Progress>, fresh: bool, refuted: bool, cost: u64) {
        let mut reward = 0;
        if fresh {
            self.reusable_failures = self.reusable_failures.saturating_add(1);
            reward += 3;
        }
        if refuted {
            self.eliminated_candidates = self.eliminated_candidates.saturating_add(1);
            reward += 8;
        }
        match event {
            Some(Progress::ClosedObligation(_)) => {
                self.closed_obligations = self.closed_obligations.saturating_add(1);
                reward += 16;
            }
            Some(Progress::Distinction(_)) => {
                self.distinctions = self.distinctions.saturating_add(1);
                reward += 4;
            }
            Some(Progress::ResolvedConflict(_)) => {
                self.resolved_conflicts = self.resolved_conflicts.saturating_add(1);
                reward += 6;
            }
            None => {}
        }
        if self.window.len() == 32 {
            self.window.pop_front();
        }
        self.window.push_back((reward, cost));
    }

    /// Integer numerator and denominator of the complexity-penalized utility.
    /// 32 quanta, at most 27 reward and 13*1024 normalized cost apiece bound
    /// both cross-products far below i128::MAX even at u32::MAX complexity.
    pub fn utility(&self, complexity: u32) -> (i128, i128) {
        let reward: i128 = self.window.iter().map(|&(r, _)| i128::from(r)).sum();
        let cost = 1 + self
            .window
            .iter()
            .map(|&(_, c)| i128::from(c))
            .sum::<i128>();
        (reward * 1024 - i128::from(complexity) * cost, cost)
    }
}

const KEY_BYTES: u64 = size_of::<FailureKey>() as u64;

pub struct Scheduler {
    profile: BatchProfile,
    ledger: Ledger,
    pending: BTreeMap<WorkId, (usize, WorkUnit)>,
    attempts: BTreeSet<(AttemptKey, Stage)>,
    completed: BTreeMap<WorkId, Disposition>,
    progress: BTreeMap<FamilyId, FamilyProgress>,
    planned: BTreeSet<u64>,
    events: BTreeSet<Progress>,
    failures: BTreeSet<FailureKey>,
    owners: BTreeMap<EvidenceId, (Pool, u64)>,
    pool_bytes: [u64; 4],
    refuted: BTreeSet<CandidateKey>,
    cursor: Option<FamilyId>,
    exploration: Option<WorkId>,
    dispatched: usize,
}

impl Scheduler {
    pub fn new(limit: Work, profile: BatchProfile) -> Result<Self, ScheduleError> {
        if profile.batch_size == 0 {
            return Err(ScheduleError::InvalidProfile);
        }
        let ledger = Ledger::new(limit, profile.reserves)
            .map_err(|r| ScheduleError::Limit(Limit::Resource(r)))?;
        Ok(Self {
            profile,
            ledger,
            pending: BTreeMap::new(),
            attempts: BTreeSet::new(),
            completed: BTreeMap::new(),
            progress: BTreeMap::new(),
            planned: BTreeSet::new(),
            events: BTreeSet::new(),
            failures: BTreeSet::new(),
            owners: BTreeMap::new(),
            pool_bytes: [0; 4],
            refuted: BTreeSet::new(),
            cursor: None,
            exploration: None,
            dispatched: 0,
        })
    }

    /// Only obligations in the caller's initial plan can earn closure credit.
    /// Duplicate attempts, even with new ordinals or families, return false.
    pub fn enqueue(&mut self, unit: WorkUnit) -> Result<bool, ScheduleError> {
        let stage = unit.stage;
        let added = self.admit(unit)?;
        if added && let Stage::CheckObligation(id) = stage {
            self.planned.insert(id);
        }
        Ok(added)
    }

    fn admit(&mut self, unit: WorkUnit) -> Result<bool, ScheduleError> {
        if self.attempts.contains(&(unit.attempt, unit.stage)) {
            return Ok(false);
        }
        if self.attempts.len() >= self.profile.max_items {
            return Err(ScheduleError::Limit(Limit::WorkItems));
        }
        if unit.dependencies.len() > self.profile.max_dependencies {
            return Err(ScheduleError::Limit(Limit::Dependencies));
        }
        if self.pending.contains_key(&unit.id) || self.completed.contains_key(&unit.id) {
            return Err(ScheduleError::DuplicateId(unit.id));
        }
        for &id in &unit.dependencies {
            if !self.pending.contains_key(&id) && !self.completed.contains_key(&id) {
                return Err(ScheduleError::MissingDependency(id));
            }
        }
        let ordinal = self.attempts.len();
        self.attempts.insert((unit.attempt, unit.stage));
        self.progress.entry(unit.family).or_default();
        self.pending.insert(unit.id, (ordinal, unit));
        Ok(true)
    }

    fn priority(&self, a: &(usize, WorkUnit), b: &(usize, WorkUnit), explore: bool) -> Ordering {
        let (x, y) = (&a.1, &b.1);
        let primary = if explore {
            let order = |f| (self.cursor.is_some_and(|last| f <= last), f);
            order(x.family).cmp(&order(y.family))
        } else {
            let (xn, xd) = self.progress[&x.family].utility(x.complexity);
            let (yn, yd) = self.progress[&y.family].utility(y.complexity);
            (yn * xd).cmp(&(xn * yd))
        };
        primary.then_with(|| {
            (x.family, x.attempt.candidate, x.stage, a.0).cmp(&(
                y.family,
                y.attempt.candidate,
                y.stage,
                b.0,
            ))
        })
    }

    fn preferred(&self, explore: bool, skip: Option<WorkId>) -> Result<WorkId, Stop> {
        let mut exhausted = None;
        let mut blocked = None;
        let best = self
            .pending
            .values()
            .filter(|(_, u)| {
                if Some(u.id) == skip {
                    return false;
                }
                if !u
                    .dependencies
                    .iter()
                    .all(|id| self.completed.get(id) == Some(&Disposition::Finished))
                {
                    blocked.get_or_insert(Stop::Blocked(u.id));
                    return false;
                }
                if let Err(r) = self.ledger.fits(u, self.profile.quantum) {
                    exhausted.get_or_insert(Stop::Exhausted {
                        unit: Some(u.id),
                        limit: Limit::Resource(r),
                    });
                    return false;
                }
                true
            })
            .min_by(|a, b| self.priority(a, b, explore));
        best.map(|(_, u)| u.id)
            .ok_or_else(|| exhausted.or(blocked).unwrap_or(Stop::Drained))
    }

    /// Keep the round-robin choice stable across epochs. Reserve its complete
    /// envelope while picking exploitation work, even with a batch size of one.
    /// If there isn't room for both, exploration runs early rather than starving.
    fn next_slot(&mut self) -> Result<WorkId, Stop> {
        let interval = self.profile.explore_every;
        let due = interval != 0 && self.dispatched.saturating_add(1).is_multiple_of(interval);
        let best = self.preferred(due, None)?;
        if interval == 0 {
            return Ok(best);
        }
        let family = self.pending[&best].1.family;
        self.cursor.get_or_insert(family);
        if self.exploration.is_none() && !due {
            let next = self.preferred(true, None)?;
            if Some(self.pending[&next].1.family) != self.cursor {
                self.exploration = Some(next);
            }
        }
        let selected = match self.exploration {
            Some(target) if !due && target != best => {
                let reserved = &self.pending[&target].1;
                self.ledger.reserve(reserved);
                let choice = self.preferred(false, Some(target)).unwrap_or(target);
                self.ledger.release(reserved);
                choice
            }
            Some(target) => target,
            None => best,
        };
        if due || self.exploration == Some(selected) {
            self.cursor = Some(self.pending[&selected].1.family);
            self.exploration = None;
        }
        Ok(selected)
    }

    fn select(&mut self) -> Result<Vec<WorkUnit>, Stop> {
        let mut batch = Vec::new();
        while batch.len() < self.profile.batch_size && !self.pending.is_empty() {
            let id = match self.next_slot() {
                Ok(id) => id,
                Err(stop) if batch.is_empty() => return Err(stop),
                Err(_) => break,
            };
            if let Some((_, unit)) = self.pending.remove(&id) {
                self.ledger.reserve(&unit);
                self.dispatched = self.dispatched.saturating_add(1);
                batch.push(unit);
            }
        }
        Ok(batch)
    }

    /// Pre-existing evidence is unowned. Each publication owns its net growth
    /// plus any previously owned storage it replaced. Recompute floors from
    /// live occupancy, including bytes above the original floor.
    fn retain(
        &mut self,
        pool: Pool,
        id: EvidenceId,
        evicted: Vec<EvidenceId>,
        before: u64,
        after: u64,
    ) {
        let mut baseline = before;
        for victim in evicted {
            if let Some((owner, bytes)) = self.owners.remove(&victim) {
                baseline -= bytes;
                self.pool_bytes[owner as usize] -= bytes;
            }
        }
        let owned = after.saturating_sub(baseline);
        if owned != 0 {
            self.owners.insert(id, (pool, owned));
            self.pool_bytes[pool as usize] += owned;
        }
        self.ledger.live_bytes = self.ledger.live_bytes - before + after;
        let memory = Resource::RetainedStateBytes;
        for (i, held) in self.ledger.held.iter_mut().enumerate() {
            held.0[memory as usize] = self.profile.reserves[i]
                .get(memory)
                .saturating_sub(self.pool_bytes[i]);
        }
    }

    fn publish(
        &mut self,
        store: &mut EvidenceStore,
        unit: &WorkUnit,
        result: WorkResult,
        record: u64,
        unpublished: u64,
        protected: &std::collections::BTreeMap<EvidenceId, usize>,
    ) -> Result<(), Stop> {
        let exhausted = |limit| Stop::Exhausted {
            unit: Some(unit.id),
            limit,
        };
        if let Some(r) = result.spent.exceeds(unit.allowance) {
            return Err(Stop::Error(ScheduleError::Overrun(unit.id, r)));
        }
        let mut fresh = false;
        let mut refuted = false;
        let mut duplicate = false;
        let mut charged = result.spent;
        if let Some((evidence, tier)) = result.evidence {
            let failure = if let Evidence::Failure(f) = &evidence {
                Some((FailureKey::of(f), f.candidate()))
            } else {
                None
            };
            let memory = Resource::RetainedStateBytes;
            // An unindexed seed can be evicted and then replayed under another
            // candidate. Keep accepting evidence, but never reward uncertain novelty.
            let novel = !self.ledger.novelty_seed_skipped
                && failure.is_some_and(|(key, _)| !self.failures.contains(&key));
            if novel {
                if unit.allowance.get(memory).saturating_sub(record) < KEY_BYTES
                    || self.ledger.remaining(memory).saturating_sub(unpublished) < KEY_BYTES
                {
                    return Err(exhausted(Limit::Resource(memory)));
                }
                // Scratch has already been settled; only the additional peak
                // of the persistent record and key is new work.
                charged = charged.with(memory, charged.get(memory).max(record + KEY_BYTES));
            }
            let before = u64::try_from(store.retained_bytes()).unwrap_or(u64::MAX);
            let (admission, evicted) = store
                .insert_tracked_preserving(evidence, tier, protected)
                .map_err(|e| match e {
                    EvidenceError::Records => exhausted(Limit::EvidenceRecords),
                    EvidenceError::Bytes => exhausted(Limit::EvidenceBytes),
                    EvidenceError::Stale
                    | EvidenceError::WrongScope
                    | EvidenceError::InvalidDependency => {
                        Stop::Error(ScheduleError::InvalidEvidence(e))
                    }
                })?;
            let pool = unit.stage.pool();
            duplicate = !admission.inserted;
            if let Some((key, candidate)) = failure {
                if novel {
                    self.ledger
                        .charge_key(charged.get(memory) - result.spent.get(memory), unpublished);
                    self.pool_bytes[pool as usize] += KEY_BYTES;
                    self.failures.insert(key);
                }
                fresh = novel && admission.inserted;
                duplicate = !fresh;
                refuted = fresh
                    && candidate == unit.attempt.candidate
                    && result.disposition == Disposition::Refuted
                    && self.refuted.insert(candidate);
            }
            let after = u64::try_from(store.retained_bytes()).unwrap_or(u64::MAX);
            self.retain(pool, admission.id, evicted, before, after);
            self.ledger.high_water_bytes = self.ledger.high_water_bytes.max(self.ledger.live_bytes);
        }
        let progress = result.progress.filter(|&event| {
            let permitted = match event {
                Progress::ClosedObligation(id) => {
                    unit.stage == Stage::CheckObligation(id)
                        && self.planned.contains(&id)
                        && result.disposition == Disposition::Finished
                }
                Progress::Distinction(_) | Progress::ResolvedConflict(_) => !duplicate,
            };
            permitted && self.events.insert(event)
        });
        self.progress.entry(unit.family).or_default().record(
            progress,
            fresh,
            refuted,
            charged.normalized(self.profile.quantum),
        );
        if let Disposition::Exhausted(r) = result.disposition {
            return Err(exhausted(Limit::Resource(r)));
        }
        if let Some(next) = result.continuation {
            self.admit(next).map_err(|e| {
                if let ScheduleError::Limit(limit) = e {
                    exhausted(limit)
                } else {
                    Stop::Error(e)
                }
            })?;
        }
        Ok(())
    }

    /// Each operation is atomic within its advertised allowance. No retries:
    /// every dispatch removes a distinct admitted attempt, and both admissions
    /// and epochs are capped even for zero-cost, endlessly spawning producers.
    pub fn run(
        mut self,
        store: &mut EvidenceStore,
        workers: usize,
        execute: impl Fn(&WorkUnit, EvidenceView<'_>) -> WorkResult + Sync,
    ) -> DiscoveryReport {
        let mut epochs = Vec::new();
        let memory = Resource::RetainedStateBytes;
        let initial_bytes = u64::try_from(store.retained_bytes()).unwrap_or(u64::MAX);
        self.ledger.live_bytes = initial_bytes;
        self.ledger.high_water_bytes = initial_bytes;
        if workers != 0
            && !self.pending.is_empty()
            && self.ledger.live_bytes <= self.ledger.limit.get(memory)
        {
            for (_, evidence) in store.view().records() {
                if let Evidence::Failure(failure) = evidence {
                    let key = FailureKey::of(failure);
                    if !self.failures.contains(&key) {
                        if self.ledger.available(memory, None) < KEY_BYTES {
                            // Partial history cannot establish novelty. Discard
                            // it before dispatch, preserving work and peak usage
                            // but releasing every byte of the temporary index.
                            self.failures.clear();
                            self.ledger.live_bytes = initial_bytes;
                            self.ledger.novelty_seed_skipped = true;
                            break;
                        }
                        self.ledger.charge_key(KEY_BYTES, 0);
                        self.failures.insert(key);
                    }
                }
            }
        }
        let stop = loop {
            if workers == 0 {
                break Stop::Error(ScheduleError::InvalidProfile);
            }
            if self.ledger.live_bytes > self.ledger.limit.get(memory) {
                break Stop::Exhausted {
                    unit: None,
                    limit: Limit::Resource(memory),
                };
            }
            if self.pending.is_empty() {
                break Stop::Drained;
            }
            if epochs.len() >= self.profile.max_epochs {
                break Stop::Exhausted {
                    unit: None,
                    limit: Limit::Epochs,
                };
            }
            let batch = match self.select() {
                Ok(batch) => batch,
                Err(stop) => break stop,
            };
            let mut epoch = Epoch {
                dispatched: batch.iter().map(|u| u.id).collect(),
                committed: Vec::new(),
            };
            let mut results = match execute_batch(
                &batch,
                store.view(),
                workers,
                self.profile.worker_stack_bytes,
                &execute,
            ) {
                Ok(results) => results,
                Err(error) => {
                    for unit in &batch {
                        self.ledger.release(unit);
                    }
                    break Stop::Error(error);
                }
            };
            results.sort_unstable_by_key(|(unit, _)| unit.id);
            let mut peak = self.ledger.live_bytes;
            let mut unpublished = 0u64;
            // All siblings have left pending. Make every completion visible
            // before admitting a continuation, regardless of sibling ID order.
            for (unit, result) in &mut results {
                let bytes = result.evidence_bytes();
                unpublished = unpublished.saturating_add(bytes);
                result.spent = result
                    .spent
                    .with(memory, result.spent.get(memory).max(bytes));
                peak = peak.saturating_add(result.spent.get(memory));
                self.ledger.settle(unit, result.spent);
                self.completed.insert(unit.id, result.disposition);
                epoch.committed.push((unit.id, result.disposition));
            }
            self.ledger.high_water_bytes = self.ledger.high_water_bytes.max(peak);
            let mut failure = None;
            let mut protected = std::collections::BTreeMap::<EvidenceId, usize>::new();
            for (_, result) in &results {
                if let Some((ev, _)) = &result.evidence
                    && let Some(parent) = ev.parent()
                {
                    *protected.entry(parent).or_default() += 1;
                }
            }
            // Scratch is gone, but each result still owns its evidence until
            // publication. Protect parents referenced by later siblings so an
            // earlier sibling cannot evict an ancestor used in the same epoch.
            for (unit, result) in results {
                if let Some((ev, _)) = &result.evidence
                    && let Some(parent) = ev.parent()
                    && let Some(count) = protected.get_mut(&parent)
                {
                    *count -= 1;
                    if *count == 0 {
                        protected.remove(&parent);
                    }
                }
                let record = result.evidence_bytes();
                if let Err(stop) = self.publish(store, unit, result, record, unpublished, &protected) {
                    failure.get_or_insert(stop);
                }
                unpublished = unpublished.saturating_sub(record);
            }
            epochs.push(epoch);
            if let Some(stop) = failure {
                break stop;
            }
        };
        DiscoveryReport {
            stop,
            epochs,
            ledger: self.ledger,
            progress: self.progress,
        }
    }
}

fn execute_batch<'a>(
    batch: &'a [WorkUnit],
    view: EvidenceView<'_>,
    workers: usize,
    stack: Option<usize>,
    execute: &(impl Fn(&WorkUnit, EvidenceView<'_>) -> WorkResult + Sync),
) -> Result<Vec<(&'a WorkUnit, WorkResult)>, ScheduleError> {
    let run = |unit: &'a WorkUnit| (unit, execute(unit, view));
    if workers == 1 || batch.len() == 1 {
        return Ok(batch.iter().map(run).collect());
    }
    let chunk_size = batch.len().div_ceil(workers.min(64));
    // No worker starts user work until all spawns have succeeded. On failure
    // release the waiting workers and return every unspent reservation.
    let start = OnceLock::new();
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in batch.chunks(chunk_size) {
            let builder = thread::Builder::new();
            let builder = if let Some(bytes) = stack {
                builder.stack_size(bytes)
            } else {
                builder
            };
            let gate = &start;
            match builder.spawn_scoped(scope, move || {
                if *gate.wait() {
                    chunk.iter().map(run).collect::<Vec<_>>()
                } else {
                    Vec::new()
                }
            }) {
                Ok(handle) => handles.push(handle),
                Err(error) => {
                    let _ = start.set(false);
                    return Err(ScheduleError::WorkerSpawn(error.kind()));
                }
            }
        }
        let _ = start.set(true);
        Ok(handles
            .into_iter()
            .flat_map(|handle| match handle.join() {
                Ok(results) => results,
                Err(panic) => std::panic::resume_unwind(panic),
            })
            .collect())
    })
}
