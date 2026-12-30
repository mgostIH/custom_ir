//! Relational ICE constraint store and Stage 1 monotone conjunctive
//! supporting-invariant closure (§4a.10, §5.18).
//!
//! All closure steps are purely concrete and monotone: removing a supporting
//! predicate only enlarges the accepted set, and every implication activation
//! records its derivation parent for conflict explanations. Overapproximated
//! or unknown-reachability transitions remain guarded and never enter the
//! unconditional implication worklist.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::dfa::StateId;
use super::reachability::ExclusionProof;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PhaseKey(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PointId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FeatureId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct IceConstraintId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ContextKey(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct InputBlockId(pub u64);

/// Matches `FrozenDfa::identity() -> (spec_id, content_hash)`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DfaIdentity {
    pub spec_id: u64,
    pub content_hash: u64,
}

/// Compact deterministic bitset over zero-based IDs.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct BitSet {
    words: Vec<u64>,
    len_bits: usize,
}

impl BitSet {
    pub fn new(len_bits: usize, fill: bool) -> Self {
        let word_count = len_bits.div_ceil(64);
        let fill_word = if fill { u64::MAX } else { 0 };
        let mut words = vec![fill_word; word_count];
        if fill {
            let rem = len_bits % 64;
            if rem != 0
                && let Some(last) = words.last_mut()
            {
                *last = (1u64 << rem) - 1;
            }
        }
        Self { words, len_bits }
    }

    pub fn len_bits(&self) -> usize {
        self.len_bits
    }

    pub fn get(&self, idx: usize) -> bool {
        if idx >= self.len_bits {
            return false;
        }
        (self.words[idx / 64] >> (idx % 64)) & 1 == 1
    }

    pub fn set(&mut self, idx: usize) {
        if idx < self.len_bits {
            self.words[idx / 64] |= 1u64 << (idx % 64);
        }
    }

    pub fn clear(&mut self, idx: usize) -> bool {
        if idx >= self.len_bits {
            return false;
        }
        let mask = 1u64 << (idx % 64);
        let word = &mut self.words[idx / 64];
        let was_set = (*word & mask) != 0;
        *word &= !mask;
        was_set
    }

    pub fn iter_ones(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for (wi, &word) in self.words.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                let idx = wi * 64 + bit;
                if idx < self.len_bits {
                    out.push(idx);
                }
                w &= w - 1;
            }
        }
        out
    }

    pub fn word_count(&self) -> usize {
        self.words.len()
    }

    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    pub fn count_ones(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }
}

/// Origin tag separating genuine entry replays from poisoned/arbitrary cut
/// states and unestablished overapproximation models.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PointOrigin {
    EntryReplay(u64),
    CutReplay(u64),
    PoisonedArbitrary(u64),
    SymbolicOverapproxModel(u64),
}

impl PointOrigin {
    pub fn is_entry_replay(self) -> bool {
        matches!(self, Self::EntryReplay(_))
    }

    pub fn is_poisoned(self) -> bool {
        matches!(self, Self::PoisonedArbitrary(_))
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ConstraintStamp {
    pub dfa: DfaIdentity,
    pub invariant_epoch: u64,
    pub suffix_epoch: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConcretePoint {
    pub id: PointId,
    pub phase: PhaseKey,
    pub exclusion_predicate: Option<u64>,
    pub machine: Box<[u8]>,
    pub imports: Box<[u8]>,
    pub observation: Option<bool>,
    pub origin: PointOrigin,
}

/// Distinguishes checked one-step transitions from guarded/unknown-reachability
/// transitions. Only `Established` edges enter the unconditional closure loop.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransitionEvidence {
    Established { step_id: u64 },
    GuardedOverapprox { guard_id: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IceEdge {
    pub source: PointId,
    pub destination: PointId,
    pub input: InputBlockId,
    pub source_class: StateId,
    pub destination_class: StateId,
    pub guard_context: ContextKey,
    pub transition_evidence: TransitionEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IceConstraint {
    MustContain {
        point: PointId,
        class: StateId,
        evidence_id: u64,
    },
    MayExclude {
        point: PointId,
        exclusion: ExclusionProof,
    },
    Implies(IceEdge),
    Forbidden {
        point: PointId,
        class: StateId,
        reason: &'static str,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StoredConstraint {
    pub id: IceConstraintId,
    pub dfa: DfaIdentity,
    pub invariant_epoch: u64,
    pub suffix_epoch: u64,
    pub constraint: IceConstraint,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IceLimits {
    pub max_points: usize,
    pub max_constraints: usize,
    pub max_features: usize,
    pub max_work: usize,
}

impl Default for IceLimits {
    fn default() -> Self {
        Self {
            max_points: 4096,
            max_constraints: 16_384,
            max_features: 256,
            max_work: 262_144,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IceError {
    CapacityExceeded(&'static str),
    UnknownPoint(PointId),
    StateOutOfRange(StateId),
    StaleEpoch(&'static str),
    ScopeMismatch(&'static str),
    TraceIdConflict(u64),
    ExpressionDepthExceeded,
    MalformedClassifier,
}

/// Derivation step explaining why a `(point, class)` membership became active.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ActivationReason {
    MustContain {
        constraint: IceConstraintId,
    },
    Implication {
        constraint: IceConstraintId,
        from_point: PointId,
        from_class: StateId,
        parent_node: usize,
    },
    WidenedSupport {
        phase: PhaseKey,
        class: StateId,
        removed_feature: Option<FeatureId>,
        trigger_node: Option<usize>,
    },
    ForbiddenSupportMatch {
        forbidden: IceConstraintId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DerivationStep {
    pub point: PointId,
    pub class: StateId,
    pub reason: ActivationReason,
}

/// Public trigger summary for a removed supporting predicate. Contains no
/// internal worklist node indices.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RemovalTrigger {
    MustContain(IceConstraintId),
    Implication {
        constraint: IceConstraintId,
        from_point: PointId,
        from_class: StateId,
    },
    WidenedSupport {
        phase: PhaseKey,
        class: StateId,
        removed_feature: Option<FeatureId>,
    },
    ForbiddenSupportMatch(IceConstraintId),
}

impl From<ActivationReason> for RemovalTrigger {
    fn from(reason: ActivationReason) -> Self {
        match reason {
            ActivationReason::MustContain { constraint } => Self::MustContain(constraint),
            ActivationReason::Implication {
                constraint,
                from_point,
                from_class,
                ..
            } => Self::Implication {
                constraint,
                from_point,
                from_class,
            },
            ActivationReason::WidenedSupport {
                phase,
                class,
                removed_feature,
                ..
            } => Self::WidenedSupport {
                phase,
                class,
                removed_feature,
            },
            ActivationReason::ForbiddenSupportMatch { forbidden } => {
                Self::ForbiddenSupportMatch(forbidden)
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PredicateRemoval {
    pub phase: PhaseKey,
    pub class: StateId,
    pub feature: FeatureId,
    pub point: PointId,
    pub trigger: RemovalTrigger,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stage1Outcome {
    Closed {
        /// Remaining supporting predicates per `(phase, class)`.
        kept_predicates: BTreeMap<(PhaseKey, StateId), Vec<FeatureId>>,
        accepted_memberships: usize,
        removals: Vec<PredicateRemoval>,
        work: usize,
    },
    ClassifierConflict {
        constraint: IceConstraintId,
        point: PointId,
        class: StateId,
        phase: PhaseKey,
    },
    ExcludedConflict {
        constraint: IceConstraintId,
        exclusion: IceConstraintId,
        point: PointId,
        class: StateId,
        phase: PhaseKey,
    },
    ForbiddenConflict {
        forbidden: IceConstraintId,
        point: PointId,
        class: StateId,
        derivation: Vec<DerivationStep>,
    },
    BudgetExhausted {
        work: usize,
    },
}

/// Persistent phase-indexed ICE constraint store.
///
/// Raw points and raw replay traces survive DFA revisions and suffix-epoch
/// bumps; DFA-labeled constraints (`MustContain`, `Implies`, `Forbidden`) are
/// invalidated on DFA change, and `MayExclude` constraints are invalidated on
/// invariant-epoch change.
#[derive(Clone, Debug)]
pub struct IceConstraintStore {
    dfa: DfaIdentity,
    domain_id: u64,
    retired_dfas: BTreeSet<DfaIdentity>,
    num_states: usize,
    invariant_epoch: u64,
    suffix_epoch: u64,
    limits: IceLimits,
    points: Vec<ConcretePoint>,
    raw_words: BTreeMap<u64, Box<[u8]>>,
    constraints: Vec<StoredConstraint>,
    active_must: Vec<usize>,
    active_implications: Vec<usize>,
    guarded_implications: Vec<usize>,
    active_forbidden: Vec<usize>,
    active_exclusions: Vec<usize>,
    invalidated_count: usize,
    next_constraint_id: u32,
}

impl IceConstraintStore {
    pub fn new(
        dfa: DfaIdentity,
        domain_id: u64,
        num_states: usize,
        limits: IceLimits,
    ) -> Result<Self, IceError> {
        if num_states == 0 {
            return Err(IceError::StateOutOfRange(StateId(0)));
        }
        Ok(Self {
            dfa,
            domain_id,
            retired_dfas: BTreeSet::new(),
            num_states,
            invariant_epoch: 0,
            suffix_epoch: 0,
            limits,
            points: Vec::new(),
            raw_words: BTreeMap::new(),
            constraints: Vec::new(),
            active_must: Vec::new(),
            active_implications: Vec::new(),
            guarded_implications: Vec::new(),
            active_forbidden: Vec::new(),
            active_exclusions: Vec::new(),
            invalidated_count: 0,
            next_constraint_id: 0,
        })
    }

    pub fn domain_id(&self) -> u64 {
        self.domain_id
    }

    pub fn current_stamp(&self) -> ConstraintStamp {
        ConstraintStamp {
            dfa: self.dfa,
            invariant_epoch: self.invariant_epoch,
            suffix_epoch: self.suffix_epoch,
        }
    }

    pub fn dfa(&self) -> DfaIdentity {
        self.dfa
    }

    pub fn num_states(&self) -> usize {
        self.num_states
    }

    pub fn invariant_epoch(&self) -> u64 {
        self.invariant_epoch
    }

    pub fn suffix_epoch(&self) -> u64 {
        self.suffix_epoch
    }

    pub fn limits(&self) -> IceLimits {
        self.limits
    }

    pub fn points(&self) -> &[ConcretePoint] {
        &self.points
    }

    pub fn point(&self, id: PointId) -> Option<&ConcretePoint> {
        self.points.get(id.0 as usize)
    }

    pub fn raw_words(&self) -> &BTreeMap<u64, Box<[u8]>> {
        &self.raw_words
    }

    pub fn invalidated_count(&self) -> usize {
        self.invalidated_count
    }

    pub fn active_must_count(&self) -> usize {
        self.active_must.len()
    }

    pub fn active_implication_count(&self) -> usize {
        self.active_implications.len()
    }

    pub fn guarded_implication_count(&self) -> usize {
        self.guarded_implications.len()
    }

    pub fn active_forbidden_count(&self) -> usize {
        self.active_forbidden.len()
    }

    pub fn active_exclusion_count(&self) -> usize {
        self.active_exclusions.len()
    }

    pub fn iter_active_must(&self) -> impl Iterator<Item = &StoredConstraint> {
        self.active_must.iter().map(|&i| &self.constraints[i])
    }

    pub fn iter_active_implications(&self) -> impl Iterator<Item = &StoredConstraint> {
        self.active_implications
            .iter()
            .map(|&i| &self.constraints[i])
    }

    pub fn iter_active_forbidden(&self) -> impl Iterator<Item = &StoredConstraint> {
        self.active_forbidden.iter().map(|&i| &self.constraints[i])
    }

    pub fn iter_active_exclusions(&self) -> impl Iterator<Item = &StoredConstraint> {
        self.active_exclusions.iter().map(|&i| &self.constraints[i])
    }

    pub fn active_must_constraints(&self) -> Vec<&StoredConstraint> {
        self.iter_active_must().collect()
    }

    pub fn active_implications(&self) -> Vec<&StoredConstraint> {
        self.iter_active_implications().collect()
    }

    pub fn guarded_implications(&self) -> Vec<&StoredConstraint> {
        self.guarded_implications
            .iter()
            .map(|&i| &self.constraints[i])
            .collect()
    }

    pub fn active_forbidden(&self) -> Vec<&StoredConstraint> {
        self.iter_active_forbidden().collect()
    }

    pub fn active_exclusions(&self) -> Vec<&StoredConstraint> {
        self.iter_active_exclusions().collect()
    }

    pub fn record_raw_word(&mut self, trace_id: u64, word: &[u8]) -> Result<(), IceError> {
        if let Some(existing) = self.raw_words.get(&trace_id) {
            return if &**existing == word {
                Ok(())
            } else {
                Err(IceError::TraceIdConflict(trace_id))
            };
        }
        if self.raw_words.len() >= self.limits.max_points {
            return Err(IceError::CapacityExceeded("raw trace capacity exceeded"));
        }
        self.raw_words.insert(trace_id, word.into());
        Ok(())
    }

    pub fn add_point(
        &mut self,
        phase: PhaseKey,
        exclusion_predicate: Option<u64>,
        machine: &[u8],
        imports: &[u8],
        observation: Option<bool>,
        origin: PointOrigin,
    ) -> Result<PointId, IceError> {
        if self.points.len() >= self.limits.max_points {
            return Err(IceError::CapacityExceeded("point capacity exceeded"));
        }
        let id = PointId(
            u32::try_from(self.points.len())
                .map_err(|_| IceError::CapacityExceeded("point ID overflow"))?,
        );
        self.points.push(ConcretePoint {
            id,
            phase,
            exclusion_predicate,
            machine: machine.into(),
            imports: imports.into(),
            observation,
            origin,
        });
        Ok(id)
    }

    pub fn add_constraint(
        &mut self,
        stamp: ConstraintStamp,
        constraint: IceConstraint,
    ) -> Result<IceConstraintId, IceError> {
        if stamp != self.current_stamp() {
            return Err(IceError::StaleEpoch("constraint stamp does not match active store stamp"));
        }
        if self.constraints.len() >= self.limits.max_constraints {
            return Err(IceError::CapacityExceeded("constraint capacity exceeded"));
        }
        let validate_point = |id: PointId, len: usize| {
            if (id.0 as usize) >= len {
                Err(IceError::UnknownPoint(id))
            } else {
                Ok(())
            }
        };
        let validate_state = |st: StateId, num_states: usize| {
            if (st.0 as usize) >= num_states {
                Err(IceError::StateOutOfRange(st))
            } else {
                Ok(())
            }
        };
        let id = IceConstraintId(self.next_constraint_id);
        let next_id = self
            .next_constraint_id
            .checked_add(1)
            .ok_or(IceError::CapacityExceeded("constraint ID overflow"))?;
        let idx = self.constraints.len();
        match &constraint {
            IceConstraint::MustContain { point, class, .. } => {
                validate_point(*point, self.points.len())?;
                validate_state(*class, self.num_states)?;
                self.active_must.push(idx);
            }
            IceConstraint::MayExclude { point, exclusion } => {
                validate_point(*point, self.points.len())?;
                let pt = &self.points[point.0 as usize];
                let key = exclusion.key();
                if key.phase_id != pt.phase.0
                    || key.domain_id != self.domain_id
                    || pt.exclusion_predicate != Some(key.predicate_id)
                {
                    return Err(IceError::ScopeMismatch(
                        "exclusion proof scope does not match point phase, domain, and predicate",
                    ));
                }
                if exclusion.invariant_epoch() != self.invariant_epoch {
                    return Err(IceError::StaleEpoch(
                        "exclusion proof invariant epoch does not match store epoch",
                    ));
                }
                self.active_exclusions.push(idx);
            }
            IceConstraint::Implies(edge) => {
                validate_point(edge.source, self.points.len())?;
                validate_point(edge.destination, self.points.len())?;
                validate_state(edge.source_class, self.num_states)?;
                validate_state(edge.destination_class, self.num_states)?;
                match edge.transition_evidence {
                    TransitionEvidence::Established { .. } => self.active_implications.push(idx),
                    TransitionEvidence::GuardedOverapprox { .. } => {
                        self.guarded_implications.push(idx)
                    }
                }
            }
            IceConstraint::Forbidden { point, class, .. } => {
                validate_point(*point, self.points.len())?;
                validate_state(*class, self.num_states)?;
                self.active_forbidden.push(idx);
            }
        }
        self.next_constraint_id = next_id;
        self.constraints.push(StoredConstraint {
            id,
            dfa: self.dfa,
            invariant_epoch: self.invariant_epoch,
            suffix_epoch: self.suffix_epoch,
            constraint,
        });
        Ok(id)
    }

    /// Monotonically advances the invariant epoch, retiring and reclaiming
    /// invalidated exclusions while retaining raw points, traces, and active
    /// non-exclusion constraints.
    pub fn advance_invariant_epoch(&mut self, next: u64) -> Result<(), IceError> {
        if next <= self.invariant_epoch {
            return Err(IceError::StaleEpoch("invariant epoch must strictly increase"));
        }
        self.invariant_epoch = next;
        self.invalidated_count = self
            .invalidated_count
            .saturating_add(self.active_exclusions.len());
        self.active_exclusions.clear();
        self.compact_active_constraints();
        Ok(())
    }

    fn compact_active_constraints(&mut self) {
        let mut live_indices: BTreeSet<usize> = BTreeSet::new();
        live_indices.extend(self.active_must.iter().copied());
        live_indices.extend(self.active_implications.iter().copied());
        live_indices.extend(self.guarded_implications.iter().copied());
        live_indices.extend(self.active_forbidden.iter().copied());
        live_indices.extend(self.active_exclusions.iter().copied());
        if live_indices.len() == self.constraints.len() {
            return;
        }
        let old = std::mem::take(&mut self.constraints);
        let mut new_must = Vec::new();
        let mut new_imp = Vec::new();
        let mut new_guarded = Vec::new();
        let mut new_forb = Vec::new();
        let mut new_excl = Vec::new();
        for (old_idx, stored) in old.into_iter().enumerate() {
            if !live_indices.contains(&old_idx) {
                continue;
            }
            let new_idx = self.constraints.len();
            match &stored.constraint {
                IceConstraint::MustContain { .. } => new_must.push(new_idx),
                IceConstraint::MayExclude { .. } => new_excl.push(new_idx),
                IceConstraint::Implies(edge) => match edge.transition_evidence {
                    TransitionEvidence::Established { .. } => new_imp.push(new_idx),
                    TransitionEvidence::GuardedOverapprox { .. } => new_guarded.push(new_idx),
                },
                IceConstraint::Forbidden { .. } => new_forb.push(new_idx),
            }
            self.constraints.push(stored);
        }
        self.active_must = new_must;
        self.active_implications = new_imp;
        self.guarded_implications = new_guarded;
        self.active_forbidden = new_forb;
        self.active_exclusions = new_excl;
    }

    /// Monotonically advances the suffix epoch while retaining raw points,
    /// traces, and DFA labels.
    pub fn advance_suffix_epoch(&mut self, next: u64) -> Result<(), IceError> {
        if next <= self.suffix_epoch {
            return Err(IceError::StaleEpoch("suffix epoch must strictly increase"));
        }
        self.suffix_epoch = next;
        Ok(())
    }

    /// Installs a revised frozen DFA, transitively invalidating all prior
    /// DFA-labeled constraints while retaining raw concrete points and raw
    /// entry-replay words/traces. Rejects unchanged/retired DFAs, zero-state
    /// automata, and overflowing epoch counters.
    pub fn revise_dfa(&mut self, new_dfa: DfaIdentity, new_num_states: usize) -> Result<(), IceError> {
        if new_num_states == 0 {
            return Err(IceError::StateOutOfRange(StateId(0)));
        }
        if new_dfa == self.dfa || self.retired_dfas.contains(&new_dfa) {
            return Err(IceError::StaleEpoch("revised DFA identity already used"));
        }
        let next_inv = self
            .invariant_epoch
            .checked_add(1)
            .ok_or(IceError::CapacityExceeded("invariant epoch overflow"))?;
        let next_suf = self
            .suffix_epoch
            .checked_add(1)
            .ok_or(IceError::CapacityExceeded("suffix epoch overflow"))?;
        self.retired_dfas.insert(self.dfa);
        self.dfa = new_dfa;
        self.num_states = new_num_states;
        self.invariant_epoch = next_inv;
        self.suffix_epoch = next_suf;
        let cleared = self
            .active_must
            .len()
            .saturating_add(self.active_implications.len())
            .saturating_add(self.guarded_implications.len())
            .saturating_add(self.active_forbidden.len())
            .saturating_add(self.active_exclusions.len());
        self.invalidated_count = self.invalidated_count.saturating_add(cleared);
        self.active_must.clear();
        self.active_implications.clear();
        self.guarded_implications.clear();
        self.active_forbidden.clear();
        self.active_exclusions.clear();
        // Reclaim invalidated storage while keeping `next_constraint_id` monotone.
        self.constraints.clear();
        Ok(())
    }

    /// Runs Stage 1 monotone conjunctive closure (§4a.10) against a fixed
    /// classifier assignment `classifier[point] -> Option<StateId>` and a
    /// pre-evaluated feature bitset vector `feature_evals[feature_id]` indexed
    /// by `PointId`.
    ///
    /// Note: removing a predicate from `K_{phase, q}` can enlarge `R_{phase, q}`
    /// to accept additional source points of unconditional implications, so
    /// every predicate removal rechecks implication sources indexed by
    /// `(phase, q)`.
    pub fn stage1_close(
        &self,
        classifier: &[Option<StateId>],
        feature_evals: &[BitSet],
    ) -> Result<Stage1Outcome, IceError> {
        self.stage1_close_with_work(classifier, feature_evals, self.limits.max_work)
            .map(|(outcome, _)| outcome)
    }

    /// Bounded variant of [`Self::stage1_close`] capping work at
    /// `max_work.min(self.limits.max_work)` and returning measured work on every outcome.
    pub fn stage1_close_with_work(
        &self,
        classifier: &[Option<StateId>],
        feature_evals: &[BitSet],
        max_work: usize,
    ) -> Result<(Stage1Outcome, usize), IceError> {
        let (res, work) = self.stage1_close_measured(classifier, feature_evals, max_work);
        res.map(|outcome| (outcome, work))
    }

    /// Internal variant returning accumulated measured work even on validation
    /// errors (`StateOutOfRange` / `MalformedClassifier`).
    pub(crate) fn stage1_close_measured(
        &self,
        classifier: &[Option<StateId>],
        feature_evals: &[BitSet],
        max_work: usize,
    ) -> (Result<Stage1Outcome, IceError>, usize) {
        let mut work = 0usize;
        let res = self.stage1_close_inner(classifier, feature_evals, max_work, &mut work);
        (res, work)
    }

    fn stage1_close_inner(
        &self,
        classifier: &[Option<StateId>],
        feature_evals: &[BitSet],
        max_work: usize,
        work: &mut usize,
    ) -> Result<Stage1Outcome, IceError> {
        let num_points = self.points.len();
        let num_features = feature_evals.len();
        if classifier.len() != num_points {
            return Err(IceError::MalformedClassifier);
        }
        if num_features > self.limits.max_features {
            return Err(IceError::CapacityExceeded("feature count exceeds limit"));
        }
        let limit = max_work.min(self.limits.max_work);
        let charge = |work: &mut usize, n: usize| -> bool {
            if let Some(next) = work.checked_add(n)
                && next <= limit
            {
                *work = next;
                true
            } else {
                false
            }
        };

        for &entry in classifier {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            if let Some(st) = entry
                && (st.0 as usize) >= self.num_states
            {
                return Err(IceError::StateOutOfRange(st));
            }
        }
        for eval in feature_evals {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            if eval.len_bits() != num_points {
                return Err(IceError::MalformedClassifier);
            }
        }

        let mut excluded: BTreeMap<PointId, IceConstraintId> = BTreeMap::new();
        for &idx in &self.active_exclusions {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let stored = &self.constraints[idx];
            if let IceConstraint::MayExclude { point, exclusion } = &stored.constraint {
                let pt = &self.points[point.0 as usize];
                let key = exclusion.key();
                if key.phase_id == pt.phase.0
                    && key.domain_id == self.domain_id
                    && pt.exclusion_predicate == Some(key.predicate_id)
                    && exclusion.invariant_epoch() == self.invariant_epoch
                {
                    excluded.entry(*point).or_insert(stored.id);
                }
            }
        }

        let mut forbidden: BTreeMap<(PointId, StateId), IceConstraintId> = BTreeMap::new();
        for &idx in &self.active_forbidden {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let stored = &self.constraints[idx];
            if let IceConstraint::Forbidden { point, class, .. } = stored.constraint {
                forbidden.entry((point, class)).or_insert(stored.id);
            }
        }

        // Index unconditional implication edges by (source point, source class)
        // AND by (source phase, source class) for enlargement rechecks.
        let mut by_src_pc: BTreeMap<(PointId, StateId), Vec<usize>> = BTreeMap::new();
        let mut by_src_phase_class: BTreeMap<(PhaseKey, StateId), BTreeSet<PointId>> =
            BTreeMap::new();
        let mut phases = BTreeSet::new();
        for pt in &self.points {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            phases.insert(pt.phase);
        }
        for &idx in &self.active_implications {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let stored = &self.constraints[idx];
            if let IceConstraint::Implies(edge) = stored.constraint {
                by_src_pc.entry((edge.source, edge.source_class)).or_default().push(idx);
                let phase = self.points[edge.source.0 as usize].phase;
                by_src_phase_class
                    .entry((phase, edge.source_class))
                    .or_default()
                    .insert(edge.source);
            }
        }

        let mut kept: BTreeMap<(PhaseKey, StateId), BitSet> = BTreeMap::new();
        for &phase in &phases {
            for q in 0..self.num_states {
                if !charge(work, num_features.saturating_add(1)) {
                    return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                }
                let q_id = StateId(
                    u32::try_from(q)
                        .map_err(|_| IceError::CapacityExceeded("state ID overflow"))?,
                );
                kept.insert((phase, q_id), BitSet::new(num_features, true));
            }
        }

        let mut accepted: BTreeMap<(PointId, StateId), usize> = BTreeMap::new();
        let mut activated_phase_classes: BTreeSet<(PhaseKey, StateId)> = BTreeSet::new();
        let mut nodes: Vec<DerivationStep> = Vec::new();
        let mut queue: VecDeque<usize> = VecDeque::new();
        let mut removals: Vec<PredicateRemoval> = Vec::new();

        for &idx in &self.active_must {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let stored = &self.constraints[idx];
            let IceConstraint::MustContain { point, class, .. } = stored.constraint else {
                continue;
            };
            let phase = self.points[point.0 as usize].phase;
            if let Some(&excl_id) = excluded.get(&point) {
                return Ok(Stage1Outcome::ExcludedConflict {
                    constraint: stored.id,
                    exclusion: excl_id,
                    point,
                    class,
                    phase,
                });
            }
            if classifier[point.0 as usize] != Some(class) {
                return Ok(Stage1Outcome::ClassifierConflict {
                    constraint: stored.id,
                    point,
                    class,
                    phase,
                });
            }
            let node_idx = nodes.len();
            nodes.push(DerivationStep {
                point,
                class,
                reason: ActivationReason::MustContain {
                    constraint: stored.id,
                },
            });
            queue.push_back(node_idx);
        }

        // Seed every implication source already admitted by `classifier && /\ K`
        // (even when no `MustContain` exists for that `(phase, class)`).
        for (&(phase, class), src_points) in &by_src_phase_class {
            let Some(kset) = kept.get(&(phase, class)) else {
                continue;
            };
            if !charge(work, kset.word_count()) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let remaining = kset.iter_ones();
            for &src_pt in src_points {
                if !charge(work, 1) {
                    return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                }
                if excluded.contains_key(&src_pt) || classifier[src_pt.0 as usize] != Some(class) {
                    continue;
                }
                let mut satisfies_all = true;
                for &fid in &remaining {
                    if !charge(work, 1) {
                        return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                    }
                    if !feature_evals[fid].get(src_pt.0 as usize) {
                        satisfies_all = false;
                        break;
                    }
                }
                if satisfies_all {
                    let node_idx = nodes.len();
                    nodes.push(DerivationStep {
                        point: src_pt,
                        class,
                        reason: ActivationReason::WidenedSupport {
                            phase,
                            class,
                            removed_feature: None,
                            trigger_node: None,
                        },
                    });
                    queue.push_back(node_idx);
                }
            }
        }

        while let Some(node_idx) = queue.pop_front() {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let step = nodes[node_idx].clone();
            if accepted.contains_key(&(step.point, step.class)) {
                continue;
            }
            let phase = self.points[step.point.0 as usize].phase;
            // Fixed classifier must accept every forced consequence, not only MustContain seeds.
            if classifier[step.point.0 as usize] != Some(step.class) {
                let constraint = match step.reason {
                    ActivationReason::MustContain { constraint } => constraint,
                    ActivationReason::Implication { constraint, .. } => constraint,
                    ActivationReason::WidenedSupport { .. } => IceConstraintId(0),
                    ActivationReason::ForbiddenSupportMatch { forbidden } => forbidden,
                };
                return Ok(Stage1Outcome::ClassifierConflict {
                    constraint,
                    point: step.point,
                    class: step.class,
                    phase,
                });
            }
            if let Some(&forb_id) = forbidden.get(&(step.point, step.class)) {
                let derivation = reconstruct_chain(&nodes, node_idx);
                return Ok(Stage1Outcome::ForbiddenConflict {
                    forbidden: forb_id,
                    point: step.point,
                    class: step.class,
                    derivation,
                });
            }
            accepted.insert((step.point, step.class), node_idx);
            let first_for_pc = activated_phase_classes.insert((phase, step.class));

            // Remove any predicate in K_{phase, class} that is false at step.point.
            let mut removed_any = None;
            if let Some(kset) = kept.get_mut(&(phase, step.class)) {
                if !charge(work, kset.word_count()) {
                    return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                }
                let active_features = if kset.is_empty() {
                    Vec::new()
                } else {
                    kset.iter_ones()
                };
                for fid in active_features {
                    if !charge(work, 1) {
                        return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                    }
                    if !feature_evals[fid].get(step.point.0 as usize) && kset.clear(fid) {
                        let f_id = FeatureId(
                            u32::try_from(fid)
                                .map_err(|_| IceError::CapacityExceeded("feature ID overflow"))?,
                        );
                        removals.push(PredicateRemoval {
                            phase,
                            class: step.class,
                            feature: f_id,
                            point: step.point,
                            trigger: RemovalTrigger::from(step.reason),
                        });
                        if removed_any.is_none() {
                            removed_any = Some(f_id);
                        }
                    }
                }
            }

            // Enqueue unconditional consequences directly from (step.point, step.class).
            // Never erase an established implication whose destination carries MayExclude:
            // an accepted antecedent forcing an excluded destination is a contradiction.
            if let Some(edge_indices) = by_src_pc.get(&(step.point, step.class)) {
                for &idx in edge_indices {
                    if !charge(work, 1) {
                        return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                    }
                    let stored = &self.constraints[idx];
                    if let IceConstraint::Implies(edge) = stored.constraint {
                        if let Some(&excl_id) = excluded.get(&edge.destination) {
                            let dst_phase = self.points[edge.destination.0 as usize].phase;
                            return Ok(Stage1Outcome::ExcludedConflict {
                                constraint: stored.id,
                                exclusion: excl_id,
                                point: edge.destination,
                                class: edge.destination_class,
                                phase: dst_phase,
                            });
                        }
                        if !accepted.contains_key(&(edge.destination, edge.destination_class)) {
                            let next_idx = nodes.len();
                            nodes.push(DerivationStep {
                                point: edge.destination,
                                class: edge.destination_class,
                                reason: ActivationReason::Implication {
                                    constraint: stored.id,
                                    from_point: step.point,
                                    from_class: step.class,
                                    parent_node: node_idx,
                                },
                            });
                            queue.push_back(next_idx);
                        }
                    }
                }
            }

            // Enlargement recheck: run both on first activation of `(phase, class)`
            // and whenever `K_{phase, class}` shrinks so implication sources already
            // passing the fixed classifier and conjunction fire deterministically.
            if (first_for_pc || removed_any.is_some())
                && let Some(src_points) = by_src_phase_class.get(&(phase, step.class))
                && let Some(kset) = kept.get(&(phase, step.class))
            {
                if !charge(work, kset.word_count()) {
                    return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                }
                let remaining = if kset.is_empty() {
                    Vec::new()
                } else {
                    kset.iter_ones()
                };
                for &src_pt in src_points {
                    if !charge(work, 1) {
                        return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                    }
                    if excluded.contains_key(&src_pt)
                        || accepted.contains_key(&(src_pt, step.class))
                    {
                        continue;
                    }
                    if classifier[src_pt.0 as usize] != Some(step.class) {
                        continue;
                    }
                    let mut satisfies_all = true;
                    for &fid in &remaining {
                        if !charge(work, 1) {
                            return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                        }
                        if !feature_evals[fid].get(src_pt.0 as usize) {
                            satisfies_all = false;
                            break;
                        }
                    }
                    if satisfies_all {
                        let widened_idx = nodes.len();
                        nodes.push(DerivationStep {
                            point: src_pt,
                            class: step.class,
                            reason: ActivationReason::WidenedSupport {
                                phase,
                                class: step.class,
                                removed_feature: removed_any,
                                trigger_node: Some(node_idx),
                            },
                        });
                        queue.push_back(widened_idx);
                    }
                }
            }
        }

        // Final soundness check: no Forbidden point may satisfy both the fixed
        // classifier and the final conjunction K_{phase, class}. We keep
        // Forbidden enforced conservatively even if a point carries MayExclude
        // because ConcretePoint does not carry domain/predicate IDs.
        for (&(forb_pt, forb_class), &forb_id) in &forbidden {
            if !charge(work, 1) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            if classifier[forb_pt.0 as usize] != Some(forb_class) {
                continue;
            }
            let phase = self.points[forb_pt.0 as usize].phase;
            let Some(kset) = kept.get(&(phase, forb_class)) else {
                continue;
            };
            if !charge(work, kset.word_count()) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let remaining = if kset.is_empty() {
                Vec::new()
            } else {
                kset.iter_ones()
            };
            let mut accepts_forbidden = true;
            for &fid in &remaining {
                if !charge(work, 1) {
                    return Ok(Stage1Outcome::BudgetExhausted { work: *work });
                }
                if !feature_evals[fid].get(forb_pt.0 as usize) {
                    accepts_forbidden = false;
                    break;
                }
            }
            if accepts_forbidden {
                return Ok(Stage1Outcome::ForbiddenConflict {
                    forbidden: forb_id,
                    point: forb_pt,
                    class: forb_class,
                    derivation: vec![DerivationStep {
                        point: forb_pt,
                        class: forb_class,
                        reason: ActivationReason::ForbiddenSupportMatch { forbidden: forb_id },
                    }],
                });
            }
        }

        let mut kept_predicates = BTreeMap::new();
        for (key, bitset) in kept {
            // Charge the word scan BEFORE calling `count_ones()` or `iter_ones()`.
            if !charge(work, bitset.word_count().saturating_add(1)) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let count = bitset.count_ones();
            if !charge(work, count) {
                return Ok(Stage1Outcome::BudgetExhausted { work: *work });
            }
            let ones = if count == 0 {
                Vec::new()
            } else {
                bitset.iter_ones()
            };
            let mut ids = Vec::with_capacity(ones.len());
            for i in ones {
                ids.push(FeatureId(
                    u32::try_from(i)
                        .map_err(|_| IceError::CapacityExceeded("feature ID overflow"))?,
                ));
            }
            kept_predicates.insert(key, ids);
        }

        Ok(Stage1Outcome::Closed {
            kept_predicates,
            accepted_memberships: accepted.len(),
            removals,
            work: *work,
        })
    }
}

fn reconstruct_chain(nodes: &[DerivationStep], end: usize) -> Vec<DerivationStep> {
    let mut chain = Vec::new();
    let mut cur = Some(end);
    let mut seen = BTreeSet::new();
    while let Some(idx) = cur {
        if !seen.insert(idx) {
            break;
        }
        let step = nodes[idx].clone();
        cur = match step.reason {
            ActivationReason::MustContain { .. }
            | ActivationReason::ForbiddenSupportMatch { .. } => None,
            ActivationReason::Implication { parent_node, .. } => Some(parent_node),
            ActivationReason::WidenedSupport { trigger_node, .. } => trigger_node,
        };
        chain.push(step);
    }
    chain.reverse();
    // Remap parent/trigger indices into the compacted linear chain.
    for (i, step) in chain.iter_mut().enumerate() {
        let parent = i.checked_sub(1);
        match &mut step.reason {
            ActivationReason::Implication { parent_node, .. } => {
                *parent_node = parent.unwrap_or(0);
            }
            ActivationReason::WidenedSupport { trigger_node, .. } => {
                *trigger_node = parent;
            }
            ActivationReason::MustContain { .. }
            | ActivationReason::ForbiddenSupportMatch { .. } => {}
        }
    }
    chain
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::discovery::reachability::PhaseDomainKey;

    #[test]
    fn expired_exclusion_cannot_reenter_and_invariant_epoch_reclaims_capacity() {
        let dfa = DfaIdentity {
            spec_id: 1,
            content_hash: 42,
        };
        let limits = IceLimits {
            max_constraints: 1,
            ..IceLimits::default()
        };
        let mut store = IceConstraintStore::new(dfa, 7, 2, limits).expect("ok");
        let p0 = store
            .add_point(
                PhaseKey(1),
                Some(9),
                &[0],
                &[],
                None,
                PointOrigin::CutReplay(1),
            )
            .expect("ok");
        let old_excl = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: 1,
                domain_id: 7,
                predicate_id: 9,
            },
            [5; 32],
            0,
        );
        let unsubmitted_epoch0 = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: 1,
                domain_id: 7,
                predicate_id: 9,
            },
            [8; 32],
            0,
        );
        let fresh_excl = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: 1,
                domain_id: 7,
                predicate_id: 9,
            },
            [6; 32],
            1,
        );
        store
            .add_constraint(
                store.current_stamp(),
                IceConstraint::MayExclude {
                    point: p0,
                    exclusion: old_excl.clone(),
                },
            )
            .expect("ok");
        store.advance_invariant_epoch(1).expect("ok");
        // Re-inserting expired digest with fresh stamp must fail.
        assert!(matches!(
            store.add_constraint(
                store.current_stamp(),
                IceConstraint::MayExclude {
                    point: p0,
                    exclusion: old_excl,
                },
            ),
            Err(IceError::StaleEpoch(_))
        ));
        // Unsubmitted proof from epoch 0 must also fail in epoch 1.
        assert!(matches!(
            store.add_constraint(
                store.current_stamp(),
                IceConstraint::MayExclude {
                    point: p0,
                    exclusion: unsubmitted_epoch0,
                },
            ),
            Err(IceError::StaleEpoch(_))
        ));
        // Re-certifying an unchanged certificate digest in the new epoch is allowed.
        let rechecked_epoch1 = ExclusionProof::from_checked_digest_at_epoch(
            PhaseDomainKey {
                phase_id: 1,
                domain_id: 7,
                predicate_id: 9,
            },
            [5; 32],
            1,
        );
        // Capacity was reclaimed so a genuinely fresh-epoch exclusion fits in max_constraints=1.
        store
            .add_constraint(
                store.current_stamp(),
                IceConstraint::MayExclude {
                    point: p0,
                    exclusion: rechecked_epoch1,
                },
            )
            .expect("rechecked epoch-1 exclusion fits after reclamation");
        let _ = fresh_excl;
    }
}
