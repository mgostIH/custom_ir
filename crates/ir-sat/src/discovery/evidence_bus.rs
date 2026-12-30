//! Attempt-local, immutable evidence (§4d.8). The evidence bus isolates all
//! cached records by experiment scope. Even a cloned record or view keeps its
//! original binding. Consumers can inspect replay and exclusion metadata, never
//! extract an unscoped `VerifiedScalarReplay`, `VerifiedPairedMismatch` or
//! `ExclusionProof` to reuse on another subject.
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use super::{
    ContextKey, DfaIdentity, ExclusionProof, IceEdge, InputBlockId, ObservationKey, PhaseDomainKey,
    PhaseKey, PointId, ProblemId, SealError, StateId, TransitionEvidence, VerifiedPairedMismatch,
    VerifiedScalarReplay, WordArena, WordId,
    fingerprints::{Algebra, DifferentialProbe, LawSample, WordWidth},
    portfolio::LawFailure,
};

/// The problem binds the binary image. Environment includes the ABI, padding,
/// coupling, address-space and host-event policies. A new binding is a new scope.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ExperimentScope {
    pub problem: ProblemId,
    pub entry: u64,
    pub memory: u64,
    pub environment: u64,
    pub domain: u64,
    pub phase: PhaseKey,
    pub observation: ObservationKey,
}

/// Consumers supply their own expected subject (`W = ()`). Execution or
/// checking binds the same identity to an owned witness before admission.
/// A successful export keeps the binding on the borrowed witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvidenceScope<W = ()> {
    scope: ExperimentScope,
    witness: W,
}

impl From<ExperimentScope> for EvidenceScope {
    fn from(scope: ExperimentScope) -> Self {
        Self { scope, witness: () }
    }
}

impl<W> EvidenceScope<W> {
    fn borrowed(&self) -> EvidenceScope<&W> {
        EvidenceScope {
            scope: self.scope,
            witness: &self.witness,
        }
    }

    pub fn scope(&self) -> ExperimentScope {
        self.scope
    }

    pub fn matches_scope(&self, expected: &EvidenceScope) -> bool {
        self.scope == expected.scope
    }
}

impl EvidenceScope<&VerifiedScalarReplay> {
    pub fn trace_id(&self) -> u64 {
        self.witness.trace_id()
    }

    pub fn word(&self) -> WordId {
        self.witness.word()
    }

    pub fn word_bytes(&self) -> &[u8] {
        self.witness.word_bytes()
    }

    pub fn scalar_accepts(&self) -> bool {
        self.witness.scalar_accepts()
    }
}

impl EvidenceScope<&VerifiedPairedMismatch> {
    pub fn trace_id(&self) -> u64 {
        self.witness.trace_id()
    }

    pub fn word(&self) -> WordId {
        self.witness.word()
    }

    pub fn word_bytes(&self) -> &[u8] {
        self.witness.word_bytes()
    }

    pub fn scalar_accepts(&self) -> bool {
        self.witness.scalar_accepts()
    }

    pub fn candidate_accepts(&self) -> bool {
        self.witness.candidate_accepts()
    }
}

/// Only the checker knows which image and memory configuration produced a
/// reachability proof. Admission also validates its phase, domain and epoch.
pub type ScopedExclusionProof = EvidenceScope<ExclusionProof>;

impl ScopedExclusionProof {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn from_checked(scope: EvidenceScope, proof: ExclusionProof) -> Self {
        Self {
            scope: scope.scope,
            witness: proof,
        }
    }
}

impl EvidenceScope<&ExclusionProof> {
    pub fn key(&self) -> PhaseDomainKey {
        self.witness.key()
    }

    pub fn certificate_digest(&self) -> [u8; 32] {
        self.witness.certificate_digest()
    }

    pub fn invariant_epoch(&self) -> u64 {
        self.witness.invariant_epoch()
    }
}

impl EvidenceScope<VerifiedScalarReplay> {
    pub fn entry(
        scope: ExperimentScope,
        trace: u64,
        word: WordId,
        arena: &WordArena,
        evaluate: impl FnOnce(ExperimentScope, &[u8]) -> bool,
    ) -> Result<Self, SealError> {
        let witness = VerifiedScalarReplay::from_entry_replay(trace, word, arena, |bytes| {
            evaluate(scope, bytes)
        })?;
        Ok(Self { scope, witness })
    }
}

impl EvidenceScope<VerifiedPairedMismatch> {
    pub fn paired(
        scope: ExperimentScope,
        trace: u64,
        word: WordId,
        arena: &WordArena,
        scalar: impl FnOnce(ExperimentScope, &[u8]) -> bool,
        candidate: impl FnOnce(ExperimentScope, &[u8]) -> bool,
    ) -> Result<Self, SealError> {
        let witness = VerifiedPairedMismatch::from_paired_replay(
            trace,
            word,
            arena,
            |bytes| scalar(scope, bytes),
            |bytes| candidate(scope, bytes),
        )?;
        Ok(Self { scope, witness })
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Epochs {
    pub dfa: Option<DfaIdentity>,
    pub invariant: u64,
    pub suffix: u64,
    pub coordinates: u64,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct EvidenceId {
    store_id: u64,
    ordinal: u64,
}

// IDs are opaque handles, not semantic novelty keys. Relaxed ordering suffices
// for uniqueness; ordering within one store is always by its local ordinal.
static NEXT_STORE: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Retention {
    Disposable,
    Reusable,
    Pinned,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StepRecord {
    pub source: PointId,
    pub input: InputBlockId,
    pub destination: PointId,
    pub choices: u64,
    pub context: ContextKey,
    pub evidence: TransitionEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicModelRecord {
    model: u64,
    input: Arc<[u8]>,
}

impl EvidenceScope<SymbolicModelRecord> {
    pub fn model(&self) -> u64 {
        self.witness.model
    }

    pub fn input(&self) -> &[u8] {
        &self.witness.input
    }
}

impl EvidenceScope<SyntheticCutRecord> {
    pub fn snapshot(&self) -> u64 {
        self.witness.snapshot
    }
}

impl EvidenceScope<StepRecord> {
    pub fn source(&self) -> PointId {
        self.witness.source
    }

    pub fn input(&self) -> InputBlockId {
        self.witness.input
    }

    pub fn destination(&self) -> PointId {
        self.witness.destination
    }

    pub fn choices(&self) -> u64 {
        self.witness.choices
    }

    pub fn context(&self) -> ContextKey {
        self.witness.context
    }

    pub fn evidence(&self) -> TransitionEvidence {
        self.witness.evidence
    }
}

impl SymbolicModelRecord {
    pub fn model(&self) -> u64 {
        self.model
    }

    pub fn input(&self) -> &[u8] {
        &self.input
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SyntheticCutRecord {
    snapshot: u64,
}

impl SyntheticCutRecord {
    pub fn snapshot(&self) -> u64 {
        self.snapshot
    }
}

/// Dependencies are structural, not an arbitrary caller-supplied list. The raw
/// step and a class-indexed interpretation of it have different lifetimes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Evidence {
    Word(Arc<[u8]>),
    SymbolicModel(EvidenceScope<SymbolicModelRecord>),
    SyntheticCut(EvidenceScope<SyntheticCutRecord>),
    BoundedMiss {
        input: EvidenceId,
    },
    Entry {
        replay: EvidenceScope<VerifiedScalarReplay>,
        source: Option<EvidenceId>,
    },
    Paired(EvidenceScope<VerifiedPairedMismatch>),
    Transition(EvidenceScope<StepRecord>),
    Implication {
        step: EvidenceId,
        dfa: DfaIdentity,
        source: StateId,
        destination: StateId,
    },
    Exclusion(ScopedExclusionProof),
    Signature {
        word: EvidenceId,
        suffix_epoch: u64,
        values: Arc<[u8]>,
    },
    Projection {
        visit: EvidenceId,
        coordinates: u64,
        values: Arc<[u8]>,
    },
    Classification {
        source: EvidenceId,
        invariant_epoch: u64,
        class: u32,
    },
    Failure(Box<LawFailure>),
}

impl Evidence {
    pub fn symbolic_model(scope: ExperimentScope, model: u64, input: Arc<[u8]>) -> Self {
        Self::SymbolicModel(EvidenceScope {
            scope,
            witness: SymbolicModelRecord { model, input },
        })
    }

    pub fn synthetic_cut(scope: ExperimentScope, snapshot: u64) -> Self {
        Self::SyntheticCut(EvidenceScope {
            scope,
            witness: SyntheticCutRecord { snapshot },
        })
    }

    pub fn transition(scope: ExperimentScope, step: StepRecord) -> Self {
        Self::Transition(EvidenceScope {
            scope,
            witness: step,
        })
    }

    pub(super) fn parent(&self) -> Option<EvidenceId> {
        match self {
            Self::Entry { source, .. } => *source,
            Self::BoundedMiss { input } => Some(*input),
            Self::Implication { step, .. } => Some(*step),
            Self::Signature { word, .. } => Some(*word),
            Self::Projection { visit, .. } => Some(*visit),
            Self::Classification { source, .. } => Some(*source),
            Self::Word(_)
            | Self::SymbolicModel(_)
            | Self::SyntheticCut(_)
            | Self::Paired(_)
            | Self::Transition(_)
            | Self::Exclusion(_)
            | Self::Failure(_) => None,
        }
    }

    fn current(&self, epochs: Epochs) -> bool {
        match self {
            Self::Implication { dfa, .. } => Some(*dfa) == epochs.dfa,
            Self::Signature { suffix_epoch, .. } => *suffix_epoch == epochs.suffix,
            Self::Projection { coordinates, .. } => *coordinates == epochs.coordinates,
            Self::Classification {
                invariant_epoch, ..
            } => *invariant_epoch == epochs.invariant,
            Self::Exclusion(proof) => proof.witness.invariant_epoch() == epochs.invariant,
            Self::Word(_)
            | Self::SymbolicModel(_)
            | Self::SyntheticCut(_)
            | Self::BoundedMiss { .. }
            | Self::Entry { .. }
            | Self::Paired(_)
            | Self::Transition(_)
            | Self::Failure(_) => true,
        }
    }

    /// Logical retained bytes (shared slices charged conservatively per record).
    pub fn bytes(&self) -> usize {
        let extra = match self {
            Self::Word(bytes)
            | Self::Signature { values: bytes, .. }
            | Self::Projection { values: bytes, .. } => bytes.len(),
            Self::SymbolicModel(rec) => rec.witness.input.len(),
            Self::Entry { replay, .. } => replay.witness.word_bytes().len(),
            Self::Paired(replay) => replay.witness.word_bytes().len(),
            Self::Failure(failure) => failure.retained_bytes(),
            Self::SyntheticCut(_)
            | Self::BoundedMiss { .. }
            | Self::Transition(_)
            | Self::Implication { .. }
            | Self::Exclusion(_)
            | Self::Classification { .. } => 0,
        };
        size_of::<Record>().saturating_add(extra)
    }
}

/// A semantic novelty key, deliberately independent of trace IDs, candidate
/// spelling, feature labels, argument order and the physical retention slot.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FailureKey(ExperimentScope, Algebra, WordWidth, [(u128, u128); 4]);

impl FailureKey {
    pub(super) fn of(failure: &LawFailure) -> Self {
        let sample = failure.sample();
        let probe = sample.probe();
        let xs = probe.points();
        let ys = sample.outputs();
        let mut terms = std::array::from_fn(|i| (xs[i], ys[i]));
        match probe.algebra() {
            Algebra::Gf2 => terms.sort_unstable(),
            Algebra::Modular => {
                // Preserve the two signs of the modular equation, up to negation.
                terms.swap(1, 3);
                terms[..2].sort_unstable();
                terms[2..].sort_unstable();
                if terms[..2] > terms[2..] {
                    terms.rotate_left(2);
                }
            }
        }
        Self(failure.scope(), probe.algebra(), probe.width(), terms)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceError {
    Records,
    Bytes,
    Stale,
    WrongScope,
    InvalidDependency,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Admission {
    pub id: EvidenceId,
    pub inserted: bool,
}

struct Record {
    tier: Retention,
    evidence: Evidence,
}

pub struct EvidenceStore {
    store_id: u64,
    scope: ExperimentScope,
    epochs: Epochs,
    retired_dfas: BTreeSet<DfaIdentity>,
    records: BTreeMap<EvidenceId, Record>,
    next: u64,
    bytes: usize,
    max_records: usize,
    max_bytes: usize,
}

impl EvidenceStore {
    pub fn new(
        scope: ExperimentScope,
        epochs: Epochs,
        max_records: usize,
        max_bytes: usize,
    ) -> Result<Self, EvidenceError> {
        let store_id = NEXT_STORE
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| EvidenceError::Records)?;
        Ok(Self {
            store_id,
            scope,
            epochs,
            retired_dfas: BTreeSet::new(),
            records: BTreeMap::new(),
            next: 0,
            bytes: 0,
            max_records,
            max_bytes,
        })
    }

    pub fn view(&self) -> EvidenceView<'_> {
        EvidenceView(self)
    }

    pub fn retained_bytes(&self) -> usize {
        self.bytes
    }

    pub fn insert(
        &mut self,
        evidence: Evidence,
        tier: Retention,
    ) -> Result<Admission, EvidenceError> {
        self.insert_tracked(evidence, tier)
            .map(|(admission, _)| admission)
    }

    /// The scheduler needs the exact evicted owners, not just the net byte delta,
    /// and protects parents referenced by later siblings in the same epoch.
    pub(super) fn insert_tracked(
        &mut self,
        evidence: Evidence,
        tier: Retention,
    ) -> Result<(Admission, Vec<EvidenceId>), EvidenceError> {
        self.insert_tracked_preserving(evidence, tier, &BTreeMap::new())
    }

    pub(super) fn insert_tracked_preserving(
        &mut self,
        evidence: Evidence,
        tier: Retention,
        protected: &BTreeMap<EvidenceId, usize>,
    ) -> Result<(Admission, Vec<EvidenceId>), EvidenceError> {
        let size = evidence.bytes();
        if size > self.max_bytes {
            return Err(EvidenceError::Bytes);
        }
        if !evidence.current(self.epochs) {
            return Err(EvidenceError::Stale);
        }
        let bound_scope = match &evidence {
            Evidence::Entry { replay, .. } => replay.scope,
            Evidence::Paired(replay) => replay.scope,
            Evidence::SymbolicModel(rec) => rec.scope,
            Evidence::SyntheticCut(rec) => rec.scope,
            Evidence::Transition(rec) => rec.scope,
            Evidence::Exclusion(proof) => {
                let key = proof.witness.key();
                if key.phase_id != self.scope.phase.0 || key.domain_id != self.scope.domain {
                    return Err(EvidenceError::WrongScope);
                }
                proof.scope
            }
            Evidence::Failure(failure) => failure.scope(),
            Evidence::Word(_)
            | Evidence::BoundedMiss { .. }
            | Evidence::Implication { .. }
            | Evidence::Signature { .. }
            | Evidence::Projection { .. }
            | Evidence::Classification { .. } => self.scope,
        };
        if bound_scope != self.scope {
            return Err(EvidenceError::WrongScope);
        }
        if let Some(parent) = evidence.parent() {
            let source = self
                .view()
                .get(parent)
                .ok_or(EvidenceError::InvalidDependency)?;
            let valid = match &evidence {
                Evidence::Entry { replay, .. } => {
                    self.view().replay_input(parent) == Some(replay.witness.word_bytes())
                }
                Evidence::BoundedMiss { .. } => self.view().replay_input(parent).is_some(),
                Evidence::Implication { .. } => matches!(source, Evidence::Transition(_)),
                Evidence::Signature { .. } => matches!(source, Evidence::Word(_)),
                Evidence::Projection { .. } => matches!(
                    source,
                    Evidence::Entry { .. } | Evidence::SyntheticCut(_)
                ),
                Evidence::Classification { .. } => true,
                Evidence::Word(_)
                | Evidence::SymbolicModel(_)
                | Evidence::SyntheticCut(_)
                | Evidence::Paired(_)
                | Evidence::Transition(_)
                | Evidence::Exclusion(_)
                | Evidence::Failure(_) => false,
            };
            if !valid {
                return Err(EvidenceError::InvalidDependency);
            }
        }
        // Identity is exact, not a hash or a user-supplied evidence ID. Preserve
        // different provenance even when the scheduler awards only one novelty.
        if let Some((&id, record)) = self
            .records
            .iter_mut()
            .find(|(_, r)| r.evidence == evidence)
        {
            record.tier = record.tier.max(tier);
            return Ok((
                Admission {
                    id,
                    inserted: false,
                },
                Vec::new(),
            ));
        }
        let id = EvidenceId {
            store_id: self.store_id,
            ordinal: self.next,
        };
        let next = self.next.checked_add(1).ok_or(EvidenceError::Records)?;
        let evicted =
            if self.records.len() >= self.max_records || self.bytes > self.max_bytes - size {
                self.make_room(size, evidence.parent(), protected)?
            } else {
                Vec::new()
            };
        self.next = next;
        self.bytes += size;
        self.records.insert(id, Record { tier, evidence });
        Ok((Admission { id, inserted: true }, evicted))
    }

    /// Simulate leaf eviction first. A failed admission cannot evict useful
    /// evidence, sever a dependency, or drop a pinned ancestor. The incoming
    /// dependency and any later sibling dependencies in the same epoch are
    /// treated as extra live children.
    fn make_room(
        &mut self,
        size: usize,
        parent: Option<EvidenceId>,
        protected: &BTreeMap<EvidenceId, usize>,
    ) -> Result<Vec<EvidenceId>, EvidenceError> {
        let mut children = BTreeMap::<EvidenceId, usize>::new();
        for (&id, &count) in protected {
            *children.entry(id).or_default() += count;
        }
        for id in self
            .records
            .values()
            .filter_map(|r| r.evidence.parent())
            .chain(parent)
        {
            *children.entry(id).or_default() += 1;
        }
        let mut leaves: BTreeSet<_> = self
            .records
            .iter()
            .filter(|(id, r)| r.tier != Retention::Pinned && !children.contains_key(id))
            .map(|(&id, r)| (r.tier, id))
            .collect();
        let mut victims = Vec::new();
        let mut bytes = self.bytes;
        while self.records.len() - victims.len() >= self.max_records
            || bytes > self.max_bytes - size
        {
            let Some((_, id)) = leaves.pop_first() else {
                return Err(if self.records.len() - victims.len() >= self.max_records {
                    EvidenceError::Records
                } else {
                    EvidenceError::Bytes
                });
            };
            let record = &self.records[&id];
            bytes -= record.evidence.bytes();
            victims.push(id);
            if let Some(p) = record.evidence.parent()
                && let Some(n) = children.get_mut(&p)
            {
                *n -= 1;
                let tier = self.records[&p].tier;
                if *n == 0 && tier != Retention::Pinned {
                    leaves.insert((tier, p));
                }
            }
        }
        for id in &victims {
            self.records.remove(id);
        }
        self.bytes = bytes;
        Ok(victims)
    }

    /// Reuse only generic input words across an image, domain, environment or
    /// observation change. Scalar replay answers are not complete raw traces.
    /// The original store, including any pinned witnesses, remains untouched.
    pub fn fork_scope(
        &self,
        scope: ExperimentScope,
        epochs: Epochs,
    ) -> Result<Self, EvidenceError> {
        let mut fork = Self::new(scope, epochs, self.max_records, self.max_bytes)?;
        fork.next = self.next;
        for (id, record) in &self.records {
            if let Evidence::Word(word) = &record.evidence {
                fork.bytes += record.evidence.bytes();
                fork.records.insert(
                    EvidenceId {
                        store_id: fork.store_id,
                        ordinal: id.ordinal,
                    },
                    Record {
                        tier: Retention::Reusable,
                        evidence: Evidence::Word(Arc::clone(word)),
                    },
                );
            }
        }
        Ok(fork)
    }

    /// IDs increase along every dependency edge. One forward pass suffices
    /// for transitive invalidation, even for long chains. Invalidated pins are
    /// explicitly reported, never dropped by normal retention pressure.
    pub fn advance(&mut self, epochs: Epochs) -> Result<Vec<EvidenceId>, EvidenceError> {
        if epochs.invariant < self.epochs.invariant
            || epochs.suffix < self.epochs.suffix
            || epochs.coordinates < self.epochs.coordinates
            || epochs
                .dfa
                .is_some_and(|dfa| self.retired_dfas.contains(&dfa))
        {
            return Err(EvidenceError::Stale);
        }
        if self.epochs.dfa != epochs.dfa
            && let Some(previous) = self.epochs.dfa
        {
            // Bound history separately from live records. Never drop a retired
            // identity to make room: doing so would re-enable stale labels.
            if self.retired_dfas.len() >= self.max_records {
                return Err(EvidenceError::Records);
            }
            self.retired_dfas.insert(previous);
        }
        self.epochs = epochs;
        let mut stale = BTreeSet::new();
        self.records.retain(|&id, record| {
            if !record.evidence.current(epochs)
                || record.evidence.parent().is_some_and(|p| stale.contains(&p))
            {
                stale.insert(id);
                self.bytes -= record.evidence.bytes();
                false
            } else {
                true
            }
        });
        Ok(stale.into_iter().collect())
    }
}

#[derive(Clone, Copy)]
pub struct EvidenceView<'a>(&'a EvidenceStore);

impl<'a> EvidenceView<'a> {
    pub fn scope(self) -> ExperimentScope {
        self.0.scope
    }

    pub fn len(self) -> usize {
        self.0.records.len()
    }

    pub fn is_empty(self) -> bool {
        self.0.records.is_empty()
    }

    pub fn get(self, id: EvidenceId) -> Option<&'a Evidence> {
        self.0.records.get(&id).map(|r| &r.evidence)
    }

    pub fn records(self) -> impl Iterator<Item = (EvidenceId, &'a Evidence)> {
        self.0.records.iter().map(|(&id, r)| (id, &r.evidence))
    }

    pub fn replay_input(self, id: EvidenceId) -> Option<&'a [u8]> {
        match self.get(id)? {
            Evidence::Word(bytes) => Some(bytes),
            Evidence::SymbolicModel(rec) => Some(&rec.witness.input),
            Evidence::Entry { replay, .. } => Some(replay.witness.word_bytes()),
            Evidence::Paired(replay) => Some(replay.witness.word_bytes()),
            Evidence::BoundedMiss { .. }
            | Evidence::SyntheticCut(_)
            | Evidence::Transition(_)
            | Evidence::Implication { .. }
            | Evidence::Exclusion(_)
            | Evidence::Signature { .. }
            | Evidence::Projection { .. }
            | Evidence::Classification { .. }
            | Evidence::Failure(_) => None,
        }
    }

    /// All admitted witnesses have this store's immutable scope. Require the
    /// consumer's binding before inspecting the requested handle or its kind.
    fn export(
        self,
        id: EvidenceId,
        expected: &EvidenceScope,
    ) -> Result<&'a Evidence, EvidenceError> {
        if self.scope() != expected.scope {
            return Err(EvidenceError::WrongScope);
        }
        self.get(id).ok_or(EvidenceError::InvalidDependency)
    }

    pub fn entry(
        self,
        id: EvidenceId,
        expected: &EvidenceScope,
    ) -> Result<EvidenceScope<&'a VerifiedScalarReplay>, EvidenceError> {
        let Evidence::Entry { replay, .. } = self.export(id, expected)? else {
            return Err(EvidenceError::InvalidDependency);
        };
        Ok(replay.borrowed())
    }

    pub fn difference(
        self,
        id: EvidenceId,
        expected: &EvidenceScope,
    ) -> Result<EvidenceScope<&'a VerifiedPairedMismatch>, EvidenceError> {
        let Evidence::Paired(replay) = self.export(id, expected)? else {
            return Err(EvidenceError::InvalidDependency);
        };
        Ok(replay.borrowed())
    }

    pub fn exclusion(
        self,
        id: EvidenceId,
        predicate: u64,
        expected: &EvidenceScope,
    ) -> Result<EvidenceScope<&'a ExclusionProof>, EvidenceError> {
        let Evidence::Exclusion(proof) = self.export(id, expected)? else {
            return Err(EvidenceError::InvalidDependency);
        };
        if proof.witness.key().predicate_id != predicate {
            return Err(EvidenceError::InvalidDependency);
        }
        Ok(proof.borrowed())
    }

    /// Preserve the original transition evidence. In particular a guarded edge
    /// cannot become unconditional because the current DFA assigned it labels.
    pub fn ice_edge(
        self,
        id: EvidenceId,
        expected: &EvidenceScope,
    ) -> Result<(DfaIdentity, IceEdge), EvidenceError> {
        let Evidence::Implication {
            step,
            dfa,
            source,
            destination,
        } = self.export(id, expected)?
        else {
            return Err(EvidenceError::InvalidDependency);
        };
        let Some(Evidence::Transition(raw)) = self.get(*step) else {
            return Err(EvidenceError::InvalidDependency);
        };
        let raw = &raw.witness;
        Ok((
            *dfa,
            IceEdge {
                source: raw.source,
                destination: raw.destination,
                input: raw.input,
                guard_context: raw.context,
                transition_evidence: raw.evidence,
                source_class: *source,
                destination_class: *destination,
            },
        ))
    }

    /// Retrieve the three common observations and obtain the *actual* modular
    /// fourth point. This is intentionally not a reinterpretation of f(x XOR y).
    pub fn modular_replay(
        self,
        id: EvidenceId,
        region: impl Fn(u128) -> bool,
        mut eval: impl FnMut(u128) -> u128,
    ) -> Option<LawSample> {
        let Evidence::Failure(failure) = self.get(id)? else {
            return None;
        };
        let source = failure.sample();
        let probe = source.probe();
        if probe.algebra() != Algebra::Gf2 {
            return None;
        }
        let [base, x, y, _] = probe.points();
        let modular = DifferentialProbe::translated(Algebra::Modular, probe.width(), base, x, y);
        modular.sample(region, |p| {
            probe
                .points()
                .iter()
                .position(|&q| q == p)
                .map_or_else(|| eval(p), |i| source.outputs()[i])
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exclusion_scope_includes_image_and_memory_even_with_the_same_epoch_and_domain() {
        let scope = ExperimentScope {
            problem: ProblemId(1),
            entry: 2,
            memory: 3,
            environment: 4,
            domain: 5,
            phase: PhaseKey(6),
            observation: ObservationKey(7),
        };
        let key = PhaseDomainKey {
            phase_id: 6,
            domain_id: 5,
            predicate_id: 8,
        };
        let proof = Evidence::Exclusion(ScopedExclusionProof::from_checked(
            scope.into(),
            ExclusionProof::from_checked_digest(key, [9; 32]),
        ));
        let mut db = EvidenceStore::new(scope, Epochs::default(), 2, 4096).expect("store");
        let id = db
            .insert(proof.clone(), Retention::Pinned)
            .expect("matching scope")
            .id;
        let expected = EvidenceScope::from(scope);
        let exported = db.view().exclusion(id, 8, &expected).expect("predicate");
        assert_eq!(exported.scope(), scope);
        assert!(exported.matches_scope(&expected));
        assert_eq!(exported.key(), key);
        assert_eq!(exported.certificate_digest(), [9; 32]);
        assert_eq!(exported.invariant_epoch(), 0);
        assert_eq!(
            db.view().exclusion(id, 9, &expected),
            Err(EvidenceError::InvalidDependency)
        );
        for changed in [
            ExperimentScope {
                memory: 11,
                ..scope
            },
            ExperimentScope {
                problem: ProblemId(12),
                ..scope
            },
        ] {
            assert!(!exported.clone().matches_scope(&changed.into()));
            assert_eq!(
                db.view().exclusion(id, 8, &changed.into()),
                Err(EvidenceError::WrongScope)
            );
            let mut other = db.fork_scope(changed, Epochs::default()).expect("fork");
            assert_eq!(
                other.insert(proof.clone(), Retention::Pinned),
                Err(EvidenceError::WrongScope)
            );
        }
    }

    #[test]
    fn checked_admission_still_requires_the_proofs_domain_and_epoch() {
        let scope = ExperimentScope {
            problem: ProblemId(1),
            entry: 2,
            memory: 3,
            environment: 4,
            domain: 5,
            phase: PhaseKey(6),
            observation: ObservationKey(7),
        };
        let mut db = EvidenceStore::new(
            scope,
            Epochs {
                invariant: 3,
                ..Default::default()
            },
            1,
            4096,
        )
        .expect("store");
        let checked = |domain_id, epoch| {
            let key = PhaseDomainKey {
                phase_id: scope.phase.0,
                domain_id,
                predicate_id: 8,
            };
            Evidence::Exclusion(ScopedExclusionProof::from_checked(
                scope.into(),
                ExclusionProof::from_checked_digest_at_epoch(key, [9; 32], epoch),
            ))
        };
        assert_eq!(
            db.insert(checked(4, 3), Retention::Pinned),
            Err(EvidenceError::WrongScope)
        );
        assert_eq!(
            db.insert(checked(5, 2), Retention::Pinned),
            Err(EvidenceError::Stale)
        );
        let id = db
            .insert(checked(5, 3), Retention::Pinned)
            .expect("current")
            .id;
        assert_eq!(
            db.view()
                .exclusion(id, 8, &scope.into())
                .expect("metadata")
                .invariant_epoch(),
            3
        );
    }
}
