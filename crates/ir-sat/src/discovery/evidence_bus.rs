//! Attempt-local, immutable evidence (§4d.8). The store owns a single semantic
//! scope. Only typed replay/exclusion witnesses expose the corresponding views;
//! no confidence counter, origin string or sample count can mint one.
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use super::{
    ContextKey, DfaIdentity, ExclusionProof, IceEdge, InputBlockId, ObservationKey, PhaseKey,
    PointId, ProblemId, StateId, TransitionEvidence, VerifiedPairedMismatch, VerifiedScalarReplay,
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

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Epochs {
    pub dfa: Option<DfaIdentity>,
    pub invariant: u64,
    pub suffix: u64,
    pub coordinates: u64,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct EvidenceId(ExperimentScope, u64);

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

/// Dependencies are structural, not an arbitrary caller-supplied list. The raw
/// step and a class-indexed interpretation of it have different lifetimes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Evidence {
    Word(Arc<[u8]>),
    SymbolicModel {
        model: u64,
        input: Arc<[u8]>,
    },
    SyntheticCut {
        snapshot: u64,
    },
    BoundedMiss {
        input: EvidenceId,
    },
    Entry {
        replay: VerifiedScalarReplay,
        source: Option<EvidenceId>,
    },
    Paired(VerifiedPairedMismatch),
    Transition(StepRecord),
    Implication {
        step: EvidenceId,
        dfa: DfaIdentity,
        source: StateId,
        destination: StateId,
    },
    Exclusion(ExclusionProof),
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
    fn parent(&self) -> Option<EvidenceId> {
        match self {
            Self::Entry { source, .. } => *source,
            Self::BoundedMiss { input } => Some(*input),
            Self::Implication { step, .. } => Some(*step),
            Self::Signature { word, .. } => Some(*word),
            Self::Projection { visit, .. } => Some(*visit),
            Self::Classification { source, .. } => Some(*source),
            Self::Word(_)
            | Self::SymbolicModel { .. }
            | Self::SyntheticCut { .. }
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
            Self::Exclusion(proof) => proof.invariant_epoch() == epochs.invariant,
            Self::Word(_)
            | Self::SymbolicModel { .. }
            | Self::SyntheticCut { .. }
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
            | Self::SymbolicModel { input: bytes, .. }
            | Self::Signature { values: bytes, .. }
            | Self::Projection { values: bytes, .. } => bytes.len(),
            Self::Entry { replay, .. } => replay.word_bytes().len(),
            Self::Paired(replay) => replay.word_bytes().len(),
            Self::Failure(failure) => failure.retained_bytes(),
            Self::SyntheticCut { .. }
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
    ) -> Self {
        Self {
            scope,
            epochs,
            retired_dfas: BTreeSet::new(),
            records: BTreeMap::new(),
            next: 0,
            bytes: 0,
            max_records,
            max_bytes,
        }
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
        let size = evidence.bytes();
        if size > self.max_bytes {
            return Err(EvidenceError::Bytes);
        }
        if !evidence.current(self.epochs) {
            return Err(EvidenceError::Stale);
        }
        if let Evidence::Failure(failure) = &evidence
            && failure.scope() != self.scope
        {
            return Err(EvidenceError::WrongScope);
        }
        if let Evidence::Exclusion(proof) = &evidence
            && (proof.key().phase_id != self.scope.phase.0
                || proof.key().domain_id != self.scope.domain)
        {
            return Err(EvidenceError::WrongScope);
        }
        if let Some(parent) = evidence.parent() {
            let source = self
                .view()
                .get(parent)
                .ok_or(EvidenceError::InvalidDependency)?;
            let valid = match &evidence {
                Evidence::Entry { replay, .. } => {
                    self.view().replay_input(parent) == Some(replay.word_bytes())
                }
                Evidence::BoundedMiss { .. } => self.view().replay_input(parent).is_some(),
                Evidence::Implication { .. } => matches!(source, Evidence::Transition(_)),
                Evidence::Signature { .. } => matches!(source, Evidence::Word(_)),
                Evidence::Projection { .. } => matches!(
                    source,
                    Evidence::Entry { .. } | Evidence::SyntheticCut { .. }
                ),
                Evidence::Classification { .. } => true,
                Evidence::Word(_)
                | Evidence::SymbolicModel { .. }
                | Evidence::SyntheticCut { .. }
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
            return Ok(Admission {
                id,
                inserted: false,
            });
        }
        let id = EvidenceId(self.scope, self.next);
        let next = self.next.checked_add(1).ok_or(EvidenceError::Records)?;
        if self.records.len() >= self.max_records || self.bytes > self.max_bytes - size {
            self.make_room(size, evidence.parent())?;
        }
        self.next = next;
        self.bytes += size;
        self.records.insert(id, Record { tier, evidence });
        Ok(Admission { id, inserted: true })
    }

    /// Simulate leaf eviction first. A failed admission cannot evict useful
    /// evidence, sever a dependency, or drop a pinned ancestor. The incoming
    /// dependency is treated as having an extra live child.
    fn make_room(&mut self, size: usize, parent: Option<EvidenceId>) -> Result<(), EvidenceError> {
        let mut children = BTreeMap::<EvidenceId, usize>::new();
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
        for id in victims {
            self.records.remove(&id);
        }
        self.bytes = bytes;
        Ok(())
    }

    /// Reuse only generic input words across an image, domain, environment or
    /// observation change. Scalar replay answers are not complete raw traces.
    /// The original store, including any pinned witnesses, remains untouched.
    pub fn fork_scope(&self, scope: ExperimentScope, epochs: Epochs) -> Self {
        let mut fork = Self::new(scope, epochs, self.max_records, self.max_bytes);
        fork.next = self.next;
        for (&EvidenceId(_, ordinal), record) in &self.records {
            if let Evidence::Word(word) = &record.evidence {
                fork.bytes += record.evidence.bytes();
                fork.records.insert(
                    EvidenceId(scope, ordinal),
                    Record {
                        tier: Retention::Reusable,
                        evidence: Evidence::Word(Arc::clone(word)),
                    },
                );
            }
        }
        fork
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
            Evidence::Word(bytes) | Evidence::SymbolicModel { input: bytes, .. } => Some(bytes),
            Evidence::Entry { replay, .. } => Some(replay.word_bytes()),
            Evidence::Paired(replay) => Some(replay.word_bytes()),
            Evidence::BoundedMiss { .. }
            | Evidence::SyntheticCut { .. }
            | Evidence::Transition(_)
            | Evidence::Implication { .. }
            | Evidence::Exclusion(_)
            | Evidence::Signature { .. }
            | Evidence::Projection { .. }
            | Evidence::Classification { .. }
            | Evidence::Failure(_) => None,
        }
    }

    pub fn entry(self, id: EvidenceId) -> Option<&'a VerifiedScalarReplay> {
        let Evidence::Entry { replay, .. } = self.get(id)? else {
            return None;
        };
        Some(replay)
    }

    pub fn difference(self, id: EvidenceId) -> Option<&'a VerifiedPairedMismatch> {
        let Evidence::Paired(replay) = self.get(id)? else {
            return None;
        };
        Some(replay)
    }

    pub fn exclusion(self, id: EvidenceId, predicate: u64) -> Option<&'a ExclusionProof> {
        let Evidence::Exclusion(proof) = self.get(id)? else {
            return None;
        };
        (proof.key().predicate_id == predicate).then_some(proof)
    }

    /// Preserve the original transition evidence. In particular a guarded edge
    /// cannot become unconditional because the current DFA assigned it labels.
    pub fn ice_edge(self, id: EvidenceId) -> Option<IceEdge> {
        let Evidence::Implication {
            step,
            source,
            destination,
            ..
        } = self.get(id)?
        else {
            return None;
        };
        let Evidence::Transition(raw) = self.get(*step)? else {
            return None;
        };
        Some(IceEdge {
            source: raw.source,
            destination: raw.destination,
            input: raw.input,
            guard_context: raw.context,
            transition_evidence: raw.evidence,
            source_class: *source,
            destination_class: *destination,
        })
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
