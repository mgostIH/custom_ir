//! Immutable typed discovery evidence store with deterministic retention and
//! transitive invalidation (§4d.8, §5.8, §5.14).
//!
//! Evidence records are immutable and carry non-linear epistemic origin tags.
//! Eviction never leaves dangling dependencies on any surviving record.
//! Changing a DFA, suffix set, or invariant epoch transitively invalidates
//! dependent labels while preserving raw words, concrete traces, and pinned
//! dependency closures.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EvidenceId(pub u64);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RetentionTier {
    /// Referenced by accepted proof artifacts, active replay witnesses, or active ICE constraints.
    Pinned,
    /// Distinct falsification examples, representative transitions, boundary words.
    Reusable,
    /// Redundant failed probes, duplicate synthetic states, superseded projections.
    Disposable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceOrigin {
    ConcreteEntry,
    ConcreteCut,
    SyntheticExperiment,
    SymbolicModel,
    CheckedTransition,
    CheckedExclusion,
    CheckedTheorem,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DiscoveryPayload {
    RawWord(Vec<u8>),
    ConcreteTrace {
        word: Vec<u8>,
        accepted: bool,
    },
    DfaLabel {
        spec_id: u64,
        content_hash: u64,
        word: Vec<u8>,
        state: u32,
    },
    IceImplication {
        epoch: u64,
        spec_id: u64,
        content_hash: u64,
        suffix_epoch: u64,
        premise: String,
        conclusion: String,
    },
    Exclusion {
        phase_id: u64,
        domain_id: u64,
        digest: [u8; 32],
    },
    DerivedFeature {
        suffix_epoch: u64,
        label: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvidenceRecord {
    pub id: EvidenceId,
    pub origin: EvidenceOrigin,
    pub tier: RetentionTier,
    pub payload: DiscoveryPayload,
    pub dependencies: Vec<EvidenceId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InvalidationEvent {
    NewInvariantEpoch(u64),
    NewDfa { spec_id: u64, content_hash: u64 },
    NewSuffixEpoch(u64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StoreError {
    CapacityZero,
    MissingDependency(EvidenceId),
    InvalidDependency(EvidenceId),
    StalePayload,
    PinnedBudgetExceeded,
}

/// Bounded immutable store enforcing retention tiers, dependency integrity,
/// active epoch watermarks, and transitive invalidation rules.
#[derive(Clone, Debug)]
pub struct EvidenceStore {
    next_id: u64,
    max_records: usize,
    records: BTreeMap<EvidenceId, EvidenceRecord>,
    dependents: BTreeMap<EvidenceId, BTreeSet<EvidenceId>>,
    invalidated: BTreeSet<EvidenceId>,
    current_dfa: Option<(u64, u64)>,
    current_invariant_epoch: Option<u64>,
    current_suffix_epoch: Option<u64>,
}

impl EvidenceStore {
    pub fn new(max_records: usize) -> Self {
        Self {
            next_id: 1,
            max_records,
            records: BTreeMap::new(),
            dependents: BTreeMap::new(),
            invalidated: BTreeSet::new(),
            current_dfa: None,
            current_invariant_epoch: None,
            current_suffix_epoch: None,
        }
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    pub fn get(&self, id: EvidenceId) -> Option<&EvidenceRecord> {
        self.records.get(&id)
    }

    pub fn is_valid(&self, id: EvidenceId) -> bool {
        self.records.contains_key(&id) && !self.invalidated.contains(&id)
    }

    /// Explicitly demotes a record (e.g., an invalidated pinned ICE record) to
    /// `Disposable` so later inserts can reclaim it without wedging the store.
    pub fn demote_invalidated(&mut self, id: EvidenceId) -> bool {
        if !self.invalidated.contains(&id) {
            return false;
        }
        if let Some(rec) = self.records.get_mut(&id) {
            rec.tier = RetentionTier::Disposable;
            return true;
        }
        false
    }

    /// Inserts an immutable record. Rejects unknown or invalidated dependencies
    /// and protects both the pinned closure and the incoming record's full
    /// dependency closure during eviction.
    pub fn insert(
        &mut self,
        origin: EvidenceOrigin,
        tier: RetentionTier,
        payload: DiscoveryPayload,
        dependencies: Vec<EvidenceId>,
    ) -> Result<EvidenceId, StoreError> {
        if self.max_records == 0 {
            return Err(StoreError::CapacityZero);
        }
        for &dep in &dependencies {
            if !self.records.contains_key(&dep) {
                return Err(StoreError::MissingDependency(dep));
            }
            if self.invalidated.contains(&dep) {
                return Err(StoreError::InvalidDependency(dep));
            }
        }
        let stale_incoming = match &payload {
            DiscoveryPayload::DfaLabel {
                spec_id,
                content_hash,
                ..
            } => self
                .current_dfa
                .is_some_and(|cur| (*spec_id, *content_hash) != cur),
            DiscoveryPayload::IceImplication {
                epoch,
                spec_id,
                content_hash,
                suffix_epoch,
                ..
            } => {
                self.current_dfa
                    .is_some_and(|cur| (*spec_id, *content_hash) != cur)
                    || self.current_invariant_epoch.is_some_and(|cur| *epoch != cur)
                    || self
                        .current_suffix_epoch
                        .is_some_and(|cur| *suffix_epoch != cur)
            }
            DiscoveryPayload::DerivedFeature { suffix_epoch, .. } => self
                .current_suffix_epoch
                .is_some_and(|cur| *suffix_epoch != cur),
            DiscoveryPayload::RawWord(_)
            | DiscoveryPayload::ConcreteTrace { .. }
            | DiscoveryPayload::Exclusion { .. } => false,
        };
        if stale_incoming {
            return Err(StoreError::StalePayload);
        }
        let protected = self.protected_closure(&dependencies);
        while self.records.len() >= self.max_records {
            if !self.evict_one(&protected) {
                return Err(StoreError::PinnedBudgetExceeded);
            }
        }
        let id = EvidenceId(self.next_id);
        self.next_id += 1;
        for &dep in &dependencies {
            self.dependents.entry(dep).or_default().insert(id);
        }
        self.records.insert(
            id,
            EvidenceRecord {
                id,
                origin,
                tier,
                payload,
                dependencies,
            },
        );
        Ok(id)
    }

    fn protected_closure(&self, incoming_deps: &[EvidenceId]) -> BTreeSet<EvidenceId> {
        let mut protected = BTreeSet::new();
        let mut stack: Vec<EvidenceId> = self
            .records
            .values()
            .filter(|r| r.tier == RetentionTier::Pinned)
            .map(|r| r.id)
            .chain(incoming_deps.iter().copied())
            .collect();
        while let Some(id) = stack.pop() {
            if !protected.insert(id) {
                continue;
            }
            if let Some(rec) = self.records.get(&id) {
                stack.extend(rec.dependencies.iter().copied());
            }
        }
        protected
    }

    fn has_surviving_dependents(&self, id: EvidenceId) -> bool {
        self.dependents.get(&id).is_some_and(|set| !set.is_empty())
    }

    fn evict_one(&mut self, protected: &BTreeSet<EvidenceId>) -> bool {
        for target_tier in [RetentionTier::Disposable, RetentionTier::Reusable] {
            let victim = self
                .records
                .values()
                .find(|r| {
                    r.tier == target_tier
                        && !protected.contains(&r.id)
                        && !self.has_surviving_dependents(r.id)
                })
                .map(|r| r.id);
            if let Some(id) = victim {
                if let Some(removed) = self.records.remove(&id) {
                    for dep in removed.dependencies {
                        if let Some(set) = self.dependents.get_mut(&dep) {
                            set.remove(&id);
                            if set.is_empty() {
                                self.dependents.remove(&dep);
                            }
                        }
                    }
                }
                self.invalidated.remove(&id);
                return true;
            }
        }
        false
    }

    /// Applies §4d.8.8 invalidation rules transitively across `dependents`:
    /// - Raw words and concrete traces are preserved unless invalidated via a
    ///   stale dependency (which `insert` forbids).
    /// - Changing the DFA invalidates older `DfaLabel` / `IceImplication`.
    /// - Changing the invariant epoch invalidates older `IceImplication`s.
    /// - Changing the suffix set invalidates older `DerivedFeature`s and
    ///   `IceImplication`s.
    pub fn invalidate(&mut self, event: InvalidationEvent) -> usize {
        match event {
            InvalidationEvent::NewDfa {
                spec_id,
                content_hash,
            } => self.current_dfa = Some((spec_id, content_hash)),
            InvalidationEvent::NewInvariantEpoch(cur) => {
                if self.current_invariant_epoch.is_some_and(|prev| cur < prev) {
                    return 0;
                }
                self.current_invariant_epoch = Some(cur);
            }
            InvalidationEvent::NewSuffixEpoch(cur) => {
                if self.current_suffix_epoch.is_some_and(|prev| cur < prev) {
                    return 0;
                }
                self.current_suffix_epoch = Some(cur);
            }
        }
        let mut queue = VecDeque::new();
        let mut newly_invalid = 0usize;
        for (&id, rec) in &self.records {
            if self.invalidated.contains(&id) {
                continue;
            }
            let stale = match (event, &rec.payload) {
                (
                    InvalidationEvent::NewDfa {
                        spec_id: cur_id,
                        content_hash: cur_hash,
                    },
                    DiscoveryPayload::DfaLabel {
                        spec_id,
                        content_hash,
                        ..
                    },
                ) => (*spec_id, *content_hash) != (cur_id, cur_hash),
                (
                    InvalidationEvent::NewDfa {
                        spec_id: cur_id,
                        content_hash: cur_hash,
                    },
                    DiscoveryPayload::IceImplication {
                        spec_id,
                        content_hash,
                        ..
                    },
                ) => (*spec_id, *content_hash) != (cur_id, cur_hash),
                (
                    InvalidationEvent::NewInvariantEpoch(cur),
                    DiscoveryPayload::IceImplication { epoch, .. },
                ) => *epoch != cur,
                (
                    InvalidationEvent::NewSuffixEpoch(cur),
                    DiscoveryPayload::DerivedFeature { suffix_epoch, .. },
                ) => *suffix_epoch != cur,
                (
                    InvalidationEvent::NewSuffixEpoch(cur),
                    DiscoveryPayload::IceImplication { suffix_epoch, .. },
                ) => *suffix_epoch != cur,
                (
                    InvalidationEvent::NewDfa { .. }
                    | InvalidationEvent::NewInvariantEpoch(_)
                    | InvalidationEvent::NewSuffixEpoch(_),
                    DiscoveryPayload::RawWord(_)
                    | DiscoveryPayload::ConcreteTrace { .. }
                    | DiscoveryPayload::Exclusion { .. },
                ) => false,
                (InvalidationEvent::NewInvariantEpoch(_), DiscoveryPayload::DfaLabel { .. })
                | (InvalidationEvent::NewSuffixEpoch(_), DiscoveryPayload::DfaLabel { .. })
                | (InvalidationEvent::NewInvariantEpoch(_), DiscoveryPayload::DerivedFeature { .. })
                | (InvalidationEvent::NewDfa { .. }, DiscoveryPayload::DerivedFeature { .. }) => {
                    false
                }
            };
            if stale {
                self.invalidated.insert(id);
                queue.push_back(id);
                newly_invalid += 1;
            }
        }
        while let Some(stale_id) = queue.pop_front() {
            let Some(children) = self.dependents.get(&stale_id) else {
                continue;
            };
            for &child in children {
                if self.invalidated.insert(child) {
                    queue.push_back(child);
                    newly_invalid += 1;
                }
            }
        }
        newly_invalid
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capacity_zero_and_missing_dependency_rejected() {
        let mut zero = EvidenceStore::new(0);
        assert_eq!(
            zero.insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Disposable,
                DiscoveryPayload::RawWord(vec![1]),
                vec![],
            ),
            Err(StoreError::CapacityZero)
        );
        let mut store = EvidenceStore::new(2);
        assert_eq!(
            store.insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Reusable,
                DiscoveryPayload::RawWord(vec![1]),
                vec![EvidenceId(99)],
            ),
            Err(StoreError::MissingDependency(EvidenceId(99)))
        );
    }

    #[test]
    fn insert_never_evicts_its_own_dependency_or_surviving_deps() {
        let mut store = EvidenceStore::new(2);
        let a = store
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Disposable,
                DiscoveryPayload::RawWord(vec![0xC2]),
                vec![],
            )
            .expect("a");
        let b = store
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Reusable,
                DiscoveryPayload::RawWord(vec![0x80]),
                vec![],
            )
            .expect("b");
        // Incoming Pinned record depends on Disposable `a`: must evict `b`, NOT `a`.
        let p = store
            .insert(
                EvidenceOrigin::CheckedTransition,
                RetentionTier::Pinned,
                DiscoveryPayload::IceImplication {
                    epoch: 0,
                    spec_id: 1,
                    content_hash: 100,
                    suffix_epoch: 0,
                    premise: "A".into(),
                    conclusion: "C1".into(),
                },
                vec![a],
            )
            .expect("p");
        assert!(store.get(a).is_some());
        assert!(store.get(p).is_some());
        assert!(store.get(b).is_none());

        // Multi-hop protection: Reusable `c` depends on Disposable `d`; neither can vanish.
        let mut s2 = EvidenceStore::new(2);
        let d = s2
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Disposable,
                DiscoveryPayload::RawWord(vec![1]),
                vec![],
            )
            .expect("d");
        let _r = s2
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Reusable,
                DiscoveryPayload::RawWord(vec![2]),
                vec![d],
            )
            .expect("r");
        // Adding a 3rd entry cannot evict `d` (depended on by `r`), so it can evict `r` instead!
        let _x = s2
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Disposable,
                DiscoveryPayload::RawWord(vec![3]),
                vec![],
            )
            .expect("x");
        assert!(s2.get(d).is_some());
    }

    #[test]
    fn transitive_invalidation_and_demote_preserve_raw_evidence() {
        let mut store = EvidenceStore::new(5);
        let word = store
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Reusable,
                DiscoveryPayload::RawWord(vec![0xC2, 0x80]),
                vec![],
            )
            .expect("raw word");
        let trace = store
            .insert(
                EvidenceOrigin::ConcreteEntry,
                RetentionTier::Reusable,
                DiscoveryPayload::ConcreteTrace {
                    word: vec![0xE0, 0x80],
                    accepted: false,
                },
                vec![],
            )
            .expect("trace");
        let label = store
            .insert(
                EvidenceOrigin::SymbolicModel,
                RetentionTier::Reusable,
                DiscoveryPayload::DfaLabel {
                    spec_id: 1,
                    content_hash: 0xAA,
                    word: vec![0xC2, 0x80],
                    state: 0,
                },
                vec![word],
            )
            .expect("label");
        // `ice` claims spec_id=2/hash=0xBB, yet depends on stale `label` -> must invalidate transitively.
        let ice = store
            .insert(
                EvidenceOrigin::CheckedTransition,
                RetentionTier::Pinned,
                DiscoveryPayload::IceImplication {
                    epoch: 0,
                    spec_id: 2,
                    content_hash: 0xBB,
                    suffix_epoch: 0,
                    premise: "A".into(),
                    conclusion: "A".into(),
                },
                vec![label],
            )
            .expect("ice");

        assert_eq!(
            store.invalidate(InvalidationEvent::NewDfa {
                spec_id: 2,
                content_hash: 0xBB
            }),
            2
        );
        assert!(!store.is_valid(label));
        assert!(!store.is_valid(ice));
        assert!(store.is_valid(word));
        assert!(store.is_valid(trace));
        // Idempotent second call.
        assert_eq!(
            store.invalidate(InvalidationEvent::NewDfa {
                spec_id: 2,
                content_hash: 0xBB
            }),
            0
        );

        // Same spec_id=2 with a different DFA content_hash must invalidate labels for 0xBB
        // and reject late inserts for 0xBB.
        let label_same_spec = store
            .insert(
                EvidenceOrigin::SymbolicModel,
                RetentionTier::Disposable,
                DiscoveryPayload::DfaLabel {
                    spec_id: 2,
                    content_hash: 0xBB,
                    word: vec![0x42],
                    state: 0,
                },
                vec![word],
            )
            .expect("label_same_spec");
        assert_eq!(
            store.invalidate(InvalidationEvent::NewDfa {
                spec_id: 2,
                content_hash: 0xCC
            }),
            1
        );
        assert!(!store.is_valid(label_same_spec));
        assert_eq!(
            store.insert(
                EvidenceOrigin::SymbolicModel,
                RetentionTier::Disposable,
                DiscoveryPayload::DfaLabel {
                    spec_id: 2,
                    content_hash: 0xBB,
                    word: vec![0x43],
                    state: 0,
                },
                vec![word],
            ),
            Err(StoreError::StalePayload)
        );

        // Inserting with invalidated dependency must be rejected.
        assert_eq!(
            store.insert(
                EvidenceOrigin::SymbolicModel,
                RetentionTier::Disposable,
                DiscoveryPayload::DerivedFeature {
                    suffix_epoch: 0,
                    label: "f".into(),
                },
                vec![label],
            ),
            Err(StoreError::InvalidDependency(label))
        );

        // Demoting invalidated pinned `ice` allows reclamation.
        assert!(store.demote_invalidated(ice));
        assert!(!store.demote_invalidated(word));

        // Suffix epoch & invariant epoch checks on fresh records.
        let feat = store
            .insert(
                EvidenceOrigin::SyntheticExperiment,
                RetentionTier::Reusable,
                DiscoveryPayload::DerivedFeature {
                    suffix_epoch: 0,
                    label: "s0".into(),
                },
                vec![word],
            )
            .expect("feat");
        assert_eq!(store.invalidate(InvalidationEvent::NewSuffixEpoch(1)), 1);
        assert!(!store.is_valid(feat));
        assert!(store.is_valid(word));
        // Delayed lower suffix epoch must NOT rewind the watermark!
        assert_eq!(store.invalidate(InvalidationEvent::NewSuffixEpoch(0)), 0);
        assert_eq!(
            store.insert(
                EvidenceOrigin::SyntheticExperiment,
                RetentionTier::Disposable,
                DiscoveryPayload::DerivedFeature {
                    suffix_epoch: 0,
                    label: "stale_suffix".into(),
                },
                vec![word],
            ),
            Err(StoreError::StalePayload)
        );
        // Delayed lower invariant epoch must NOT rewind the watermark!
        assert_eq!(store.invalidate(InvalidationEvent::NewInvariantEpoch(2)), 0);
        assert_eq!(store.invalidate(InvalidationEvent::NewInvariantEpoch(1)), 0);
        assert_eq!(
            store.insert(
                EvidenceOrigin::CheckedTransition,
                RetentionTier::Disposable,
                DiscoveryPayload::IceImplication {
                    epoch: 1,
                    spec_id: 2,
                    content_hash: 0xCC,
                    suffix_epoch: 1,
                    premise: "A".into(),
                    conclusion: "A".into(),
                },
                vec![word],
            ),
            Err(StoreError::StalePayload)
        );

        // Late insert carrying a pre-invalidation DFA spec_id must be rejected as StalePayload!
        assert_eq!(
            store.insert(
                EvidenceOrigin::SymbolicModel,
                RetentionTier::Disposable,
                DiscoveryPayload::DfaLabel {
                    spec_id: 1,
                    content_hash: 0xAA,
                    word: vec![0x41],
                    state: 0,
                },
                vec![word],
            ),
            Err(StoreError::StalePayload)
        );
    }
}
