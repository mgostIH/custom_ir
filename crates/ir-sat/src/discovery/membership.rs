//! Keyed membership cache bound to raw byte words (eliminating cross-arena
//! `WordId` aliasing) while keeping `Undefined` distinct from `Rejected`.
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProblemId(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ResetKey(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObservationKey(pub u64);

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MembershipKey {
    pub subject: ProblemId,
    pub word: Box<[u8]>,
    pub reset: ResetKey,
    pub observation: ObservationKey,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UndefinedReason {
    ReplayFailure,
    UnsupportedInstruction,
    FuelExhausted,
    FaultingRead,
    MissingEnvironment,
}

/// Result of querying a concrete word against a subject.
/// `Undefined` MUST NEVER be coerced into `Rejected`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MembershipOutcome {
    Accepted,
    Rejected,
    Undefined(UndefinedReason),
}

impl MembershipOutcome {
    pub fn as_bool(self) -> Option<bool> {
        match self {
            Self::Accepted => Some(true),
            Self::Rejected => Some(false),
            Self::Undefined(_) => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MembershipCache {
    subject: ProblemId,
    reset: ResetKey,
    observation: ObservationKey,
    entries: BTreeMap<MembershipKey, MembershipOutcome>,
    max_entries: usize,
}

impl MembershipCache {
    pub fn new(
        subject: ProblemId,
        reset: ResetKey,
        observation: ObservationKey,
        max_entries: usize,
    ) -> Self {
        Self {
            subject,
            reset,
            observation,
            entries: BTreeMap::new(),
            max_entries,
        }
    }

    pub fn key(&self, word: &[u8]) -> MembershipKey {
        MembershipKey {
            subject: self.subject,
            word: word.into(),
            reset: self.reset,
            observation: self.observation,
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn get(&self, word: &[u8]) -> Option<MembershipOutcome> {
        self.entries.get(&self.key(word)).copied()
    }

    pub fn insert(&mut self, word: &[u8], outcome: MembershipOutcome) -> bool {
        let key = self.key(word);
        if let Some(prev) = self.entries.get(&key) {
            return *prev == outcome;
        }
        if self.entries.len() >= self.max_entries {
            return false;
        }
        self.entries.insert(key, outcome);
        true
    }

    /// Invalidates cached answers when the observation contract changes while
    /// keeping the arena words intact.
    pub fn rekey_observation(&mut self, observation: ObservationKey) {
        if self.observation != observation {
            self.observation = observation;
            self.entries.clear();
        }
    }
}
