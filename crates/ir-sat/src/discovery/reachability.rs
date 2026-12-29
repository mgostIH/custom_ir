//! Three-way reachability engine (§4a.11, §5.14).
//!
//! - Bounded path search can establish `Reachable` ONLY when a concrete trace
//!   matches the exact state predicate.
//! - Exhausting a bounded search ALWAYS returns `Unknown`, never `Unreachable`.
//! - `Unreachable` requires an explicit checked [`ExclusionProof`] indexed by
//!   exact `(phase, domain)`.
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PhaseDomainKey {
    pub phase_id: u64,
    pub domain_id: u64,
    pub predicate_id: u64,
}

/// Token proving a predicate is excluded on an exact `(phase, domain)` at a
/// specific `invariant_epoch`. Constructor is crate-private so untrusted
/// callers cannot forge `Unreachable` or replay an exclusion across epochs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExclusionProof {
    key: PhaseDomainKey,
    certificate_digest: [u8; 32],
    invariant_epoch: u64,
}

impl ExclusionProof {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn from_checked_digest(key: PhaseDomainKey, certificate_digest: [u8; 32]) -> Self {
        Self::from_checked_digest_at_epoch(key, certificate_digest, 0)
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn from_checked_digest_at_epoch(
        key: PhaseDomainKey,
        certificate_digest: [u8; 32],
        invariant_epoch: u64,
    ) -> Self {
        Self {
            key,
            certificate_digest,
            invariant_epoch,
        }
    }

    pub fn key(&self) -> PhaseDomainKey {
        self.key
    }

    pub fn certificate_digest(&self) -> [u8; 32] {
        self.certificate_digest
    }

    pub fn invariant_epoch(&self) -> u64 {
        self.invariant_epoch
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExclusionWitness<S> {
    pub key: PhaseDomainKey,
    pub state: S,
    pub path: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReachabilityQuery<S> {
    pub key: PhaseDomainKey,
    pub invariant_epoch: u64,
    pub initial: S,
    pub max_steps: usize,
    pub max_states: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReachabilityOutcome<S> {
    Reachable(ExclusionWitness<S>),
    Unreachable(ExclusionProof),
    Unknown(&'static str),
}

/// Runs a bounded BFS looking for a concrete state satisfying `predicate`.
/// Checks `predicate(&query.initial)` first so a contradictory exclusion digest
/// can never hide a concretely reachable initial state. Exhausting a bounded
/// search without a matching `ExclusionProof` ALWAYS returns `Unknown`.
pub fn bounded_reachability<S: Clone + Eq + Ord>(
    query: ReachabilityQuery<S>,
    step: impl Fn(&S, u8) -> Option<S>,
    predicate: impl Fn(&S) -> bool,
    exclusion: Option<ExclusionProof>,
) -> ReachabilityOutcome<S> {
    if predicate(&query.initial) {
        return ReachabilityOutcome::Reachable(ExclusionWitness {
            key: query.key,
            state: query.initial,
            path: Vec::new(),
        });
    }
    if let Some(proof) = exclusion
        && proof.key() == query.key
        && proof.invariant_epoch() == query.invariant_epoch
    {
        return ReachabilityOutcome::Unreachable(proof);
    }
    let mut visited = BTreeSet::new();
    let mut queue: VecDeque<(S, Vec<u8>)> = VecDeque::new();
    visited.insert(query.initial.clone());
    queue.push_back((query.initial, Vec::new()));

    let mut steps = 0usize;
    while let Some((cur, path)) = queue.pop_front() {
        for b in 0u8..=255 {
            if steps >= query.max_steps {
                return ReachabilityOutcome::Unknown("search step bound exhausted");
            }
            steps += 1;
            let Some(next) = step(&cur, b) else {
                continue;
            };
            let mut next_path = path.clone();
            next_path.push(b);
            if predicate(&next) {
                return ReachabilityOutcome::Reachable(ExclusionWitness {
                    key: query.key,
                    state: next,
                    path: next_path,
                });
            }
            if visited.contains(&next) {
                continue;
            }
            if visited.len() >= query.max_states {
                return ReachabilityOutcome::Unknown("search state bound exhausted");
            }
            visited.insert(next.clone());
            queue.push_back((next, next_path));
        }
    }
    // Without an independently checked exclusion proof, even a small explored
    // fragment stays `Unknown` unless the caller supplies an `ExclusionProof`.
    ReachabilityOutcome::Unknown("bounded exploration found no witness; no checked exclusion proof")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crate_private_exclusion_proof_requires_exact_key_and_misses_initial_hit() {
        let key = PhaseDomainKey {
            phase_id: 1,
            domain_id: 2,
            predicate_id: 3,
        };
        let wrong = PhaseDomainKey {
            phase_id: 99,
            domain_id: 2,
            predicate_id: 3,
        };
        assert!(matches!(
            bounded_reachability(
                ReachabilityQuery { key, invariant_epoch: 0, initial: 0u8, max_steps: 10, max_states: 4 },
                |s, b| Some(s.wrapping_add(b)),
                |s| *s == 0,
                Some(ExclusionProof::from_checked_digest_at_epoch(key, [9; 32], 0)),
            ),
            ReachabilityOutcome::Reachable(_)
        ));
        assert!(matches!(
            bounded_reachability(
                ReachabilityQuery { key, invariant_epoch: 0, initial: 1u8, max_steps: 10, max_states: 4 },
                |s, _| Some(*s),
                |s| *s == 2,
                Some(ExclusionProof::from_checked_digest_at_epoch(wrong, [0; 32], 0)),
            ),
            ReachabilityOutcome::Unknown(_)
        ));
        // Stale epoch-0 exclusion must NOT make an epoch-1 search return Unreachable.
        assert!(matches!(
            bounded_reachability(
                ReachabilityQuery { key, invariant_epoch: 1, initial: 1u8, max_steps: 10, max_states: 4 },
                |s, _| Some(*s),
                |s| *s == 2,
                Some(ExclusionProof::from_checked_digest_at_epoch(key, [7; 32], 0)),
            ),
            ReachabilityOutcome::Unknown(_)
        ));
        assert!(matches!(
            bounded_reachability(
                ReachabilityQuery { key, invariant_epoch: 1, initial: 1u8, max_steps: 10, max_states: 4 },
                |s, _| Some(*s),
                |s| *s == 2,
                Some(ExclusionProof::from_checked_digest_at_epoch(key, [7; 32], 1)),
            ),
            ReachabilityOutcome::Unreachable(_)
        ));
    }
}
