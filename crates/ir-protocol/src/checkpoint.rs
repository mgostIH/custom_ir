//! Budgeted storage for opaque checkpoint state.

use std::collections::BTreeMap;

use crate::{CheckpointId, RuntimeError};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckpointBudget {
    pub max_checkpoints: usize,
    pub max_total_bytes: usize,
}

/// Count and byte budgets for active checkpoints. The backend supplies each
/// state's retained-size estimate; rejected insertions do not consume an ID.
pub struct CheckpointStore<S> {
    budget: CheckpointBudget,
    states: BTreeMap<u64, (S, usize)>,
    active_bytes: usize,
    next_id: u64,
}

impl<S> CheckpointStore<S> {
    pub fn new(budget: CheckpointBudget) -> Self {
        Self { budget, states: BTreeMap::new(), active_bytes: 0, next_id: 1 }
    }

    pub fn insert(&mut self, state: S, state_bytes: usize) -> Result<CheckpointId, RuntimeError> {
        self.insert_with(state_bytes, || state)
    }

    // Admit the checkpoint before cloning potentially large execution state.
    pub fn insert_with(&mut self, state_bytes: usize, state: impl FnOnce() -> S) -> Result<CheckpointId, RuntimeError> {
        let count = self.active_count();
        let total = self.active_bytes.checked_add(state_bytes);
        let Some(total) = total.filter(|&bytes| count < self.budget.max_checkpoints && bytes <= self.budget.max_total_bytes) else {
            return Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: self.budget.max_checkpoints as u64,
                limit_bytes: self.budget.max_total_bytes as u64,
                active_checkpoints: count as u64,
                active_bytes: self.active_bytes as u64,
                requested_bytes: state_bytes as u64,
            });
        };
        let id = self.next_id;
        let next = id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
        self.states.insert(id, (state(), state_bytes));
        self.next_id = next;
        self.active_bytes = total;
        Ok(CheckpointId(id))
    }

    pub fn get(&self, id: CheckpointId) -> Result<&S, RuntimeError> {
        self.states.get(&id.0).map(|(state, _)| state).ok_or(RuntimeError::UnknownCheckpoint(id))
    }

    pub fn remove(&mut self, id: CheckpointId) -> Result<S, RuntimeError> {
        let (state, bytes) = self.states.remove(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))?;
        self.active_bytes -= bytes;
        Ok(state)
    }

    pub fn active_count(&self) -> usize { self.states.len() }
    pub fn active_bytes(&self) -> usize { self.active_bytes }
    pub fn budget(&self) -> CheckpointBudget { self.budget }

    pub fn set_budget(&mut self, budget: CheckpointBudget) { self.budget = budget; }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_limit_reclaims_bytes_and_never_reuses_ids() {
        let budget = CheckpointBudget { max_checkpoints: 1, max_total_bytes: 20 };
        let mut store = CheckpointStore::new(budget);
        let first = store.insert("first", 3).expect("first checkpoint");
        assert!(matches!(store.insert("rejected", 4), Err(RuntimeError::CheckpointBudgetExceeded {
            limit_checkpoints: 1, limit_bytes: 20, active_checkpoints: 1, active_bytes: 3, requested_bytes: 4,
        })));
        assert_eq!(store.get(first).expect("stored checkpoint"), &"first");
        assert_eq!(store.remove(first).expect("release"), "first");
        assert!(matches!(store.get(first), Err(RuntimeError::UnknownCheckpoint(id)) if id == first));
        assert!(matches!(store.remove(first), Err(RuntimeError::UnknownCheckpoint(id)) if id == first));
        assert_eq!((store.active_count(), store.active_bytes(), store.budget()), (0, 0, budget));
        let second = store.insert("second", 20).expect("reuse capacity");
        assert_eq!(second.0, first.0 + 1);
    }

    #[test]
    fn byte_limit_rejects_excess_and_overflow_without_consuming_capacity() {
        for (limit, requested) in [(12, 9), (usize::MAX, usize::MAX)] {
            let mut store = CheckpointStore::new(CheckpointBudget { max_checkpoints: 2, max_total_bytes: limit });
            let first = store.insert(1, 4).expect("first checkpoint");
            assert!(matches!(store.insert(2, requested), Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: 2, limit_bytes, active_checkpoints: 1, active_bytes: 4, requested_bytes,
            }) if limit_bytes == limit as u64 && requested_bytes == requested as u64));
            let second = store.insert(3, limit - 4).expect("fill budget exactly");
            assert_eq!(store.active_bytes(), limit);
            assert_eq!(store.remove(first).expect("release first"), 1);
            assert_eq!(store.active_bytes(), limit - 4);
            assert_eq!(store.remove(second).expect("release second"), 3);
            assert_eq!(store.active_bytes(), 0);
        }
    }
}
