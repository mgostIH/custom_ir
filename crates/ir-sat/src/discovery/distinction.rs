//! Pair-product BFS distinguishing suffix generator for finite DFAs.
use std::collections::{BTreeMap, VecDeque};

use super::dfa::{CandidateDfa, StateId};

/// Finds a shortest byte word `w` such that `dfa.accepts(w)` differs starting
/// from `left` vs `right`, or `None` if the two states are language-equivalent.
pub fn distinguishing_suffix(dfa: &CandidateDfa, left: StateId, right: StateId) -> Option<Vec<u8>> {
    if left == right {
        return None;
    }
    let n = dfa.state_count();
    if dfa.accepting.len() != n || (left.0 as usize) >= n || (right.0 as usize) >= n {
        return None;
    }
    if dfa.transitions.iter().any(|row| row.iter().any(|s| (s.0 as usize) >= n)) {
        return None;
    }
    if dfa.accepting[left.0 as usize] != dfa.accepting[right.0 as usize] {
        return Some(Vec::new());
    }
    let mut parent: BTreeMap<(StateId, StateId), ((StateId, StateId), u8)> = BTreeMap::new();
    let mut queue = VecDeque::new();
    let start = (left, right);
    queue.push_back(start);
    parent.insert(start, (start, 0));

    while let Some((p, q)) = queue.pop_front() {
        for b in 0u8..=255 {
            let np = dfa.transitions[p.0 as usize][usize::from(b)];
            let nq = dfa.transitions[q.0 as usize][usize::from(b)];
            if np == nq || parent.contains_key(&(np, nq)) {
                continue;
            }
            parent.insert((np, nq), ((p, q), b));
            if dfa.accepting[np.0 as usize] != dfa.accepting[nq.0 as usize] {
                let mut word = Vec::new();
                let mut cur = (np, nq);
                while cur != start {
                    let &(prev, byte) = parent.get(&cur)?;
                    word.push(byte);
                    cur = prev;
                }
                word.reverse();
                return Some(word);
            }
            queue.push_back((np, nq));
        }
    }
    None
}
