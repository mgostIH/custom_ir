//! Bounded residual-language `ObservationTable` ($L^*$) learner (§4a.3, §5.14).
//!
//! Maintains a prefix-closed set `S` (`prefixes`) and suffix-closed set `E`
//! (`suffixes`), always retaining the empty suffix `ε` at `suffixes[0]`.
//! Never coerces `Undefined` membership outcomes into `Rejected`.
use std::collections::{BTreeMap, BTreeSet};

use super::dfa::{CandidateDfa, StateId};
use super::membership::{MembershipCache, MembershipOutcome, UndefinedReason};
use super::word::{WordArena, WordId};

pub type Signature = Vec<bool>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LearningBudget {
    pub max_states: usize,
    pub max_prefixes: usize,
    pub max_suffixes: usize,
    pub max_word_len: usize,
    pub max_epochs: usize,
    pub max_membership_cells: usize,
    pub max_word_bytes: usize,
}

impl Default for LearningBudget {
    fn default() -> Self {
        Self {
            max_states: 64,
            max_prefixes: 512,
            max_suffixes: 64,
            max_word_len: 256,
            max_epochs: 64,
            max_membership_cells: 100_000,
            max_word_bytes: 1 << 20,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LearningOutcome {
    Candidate(CandidateDfa),
    UndefinedMembership {
        word: Vec<u8>,
        reason: UndefinedReason,
    },
    BudgetExceeded(&'static str),
}

pub struct ObservationTable {
    pub arena: WordArena,
    prefixes: Vec<WordId>,
    prefix_set: BTreeSet<WordId>,
    suffixes: Vec<WordId>,
    suffix_set: BTreeSet<WordId>,
    pub cache: MembershipCache,
    queried_cells: BTreeSet<Box<[u8]>>,
    pub budget: LearningBudget,
    /// Independent epoch counter for invariant refinement; failing an invariant
    /// increments this without modifying the learned DFA.
    pub invariant_epoch: u64,
}

impl ObservationTable {
    pub fn new(cache: MembershipCache, budget: LearningBudget) -> Self {
        let arena = WordArena::new(budget.max_word_len, budget.max_word_bytes);
        let eps = arena.empty();
        Self {
            arena,
            prefixes: vec![eps],
            prefix_set: BTreeSet::from([eps]),
            suffixes: vec![eps],
            suffix_set: BTreeSet::from([eps]),
            cache,
            queried_cells: BTreeSet::new(),
            budget,
            invariant_epoch: 0,
        }
    }

    pub fn prefixes(&self) -> &[WordId] {
        &self.prefixes
    }

    pub fn suffixes(&self) -> &[WordId] {
        &self.suffixes
    }

    pub fn record_invariant_failure(&mut self) {
        self.invariant_epoch = self.invariant_epoch.saturating_add(1);
    }

    fn query(
        &mut self,
        word: WordId,
        oracle: &mut impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> Result<bool, LearningOutcome> {
        let bytes = self
            .arena
            .get(word)
            .ok_or(LearningOutcome::BudgetExceeded("unknown word"))?
            .to_vec();
        if !self.queried_cells.contains(bytes.as_slice()) {
            if self.queried_cells.len() >= self.budget.max_membership_cells {
                return Err(LearningOutcome::BudgetExceeded("max_membership_cells limit"));
            }
            self.queried_cells.insert(bytes.clone().into_boxed_slice());
        }
        if let Some(cached) = self.cache.get(&bytes) {
            return match cached {
                MembershipOutcome::Accepted => Ok(true),
                MembershipOutcome::Rejected => Ok(false),
                MembershipOutcome::Undefined(reason) => Err(LearningOutcome::UndefinedMembership {
                    word: bytes,
                    reason,
                }),
            };
        }
        let outcome = oracle(&bytes);
        if !self.cache.insert(&bytes, outcome) {
            return Err(LearningOutcome::BudgetExceeded("membership cache full"));
        }
        match outcome {
            MembershipOutcome::Accepted => Ok(true),
            MembershipOutcome::Rejected => Ok(false),
            MembershipOutcome::Undefined(reason) => Err(LearningOutcome::UndefinedMembership {
                word: bytes,
                reason,
            }),
        }
    }

    fn row(
        &mut self,
        prefix: WordId,
        oracle: &mut impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> Result<Signature, LearningOutcome> {
        let suffixes = self.suffixes.clone();
        let mut sig = Vec::with_capacity(suffixes.len());
        for s in suffixes {
            let full = self
                .arena
                .concat(prefix, s)
                .ok_or(LearningOutcome::BudgetExceeded("word arena limit"))?;
            sig.push(self.query(full, oracle)?);
        }
        Ok(sig)
    }

    fn add_prefix(&mut self, word: WordId) -> Result<(), LearningOutcome> {
        if self.prefix_set.contains(&word) {
            return Ok(());
        }
        if self.prefixes.len() >= self.budget.max_prefixes {
            return Err(LearningOutcome::BudgetExceeded("max_prefixes limit"));
        }
        self.prefix_set.insert(word);
        self.prefixes.push(word);
        Ok(())
    }

    fn add_suffix(&mut self, word: WordId) -> Result<(), LearningOutcome> {
        if self.suffix_set.contains(&word) {
            return Ok(());
        }
        if self.suffixes.len() >= self.budget.max_suffixes {
            return Err(LearningOutcome::BudgetExceeded("max_suffixes limit"));
        }
        self.suffix_set.insert(word);
        self.suffixes.push(word);
        Ok(())
    }

    fn build_hypothesis_with_budget(
        &mut self,
        oracle: &mut impl FnMut(&[u8]) -> MembershipOutcome,
        epochs_used: &mut usize,
    ) -> LearningOutcome {
        if self.budget.max_prefixes == 0 || self.budget.max_suffixes == 0 {
            return LearningOutcome::BudgetExceeded("zero prefix or suffix budget");
        }
        if self.suffixes.is_empty() || self.arena.get(self.suffixes[0]) != Some(&[][..]) {
            return LearningOutcome::BudgetExceeded("missing empty suffix invariant");
        }
        while *epochs_used < self.budget.max_epochs {
            *epochs_used += 1;
            let mut changed = false;

            let prefixes = self.prefixes.clone();
            let mut sig_to_state: BTreeMap<Signature, usize> = BTreeMap::new();
            let mut prefix_sigs: Vec<Signature> = Vec::with_capacity(prefixes.len());
            for &p in &prefixes {
                let sig = match self.row(p, oracle) {
                    Ok(s) => s,
                    Err(stop) => return stop,
                };
                if !sig_to_state.contains_key(&sig) {
                    if sig_to_state.len() >= self.budget.max_states {
                        return LearningOutcome::BudgetExceeded("max_states limit");
                    }
                    sig_to_state.insert(sig.clone(), sig_to_state.len());
                }
                prefix_sigs.push(sig);
            }

            // 1. Closure: ensure every `s · b` has a matching row in S.
            'closure: for &p in &prefixes {
                for b in 0u8..=255 {
                    let ext = match self.arena.append_byte(p, b) {
                        Some(w) => w,
                        None => return LearningOutcome::BudgetExceeded("word arena limit"),
                    };
                    let sig = match self.row(ext, oracle) {
                        Ok(s) => s,
                        Err(stop) => return stop,
                    };
                    if !sig_to_state.contains_key(&sig) {
                        if sig_to_state.len() >= self.budget.max_states {
                            return LearningOutcome::BudgetExceeded("max_states limit");
                        }
                        if let Err(stop) = self.add_prefix(ext) {
                            return stop;
                        }
                        changed = true;
                        break 'closure;
                    }
                }
            }
            if changed {
                continue;
            }

            // 2. Consistency: if `row(p1) == row(p2)`, then `row(p1·b) == row(p2·b)`.
            'consistency: for i in 0..prefixes.len() {
                for j in (i + 1)..prefixes.len() {
                    if prefix_sigs[i] != prefix_sigs[j] {
                        continue;
                    }
                    for b in 0u8..=255 {
                        let e1 = match self.arena.append_byte(prefixes[i], b) {
                            Some(w) => w,
                            None => return LearningOutcome::BudgetExceeded("word arena limit"),
                        };
                        let e2 = match self.arena.append_byte(prefixes[j], b) {
                            Some(w) => w,
                            None => return LearningOutcome::BudgetExceeded("word arena limit"),
                        };
                        let r1 = match self.row(e1, oracle) {
                            Ok(s) => s,
                            Err(stop) => return stop,
                        };
                        let r2 = match self.row(e2, oracle) {
                            Ok(s) => s,
                            Err(stop) => return stop,
                        };
                        if let Some((idx, _)) =
                            r1.iter().zip(&r2).enumerate().find(|(_, (x, y))| x != y)
                        {
                            let suf = self.suffixes[idx];
                            let new_suf = match self.arena.prepend_byte(b, suf) {
                                Some(w) => w,
                                None => return LearningOutcome::BudgetExceeded("word arena limit"),
                            };
                            if let Err(stop) = self.add_suffix(new_suf) {
                                return stop;
                            }
                            changed = true;
                            break 'consistency;
                        }
                    }
                }
            }
            if changed {
                continue;
            }

            // 3. Construct hypothesis DFA from unique rows (ε is always suffixes[0]).
            let mut reps: Vec<WordId> = Vec::new();
            let mut accepting: Vec<bool> = Vec::new();
            let mut state_of_sig: BTreeMap<Signature, StateId> = BTreeMap::new();
            for (idx, sig) in prefix_sigs.into_iter().enumerate() {
                if !state_of_sig.contains_key(&sig) {
                    let sid = StateId(reps.len() as u32);
                    state_of_sig.insert(sig.clone(), sid);
                    reps.push(prefixes[idx]);
                    let Some(&acc) = sig.first() else {
                        return LearningOutcome::BudgetExceeded("missing empty suffix signature");
                    };
                    accepting.push(acc);
                }
            }
            let mut transitions = Vec::with_capacity(reps.len());
            for &rep in &reps {
                let mut row = [StateId(0); 256];
                for b in 0u8..=255 {
                    let ext = match self.arena.append_byte(rep, b) {
                        Some(w) => w,
                        None => return LearningOutcome::BudgetExceeded("word arena limit"),
                    };
                    let sig = match self.row(ext, oracle) {
                        Ok(s) => s,
                        Err(stop) => return stop,
                    };
                    let Some(&target) = state_of_sig.get(&sig) else {
                        return LearningOutcome::BudgetExceeded("table became unclosed");
                    };
                    row[usize::from(b)] = target;
                }
                transitions.push(row);
            }
            let init_sig = match self.row(self.arena.empty(), oracle) {
                Ok(s) => s,
                Err(stop) => return stop,
            };
            let Some(&initial) = state_of_sig.get(&init_sig) else {
                return LearningOutcome::BudgetExceeded("initial row missing");
            };
            return LearningOutcome::Candidate(CandidateDfa {
                initial,
                accepting,
                transitions,
                access_words: reps,
                distinguishing_suffixes: self.suffixes.clone(),
            });
        }
        LearningOutcome::BudgetExceeded("max_epochs limit")
    }

    /// Closes and makes consistent the table, returning an uncertified `CandidateDfa`.
    pub fn build_hypothesis(
        &mut self,
        oracle: &mut impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> LearningOutcome {
        let mut epochs_used = 0usize;
        self.build_hypothesis_with_budget(oracle, &mut epochs_used)
    }

    /// Atomically adds all nonempty prefixes of `word` into `S` (`self.prefixes`),
    /// preserving prefix closure while leaving `ε` retained in `E` (`self.suffixes`).
    pub fn add_counterexample(&mut self, word: &[u8]) -> Result<(), LearningOutcome> {
        if word.is_empty() {
            return Err(LearningOutcome::BudgetExceeded("empty counterexample"));
        }
        if word.len() > self.budget.max_word_len {
            return Err(LearningOutcome::BudgetExceeded("word arena limit"));
        }
        let cp = self.arena.checkpoint();
        let mut staged = Vec::new();
        let mut staged_set = BTreeSet::new();
        for len in 1..=word.len() {
            let Some(pid) = self.arena.intern(&word[..len]) else {
                self.arena.rollback(cp);
                return Err(LearningOutcome::BudgetExceeded("word arena limit"));
            };
            if !self.prefix_set.contains(&pid) && staged_set.insert(pid) {
                if self.prefixes.len().saturating_add(staged.len()) >= self.budget.max_prefixes {
                    self.arena.rollback(cp);
                    return Err(LearningOutcome::BudgetExceeded("max_prefixes limit"));
                }
                staged.push(pid);
            }
        }
        for pid in staged {
            self.prefix_set.insert(pid);
            self.prefixes.push(pid);
        }
        Ok(())
    }

    /// Full bounded $L^*$ loop with an untrusted equivalence oracle sharing one
    /// total `max_epochs` budget.
    pub fn learn(
        &mut self,
        membership: &mut impl FnMut(&[u8]) -> MembershipOutcome,
        equivalence: &mut impl FnMut(&CandidateDfa) -> Option<Vec<u8>>,
    ) -> LearningOutcome {
        let mut epochs_used = 0usize;
        while epochs_used < self.budget.max_epochs {
            let hyp = match self.build_hypothesis_with_budget(membership, &mut epochs_used) {
                LearningOutcome::Candidate(dfa) => dfa,
                stop @ (LearningOutcome::UndefinedMembership { .. }
                | LearningOutcome::BudgetExceeded(_)) => return stop,
            };
            let Some(cex) = equivalence(&hyp) else {
                return LearningOutcome::Candidate(hyp);
            };
            if let Err(stop) = self.add_counterexample(&cex) {
                return stop;
            }
        }
        LearningOutcome::BudgetExceeded("max_epochs limit")
    }
}
