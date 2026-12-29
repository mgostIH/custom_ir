//! Finite injectivity is checked before constructing predicates. The frozen
//! automaton supplies transitions, not privileged distinguishing words.
use super::{
    FinishCompiler, FinishError, FrozenDfa, LearningBudget, Signature, StateId,
    distinguishing_suffix,
};
use crate::proof::{Peaks, Solver, Term, Work};
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SignatureError {
    Budget(&'static str),
    Collision {
        left: StateId,
        right: StateId,
        suffix: Vec<u8>,
    },
    Equivalent {
        left: StateId,
        right: StateId,
    },
}

/// The byte strings themselves, never word IDs resolved in a different arena.
#[derive(Debug)]
pub struct SignatureTable {
    identity: (u64, u64),
    experiments: Vec<Box<[u8]>>,
    signatures: Vec<Signature>,
}

impl SignatureTable {
    fn empty(dfa: &FrozenDfa, budget: LearningBudget) -> Result<Self, SignatureError> {
        let count = dfa.dfa().state_count();
        if count > budget.max_states {
            return Err(SignatureError::Budget("states"));
        }
        Ok(Self {
            identity: dfa.identity(),
            experiments: Vec::new(),
            signatures: vec![Vec::new(); count],
        })
    }

    fn append(
        &mut self,
        dfa: &FrozenDfa,
        suffix: &[u8],
        budget: LearningBudget,
    ) -> Result<(), SignatureError> {
        let n = self.experiments.len();
        if n >= budget.max_suffixes
            || suffix.len() > budget.max_word_len
            || n >= budget.max_membership_cells / self.signatures.len()
            || self
                .experiments
                .iter()
                .map(|e| e.len())
                .sum::<usize>()
                .saturating_add(suffix.len())
                > budget.max_word_bytes
        {
            return Err(SignatureError::Budget("experiments"));
        }
        let dfa = dfa.dfa();
        for (start, row) in self.signatures.iter_mut().enumerate() {
            let end = suffix
                .iter()
                .fold(start, |q, &b| dfa.transitions[q][usize::from(b)].0 as usize);
            row.push(dfa.accepting[end]);
        }
        self.experiments.push(suffix.into());
        Ok(())
    }

    fn check(&self, frozen: &FrozenDfa) -> Result<(), SignatureError> {
        let mut seen = BTreeMap::new();
        for (index, row) in self.signatures.iter().enumerate() {
            let right = StateId(index as u32);
            if let Some(left) = seen.insert(row, right) {
                return Err(match distinguishing_suffix(frozen.dfa(), left, right) {
                    Some(suffix) => SignatureError::Collision {
                        left,
                        right,
                        suffix,
                    },
                    None => SignatureError::Equivalent { left, right },
                });
            }
        }
        Ok(())
    }

    /// Check a proposed experiment set; never pick an arbitrary duplicate.
    pub fn from_suffixes(
        dfa: &FrozenDfa,
        suffixes: &[&[u8]],
        budget: LearningBudget,
    ) -> Result<Self, SignatureError> {
        let mut table = Self::empty(dfa, budget)?;
        for suffix in suffixes {
            table.append(dfa, suffix, budget)?;
        }
        table.check(dfa)?;
        Ok(table)
    }

    /// Starting at epsilon, resolve each collision by pair-product BFS.
    pub fn derive(dfa: &FrozenDfa, budget: LearningBudget) -> Result<Self, SignatureError> {
        let mut table = Self::empty(dfa, budget)?;
        table.append(dfa, &[], budget)?;
        loop {
            match table.check(dfa) {
                Ok(()) => return Ok(table),
                Err(SignatureError::Collision { suffix, .. }) => {
                    table.append(dfa, &suffix, budget)?
                }
                Err(error) => return Err(error),
            }
        }
    }

    pub fn identity(&self) -> (u64, u64) {
        self.identity
    }
    pub fn experiments(&self) -> &[Box<[u8]>] {
        &self.experiments
    }
    pub fn signatures(&self) -> &[Signature] {
        &self.signatures
    }
    pub fn classify(&self, observed: &[bool]) -> Option<StateId> {
        self.signatures
            .iter()
            .position(|row| row == observed)
            .map(|q| StateId(q as u32))
    }
}

/// `defined` is the union of the exact classes, not an assumption. Coverage
/// on reachable cut states remains a separate simulation obligation.
#[derive(Debug)]
pub struct SignatureClassifier {
    table: SignatureTable,
    arena: u64,
    results: Vec<Term>,
    classes: Vec<Term>,
    defined: Term,
}

impl SignatureClassifier {
    pub fn compile(
        compiler: &mut FinishCompiler<'_, '_>,
        table: SignatureTable,
    ) -> Result<Self, FinishError> {
        let mut results = Vec::with_capacity(table.experiments.len());
        for suffix in &table.experiments {
            let experiment = compiler.specialize(suffix)?;
            results.push(
                experiment
                    .result(compiler.s)
                    .ok_or(FinishError::InvalidCut)?,
            );
        }
        let s = &mut compiler.s;
        let before = s.len();
        compiler.budget.reserve(
            Work {
                checker_work: table.signatures.len().saturating_mul(results.len()) as u64,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        let mut classes = Vec::with_capacity(table.signatures.len());
        for row in &table.signatures {
            let mut class = s.tt();
            for (&bit, &outcome) in row.iter().zip(&results) {
                let expected = if bit { outcome } else { s.not(outcome) };
                class = s.and2(class, expected);
            }
            classes.push(class);
        }
        let defined = s.or(&classes);
        super::suffix::charge(s, compiler.budget, before)?;
        Ok(Self {
            table,
            arena: s.arena_id(),
            results,
            classes,
            defined,
        })
    }

    pub fn table(&self) -> &SignatureTable {
        &self.table
    }
    pub fn results(&self, s: &Solver) -> Option<&[Term]> {
        (self.arena == s.arena_id()).then_some(&self.results)
    }
    pub fn class_predicates(&self, s: &Solver) -> Option<&[Term]> {
        (self.arena == s.arena_id()).then_some(&self.classes)
    }
    pub fn defined(&self, s: &Solver) -> Option<Term> {
        (self.arena == s.arena_id()).then_some(self.defined)
    }
}
