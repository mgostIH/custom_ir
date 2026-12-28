//! Cut identity includes the phase as well as the entire location tuple.
//! Live registers, SSA, RAM, response ordinals and ghosts stay in the
//! executor's representation; the kernel never guesses a frame or liveness.

use super::Unsigned;
use sat_smt::Term;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Origin {
    Entry,
    Cut(usize),
}

#[derive(Clone, Copy, Debug)]
pub struct Cut<S, const N: usize> {
    pub phase: usize,
    pub locations: [usize; N],
    pub live: S,
}

/// The same annotation is instantiated on incoming states and on a fresh
/// state at the cut. For an exit the predicate is the postcondition.
#[derive(Debug)]
pub struct Annotation {
    pub predicate: Term,
    /// Most significant component first (outer loop before inner loop).
    pub rank: Vec<Unsigned>,
}

impl Annotation {
    pub fn assertion(predicate: Term) -> Self {
        Self {
            predicate,
            rank: Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Progress {
    /// Every cut-to-cut path must strictly decrease the common rank.
    Ranked,
    /// Partial correctness only. A path advancing *every* component may
    /// repeat. Otherwise it must decrease the common rank, even if the
    /// stuttering side alternates. A constant per-cut rank gives a finite
    /// stutter budget; only an all-sides advance can reset that budget.
    Matched,
}
