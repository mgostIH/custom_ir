//! A segment is one universal miter. Missing paths, clipped paths, and
//! failed assertions contribute counterexamples; none become assumptions.
//! Keep differences in positive polarity (some use a fresh byte witness).

use super::{
    Clauses, Edge, Error, Universal,
    logic::Candidate,
    memory::{Permission, RAM, expect},
};
use crate::footprint::{ByteRange, Footprint, symbolic};
use sat_smt::{Sort, Term, Terms};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Goal {
    Coverage(usize),
    Clipped,
    Alignment,
    Invariant(usize),
    Exit(usize),
    Descent { from: usize, to: usize },
    Assertion,
    Frame,
    Exclusion,
}

pub(super) fn boolean(s: &Terms, term: Term) -> Result<(), Error> {
    if term.index() >= s.len() || !s.sort(term).is_bool() {
        return Err(Error::InvalidTerm);
    }
    Ok(())
}

/// Ground final-state frame shared by segment checks and scoped consequences.
pub(super) fn frame_at(
    s: &mut Terms,
    entry: Term,
    exit: Term,
    address: Term,
    may_write: Term,
) -> Result<Term, Error> {
    expect(s, entry, RAM)?;
    expect(s, exit, RAM)?;
    expect(s, address, Sort::BitVec(64))?;
    boolean(s, may_write)?;
    Ok(symbolic::frame_at(s, entry, exit, address, may_write))
}

#[derive(Clone)]
pub(super) enum Check {
    Named(String),
    Permission(Permission),
}

/// One executed edge, identified by its ordinal, destination and actual
/// advances. Even an impossible edge must be supplied, with a false guard.
pub struct Arm<S, const N: usize> {
    pub(super) ordinal: usize,
    pub(super) edge: Edge<N>,
    pub(super) guard: Term,
    pub(super) live: S,
    pub(super) violations: Vec<(Goal, Term, Check)>,
    pub(super) universals: Vec<Universal>,
    pub(super) candidates: Vec<Candidate>,
    // Some denotes a checked call, even when it only preserves state.
    pub(super) consequences: Option<Clauses>,
}

impl<S, const N: usize> Arm<S, N> {
    pub fn new(ordinal: usize, edge: Edge<N>, guard: Term, live: S) -> Self {
        Self {
            ordinal,
            edge,
            guard,
            live,
            violations: Vec::new(),
            universals: Vec::new(),
            candidates: Vec::new(),
            consequences: None,
        }
    }

    /// The executor reached a bound on these paths. They must be infeasible.
    pub fn clipped(&mut self, s: &Terms, path: Term) -> Result<(), Error> {
        boolean(s, path)?;
        self.violations
            .push((Goal::Clipped, path, Check::Named(String::new())));
        Ok(())
    }

    pub fn require(&mut self, s: &mut Terms, assertion: Term) -> Result<(), Error> {
        self.require_named(s, String::new(), assertion)
    }

    pub fn require_named(
        &mut self,
        s: &mut Terms,
        name: impl Into<String>,
        assertion: Term,
    ) -> Result<(), Error> {
        self.require_check(s, Check::Named(name.into()), assertion)
    }

    pub(super) fn require_check(
        &mut self,
        s: &mut Terms,
        check: Check,
        assertion: Term,
    ) -> Result<(), Error> {
        boolean(s, assertion)?;
        self.violations
            .push((Goal::Assertion, s.not(assertion), check));
        Ok(())
    }

    pub fn instantiate(&mut self, label: impl Into<String>, term: Term) {
        self.candidates
            .push(Candidate::Explicit(label.into(), term));
    }

    pub fn read_mem(&mut self, address: Term) {
        self.candidates.push(Candidate::ReadMem(address));
    }

    pub fn cursor(&mut self, term: Term) {
        self.candidates.push(Candidate::Cursor(term));
    }

    /// Check all unsigned indices below `bound` by looking for one fresh
    /// violating index. The bound is symbolic; this does not unroll a slice.
    pub fn for_all(
        &mut self,
        s: &mut Terms,
        bound: Term,
        assertion: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
    ) -> Result<(), Error> {
        if bound.index() >= s.len() || !s.sort(bound).is_bv() {
            return Err(Error::InvalidTerm);
        }
        let lo = s.bv_zero(s.width(bound));
        self.for_all_range(s, lo, bound, assertion)
    }

    pub fn for_all_range(
        &mut self,
        s: &mut Terms,
        lo: Term,
        hi: Term,
        assertion: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
    ) -> Result<(), Error> {
        self.universals
            .push(Universal::new(s, "bounded assertion", lo, hi, assertion)?);
        Ok(())
    }

    /// Final-state frame outside the permitted physical write set. Both
    /// arrays use absolute bv64 byte indices, not relative slice offsets.
    pub fn frame(
        &mut self,
        s: &mut Terms,
        entry: Term,
        exit: Term,
        permitted: &[ByteRange],
    ) -> Result<(), Error> {
        if entry == exit {
            expect(s, entry, RAM)?;
        } else {
            let byte = s.declare_bv("segment_frame", 64);
            let may_write = symbolic::contains(s, byte, permitted);
            let framed = frame_at(s, entry, exit, byte, may_write)?;
            self.violations
                .push((Goal::Frame, s.not(framed), Check::Named(String::new())));
        }
        Ok(())
    }

    /// Temporal exclusion, including masked and wrapping physical transfers.
    /// A later restoration cannot discharge this obligation.
    pub fn exclude(
        &mut self,
        s: &mut Terms,
        start: Term,
        effect: &Footprint<Term>,
        protected: &[ByteRange],
    ) -> Result<(), Error> {
        if start.index() >= s.len() || !s.sort(start).is_bv() {
            return Err(Error::InvalidTerm);
        }
        for lane in effect.lanes() {
            boolean(s, lane.commit)?;
        }
        let hit =
            symbolic::modular_overlap(s, start, effect, protected).map_err(Error::Footprint)?;
        self.violations
            .push((Goal::Exclusion, hit, Check::Named(String::new())));
        Ok(())
    }
}

/// One component of a merged product. `exit` never includes a live cut.
#[derive(Clone, Copy)]
pub(crate) struct Frontier {
    pub exit: Term,
    pub cut: Option<Term>,
    pub clipped: Term,
}

pub(crate) struct Segment {
    pub(super) domain: Term,
    pub(super) violations: Vec<Term>,
    pub(super) goals: Vec<Goal>,
}

impl Segment {
    pub(super) fn new(domain: Term) -> Self {
        Self {
            domain,
            violations: Vec::new(),
            goals: Vec::new(),
        }
    }

    pub(crate) fn reject(&mut self, goal: Goal, violation: Term) {
        self.goals.push(goal);
        self.violations.push(violation);
    }

    pub(super) fn cover(&mut self, s: &mut Terms, phase: usize, path: Term, covered: Term) {
        let missing = s.not(covered);
        self.reject(Goal::Coverage(phase), s.and2(path, missing));
    }

    /// Zip the complete frontiers, not just paths on which both machines
    /// finished. A single-sided exit/cut or any clipping is a violation.
    pub(crate) fn product(
        s: &mut Terms,
        domain: Term,
        sides: [Frontier; 2],
        different: Term,
    ) -> Self {
        let mut segment = Self::new(domain);
        let [l, r] = sides;
        let both = s.and2(l.exit, r.exit);
        segment.reject(Goal::Exit(0), s.and2(both, different));
        for side in sides {
            segment.reject(Goal::Clipped, side.clipped);
        }
        let all = s.tt();
        for (i, side) in sides.into_iter().enumerate() {
            let cut = side.cut.unwrap_or_else(|| s.ff());
            let covered = s.or2(side.exit, cut);
            segment.cover(s, i, all, covered);
            if side.cut.is_some() {
                segment.reject(Goal::Alignment, s.and2(side.exit, cut));
            }
        }
        segment.reject(Goal::Alignment, s.xor(l.exit, r.exit));
        segment
    }

    pub(crate) fn violation(&self, s: &mut Terms) -> Term {
        s.or(&self.violations)
    }
}
