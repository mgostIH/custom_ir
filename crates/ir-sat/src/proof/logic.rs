//! Bounded introduction is a fresh counterexample query. Elimination is a
//! single finite pass over ground terms, never over terms it produces.

use super::{Error, Goal, Origin, check::query, memory::expect, segment::boolean};
use ir_core::ast::BlockId;
use sat_smt::{Kind, Solver, Term, Terms};
use std::collections::BTreeSet;

pub(super) fn validate(
    s: &Terms,
    roots: &[Term],
    scope: Option<&BTreeSet<Term>>,
) -> Result<(), Error> {
    if roots.iter().any(|t| t.index() >= s.len()) {
        return Err(Error::InvalidTerm);
    }
    for t in s.topological(roots) {
        if matches!(
            s.kind(t),
            Kind::Apply(_) | Kind::Fp(_) | Kind::RomRead { .. } | Kind::RomArray { .. }
        ) || s.fp_format(t).is_some()
            || s.sort(t) == sat_smt::Sort::RoundingMode
        {
            return Err(Error::InvalidTerm);
        }
        if s.is_var(t) && scope.is_some_and(|vars| !vars.contains(&t)) {
            return Err(Error::UnboundVariable(s.var_name(t).unwrap_or("?").into()));
        }
    }
    Ok(())
}

pub(super) enum DomainQuery {
    Inhabited,
    CoversRequested,
}

pub(super) fn domain(
    s: &mut Solver,
    requested: Term,
    propose: impl FnOnce(&mut Terms) -> Result<Term, Error>,
    mut query: impl FnMut(&mut Solver, DomainQuery, &[Term]) -> Result<Option<sat_smt::Model>, Error>,
) -> Result<Term, Error> {
    if !s.assertions().is_empty() {
        return Err(Error::AmbientAssertions);
    }
    boolean(s, requested)?;
    validate(s, &[requested], None)?;
    if query(s, DomainQuery::Inhabited, &[requested])?.is_none() {
        return Err(Error::EmptyDomain(Origin::Entry));
    }
    // A proposal can require fresh layout predicates and conjunctions.
    // They must not compete with the independent witness for arena space.
    let proved = propose(s)?;
    if requested != proved {
        boolean(s, proved)?;
        validate(s, &[proved], None)?;
        let missing = s.not(proved);
        if query(s, DomainQuery::CoversRequested, &[requested, missing])?.is_some() {
            return Err(Error::NarrowedDomain);
        }
    }
    Ok(proved)
}

#[derive(Clone, Debug)]
pub struct Universal {
    arena: u64,
    label: String,
    lo: Term,
    // None is the full physical byte ring, including address u64::MAX.
    hi: Option<Term>,
    index: Term,
    predicate: Term,
    base: Option<Term>,
}

impl Universal {
    /// Kernel-generated labels live under `@proof/`. Scripts can reference
    /// these labels but cannot declare clauses in that namespace.
    pub const FRAME_LABEL: &'static str = "@proof/frame";

    /// The unique name of a callee postcondition on a downstream segment.
    /// Each call terminates its block; a path never visits the same block
    /// twice before reaching a cut, where the ground context is reset.
    pub fn call_label(site: BlockId, label: &str) -> String {
        format!("@proof/call/{}/{label}", site.0)
    }

    pub(super) fn qualify_call(&mut self, site: BlockId) {
        self.label = Self::call_label(site, &self.label);
    }

    pub fn new(
        s: &mut Terms,
        label: impl Into<String>,
        lo: Term,
        hi: Term,
        assertion: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
    ) -> Result<Self, Error> {
        Self::with_index(
            s,
            label,
            lo,
            hi,
            |s, width| s.declare_bv("j", width),
            assertion,
        )
    }

    /// For front ends with their own name allocator. A reused symbol is
    /// rejected even if simplification erased all syntactic uses of it.
    pub fn with_index(
        s: &mut Terms,
        label: impl Into<String>,
        lo: Term,
        hi: Term,
        allocate: impl FnOnce(&mut Terms, u32) -> Term,
        assertion: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
    ) -> Result<Self, Error> {
        if lo.index() >= s.len() || !s.sort(lo).is_bv() {
            return Err(Error::InvalidTerm);
        }
        expect(s, hi, s.sort(lo))?;
        let arena = s.arena_id();
        let first = s.len();
        let index = allocate(s, s.width(lo));
        if arena != s.arena_id()
            || index.index() < first
            || index.index() >= s.len()
            || !s.is_var(index)
            || s.sort(index) != s.sort(lo)
        {
            return Err(Error::IndexCapture);
        }
        let predicate = assertion(s, index)?;
        if arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        boolean(s, predicate)?;
        validate(s, &[lo, hi, predicate], None)?;
        // A new witness inside the body cannot silently depend on j. All
        // free symbols other than j must predate the binder.
        if s.topological(&[predicate])
            .into_iter()
            .any(|v| s.is_var(v) && v != index && v.index() >= first)
        {
            return Err(Error::IndexCapture);
        }
        Ok(Self {
            arena,
            label: label.into(),
            lo,
            hi: Some(hi),
            index,
            predicate,
            base: None,
        })
    }

    pub fn physical(
        s: &mut Terms,
        label: &str,
        assertion: impl FnOnce(&mut Terms, Term) -> Result<Term, Error>,
    ) -> Result<Self, Error> {
        let zero = s.bv_zero(64);
        let mut fact = Self::new(s, label, zero, zero, assertion)?;
        fact.hi = None;
        Ok(fact)
    }

    /// Treat a flat read at `address >= base` as a candidate at
    /// `address - base`. Neither underflow nor an out-of-range index fires.
    pub fn relative_to(mut self, s: &Terms, base: Term) -> Result<Self, Error> {
        self.independent(s, &[base])?;
        validate(s, &[base], None)?;
        expect(s, base, s.sort(self.lo))?;
        self.base = Some(base);
        Ok(self)
    }

    pub fn label(&self) -> &str {
        &self.label
    }
    pub(super) fn storage_bytes(&self) -> usize {
        self.label.capacity()
    }
    pub fn bounds(&self) -> (Term, Option<Term>) {
        (self.lo, self.hi)
    }
    pub fn binder(&self) -> Term {
        self.index
    }
    pub fn body(&self) -> Term {
        self.predicate
    }
    pub fn read_base(&self) -> Option<Term> {
        self.base
    }

    /// Eliminate this premise at matching reads from the original roots.
    /// The result is conditional on the universal, not an independent fact.
    pub fn selected_instances(&self, s: &mut Terms, roots: &[Term]) -> Result<Term, Error> {
        self.independent(s, roots)?;
        validate(s, roots, None)?;
        let mut candidates = Vec::new();
        selected_indices(s, roots, &mut candidates);
        instances(s, std::slice::from_ref(self), &candidates)
    }

    pub(super) fn visible(&self, s: &Terms, hidden: &BTreeSet<Term>) -> bool {
        [Some(self.lo), self.hi, self.base, Some(self.predicate)]
            .into_iter()
            .flatten()
            .all(|t| visible(s, t, hidden))
    }

    pub fn independent(&self, s: &Terms, roots: &[Term]) -> Result<(), Error> {
        if self.arena != s.arena_id() || roots.iter().any(|t| t.index() >= s.len()) {
            return Err(Error::InvalidTerm);
        }
        if s.topological(roots).contains(&self.index) {
            return Err(Error::IndexCapture);
        }
        Ok(())
    }

    pub(super) fn bind(&self, s: &mut Terms, pairs: &[(Term, Term)]) -> Result<Self, Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        // The allocator may have produced a cut variable that also occurs
        // free in a replacement. Rename *before* substitution: otherwise
        // simplification can already have collapsed `return == j` to true.
        // Every template, key and replacement predates this declaration.
        let first = s.len();
        let index = s.declare_bv("j", s.width(self.index));
        if index.index() < first || !s.is_var(index) {
            return Err(Error::IndexCapture);
        }
        let predicate = s.substitute_pairs(&[self.predicate], &[(self.index, index)])[0];
        let mut roots = vec![self.lo, predicate];
        roots.extend(self.hi);
        roots.extend(self.base);
        let mut terms = s.substitute_pairs(&roots, pairs).into_iter();
        Ok(Self {
            index,
            lo: terms.next().expect("lower bound"),
            predicate: terms.next().expect("body"),
            hi: self.hi.and_then(|_| terms.next()),
            base: self.base.and_then(|_| terms.next()),
            ..self.clone()
        })
    }

    pub(super) fn instance(&self, s: &mut Terms, t: Term) -> Result<(Term, Term), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        expect(s, t, s.sort(self.index))?;
        let guard = if let Some(hi) = self.hi {
            let above = s.bvule(self.lo, t);
            let below = s.bvult(t, hi);
            s.and2(above, below)
        } else {
            s.tt()
        };
        let body = s.substitute_pairs(&[self.predicate], &[(self.index, t)])[0];
        Ok((guard, s.implies(guard, body)))
    }

    // Alpha-rename again at the actual VC, after the whole context (including
    // transition choices and ghost terms) has been constructed.
    pub(super) fn introduce(&self, s: &mut Terms) -> Result<(Term, Term), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        let j = s.declare_bv("j", s.width(self.index));
        Ok((j, self.instance(s, j)?.1))
    }

    pub fn prove(&self, s: &mut Solver, requested: Term) -> Result<ProvedUniversal, Error> {
        self.independent(s, &[requested])?;
        domain(
            s,
            requested,
            |_| Ok(requested),
            |s, _, roots| Ok(query(s, roots)?),
        )?;
        let (j, holds) = self.introduce(s)?;
        let bad = s.not(holds);
        if let Some(model) = query(s, &[requested, bad])? {
            return Err(super::diagnostic::Failure::new(
                Origin::Entry,
                0,
                Goal::Assertion,
                self.label.clone(),
                Some(j),
            )
            .report(s, &model, &[requested, bad], &[], &[], &[]));
        }
        Ok(ProvedUniversal {
            requested,
            fact: self.clone(),
        })
    }
}

#[derive(Debug)]
pub struct ProvedUniversal {
    requested: Term,
    fact: Universal,
}

impl ProvedUniversal {
    /// The returned theorem still contains its original domain. A caller
    /// cannot carry a fact proved under a narrow domain into a wider scope.
    pub fn instantiate(&self, s: &mut Solver, t: Term) -> Result<Term, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        self.fact.independent(s, &[t])?;
        validate(s, &[t], None)?;
        let (bounds, conditional) = self.fact.instance(s, t)?;
        let outside = s.not(bounds);
        if query(s, &[self.requested, outside])?.is_some() {
            return Err(Error::OutOfBounds(self.fact.label.clone()));
        }
        Ok(s.implies(self.requested, conditional))
    }
}

#[derive(Clone, Debug, Default)]
pub struct Clauses {
    pub(super) facts: Vec<(String, Term)>,
    pub(super) universals: Vec<Universal>,
}

pub(super) fn visible(s: &Terms, root: Term, hidden: &BTreeSet<Term>) -> bool {
    hidden.is_empty() || !s.topological(&[root]).iter().any(|t| hidden.contains(t))
}

impl Clauses {
    pub fn assert(&mut self, label: impl Into<String>, assertion: Term) {
        self.facts.push((label.into(), assertion));
    }
    pub fn for_all(&mut self, fact: Universal) {
        self.universals.push(fact);
    }
    pub fn assertions(&self) -> &[(String, Term)] {
        &self.facts
    }
    pub fn universals(&self) -> &[Universal] {
        &self.universals
    }

    pub(super) fn validate(&self, s: &Terms, scope: Option<&BTreeSet<Term>>) -> Result<(), Error> {
        Self::validate_parts(s, scope, &self.facts, &self.universals)
    }

    pub(super) fn validate_parts(
        s: &Terms,
        scope: Option<&BTreeSet<Term>>,
        facts: &[(String, Term)],
        universals: &[Universal],
    ) -> Result<(), Error> {
        let mut roots = Vec::new();
        let mut names = BTreeSet::new();
        let mut binders = BTreeSet::new();
        for label in facts
            .iter()
            .map(|(name, _)| name)
            .chain(universals.iter().map(|u| &u.label))
        {
            if (scope.is_some() && label.starts_with("@proof/")) || !names.insert(label) {
                return Err(Error::DuplicateLabel(label.clone()));
            }
        }
        for (_, fact) in facts {
            boolean(s, *fact)?;
            roots.push(*fact);
        }
        for u in universals {
            if u.arena != s.arena_id() {
                return Err(Error::InvalidTerm);
            }
            if !binders.insert(u.index) || scope.is_some_and(|vars| vars.contains(&u.index)) {
                return Err(Error::IndexCapture);
            }
            roots.push(u.lo);
            roots.extend(u.hi);
            roots.extend(u.base);
        }
        validate(s, &roots, scope)?;
        if !binders.is_empty() && s.topological(&roots).iter().any(|t| binders.contains(t)) {
            return Err(Error::IndexCapture);
        }
        // A binder is local to exactly one predicate, not a witness or
        // parameter of any other predicate in this conjunction.
        for u in universals {
            for var in s.topological(&[u.predicate]) {
                if s.is_var(var)
                    && var != u.index
                    && (binders.contains(&var) || scope.is_some_and(|vars| !vars.contains(&var)))
                {
                    return Err(Error::IndexCapture);
                }
            }
        }
        Ok(())
    }

    pub(super) fn bind(&self, s: &mut Terms, pairs: &[(Term, Term)]) -> Result<Self, Error> {
        self.bind_visible(s, pairs, &BTreeSet::new())
    }

    /// Private assertions are checked in their own frame, but cannot become
    /// a published consequence or an independent machine observation.
    pub(super) fn bind_visible(
        &self,
        s: &mut Terms,
        pairs: &[(Term, Term)],
        hidden: &BTreeSet<Term>,
    ) -> Result<Self, Error> {
        let mut out = Self::default();
        for (name, term) in &self.facts {
            if visible(s, *term, hidden) {
                out.assert(name, s.substitute_pairs(&[*term], pairs)[0]);
            }
        }
        for u in &self.universals {
            if u.visible(s, hidden) {
                out.for_all(u.bind(s, pairs)?);
            }
        }
        Ok(out)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Candidate {
    // An address supplied by the machine or an explicit memory hint.
    ReadMem(Term),
    // The entire Select: its two operands identify both the map and its key.
    ReadMap(Term),
    Cursor(Term),
    Explicit(String, Term),
}

impl super::Point {
    pub fn read_mem(&mut self, address: Term) {
        self.candidates.push(Candidate::ReadMem(address));
    }
}

impl Candidate {
    pub(super) fn term(&self) -> Term {
        match self {
            Self::ReadMem(t) | Self::ReadMap(t) | Self::Cursor(t) | Self::Explicit(_, t) => *t,
        }
    }

    pub(super) fn key_term(&self, s: &Terms) -> Term {
        match self {
            Self::ReadMap(select) => s.arg(*select, 1),
            Self::ReadMem(t) | Self::Cursor(t) | Self::Explicit(_, t) => *t,
        }
    }
}

/// Scan original goals only. A selection alone never identifies machine RAM.
pub(super) fn selected_indices(s: &Terms, roots: &[Term], out: &mut Vec<Candidate>) {
    for term in s.topological(roots) {
        if matches!(s.kind(term), Kind::Select) {
            out.push(Candidate::ReadMap(term));
        }
    }
}

/// A selection can supply a key only for a map indexed by this binder.
/// In particular a ghost read in a frame's *fixed* layout terms isn't a
/// physical trigger. Track direct and based keys separately, even when
/// both occur on the same array. Only rebase the actual native/flat address.
fn indexed_maps(s: &mut Terms, fact: &Universal) -> BTreeSet<(Term, bool)> {
    let base = fact.base.filter(|&b| s.width(b) == s.width(fact.index));
    let native = base.map(|base| s.bvadd(base, fact.index));
    let flat = native
        .filter(|&t| s.width(t) < 64)
        .map(|t| s.zext(t, 64 - s.width(t)));
    let flat_sum = base.filter(|&b| s.width(b) < 64).map(|b| {
        let extra = 64 - s.width(b);
        let start = s.zext(b, extra);
        let index = s.zext(fact.index, extra);
        s.bvadd(start, index)
    });
    let mut dependent = BTreeSet::from([fact.index]);
    let mut maps = BTreeSet::new();
    for term in s.topological(&[fact.predicate]) {
        if matches!(s.kind(term), Kind::Select) && dependent.contains(&s.arg(term, 1)) {
            let key = s.arg(term, 1);
            let based = key != fact.index && [native, flat, flat_sum].contains(&Some(key));
            // A ground miss may have forwarded through any prefix of this
            // store chain. Only the trigger changes, never the fact's body.
            let mut array = s.arg(term, 0);
            while maps.insert((array, based)) && matches!(s.kind(array), Kind::Store) {
                array = s.arg(array, 0);
            }
        }
        if s.args(term).iter().any(|arg| dependent.contains(arg)) {
            dependent.insert(term);
        }
    }
    maps
}

/// The result is a conjunction of guarded consequences, never an assertion
/// of range membership. No term in the result becomes a new trigger.
pub(super) fn instances(
    s: &mut Terms,
    facts: &[Universal],
    candidates: &[Candidate],
) -> Result<Term, Error> {
    let mut premise = s.tt();
    for u in facts {
        if u.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        let mut seen = BTreeSet::new();
        let mut maps = None;
        for candidate in candidates {
            let modes: &[bool] = match candidate {
                Candidate::ReadMap(select) => {
                    let maps = maps.get_or_insert_with(|| indexed_maps(s, u));
                    let array = s.arg(*select, 0);
                    match (
                        maps.contains(&(array, false)),
                        maps.contains(&(array, true)),
                    ) {
                        (false, false) => continue,
                        (true, false) => &[false],
                        (false, true) => &[true],
                        (true, true) => &[false, true],
                    }
                }
                Candidate::ReadMem(_) => &[true],
                Candidate::Explicit(name, _) if name != &u.label => continue,
                Candidate::Explicit(_, _) | Candidate::Cursor(_) => &[false],
            };
            let t = candidate.key_term(s);
            if t.index() >= s.len() || !s.sort(t).is_bv() {
                return Err(Error::InvalidTerm);
            }
            for &physical in modes {
                let (t, applicable) = match (physical, u.base, u.hi) {
                    (true, Some(base), Some(hi)) if s.width(t) == 64 && s.width(base) < 64 => {
                        // Physical RAM keys are bv64 even on narrower targets.
                        // Bound the full delta before extracting the index; instance
                        // still checks both bounds of the source interval.
                        let width = s.width(base);
                        let start = s.zext(base, 64 - width);
                        let end = s.zext(hi, 64 - width);
                        let delta = s.bvsub(t, start);
                        let above = s.bvuge(t, start);
                        let below = s.bvult(delta, end);
                        (s.extract(delta, width - 1, 0), s.and2(above, below))
                    }
                    _ if s.sort(t) != s.sort(u.index) => continue,
                    (true, Some(base), _) => (s.bvsub(t, base), s.bvuge(t, base)),
                    _ => (t, s.tt()),
                };
                if seen.insert((t, applicable)) {
                    let (_, fact) = u.instance(s, t)?;
                    let guarded = s.implies(applicable, fact);
                    premise = s.and2(premise, guarded);
                }
            }
        }
    }
    Ok(premise)
}

#[test]
fn read_map_hint_reports_the_key_not_the_selected_value() {
    let mut s = Solver::new();
    let map = s.declare_array("P", 64, 8);
    let key = s.bv_u64(42, 64);
    let read = s.select(map, key);
    let value = s.bv_u64(17, 8);
    let roots = [s.eq(read, value)];
    let mut candidates = Vec::new();
    selected_indices(&s, &roots, &mut candidates);
    let sat_smt::SolveResult::Sat(model) = s.check_sat_assuming(&roots) else {
        panic!("one freely chosen map value")
    };
    let failure =
        super::diagnostic::Failure::new(Origin::Entry, 0, Goal::Assertion, String::new(), None);
    let Error::Diagnostic(d) = failure.report(&s, &model, &roots, &[], &[], &candidates) else {
        panic!("missing diagnostic")
    };
    assert_eq!(d.hints, ["check lo <= ReadMap(0x2a) < hi"]);
}
