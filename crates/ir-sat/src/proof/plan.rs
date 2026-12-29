//! Exact query inputs. A segment refutation covers the ordered list of
//! guarded violations, even if the solver erases some or all of them.
//! A uniform transfer has one permission ID, whether its winning assertion
//! checks single-slice containment or exact byte coverage. Failed speculative
//! queries and diagnostic byte searches are not evidence.

use super::{
    AttemptBudget, ContextArena, ContextId, Error, EvidenceKind, ExprId, Goal, Origin,
    RawExprArena, RawKind, RawSort, Term, Terms,
};
use sat_smt::{SolveResult, Solver};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObligationId(pub(super) u32, pub(super) usize);

impl ObligationId {
    pub fn index(self) -> usize {
        self.1
    }
}

/// Live-only handles are never treated as raw syntax or as portable origins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LiveExpr {
    arena: u64,
    term: Term,
}

impl LiveExpr {
    pub(super) fn new(s: &Terms, term: Term) -> Self {
        Self {
            arena: s.arena_id(),
            term,
        }
    }
    pub fn term(self, s: &Terms) -> Result<Term, Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(self.term)
    }
}

#[derive(Clone, Debug)]
pub struct Obligation {
    pub id: ObligationId,
    pub context: ContextId,
    pub from: Origin,
    pub to: usize,
    pub goal: Goal,
    pub label: String,
    pub evidence: EvidenceKind,
    /// A guarded violation for RejectAny, a positive condition for Witness.
    pub assertion: LiveExpr,
    pub dependencies: Arc<[ObligationId]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessKind {
    Entry,
    GroundCut,
    /// Only the ground premise and lower-bound instances were inhabited,
    /// not the full universal invariant.
    SampledCut,
}

#[derive(Debug, Eq, PartialEq)]
pub enum QueryPurpose {
    Conjunction,
    RejectAny(Box<[ObligationId]>),
    Witness {
        kind: WitnessKind,
        obligation: ObligationId,
    },
}

#[derive(Debug)]
pub struct QueryPlan<T = ExprId> {
    /// Fixed roots followed by the exact temporary assumptions, in order.
    roots: Box<[T]>,
    temporary_start: usize,
    purpose: QueryPurpose,
}

impl<T> QueryPlan<T> {
    pub fn roots(&self) -> &[T] {
        &self.roots
    }
    pub fn assumptions(&self) -> &[T] {
        &self.roots[self.temporary_start..]
    }
    pub fn purpose(&self) -> &QueryPurpose {
        &self.purpose
    }
    pub fn obligations(&self) -> &[ObligationId] {
        match &self.purpose {
            QueryPurpose::Conjunction => &[],
            QueryPurpose::RejectAny(ids) => ids,
            QueryPurpose::Witness { obligation, .. } => std::slice::from_ref(obligation),
        }
    }
}

impl QueryPlan<ExprId> {
    pub fn capture(
        raw: &RawExprArena,
        assertions: &[ExprId],
        assumptions: &[ExprId],
    ) -> Result<Self, Error> {
        let roots: Box<[_]> = assertions.iter().chain(assumptions).copied().collect();
        for &root in &roots {
            if raw.sort(root)? != RawSort::Bool {
                return Err(Error::InvalidTerm);
            }
        }
        for id in raw.topological(&roots)? {
            if matches!(raw.node(id)?.kind, RawKind::Bound(_)) {
                return Err(Error::IndexCapture);
            }
        }
        Ok(Self {
            roots,
            temporary_start: assertions.len(),
            purpose: QueryPurpose::Conjunction,
        })
    }

    /// A raw query can produce a solver answer, never a procedure theorem.
    pub fn solve(
        &self,
        raw: &RawExprArena,
        s: &mut Solver,
        budget: &mut AttemptBudget,
    ) -> Result<SolveResult, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        if super::budget::terms_over_limit(s) {
            return Ok(SolveResult::Unknown(sat_smt::Reason::TermLimit));
        }
        let order = raw.topological(&self.roots)?;
        budget.reserve_nodes(s.len(), order.len())?;
        let lowered = raw.lower_bound(s, order, &[])?;
        let roots = self
            .roots
            .iter()
            .map(|&id| lowered.term(s, id))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(budget.query(s, &roots)?)
    }
}

impl QueryPlan<LiveExpr> {
    pub(super) fn live(s: &Terms, assumptions: &[Term], purpose: QueryPurpose) -> Self {
        Self {
            roots: assumptions.iter().map(|&t| LiveExpr::new(s, t)).collect(),
            temporary_start: 0,
            purpose,
        }
    }
}

#[derive(Debug)]
pub struct ObligationPlan {
    pub(super) contexts: ContextArena,
    pub(super) obligations: Vec<Obligation>,
    pub(super) queries: Vec<QueryPlan<LiveExpr>>,
}

impl ObligationPlan {
    /// Retained payload, including spare vector capacity but excluding allocator
    /// metadata. An inherited dependency slice is stored only once.
    pub(super) fn storage_bytes(&self) -> usize {
        let mut bytes = self.contexts.storage_bytes()
            + self.obligations.capacity() * size_of::<Obligation>()
            + self.queries.capacity() * size_of::<QueryPlan<LiveExpr>>();
        let mut shared = std::collections::HashSet::new();
        for obligation in &self.obligations {
            bytes += obligation.label.capacity();
            let deps = &obligation.dependencies;
            if !deps.is_empty() && (Arc::strong_count(deps) == 1 || shared.insert(deps.as_ptr())) {
                bytes += size_of_val(&**deps);
            }
        }
        for query in &self.queries {
            bytes += size_of_val(&*query.roots);
            if let QueryPurpose::RejectAny(ids) = query.purpose() {
                bytes += size_of_val(&**ids);
            }
        }
        bytes
    }

    pub fn contexts(&self) -> &ContextArena {
        &self.contexts
    }
    pub fn obligations(&self) -> &[Obligation] {
        &self.obligations
    }
    pub fn queries(&self) -> &[QueryPlan<LiveExpr>] {
        &self.queries
    }
    pub fn get(&self, id: ObligationId) -> Option<&Obligation> {
        self.obligations.get(id.1).filter(|o| o.id == id)
    }
}
