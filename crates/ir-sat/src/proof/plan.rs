//! Exact query inputs. A segment refutation covers the ordered list of
//! guarded violations, even if the solver erases some or all of them.
//! A uniform transfer has one permission ID, whether its winning assertion
//! checks single-slice containment or exact byte coverage. Failed speculative
//! queries and diagnostic byte searches are not evidence.

use super::{
    AttemptBudget, BinderId, ContextArena, ContextId, Error, EvidenceKind, ExprId, Goal, Origin,
    RawArena, RawExprArena, RawKind, RawOp, RawSort, Term, Terms,
};
use sat_smt::{SolveResult, Solver};
use std::sync::Arc;

/// A source is an original body in a particular executable and address
/// space, not a display name, an optimized term or a process-local arena.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SourceId {
    pub image_namespace: u32,
    pub entry: ir_core::provenance::Address,
    pub original: [u8; 32],
    /// Full versioned SubjectKey, including mapped permissions and linkage.
    pub subject: [u8; 32],
    pub image: Option<[u8; 32]>,
    pub abi: [u8; 32],
}

impl SourceId {
    pub fn new(program: &crate::receipt::Program, image_namespace: u32) -> Self {
        let (original, subject) = super::SubjectKey::source_keys(program);
        Self {
            image_namespace,
            entry: program.entry(),
            original,
            subject,
            image: match program.origin() {
                crate::receipt::Origin::Machine(body) => Some(*body.image.bytes()),
                crate::receipt::Origin::SuppliedIr { .. } => None,
            },
            abi: *program.abi().bytes(),
        }
    }
}

impl ContextId {
    pub fn index(self) -> usize {
        self.index
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PremiseOccurrenceId(pub(super) u32, pub(super) usize);
impl PremiseOccurrenceId {
    pub fn index(self) -> usize {
        self.1
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct QueryId(pub(super) u32, pub(super) usize);
impl QueryId {
    pub fn index(self) -> usize {
        self.1
    }
}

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
    /// Raw and live occurrence IDs survive interning. The live path retains
    /// individual terms even when the conjunction simplified to a constant.
    occurrences: Arc<[(PremiseOccurrenceId, T)]>,
    /// Fixed roots followed by the exact temporary assumptions, in order.
    roots: Box<[T]>,
    temporary_start: usize,
    purpose: QueryPurpose,
}

impl<T> QueryPlan<T> {
    pub fn occurrences(&self) -> &[(PremiseOccurrenceId, T)] {
        &self.occurrences
    }
    pub fn fixed(&self) -> &[T] {
        &self.roots[..self.temporary_start]
    }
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
            occurrences: Arc::default(),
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
        let site = || super::QuerySite {
            fixed_roots: self.temporary_start,
            ..super::QuerySite::default()
        };
        if super::budget::terms_over_limit(s) {
            super::telemetry::site(site);
            return Ok(super::telemetry::observe(s, self.roots.len(), |_| {
                Ok(SolveResult::Unknown(sat_smt::Reason::TermLimit))
            })?);
        }
        let order = raw.topological(&self.roots)?;
        if let Err(reason) = budget.reserve_nodes(s.len(), order.len()) {
            super::telemetry::site(site);
            return Ok(super::telemetry::observe(s, self.roots.len(), |_| {
                Err(reason)
            })?);
        }
        let lowered = raw.lower_bound(s, order, &[])?;
        let roots = self
            .roots
            .iter()
            .map(|&id| lowered.term(s, id))
            .collect::<Result<Vec<_>, _>>()?;
        super::telemetry::site(site);
        Ok(budget.query(s, &roots)?)
    }
}

impl QueryPlan<LiveExpr> {
    pub(super) fn with_occurrences(
        mut self,
        occurrences: Arc<[(PremiseOccurrenceId, LiveExpr)]>,
    ) -> Self {
        self.occurrences = occurrences;
        self
    }
    pub(super) fn live(s: &Terms, assumptions: &[Term], purpose: QueryPurpose) -> Self {
        Self {
            occurrences: Arc::default(),
            roots: assumptions.iter().map(|&t| LiveExpr::new(s, t)).collect(),
            temporary_start: 0,
            purpose,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawInstance {
    pub binder: BinderId,
    pub body: ExprId,
    pub value: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RawPremise {
    pub id: PremiseOccurrenceId,
    pub context: ContextId,
    pub expression: ExprId,
    pub instance: Option<RawInstance>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RawRole {
    Violation,
    Witness(WitnessKind),
}

#[derive(Debug)]
pub struct RawGoal {
    pub from: Origin,
    pub to: usize,
    pub goal: Goal,
    pub label: String,
    /// Guarded bad condition, or the positive witness condition.
    pub assertion: ExprId,
    pub role: RawRole,
    pub dependencies: Box<[ObligationId]>,
}

#[derive(Debug)]
pub struct RawObligation {
    pub id: ObligationId,
    pub context: ContextId,
    pub goal: RawGoal,
}

#[derive(Debug)]
pub struct RawQuery {
    pub id: QueryId,
    pub context: ContextId,
    pub premises: Box<[PremiseOccurrenceId]>,
    pub plan: QueryPlan,
}

/// The root is fixed before a heuristic proposes any subsets. A whole
/// query is its own singleton cover. Witness queries cannot be partitioned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RawCover {
    pub root: QueryId,
    pub partitions: Box<[QueryId]>,
}

impl RawCover {
    pub fn whole(root: QueryId) -> Self {
        Self {
            root,
            partitions: Box::new([root]),
        }
    }
}

#[derive(Debug)]
pub struct Partition {
    pub premises: Box<[PremiseOccurrenceId]>,
    pub obligations: Box<[ObligationId]>,
}

#[derive(Debug)]
pub struct LiveViolation<'a> {
    pub id: ObligationId,
    pub context: ContextId,
    pub assertion: Term,
    pub dependencies: &'a [ObligationId],
}

/// Scheduling only. Neither a callback nor a proposed subset can introduce
/// a fact, mutate a term, issue a summary, or provide a solver answer.
pub type Partitioner = fn(
    &Terms,
    ContextId,
    Term,
    &[(PremiseOccurrenceId, Term)],
    &[LiveViolation<'_>],
) -> Result<Vec<Partition>, Error>;

/// Return the occurrence positions in the original query. Dense indices
/// alone are insufficient: a slot from another arena must never match.
pub(super) fn subset<T: Copy + Eq>(
    original: &[T],
    selected: &[T],
    index: impl Fn(T) -> usize,
) -> Result<Vec<usize>, Error> {
    if !selected.is_sorted_by(|&a, &b| index(a) < index(b)) {
        return Err(Error::InvalidContext);
    }
    selected
        .iter()
        .map(|&id| {
            original
                .binary_search_by_key(&index(id), |&x| index(x))
                .ok()
                .filter(|&i| original[i] == id)
                .ok_or(Error::InvalidContext)
        })
        .collect()
}

/// All slots are dense and append-only. A portable reference is the source
/// plus the local index, never the transient arena guard used for API safety.
#[derive(Debug)]
pub struct RawObligationPlan {
    source: SourceId,
    arena: RawArena,
    premises: Vec<RawPremise>,
    obligations: Vec<RawObligation>,
    queries: Vec<RawQuery>,
    // First query that includes each obligation. Later queries are attempts,
    // never a replacement for the original sequent.
    original: Vec<Option<QueryId>>,
}

impl RawObligationPlan {
    pub fn new(source: SourceId, arena: RawArena) -> Self {
        Self {
            source,
            arena,
            premises: Vec::new(),
            obligations: Vec::new(),
            queries: Vec::new(),
            original: Vec::new(),
        }
    }

    pub fn source(&self) -> SourceId {
        self.source
    }
    pub fn arena(&self) -> &RawArena {
        &self.arena
    }
    pub fn premises(&self) -> &[RawPremise] {
        &self.premises
    }
    pub fn obligations(&self) -> &[RawObligation] {
        &self.obligations
    }
    pub fn queries(&self) -> &[RawQuery] {
        &self.queries
    }

    fn condition(&self, context: ContextId, expr: ExprId) -> Result<(), Error> {
        if self.arena.expressions().sort(expr)? != RawSort::Bool {
            return Err(Error::InvalidTerm);
        }
        self.arena.visible(context, &[expr], None)
    }

    pub fn premise(
        &mut self,
        context: ContextId,
        expression: ExprId,
    ) -> Result<PremiseOccurrenceId, Error> {
        self.condition(context, expression)?;
        Ok(self.push_premise(context, expression, None))
    }

    fn push_premise(
        &mut self,
        context: ContextId,
        expression: ExprId,
        instance: Option<RawInstance>,
    ) -> PremiseOccurrenceId {
        let id = PremiseOccurrenceId(context.arena, self.premises.len());
        self.premises.push(RawPremise {
            id,
            context,
            expression,
            instance,
        });
        id
    }

    pub fn instance(
        &mut self,
        context: ContextId,
        instance: RawInstance,
    ) -> Result<PremiseOccurrenceId, Error> {
        let RawInstance {
            binder,
            body,
            value,
        } = instance;
        if self.arena.expressions().sort(body)? != RawSort::Bool {
            return Err(Error::InvalidTerm);
        }
        self.arena.visible(context, &[body], Some(binder))?;
        self.arena.visible(context, &[value], None)?;
        // Instantiation checks the replacement sort before rebuilding. A
        // sort-preserving substitution of ground terms cannot escape scope.
        let expression = self.arena.instantiate(binder, body, value)?;
        Ok(self.push_premise(context, expression, Some(instance)))
    }

    fn goal(&self, id: ObligationId, context: ContextId) -> Result<&RawGoal, Error> {
        let o = self
            .obligations
            .get(id.index())
            .ok_or(Error::InvalidContext)?;
        if o.id != id || !self.arena.contexts().contains(o.context, context) {
            return Err(Error::InvalidContext);
        }
        Ok(&o.goal)
    }

    pub fn obligation(&mut self, context: ContextId, goal: RawGoal) -> Result<ObligationId, Error> {
        self.condition(context, goal.assertion)?;
        if let RawRole::Witness(kind) = goal.role
            && (kind == WitnessKind::Entry) != (goal.from == Origin::Entry)
        {
            return Err(Error::InvalidContext);
        }
        for &dep in &goal.dependencies {
            if self.goal(dep, context)?.role == RawRole::Witness(WitnessKind::SampledCut) {
                return Err(Error::InvalidContext);
            }
        }
        let id = ObligationId(context.arena, self.obligations.len());
        self.obligations.push(RawObligation { id, context, goal });
        self.original.push(None);
        Ok(id)
    }

    /// Build the exact fixed/temporary boundary before lowering. Duplicate
    /// expressions remain distinct occurrences; the same slot cannot be
    /// selected twice. Every disjunction edge is a raw operation.
    pub fn query(
        &mut self,
        context: ContextId,
        fixed: &[ExprId],
        premises: &[PremiseOccurrenceId],
        purpose: QueryPurpose,
    ) -> Result<QueryId, Error> {
        self.arena.visible(context, fixed, None)?;
        for &root in fixed {
            if self.arena.expressions().sort(root)? != RawSort::Bool {
                return Err(Error::InvalidTerm);
            }
        }
        if !premises.is_sorted_by(|a, b| a.index() < b.index()) {
            return Err(Error::InvalidContext);
        }
        let extra = usize::from(!matches!(purpose, QueryPurpose::Conjunction));
        let mut roots = Vec::with_capacity(fixed.len() + premises.len() + extra);
        roots.extend_from_slice(fixed);
        for &id in premises {
            let p = self.premises.get(id.index()).ok_or(Error::InvalidContext)?;
            if p.id != id || !self.arena.contexts().contains(p.context, context) {
                return Err(Error::InvalidContext);
            }
            roots.push(p.expression);
        }
        match &purpose {
            QueryPurpose::Conjunction => (),
            QueryPurpose::Witness { kind, obligation } => {
                let goal = self.goal(*obligation, context)?;
                if goal.role != RawRole::Witness(*kind) {
                    return Err(Error::InvalidTerm);
                }
                roots.push(goal.assertion);
            }
            QueryPurpose::RejectAny(ids) => {
                if !ids.is_sorted_by(|a, b| a.index() < b.index()) {
                    return Err(Error::InvalidContext);
                }
                // A late bad slot must not leave an interned prefix behind.
                for &id in ids {
                    if self.goal(id, context)?.role != RawRole::Violation {
                        return Err(Error::InvalidTerm);
                    }
                }
                let mut bad = None;
                for &id in ids {
                    let assertion = self.obligations[id.index()].goal.assertion;
                    bad = Some(if let Some(prev) = bad {
                        self.arena.apply(RawOp::Or, &[prev, assertion])?
                    } else {
                        assertion
                    });
                }
                roots.push(bad.unwrap_or_else(|| self.arena.boolean(false)));
            }
        }
        // Fixed roots were checked above; premises and goals are scoped
        // ground Booleans by construction. No fallible pass after interning.
        let plan = QueryPlan {
            occurrences: premises
                .iter()
                .map(|&id| (id, self.premises[id.index()].expression))
                .collect(),
            roots: roots.into_boxed_slice(),
            temporary_start: fixed.len(),
            purpose,
        };
        let id = QueryId(context.arena, self.queries.len());
        for slot in plan.obligations() {
            self.original[slot.index()].get_or_insert(id);
        }
        self.queries.push(RawQuery {
            id,
            context,
            premises: premises.into(),
            plan,
        });
        Ok(id)
    }

    pub(super) fn get_query(&self, id: QueryId) -> Result<&RawQuery, Error> {
        self.queries
            .get(id.index())
            .filter(|q| q.id == id)
            .ok_or(Error::InvalidContext)
    }

    /// Check every occurrence before any solver attempt. Prerequisites
    /// must occur in an earlier, complete batch. Witness polarity and
    /// location are part of the checked query, never inferred from SAT.
    pub fn complete_cover(&self, covers: &[RawCover]) -> Result<(), Error> {
        let mut done = vec![false; self.obligations.len()];
        for cover in covers {
            let root = self.get_query(cover.root)?;
            let slots = root.plan.obligations();
            if slots.is_empty() || cover.partitions.is_empty() {
                return Err(Error::InvalidContext);
            }
            for &id in slots {
                let item = &self.obligations[id.index()];
                if self.original[id.index()] != Some(root.id)
                    || done[id.index()]
                    || item.goal.dependencies.iter().any(|d| !done[d.index()])
                {
                    return Err(Error::InvalidContext);
                }
            }
            match root.plan.purpose() {
                QueryPurpose::Witness { .. } if cover.partitions.as_ref() == [root.id] => {
                    done[slots[0].index()] = true;
                }
                QueryPurpose::Witness { .. } | QueryPurpose::Conjunction => {
                    return Err(Error::InvalidContext);
                }
                QueryPurpose::RejectAny(_) => {
                    for &id in &cover.partitions {
                        let part = self.get_query(id)?;
                        if root.context != part.context
                            || root.plan.fixed() != part.plan.fixed()
                            || !matches!(part.plan.purpose(), QueryPurpose::RejectAny(ids) if !ids.is_empty())
                        {
                            return Err(Error::InvalidContext);
                        }
                        subset(&root.premises, &part.premises, PremiseOccurrenceId::index)?;
                        for pos in subset(slots, part.plan.obligations(), ObligationId::index)? {
                            if std::mem::replace(&mut done[slots[pos].index()], true) {
                                return Err(Error::InvalidContext);
                            }
                        }
                    }
                    if slots.iter().any(|o| !done[o.index()]) {
                        return Err(Error::InvalidContext);
                    }
                }
            }
        }
        if done.contains(&false) {
            return Err(Error::InvalidContext);
        }
        Ok(())
    }

    pub(super) fn domain_queries(
        &mut self,
        requested: ExprId,
        required: ExprId,
    ) -> Result<[QueryId; 2], Error> {
        let context = self.arena.contexts().id(0)?;
        let witness = self.obligation(
            context,
            RawGoal {
                from: Origin::Entry,
                to: 0,
                goal: Goal::Coverage(0),
                label: "nonempty requested domain".into(),
                assertion: requested,
                role: RawRole::Witness(WitnessKind::Entry),
                dependencies: Box::default(),
            },
        )?;
        let seed = self.query(
            context,
            &[],
            &[],
            QueryPurpose::Witness {
                kind: WitnessKind::Entry,
                obligation: witness,
            },
        )?;
        let missing = self.arena.apply(RawOp::Not, &[required])?;
        let obligation = self.obligation(
            context,
            RawGoal {
                from: Origin::Entry,
                to: 0,
                goal: Goal::Coverage(0),
                label: "requested implies required".into(),
                assertion: missing,
                role: RawRole::Violation,
                dependencies: Box::new([witness]),
            },
        )?;
        let coverage = self.query(
            context,
            &[requested],
            &[],
            QueryPurpose::RejectAny(Box::new([obligation])),
        )?;
        Ok([seed, coverage])
    }

    /// A shared lowering is deliberately an external, solver-bound value.
    pub fn lower(&self, s: &mut Terms) -> Result<super::Lowering, Error> {
        let roots: Vec<_> = self
            .queries
            .iter()
            .flat_map(|q| q.plan.roots().iter().copied())
            .collect();
        self.arena.expressions().lower(s, &roots)
    }

    pub fn solve(
        &self,
        id: QueryId,
        lowered: &super::Lowering,
        s: &mut Solver,
        budget: &mut AttemptBudget,
    ) -> Result<SolveResult, Error> {
        let q = self.get_query(id)?;
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        lowered.check_arena(self.arena.expressions(), s)?;
        let roots = q
            .plan
            .roots()
            .iter()
            .map(|&x| lowered.term(s, x))
            .collect::<Result<Vec<_>, _>>()?;
        super::telemetry::raw(self, q, || {
            Ok(budget.with_node_batch(s, |s, budget| budget.query(s, &roots))??)
        })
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
    pub fn storage_bytes(&self) -> usize {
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
        let mut occurrences = std::collections::HashSet::new();
        for query in &self.queries {
            bytes += size_of_val(&*query.roots);
            if !query.occurrences.is_empty() && occurrences.insert(query.occurrences.as_ptr()) {
                bytes += size_of_val(&*query.occurrences);
            }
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
