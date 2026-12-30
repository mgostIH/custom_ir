//! Occurrence-preserving slicing of `D && P... && Or(B...)`. Support is a
//! scheduling heuristic only: each winning certificate must cover every B.
//! SAT under fewer premises is discarded, never returned as a witness.

use super::{
    AttemptBudget, ContextId, Error, Exhaustion, ExprId, Layout, Lowering, ObligationId,
    PremiseOccurrenceId, QueryAttempt, QueryId, QueryKind, QueryPurpose, QuerySite, RawExprArena,
    RawKind, RawObligationPlan, RawOp, RawSort, Solver, SourceId, Term, Terms, lemma,
    memory::Permission, segment::boolean, telemetry,
};
use sat_smt::{Model, SolveResult, UnsatCert};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

/// Record only positive, top-level And edges. Walk occurrences, not the set
/// of DAG nodes: `And(x,x)` contributes two premise IDs, even for constants.
/// Check the expansion bound before allocating any occurrence IDs.
pub fn record_conjuncts(
    plan: &mut RawObligationPlan,
    context: ContextId,
    roots: &[ExprId],
    max_occurrences: usize,
) -> Result<Vec<PremiseOccurrenceId>, Error> {
    plan.arena().visible(context, roots, None)?;
    let raw = plan.arena().expressions();
    let mut pending = Vec::new();
    let mut leaves = Vec::new();
    for &root in roots {
        if raw.sort(root)? != RawSort::Bool {
            return Err(Error::InvalidTerm);
        }
        pending.push(root);
        while let Some(id) = pending.pop() {
            if pending.len().saturating_add(leaves.len()) >= max_occurrences {
                return Err(Exhaustion::BudgetExceeded("premise_occurrences").into());
            }
            let node = raw.node(id)?;
            if node.kind == RawKind::Apply(RawOp::And) {
                pending.extend(node.args().iter().rev().copied());
            } else {
                leaves.push(id);
            }
        }
    }
    leaves
        .into_iter()
        .map(|id| plan.premise(context, id))
        .collect()
}

/// Speculation limits for the whole miter, in addition to the single shared
/// AttemptBudget used for *all* solver calls, including a possible fallback.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_partitions: usize,
    pub max_indices: usize,
    pub max_support_work: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_partitions: 32,
            max_indices: 16_384,
            max_support_work: 100_000,
        }
    }
}

/// Zero-based local occurrence positions, not global IDs or term indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Partition {
    pub premises: Vec<u32>,
    pub violations: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Plan {
    Monolithic,
    CompleteCover(Vec<Partition>),
}

#[derive(Clone, Debug)]
pub struct Violation<T> {
    pub id: ObligationId,
    pub assertion: T,
    pub dependencies: Arc<[ObligationId]>,
}

/// Fixed roots form the single domain (empty = true). For checker emission
/// build an n-ary And(domain, premises..., Or(violations...)) from these
/// slots, not by inspecting the lowered or binary-folded disjunction.
#[derive(Debug)]
pub struct Miter<T> {
    context: ContextId,
    source: Option<SourceId>,
    query: Option<QueryId>,
    solver: Option<u64>,
    fixed: Box<[T]>,
    premises: Box<[(PremiseOccurrenceId, T)]>,
    violations: Vec<Violation<T>>,
    original_bad: Option<T>,
    prerequisites: Box<[QueryId]>,
    required_invocation: Option<u32>,
    spans: BTreeMap<usize, Span>,
}

/// The proof reference is an index in the exporter's prior proof table.
#[derive(Debug, Eq, PartialEq)]
pub struct CoverRule<'a> {
    pub premises: &'a [u32],
    pub violations: &'a [u32],
    pub proof: u32,
}

#[derive(Debug)]
pub enum Evidence {
    Monolithic(UnsatCert),
    CompleteCover(Vec<(Partition, UnsatCert)>),
}

/// Borrows the exact miter revision. Refinement cannot keep a stale cover.
#[derive(Debug)]
pub struct Refutation<'a, T> {
    miter: &'a Miter<T>,
    invocation: Option<u32>,
    evidence: Evidence,
}

impl<T> Refutation<'_, T> {
    pub fn miter(&self) -> &Miter<T> {
        self.miter
    }

    pub fn evidence(&self) -> &Evidence {
        &self.evidence
    }

    /// Map winning subproofs to `Rule::CompleteCover`, in proof order.
    pub fn complete_cover(&self, proofs: &[u32]) -> Result<Vec<CoverRule<'_>>, Error> {
        let Evidence::CompleteCover(parts) = &self.evidence else {
            return Err(Error::InvalidContext);
        };
        if proofs.len() != parts.len() {
            return Err(Error::InvalidContext);
        }
        Ok(parts
            .iter()
            .zip(proofs)
            .map(|((part, _), &proof)| CoverRule {
                premises: &part.premises,
                violations: &part.violations,
                proof,
            })
            .collect())
    }
}

pub enum Outcome<'a, T> {
    Unsat(Refutation<'a, T>),
    /// A model of the exact *full* miter. Still a symbolic diagnostic, not
    /// entry reachability, a witness query, or a replayed machine execution.
    FullSat(Model),
}

fn ordered(indices: &[u32], len: usize) -> bool {
    indices.is_sorted_by(|a, b| a < b) && indices.last().is_none_or(|&i| (i as usize) < len)
}

impl<T> Miter<T> {
    pub fn query(&self) -> Option<QueryId> {
        self.query
    }

    pub fn context(&self) -> ContextId {
        self.context
    }

    pub fn fixed(&self) -> &[T] {
        &self.fixed
    }

    pub fn premises(&self) -> &[(PremiseOccurrenceId, T)] {
        &self.premises
    }

    pub fn violations(&self) -> &[Violation<T>] {
        &self.violations
    }

    pub fn prerequisites(&self) -> &[QueryId] {
        &self.prerequisites
    }

    fn slot(&self, id: ObligationId) -> Option<usize> {
        let i = self
            .violations
            .binary_search_by_key(&id.index(), |v| v.id.index())
            .ok()?;
        (self.violations[i].id == id).then_some(i)
    }

    /// `Rule::WeakenConjuncts` keeps the domain and the *original* final
    /// disjunction. Replacing that disjunction needs CompleteCover instead.
    pub fn weaken_conjuncts(&self, part: &Partition) -> Result<Vec<u32>, Error> {
        let count = self.premises.len();
        if !ordered(&part.premises, count) || count >= u32::MAX as usize {
            return Err(Error::InvalidContext);
        }
        let mut indices = Vec::with_capacity(part.premises.len() + 2);
        indices.push(0);
        indices.extend(part.premises.iter().map(|i| i + 1));
        indices.push(count as u32 + 1);
        Ok(indices)
    }

    /// Structural validation alone never produces a Refutation.
    pub fn validate_cover(&self, parts: &[Partition]) -> Result<(), Error> {
        let mut covered = vec![false; self.violations.len()];
        let mut previous = None;
        for part in parts {
            if part.violations.is_empty()
                || !ordered(&part.premises, self.premises.len())
                || !ordered(&part.violations, covered.len())
                || previous.is_some_and(|p| p >= part.violations[0])
            {
                return Err(Error::InvalidContext);
            }
            previous = Some(part.violations[0]);
            for &i in &part.violations {
                if std::mem::replace(&mut covered[i as usize], true) {
                    return Err(Error::InvalidContext);
                }
            }
        }
        if parts.is_empty() || covered.contains(&false) {
            return Err(Error::InvalidContext);
        }
        Ok(())
    }
}

impl Miter<ExprId> {
    /// Capture before lowering. Only RejectAny has violation slots. Every
    /// prerequisite is either an earlier slot of this batch or an independently
    /// refuted query under no stronger premises and the identical domain.
    /// The first external proof binds this batch to its exact lowering.
    pub fn capture(
        plan: &RawObligationPlan,
        id: QueryId,
        prior: &[&Refutation<'_, ExprId>],
    ) -> Result<Self, Error> {
        let q = plan
            .queries()
            .get(id.index())
            .filter(|q| q.id == id)
            .ok_or(Error::InvalidContext)?;
        let QueryPurpose::RejectAny(ids) = q.plan.purpose() else {
            return Err(Error::InvalidContext);
        };
        let roots = q.plan.roots();
        let fixed = &roots[..roots.len() - q.plan.assumptions().len()];
        let mut prerequisites = BTreeSet::new();
        let mut required_invocation = None;
        let mut violations = Vec::with_capacity(ids.len());
        for (i, &oid) in ids.iter().enumerate() {
            let goal = &plan.obligations()[oid.index()].goal;
            for &dep in &goal.dependencies {
                if ids[..i]
                    .binary_search_by_key(&dep.index(), |o| o.index())
                    .is_ok()
                {
                    continue;
                }
                let proof = prior
                    .iter()
                    .find(|p| {
                        let old = p.miter;
                        old.slot(dep).is_some()
                            && plan.arena().contexts().contains(old.context, q.context)
                            && old.fixed.as_ref() == fixed
                            && old.premises.iter().all(|(id, _)| {
                                q.premises
                                    .binary_search_by_key(&id.index(), |x| x.index())
                                    .is_ok()
                            })
                    })
                    .ok_or(Error::InvalidContext)?;
                let invocation = proof.invocation.ok_or(Error::InvalidContext)?;
                if *required_invocation.get_or_insert(invocation) != invocation {
                    return Err(Error::InvalidContext);
                }
                prerequisites.insert(proof.miter.query.ok_or(Error::InvalidContext)?.index());
            }
            violations.push(Violation {
                id: oid,
                assertion: goal.assertion,
                dependencies: Arc::from(&*goal.dependencies),
            });
        }
        Ok(Self {
            context: q.context,
            source: Some(plan.source()),
            query: Some(id),
            solver: None,
            fixed: fixed.into(),
            premises: q
                .premises
                .iter()
                .map(|&id| (id, plan.premises()[id.index()].expression))
                .collect(),
            violations,
            original_bad: roots.last().copied(),
            required_invocation,
            spans: BTreeMap::new(),
            prerequisites: prerequisites
                .into_iter()
                .map(|i| plan.queries()[i].id)
                .collect(),
        })
    }

    pub fn partition(&self, raw: &RawExprArena, limits: Limits) -> Result<Plan, Error> {
        self.partition_by(limits, |id| {
            let node = raw.node(id)?;
            Ok(match node.kind {
                RawKind::Bool(_) | RawKind::Bv(_) => None,
                RawKind::Declaration(_) | RawKind::Apply(_) => Some(node.args()),
                RawKind::Bound(_) => return Err(Error::IndexCapture),
            })
        })
    }

    /// Produce the plan's actual selected QueryIds for export, retaining the
    /// parent fixed roots and exact premise/obligation occurrences.
    pub fn materialize(
        &self,
        plan: &mut RawObligationPlan,
        parts: &[Partition],
    ) -> Result<Box<[QueryId]>, Error> {
        self.validate_cover(parts)?;
        let id = self.query.ok_or(Error::InvalidContext)?;
        if plan.queries().get(id.index()).is_none_or(|q| q.id != id) {
            return Err(Error::InvalidContext);
        }
        parts
            .iter()
            .map(|part| {
                let premises: Vec<_> = part
                    .premises
                    .iter()
                    .map(|&i| self.premises[i as usize].0)
                    .collect();
                let ids = part
                    .violations
                    .iter()
                    .map(|&i| self.violations[i as usize].id)
                    .collect();
                plan.query(
                    self.context,
                    &self.fixed,
                    &premises,
                    QueryPurpose::RejectAny(ids),
                )
            })
            .collect()
    }

    pub fn solve(
        &self,
        raw: &RawExprArena,
        lowered: &Lowering,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        limits: Limits,
    ) -> Result<Outcome<'_, ExprId>, Error> {
        lowered.check_arena(raw, s)?;
        let invocation = lowered.independent_invocation.ok_or(Error::InvalidTerm)?;
        if self.required_invocation.is_some_and(|id| id != invocation) {
            return Err(Error::InvalidContext);
        }
        let plan = self.partition(raw, limits)?;
        self.run(s, budget, plan, Some(invocation), |s, id| {
            lowered.term(s, id)
        })
    }
}

/// Bind the transfer before `!allowed` folds to a constant. In particular
/// another slot with the same folded assertion must not be refinable.
#[derive(Clone, Debug)]
pub struct Span {
    pub reach: Term,
    pub address: Term,
    pub bytes: u16,
    pub write: bool,
    pub layout: Arc<Layout>,
}

impl Span {
    fn permission(&self) -> Permission {
        Permission {
            address: self.address,
            bytes: self.bytes,
            write: self.write,
        }
    }
}

#[derive(Clone, Debug)]
pub enum LiveAssertion {
    Guarded(Term),
    Span(Span),
}

impl From<Term> for LiveAssertion {
    fn from(term: Term) -> Self {
        Self::Guarded(term)
    }
}

impl Miter<Term> {
    /// Live adapter: supply the source predicate and individual fact slots
    /// *before* folding them into a single solver premise. Witness queries
    /// stay with the caller; all prerequisites must be earlier violations.
    pub fn live(
        s: &mut Terms,
        context: ContextId,
        domain: Term,
        premises: &[(PremiseOccurrenceId, Term)],
        violations: impl IntoIterator<Item = Violation<impl Into<LiveAssertion>>>,
    ) -> Result<Self, Error> {
        boolean(s, domain)?;
        if !premises.is_sorted_by(|a, b| a.0.index() < b.0.index()) {
            return Err(Error::InvalidContext);
        }
        for &(id, term) in premises {
            if id.0 != context.arena {
                return Err(Error::InvalidContext);
            }
            boolean(s, term)?;
        }
        let violations = violations.into_iter();
        let mut batch = Self {
            context,
            solver: Some(s.arena_id()),
            source: None,
            query: None,
            fixed: Box::new([domain]),
            premises: premises.into(),
            violations: Vec::with_capacity(violations.size_hint().0),
            original_bad: None,
            prerequisites: Box::default(),
            required_invocation: None,
            spans: BTreeMap::new(),
        };
        for v in violations {
            if v.id.0 != context.arena
                || batch
                    .violations
                    .last()
                    .is_some_and(|prev| prev.id.index() >= v.id.index())
                || v.dependencies.iter().any(|&id| batch.slot(id).is_none())
            {
                return Err(Error::InvalidContext);
            }
            let assertion = match v.assertion.into() {
                LiveAssertion::Guarded(term) => {
                    boolean(s, term)?;
                    term
                }
                LiveAssertion::Span(span) => {
                    boolean(s, span.reach)?;
                    if span.bytes < 2
                        || span.address.index() >= s.len()
                        || !matches!(s.sort(span.address), sat_smt::Sort::BitVec(32 | 64))
                    {
                        return Err(Error::InvalidTerm);
                    }
                    // Fast containment uses bv64; exact lanes add at the
                    // native pointer width. Both must describe the same ring.
                    let permission = span.permission();
                    for &slice in permission.spans(&span.layout) {
                        slice.check(s)?;
                        if s.sort(slice.base()) != s.sort(span.address) {
                            return Err(Error::InvalidTerm);
                        }
                    }
                    let allowed = permission.allowed(s, &span.layout)?;
                    let denied = s.not(allowed);
                    let fast = s.and2(span.reach, denied);
                    batch.spans.insert(batch.violations.len(), span);
                    fast
                }
            };
            batch.violations.push(Violation {
                id: v.id,
                assertion,
                dependencies: v.dependencies,
            });
        }
        Ok(batch)
    }

    fn check(&self, s: &Terms) -> Result<(), Error> {
        if self.solver != Some(s.arena_id()) {
            return Err(Error::InvalidTerm);
        }
        Ok(())
    }

    pub fn partition(&self, s: &Terms, limits: Limits) -> Result<Plan, Error> {
        self.check(s)?;
        self.partition_by(limits, |term| {
            let args = s.args(term);
            Ok((s.is_var(term) || !args.is_empty()).then_some(args))
        })
    }

    pub fn solve(
        &self,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        limits: Limits,
    ) -> Result<Outcome<'_, Term>, Error> {
        let plan = self.partition(s, limits)?;
        self.run(s, budget, plan, None, |_, term| Ok(term))
    }

    /// Replace exactly the matching fast assertion, not its ID or dependency
    /// list. The next solve re-certifies the *entire* final mixed miter.
    pub fn refine_span(
        &mut self,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        slot: usize,
    ) -> Result<(), Error> {
        self.check(s)?;
        lemma::reserve(s, budget, 0)?;
        let span = self.spans.get(&slot).ok_or(Error::InvalidContext)?;
        let exact = budget.with_node_batch(s, |s, _| -> Result<_, Error> {
            let lanes = span.permission().failed_lanes(s, &span.layout)?;
            let any = s.or(&lanes);
            Ok(s.and2(span.reach, any))
        })??;
        lemma::reserve(s, budget, 0)?;
        self.violations[slot].assertion = exact;
        self.spans.remove(&slot);
        Ok(())
    }
}

/// Bounded, iterative, raw syntactic support. A fixed literal shared by all
/// roots is not a dependency; declarations (including RAM/state), guards and
/// compound expressions are. Equal expressions never merge occurrence IDs.
fn support<'a, T: Copy + Ord + 'a>(
    root: T,
    children: &impl Fn(T) -> Result<Option<&'a [T]>, Error>,
    fuel: &mut usize,
) -> Result<BTreeSet<T>, Error> {
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(t) = pending.pop() {
        if *fuel == 0 {
            break;
        }
        *fuel -= 1;
        if let Some(args) = children(t)?
            && seen.insert(t)
        {
            if args.len() > *fuel {
                *fuel = 0;
                break;
            }
            pending.extend_from_slice(args);
        }
    }
    Ok(seen)
}

impl<T: Copy + Ord> Miter<T> {
    fn partition_by<'a>(
        &self,
        limits: Limits,
        children: impl Fn(T) -> Result<Option<&'a [T]>, Error>,
    ) -> Result<Plan, Error>
    where
        T: 'a,
    {
        let n = self.violations.len();
        if limits.max_partitions < 2
            || n < 2
            || self.premises.is_empty()
            || n > limits.max_indices
            || n > u32::MAX as usize
            || self.premises.len() >= u32::MAX as usize
        {
            return Ok(Plan::Monolithic);
        }
        let mut fuel = limits.max_support_work;
        let mut uses = BTreeMap::<T, Vec<u32>>::new();
        let mut supports = Vec::new();
        for (i, &(_, term)) in self.premises.iter().enumerate() {
            let keys = support(term, &children, &mut fuel)?;
            if fuel == 0 {
                return Ok(Plan::Monolithic);
            }
            for &key in &keys {
                uses.entry(key).or_default().push(i as u32);
            }
            supports.push(keys);
        }
        let mut indices = n;
        let mut groups = BTreeMap::<Vec<u32>, Vec<u32>>::new();
        let mut cones = Vec::<Vec<u32>>::new();
        for (i, v) in self.violations.iter().enumerate() {
            let mut keys = support(v.assertion, &children, &mut fuel)?;
            let mut pending: Vec<_> = keys.iter().copied().collect();
            let mut selected = BTreeSet::new();
            // Every earlier cone is already transitively closed.
            for &dep in v.dependencies.iter() {
                fuel = fuel.saturating_sub(1);
                if fuel == 0 {
                    return Ok(Plan::Monolithic);
                }
                if let Some(slot) = self.slot(dep) {
                    let inherited = &cones[slot];
                    fuel = fuel.saturating_sub(inherited.len());
                    if fuel == 0 {
                        return Ok(Plan::Monolithic);
                    }
                    selected.extend(inherited.iter().copied());
                }
            }
            while let Some(key) = pending.pop() {
                if fuel == 0 {
                    return Ok(Plan::Monolithic);
                }
                let Some(readers) = uses.get(&key) else {
                    continue;
                };
                fuel = fuel.saturating_sub(readers.len());
                if fuel == 0 {
                    return Ok(Plan::Monolithic);
                }
                for &j in readers {
                    if !selected.insert(j) {
                        continue;
                    }
                    let next = &supports[j as usize];
                    fuel = fuel.saturating_sub(next.len());
                    if fuel == 0 {
                        return Ok(Plan::Monolithic);
                    }
                    pending.extend(next.iter().copied().filter(|t| keys.insert(*t)));
                }
            }
            if fuel == 0 {
                return Ok(Plan::Monolithic);
            }
            let cone: Vec<_> = selected.into_iter().collect();
            if let Some(group) = groups.get_mut(&cone) {
                group.push(i as u32);
            } else {
                indices = indices.saturating_add(cone.len());
                if groups.len() >= limits.max_partitions || indices > limits.max_indices {
                    return Ok(Plan::Monolithic);
                }
                groups.insert(cone.clone(), vec![i as u32]);
            }
            cones.push(cone);
        }
        if groups.len() < 2 {
            return Ok(Plan::Monolithic);
        }
        let mut parts: Vec<_> = groups
            .into_iter()
            .map(|(premises, violations)| Partition {
                premises,
                violations,
            })
            .collect();
        parts.sort_unstable_by_key(|part| part.violations[0]);
        self.validate_cover(&parts)?;
        Ok(Plan::CompleteCover(parts))
    }

    fn run(
        &self,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        plan: Plan,
        invocation: Option<u32>,
        lower: impl Fn(&Terms, T) -> Result<Term, Error>,
    ) -> Result<Outcome<'_, T>, Error> {
        lemma::reserve(s, budget, 0)?;
        let _subject = self.source.map(|source| telemetry::subject(|| source));
        let mut roots = self
            .fixed
            .iter()
            .map(|&t| lower(s, t))
            .collect::<Result<Vec<_>, _>>()?;
        let mut bad = Vec::new();
        let mut check = |part: Option<&Partition>, attempt| -> Result<SolveResult, Error> {
            budget.with_node_batch(s, |s, budget| {
                roots.truncate(self.fixed.len());
                bad.clear();
                let disjunction = if let Some(part) = part {
                    for &i in &part.premises {
                        roots.push(lower(s, self.premises[i as usize].1)?);
                    }
                    for &i in &part.violations {
                        bad.push(lower(s, self.violations[i as usize].assertion)?);
                    }
                    s.or(&bad)
                } else {
                    for &(_, premise) in &self.premises {
                        roots.push(lower(s, premise)?);
                    }
                    if let Some(original) = self.original_bad {
                        lower(s, original)?
                    } else {
                        for v in &self.violations {
                            bad.push(lower(s, v.assertion)?);
                        }
                        s.or(&bad)
                    }
                };
                roots.push(disjunction);
                telemetry::site(|| QuerySite {
                    kind: QueryKind::RejectAny,
                    attempt,
                    raw_query: self.query,
                    fixed_roots: self.fixed.len(),
                    premises: match part {
                        Some(p) => p
                            .premises
                            .iter()
                            .map(|&i| self.premises[i as usize].0)
                            .collect(),
                        None => self.premises.iter().map(|p| p.0).collect(),
                    },
                    obligations: match part {
                        Some(p) => p
                            .violations
                            .iter()
                            .map(|&i| self.violations[i as usize].id)
                            .collect(),
                        None => self.violations.iter().map(|v| v.id).collect(),
                    },
                    ..QuerySite::default()
                });
                Ok(budget.query(s, &roots)?)
            })?
        };
        let mut attempt = QueryAttempt::Initial;
        if let Plan::CompleteCover(parts) = plan {
            let count = parts.len();
            let mut won = Vec::with_capacity(count);
            for part in parts {
                match check(Some(&part), QueryAttempt::Initial)? {
                    SolveResult::Unsat(proof) => won.push((part, proof)),
                    // Discard both the potential model and the partial proof.
                    SolveResult::Sat(_) | SolveResult::Unknown(_) => break,
                }
            }
            if won.len() == count {
                return Ok(Outcome::Unsat(Refutation {
                    miter: self,
                    invocation,
                    evidence: Evidence::CompleteCover(won),
                }));
            }
            attempt = QueryAttempt::Retry(1);
        }
        match check(None, attempt)? {
            SolveResult::Unsat(proof) => Ok(Outcome::Unsat(Refutation {
                miter: self,
                invocation,
                evidence: Evidence::Monolithic(proof),
            })),
            SolveResult::Sat(model) => Ok(Outcome::FullSat(model)),
            SolveResult::Unknown(reason) => Err(Error::Solver(reason)),
        }
    }
}
