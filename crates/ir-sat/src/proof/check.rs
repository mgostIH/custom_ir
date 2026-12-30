//! One checker for a merged product or an explicitly composed phase CFG.
//! Only the domain and the source invariant are premises. Every incoming
//! invariant, progress condition and observation is a *goal*, including on
//! paths with no successor cut. A ground sample at a fresh cut is not
//! evidence of reachability or satisfiability of the full universal invariant.

use super::{
    Annotation, Arm, AttemptBudget, Boundary, Clauses, ContextArena, ContextId, Cut, Diagnostic,
    Error, Goal, Layout, LiveExpr, LiveViolation, Obligation, ObligationId, ObligationPlan, Origin,
    Partitioner, Peaks, PhaseGraph, PremiseOccurrenceId, Progress, QueryAttempt, QueryId,
    QueryKind, QueryPlan, QueryPurpose, QuerySite, RawCover, RawObligationPlan, Segment, Universal,
    WitnessKind, Work,
    diagnostic::Failure,
    expr::fresh_arena,
    logic::{self, Candidate, DomainQuery, instances},
    measure,
    memory::Permission,
    segment::{Check, boolean},
    telemetry,
};
use sat_smt::{Model, Reason, SolveResult, Solver, Term, Terms, UnsatCert};
use std::sync::Arc;

/// Trusted lowering of a graph to machine transitions. `start(Cut(..))`
/// supplies arbitrary live words/arrays, not a sample from the entry path.
/// `annotation` is the same predicate and measure on fresh and incoming
/// states. Implementations must not add solver assertions or hide branches.
pub trait Execution<const N: usize> {
    type Live;

    /// A proposal over the completed segment. Never consulted by execution,
    /// invariant construction, domain checks, or positive witness queries.
    fn partitioner(&self) -> Option<Partitioner> {
        None
    }

    fn start(
        &self,
        s: &mut Terms,
        from: Origin,
        locations: [usize; N],
    ) -> Result<Self::Live, Error>;

    /// Original instructions executed on each visit; synthetic transitions
    /// without an IR body have no instruction cost.
    fn ir_steps(&self, _: [usize; N]) -> u64 {
        0
    }

    /// All arms, in source order. The kernel checks their identities against
    /// the graph and proves that their guards cover the incoming path.
    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Self::Live, N>,
        path: Term,
    ) -> Result<Vec<Arm<Self::Live, N>>, Error>;

    fn annotation(&self, s: &mut Terms, at: Cut<&Self::Live, N>) -> Result<Annotation, Error>;

    /// Additional named assertions and bounded facts. Exactly the same
    /// templates must be used on incoming edges and at the arbitrary cut.
    fn clauses(&self, _: &mut Terms, _: Cut<&Self::Live, N>) -> Result<Clauses, Error> {
        Ok(Clauses::default())
    }

    /// Optional stricter witness constraint, never a proof hypothesis.
    fn witness(&self, s: &mut Terms, _: Origin, _: &Self::Live) -> Result<Term, Error> {
        Ok(s.tt())
    }

    fn observe(&self, _: &Self::Live) -> Vec<(String, Term)> {
        Vec::new()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceKind {
    Direct,
    Solver,
    Satisfiable,
    /// SAT only for the ground cut premise and each universal at its `lo`.
    SampledWitness,
}

fn record_witness(
    obligations: &mut Vec<Obligation>,
    context: ContextId,
    from: Origin,
    assertion: LiveExpr,
    kind: WitnessKind,
) -> ObligationId {
    let (label, evidence) = match kind {
        WitnessKind::Entry | WitnessKind::GroundCut => {
            ("nonempty domain", EvidenceKind::Satisfiable)
        }
        WitnessKind::SampledCut => (
            "cut witness sampled at lower bounds",
            EvidenceKind::SampledWitness,
        ),
    };
    let to = match from {
        Origin::Entry => 0,
        Origin::Cut(i) => i,
    };
    let id = ObligationId(context.arena, obligations.len());
    obligations.push(Obligation {
        id,
        context,
        from,
        to,
        goal: Goal::Coverage(to),
        label: label.into(),
        evidence,
        assertion,
        dependencies: Arc::default(),
    });
    id
}

/// Evidence for the symbolic queries only. A theorem issuer must additionally
/// bind the actual graph, semantics, domain, observations and dependencies.
#[derive(Debug)]
pub struct Checked {
    pub(super) proposed: Term,
    progress: Progress,
    evidence: Vec<(Origin, UnsatCert)>,
    plan: ObligationPlan,
}

impl Checked {
    /// [`Progress::Matched`] establishes partial correctness only. Matched
    /// steps may repeat forever. [`Progress::Ranked`] also establishes
    /// termination, hence total correctness for the checked semantics.
    pub fn progress(&self) -> Progress {
        self.progress
    }

    pub fn evidence(&self) -> &[(Origin, UnsatCert)] {
        &self.evidence
    }

    pub fn obligations(&self) -> &[Obligation] {
        self.plan.obligations()
    }

    pub fn plan(&self) -> &ObligationPlan {
        &self.plan
    }
}

/// How raw declarations were lowered when producing a [`RawDischarge`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RawBindingScope {
    /// Every raw declaration maps to a distinct fresh solver variable.
    Independent,
    /// Declarations were bound to machine registers/slots (aliasing possible).
    MachineBound,
}

/// Only successful attempts. Failed sliced searches remain in telemetry;
/// there is deliberately no model or machine-theorem conversion here.
#[derive(Debug)]
pub struct RawDischarge {
    source: super::SourceId,
    binding_scope: RawBindingScope,
    evidence: Vec<RawEvidence>,
}

#[derive(Debug)]
pub enum RawEvidence {
    Refutation(QueryId, UnsatCert),
    Witness(QueryId, WitnessKind),
}

impl RawDischarge {
    pub fn source(&self) -> super::SourceId {
        self.source
    }
    pub fn binding_scope(&self) -> RawBindingScope {
        self.binding_scope
    }
    pub fn evidence(&self) -> &[RawEvidence] {
        &self.evidence
    }
}

impl RawObligationPlan {
    pub fn discharge(
        &self,
        covers: &[RawCover],
        s: &mut Solver,
        attempt: &mut AttemptBudget,
    ) -> Result<RawDischarge, Error> {
        self.complete_cover(covers)?;
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        if super::budget::terms_over_limit(s) {
            return Err(Reason::TermLimit.into());
        }
        let raw = self.arena().expressions();
        let roots = covers
            .iter()
            .flat_map(|cover| std::iter::once(cover.root).chain(cover.partitions.iter().copied()))
            .flat_map(|id| self.queries()[id.index()].plan.roots().iter().copied())
            .collect::<Vec<_>>();
        let order = raw.topological(&roots)?;
        attempt.reserve_nodes(s.len(), order.len())?;
        let bytes = super::Lowering::storage_for(order.len())
            + self.obligations().len() * size_of::<RawEvidence>();
        attempt.with_retained(bytes, |attempt| {
            let prepaid = order.len();
            let lowered = super::lemma::lower_charged(raw, s, order, &[], prepaid, attempt)?;
            self.discharge_lowered(
                covers,
                &lowered,
                RawBindingScope::Independent,
                s,
                attempt,
            )
        })
    }

    pub(super) fn discharge_lowered(
        &self,
        covers: &[RawCover],
        lowered: &super::Lowering,
        binding_scope: RawBindingScope,
        s: &mut Solver,
        attempt: &mut AttemptBudget,
    ) -> Result<RawDischarge, Error> {
        let mut evidence = Vec::with_capacity(self.obligations().len());
        for cover in covers {
            let root = self.get_query(cover.root)?;
            let first = &self.obligations()[root.plan.obligations()[0].index()].goal;
            let mark = evidence.len();
            for &part in &cover.partitions {
                s.reset_engine();
                let result = self.solve(part, lowered, s, attempt)?;
                match (root.plan.purpose(), result) {
                    (_, SolveResult::Unknown(r)) => return Err(Error::Solver(r)),
                    (QueryPurpose::Witness { kind, .. }, SolveResult::Sat(_)) => {
                        evidence.push(RawEvidence::Witness(part, *kind));
                    }
                    (QueryPurpose::Witness { .. }, SolveResult::Unsat(_)) => {
                        return Err(Error::EmptyDomain(first.from));
                    }
                    (QueryPurpose::RejectAny(_), SolveResult::Unsat(cert)) => {
                        evidence.push(RawEvidence::Refutation(part, cert));
                    }
                    (QueryPurpose::RejectAny(_), SolveResult::Sat(model)) => {
                        // Never diagnose or replay the weakened model. Repeat
                        // the complete original sequent and discard the prefix.
                        let model = if part == cover.root {
                            model
                        } else {
                            evidence.truncate(mark);
                            s.reset_engine();
                            match self.solve(cover.root, lowered, s, attempt)? {
                                SolveResult::Unsat(cert) => {
                                    evidence.push(RawEvidence::Refutation(cover.root, cert));
                                    break;
                                }
                                SolveResult::Sat(original) => original,
                                SolveResult::Unknown(r) => return Err(Error::Solver(r)),
                            }
                        };
                        let mut eval = model.evaluator(s);
                        for id in root.plan.obligations() {
                            let goal = &self.obligations()[id.index()].goal;
                            if eval.eval_bool(lowered.term(s, goal.assertion)?) == Some(true) {
                                return Err(Error::Refuted {
                                    from: goal.from,
                                    goal: goal.goal,
                                });
                            }
                        }
                        return Err(Error::InvalidTerm);
                    }
                    (QueryPurpose::Conjunction, _) => return Err(Error::InvalidContext),
                }
            }
        }
        Ok(RawDischarge {
            source: self.source(),
            binding_scope,
            evidence,
        })
    }
}

/// Optional lifetime allowance for a single solver. sat-smt resets its work
/// limit at every check; cumulative statistics include all previous queries.
#[derive(Clone, Copy, Default)]
pub(crate) struct QueryBudget(Option<u64>);

impl QueryBudget {
    pub(crate) fn new(ticks: u64) -> Self {
        Self(Some(ticks))
    }

    pub(crate) fn spent(s: &Solver) -> u64 {
        Work::solver(s).score()
    }

    pub(crate) fn check(self, s: &mut Solver, assumptions: &[Term]) -> SolveResult {
        telemetry::observe(s, assumptions.len(), |s| {
            Ok(self.check_inner(s, assumptions))
        })
        .expect("solver-lifetime checks do not use attempt reservations")
    }

    fn check_inner(self, s: &mut Solver, assumptions: &[Term]) -> SolveResult {
        if super::budget::terms_over_limit(s) {
            return SolveResult::Unknown(Reason::TermLimit);
        }
        let Some(limit) = self.0 else {
            return s.check_sat_assuming(assumptions);
        };
        let remaining = limit.saturating_sub(Self::spent(s));
        if remaining == 0 {
            return SolveResult::Unknown(Reason::TickLimit);
        }
        let result = super::budget::check_limited(s, assumptions, remaining, remaining);
        // Some wide operations are charged in batches. An overshoot may
        // neither establish a proof nor authorize a refutation/replay.
        if !matches!(result, SolveResult::Unknown(_)) && Self::spent(s) > limit {
            return SolveResult::Unknown(Reason::TickLimit);
        }
        result
    }

    pub(crate) fn query(
        self,
        s: &mut Solver,
        assumptions: &[Term],
    ) -> Result<Option<Model>, Reason> {
        match self.check(s, assumptions) {
            SolveResult::Unsat(_) => Ok(None),
            SolveResult::Sat(model) => Ok(Some(model)),
            SolveResult::Unknown(reason) => Err(reason),
        }
    }
}

pub(crate) fn query(s: &mut Solver, assumptions: &[Term]) -> Result<Option<Model>, Reason> {
    QueryBudget::default().query(s, assumptions)
}

pub(crate) enum Discharge {
    Established,
    Refuted,
    Empty,
}

impl Segment {
    /// The entry model may be eligible for concrete replay. Abstract cut
    /// countermodels below are only useful for refinement or rejection.
    pub(crate) fn entry_model(&self, s: &mut Solver) -> Result<Option<Model>, Reason> {
        let bad = self.violation(s);
        query(s, &[self.domain, bad])
    }

    /// Query the inductive candidates separately so a refuted candidate can
    /// be removed without weakening coverage, exit or frame obligations.
    pub(crate) fn preservation(
        &self,
        s: &mut Solver,
        hypothesis: Term,
        again: Term,
        failures: &[Term],
    ) -> Result<Option<Model>, Reason> {
        let fails = s.or(failures);
        query(s, &[self.domain, hypothesis, again, fails])
    }

    pub(crate) fn discharge(
        &self,
        s: &mut Solver,
        hypothesis: Term,
        witness: Term,
        budget: QueryBudget,
    ) -> Result<Discharge, Reason> {
        let bad = self.violation(s);
        telemetry::kind(QueryKind::RejectAny);
        if budget.query(s, &[self.domain, hypothesis, bad])?.is_some() {
            return Ok(Discharge::Refuted);
        }
        // Image avoidance (when requested) is a witness constraint only.
        telemetry::kind(QueryKind::Witness);
        if budget
            .query(s, &[self.domain, hypothesis, witness])?
            .is_none()
        {
            return Ok(Discharge::Empty);
        }
        Ok(Discharge::Established)
    }

    fn refuted_goal(&self, s: &Terms, model: &Model) -> Goal {
        let mut eval = model.evaluator(s);
        self.violations
            .iter()
            .zip(&self.goals)
            .find_map(|(&term, &goal)| (eval.eval_bool(term) == Some(true)).then_some(goal))
            .unwrap_or(Goal::Assertion)
    }
}

#[derive(Clone)]
struct Ground {
    facts: Vec<Universal>,
    candidates: Vec<Candidate>,
    context: ContextId,
    dependencies: Arc<[ObligationId]>,
}

struct Detail {
    failure: Failure,
    ground: Ground,
    // Exact reach includes the path, arm guard and all grounded instances.
    span: Option<(Term, Permission)>,
}

struct Miter {
    from: Origin,
    first_goal: usize,
    premises: Arc<[(PremiseOccurrenceId, LiveExpr)]>,
    segment: Segment,
    details: Vec<Detail>,
}

impl Miter {
    /// The Wave 2 slicer receives original occurrences and prerequisites,
    /// not a reconstructed list of children of an optimized conjunction.
    fn partitions(
        &self,
        s: &mut Solver,
        options: &mut Options<'_, '_>,
        context: ContextId,
        partition: Partitioner,
        queries: &mut Vec<QueryPlan<LiveExpr>>,
        evidence: &mut Vec<(Origin, UnsatCert)>,
    ) -> Result<bool, Error> {
        let domain = self.segment.domain;
        let premises = self
            .premises
            .iter()
            .map(|&(id, x)| Ok((id, x.term(s)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        let violations = self
            .details
            .iter()
            .enumerate()
            .map(|(i, d)| LiveViolation {
                id: ObligationId(context.arena, self.first_goal + i),
                context: d.ground.context,
                assertion: self.segment.violations[i],
                dependencies: &d.ground.dependencies,
            })
            .collect::<Vec<_>>();
        let parts = partition(s, context, domain, &premises, &violations)?;
        let pids = premises.iter().map(|p| p.0).collect::<Vec<_>>();
        let ids = violations.iter().map(|x| x.id).collect::<Vec<_>>();
        let mut covered = vec![false; ids.len()];
        let mut prepared = Vec::with_capacity(parts.len());
        for part in parts {
            let ps = super::plan::subset(&pids, &part.premises, PremiseOccurrenceId::index)?;
            let slots = super::plan::subset(&ids, &part.obligations, ObligationId::index)?;
            if slots.is_empty()
                || slots
                    .iter()
                    .any(|&i| std::mem::replace(&mut covered[i], true))
            {
                return Err(Error::InvalidContext);
            }
            prepared.push((part, ps, slots));
        }
        if covered.is_empty() || covered.contains(&false) {
            return Err(Error::InvalidContext);
        }
        let mark = (queries.len(), evidence.len());
        for (part, ps, slots) in prepared {
            let mut premise = s.tt();
            for &i in &ps {
                premise = s.and2(premise, premises[i].1);
            }
            let bad = s.or(&slots
                .iter()
                .map(|&i| violations[i].assertion)
                .collect::<Vec<_>>());
            if super::budget::terms_over_limit(s) {
                return Err(Error::Solver(Reason::TermLimit));
            }
            let roots = [domain, premise, bad];
            logic::validate(s, &roots, None)?;
            telemetry::site(|| QuerySite {
                kind: QueryKind::RejectAny,
                from: Some(self.from),
                obligations: part.obligations.clone(),
                premises: part.premises,
                goals: slots
                    .iter()
                    .map(|&i| (self.details[i].failure.to, self.details[i].failure.goal))
                    .collect(),
                ..QuerySite::default()
            });
            s.reset_engine();
            match options.check(s, &roots)? {
                SolveResult::Unsat(cert) => {
                    let occurrence = ps.into_iter().map(|i| self.premises[i]).collect();
                    queries.push(
                        QueryPlan::live(s, &roots, QueryPurpose::RejectAny(part.obligations))
                            .with_occurrences(occurrence),
                    );
                    evidence.push((self.from, cert));
                }
                SolveResult::Unknown(r) => return Err(Error::Solver(r)),
                SolveResult::Sat(_) => {
                    queries.truncate(mark.0);
                    evidence.truncate(mark.1);
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn reject(
        &mut self,
        to: usize,
        goal: Goal,
        label: String,
        bad: Term,
        ground: &Ground,
    ) -> &mut Detail {
        self.segment.reject(goal, bad);
        let label = if label.is_empty() {
            format!("{goal:?}")
        } else {
            label
        };
        self.details.push_mut(Detail {
            failure: Failure::new(self.from, to, goal, label, None),
            ground: ground.clone(),
            span: None,
        })
    }

    fn universal(
        &mut self,
        s: &mut Terms,
        to: usize,
        goal: Goal,
        path: Term,
        fact: &Universal,
        ground: &Ground,
    ) -> Result<(), Error> {
        let (j, holds) = fact.introduce(s)?;
        let mut candidates = vec![Candidate::Cursor(j)];
        // Ground the old frame at physical bytes actually selected by this
        // new goal. Never re-scan the generated instances.
        logic::selected_indices(s, &[holds], &mut candidates);
        let premise = instances(s, &ground.facts, &candidates)?;
        let not = s.not(holds);
        let bad = s.and(&[path, premise, not]);
        let detail = self.reject(to, goal, fact.label().into(), bad, ground);
        detail.failure.index = Some(j);
        detail.ground.candidates.extend(candidates);
        Ok(())
    }

    /// Refine only refutable spans. An UNSAT fast prefix already proves its
    /// exact counterpart. Keep its slots (including all dependency IDs) fixed.
    /// None means the entire mixed miter still needs its own certificate.
    fn refutation(
        &mut self,
        s: &mut Solver,
        options: &mut Options<'_, '_>,
        premise: Term,
        mut model: Model,
    ) -> Result<Option<(usize, Model)>, Error> {
        let domain = self.segment.domain;
        let violations = &mut self.segment.violations;
        let mut start = 0;
        loop {
            let (offset, first) =
                options.earliest(s, domain, premise, &violations[start..], model)?;
            let slot = start + offset;
            let detail = &mut self.details[slot];
            let Some((reach, span)) = detail.span.take() else {
                return Ok(Some((slot, first)));
            };

            let layout = options.layout.ok_or(Error::InvalidContext)?;
            let lanes = span.failed_lanes(s, layout)?;
            let any = s.or(&lanes);
            let bad = s.and2(reach, any);
            logic::validate(s, &[bad], None)?;
            telemetry::site(|| QuerySite {
                kind: QueryKind::Refinement,
                attempt: QueryAttempt::ExactLane,
                from: Some(self.from),
                obligations: Box::new([ObligationId(
                    detail.ground.context.arena,
                    self.first_goal + slot,
                )]),
                goals: Box::new([(detail.failure.to, detail.failure.goal)]),
                ..QuerySite::default()
            });
            if let Some(witness) = options.query(s, &[domain, premise, bad])? {
                // A different valuation can fail an earlier lane. Diagnose
                // that byte with its own model, never the fast countermodel.
                let guarded = s.and2(premise, reach);
                let (lane, witness) = options.earliest(s, domain, guarded, &lanes, witness)?;
                detail.failure.clause = span.lane_label(lane);
                violations[slot] = s.and2(reach, lanes[lane]);
                return Ok(Some((slot, witness)));
            }

            violations[slot] = bad;
            start = slot + 1;
            let suffix = s.or(&violations[start..]);
            if s.bool_value(suffix) == Some(false) {
                return Ok(None);
            }
            telemetry::site(|| QuerySite {
                kind: QueryKind::Refinement,
                attempt: QueryAttempt::Suffix,
                from: Some(self.from),
                obligations: self.details[start..]
                    .iter()
                    .enumerate()
                    .map(|(i, d)| ObligationId(d.ground.context.arena, self.first_goal + start + i))
                    .collect(),
                ..QuerySite::default()
            });
            let Some(next) = options.query(s, &[domain, premise, suffix])? else {
                return Ok(None);
            };
            model = next;
        }
    }
}

pub(super) type Proposal<'a> = dyn Fn(&mut Terms) -> Result<Term, Error> + 'a;
pub(super) type Replay<'a> = dyn Fn(&mut Solver, &Model, &mut Diagnostic, Option<Term>, super::replay::Fuel<'_>) -> usize
    + 'a;

pub(super) enum Accounting<'a> {
    SolverLifetime(QueryBudget),
    Attempt(&'a mut AttemptBudget),
}

impl Default for Accounting<'_> {
    fn default() -> Self {
        Self::SolverLifetime(QueryBudget::default())
    }
}

impl Accounting<'_> {
    pub(super) fn with_retained<T>(
        self,
        bytes: impl FnOnce() -> usize,
        check: impl FnOnce(Accounting<'_>) -> Result<T, Error>,
    ) -> Result<T, Error> {
        match self {
            Self::SolverLifetime(_) => check(self),
            Self::Attempt(attempt) => {
                attempt.with_retained(bytes(), |attempt| check(Accounting::Attempt(attempt)))
            }
        }
    }
}

#[derive(Default)]
pub(super) struct Options<'a, 'r> {
    pub(super) accounting: Accounting<'a>,
    // Borrow the native permission sets once, not once per arm or transfer.
    pub(super) layout: Option<&'r Layout>,
    pub(super) replay: Option<(usize, &'r Replay<'r>)>,
}

impl Options<'_, '_> {
    fn check(&mut self, s: &mut Solver, roots: &[Term]) -> Result<SolveResult, Error> {
        match &mut self.accounting {
            Accounting::SolverLifetime(budget) => Ok(budget.check(s, roots)),
            Accounting::Attempt(attempt) => Ok(attempt.query(s, roots)?),
        }
    }

    fn query(&mut self, s: &mut Solver, roots: &[Term]) -> Result<Option<Model>, Error> {
        match self.check(s, roots)? {
            SolveResult::Unsat(_) => Ok(None),
            SolveResult::Sat(m) => Ok(Some(m)),
            SolveResult::Unknown(r) => Err(Error::Solver(r)),
        }
    }

    /// `model` witnesses the disjunction. Narrow it to the first *refutable*
    /// clause, not merely the first true clause in that particular model.
    fn earliest(
        &mut self,
        s: &mut Solver,
        domain: Term,
        premise: Term,
        violations: &[Term],
        mut model: Model,
    ) -> Result<(usize, Model), Error> {
        let mut eval = model.evaluator(s);
        let mut hi = violations
            .iter()
            .position(|&t| eval.eval_bool(t) == Some(true))
            .ok_or_else(|| Error::Solver(Reason::Internal("missing violated clause".into())))?;
        let mut lo = 0;
        while lo < hi {
            let mid = lo + (hi - lo).div_ceil(2);
            let earlier = s.or(&violations[lo..mid]);
            telemetry::site(|| QuerySite {
                kind: QueryKind::Refinement,
                attempt: QueryAttempt::Diagnostic,
                ..QuerySite::default()
            });
            if let Some(prior) = self.query(s, &[domain, premise, earlier])? {
                model = prior;
                hi = mid - 1;
            } else {
                lo = mid;
            }
        }
        Ok((lo, model))
    }
}

impl<const N: usize> PhaseGraph<N> {
    /// Compile and check entry, then each cut in graph order. `edge_budget`
    /// bounds the total number of executed arms, including reconverging paths.
    pub fn check(
        &self,
        s: &mut Solver,
        domain: Term,
        execution: &impl Execution<N>,
        edge_budget: usize,
    ) -> Result<Checked, Error> {
        self.check_with_budget(s, domain, execution, edge_budget, QueryBudget::default())
    }

    pub(crate) fn check_with_budget(
        &self,
        s: &mut Solver,
        domain: Term,
        execution: &impl Execution<N>,
        edge_budget: usize,
        budget: QueryBudget,
    ) -> Result<Checked, Error> {
        self.run(
            s,
            domain,
            None,
            execution,
            edge_budget,
            Options {
                accounting: Accounting::SolverLifetime(budget),
                ..Options::default()
            },
        )
    }

    /// Check non-emptiness first, then `requested => proposed`. The miter
    /// always runs over `requested` itself, not just their intersection.
    pub fn check_exact(
        &self,
        s: &mut Solver,
        requested: Term,
        proposed: Term,
        execution: &impl Execution<N>,
        edge_budget: usize,
    ) -> Result<Checked, Error> {
        self.check_detailed(
            s,
            requested,
            &|_| Ok(proposed),
            execution,
            edge_budget,
            Options::default(),
        )
    }

    /// One cumulative allowance, including domain checks and failed queries.
    pub fn check_exact_with_budget(
        &self,
        s: &mut Solver,
        requested: Term,
        proposed: Term,
        execution: &impl Execution<N>,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<Checked, Error> {
        self.check_detailed(
            s,
            requested,
            &|_| Ok(proposed),
            execution,
            edge_budget,
            Options {
                accounting: Accounting::Attempt(attempt),
                ..Options::default()
            },
        )
    }

    pub(super) fn check_detailed(
        &self,
        s: &mut Solver,
        requested: Term,
        propose: &Proposal<'_>,
        execution: &impl Execution<N>,
        edge_budget: usize,
        options: Options<'_, '_>,
    ) -> Result<Checked, Error> {
        let Options {
            accounting: Accounting::Attempt(attempt),
            layout,
            replay,
        } = options
        else {
            return self.run(s, requested, Some(propose), execution, edge_budget, options);
        };
        let start = s.len();
        attempt.reserve_nodes(start, 0)?;
        // Every non-exit phase is reachable and must execute at least once.
        // Reject an impossible budget before even the domain query; charge
        // actual visits below, including repeated paths through a join.
        attempt.preflight(Work {
            ir_steps: self
                .phases
                .iter()
                .filter(|node| node.boundary != Boundary::Exit)
                .map(|node| execution.ir_steps(node.locations))
                .fold(0, u64::saturating_add),
            ..Work::default()
        })?;
        let result = attempt.with_node_batch(s, |s, attempt| {
            self.run(
                s,
                requested,
                Some(propose),
                execution,
                edge_budget,
                Options {
                    accounting: Accounting::Attempt(attempt),
                    layout,
                    replay,
                },
            )
        })?;
        // Diagnostic replay can intern concrete values after the last query.
        // Only a successful result retains a checked plan.
        let retained_bytes = result.as_ref().map_or(0, |checked| {
            size_of::<Checked>()
                + checked.evidence.capacity() * size_of::<(Origin, UnsatCert)>()
                + checked.plan.storage_bytes()
        });
        attempt.reserve(
            Work::default(),
            Peaks {
                live_nodes: s.len() as u64,
                retained_bytes: retained_bytes as u64,
            },
        )?;
        result
    }

    fn run(
        &self,
        s: &mut Solver,
        domain: Term,
        propose: Option<&Proposal<'_>>,
        execution: &impl Execution<N>,
        mut edge_budget: usize,
        mut options: Options<'_, '_>,
    ) -> Result<Checked, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        boolean(s, domain)?;
        let start = s.len();
        let arena = fresh_arena();
        let root_context = ContextId { arena, index: 0 };
        let mut parents = vec![None];
        let mut evidence = Vec::new();
        let mut obligations = Vec::new();
        let mut queries = Vec::new();
        let exact = propose.is_some();
        let proposed = if let Some(propose) = propose {
            let entry_witness = record_witness(
                &mut obligations,
                root_context,
                Origin::Entry,
                LiveExpr::new(s, domain),
                WitnessKind::Entry,
            );
            let coverage = ObligationId(arena, obligations.len());
            let proposed = logic::domain(s, domain, propose, |s, query, roots| {
                let purpose = match query {
                    DomainQuery::Inhabited => QueryPurpose::Witness {
                        kind: WitnessKind::Entry,
                        obligation: entry_witness,
                    },
                    DomainQuery::CoversRequested => QueryPurpose::RejectAny(Box::new([coverage])),
                };
                queries.push(QueryPlan::live(s, roots, purpose));
                s.reset_engine();
                telemetry::site(|| QuerySite {
                    kind: match query {
                        DomainQuery::Inhabited => QueryKind::Witness,
                        DomainQuery::CoversRequested => QueryKind::Coverage,
                    },
                    from: Some(Origin::Entry),
                    goals: Box::new([(0, Goal::Coverage(0))]),
                    obligations: queries.last().expect("domain query").obligations().into(),
                    ..QuerySite::default()
                });
                options.query(s, roots)
            })?;
            let missing = s.not(proposed);
            obligations.push(Obligation {
                id: coverage,
                context: root_context,
                assertion: LiveExpr::new(s, missing),
                dependencies: Arc::default(),
                from: Origin::Entry,
                to: 0,
                goal: Goal::Coverage(0),
                label: "requested implies proved".into(),
                evidence: if proposed == domain {
                    EvidenceKind::Direct
                } else {
                    EvidenceKind::Solver
                },
            });
            proposed
        } else {
            domain
        };
        let cuts =
            self.phases.iter().enumerate().filter_map(|(i, phase)| {
                (phase.boundary == Boundary::Cut).then_some(Origin::Cut(i))
            });
        let mut next_premise = 0;
        for from in std::iter::once(Origin::Entry).chain(cuts) {
            let root = match from {
                Origin::Entry => 0,
                Origin::Cut(i) => i,
            };
            let live = execution.start(s, from, self.phases[root].locations)?;
            let observed = if exact {
                execution.observe(&live)
            } else {
                Vec::new()
            };
            let all = s.tt();
            let (source, clauses) = match from {
                Origin::Entry => (Annotation::assertion(all), Clauses::default()),
                Origin::Cut(_) => (
                    execution.annotation(s, self.point(root, &live))?,
                    execution.clauses(s, self.point(root, &live))?,
                ),
            };
            boolean(s, source.predicate)?;
            clauses.validate(s, None)?;
            let mut premise = source.predicate;
            let premises = std::iter::once(source.predicate)
                .chain(clauses.facts.into_iter().map(|(_, x)| x))
                .map(|term| {
                    let id = PremiseOccurrenceId(arena, next_premise);
                    next_premise += 1;
                    (id, LiveExpr::new(s, term))
                })
                .collect::<Arc<[_]>>();
            for &(_, fact) in &premises[1..] {
                let term = fact.term(s)?;
                premise = s.and2(premise, term);
            }
            let mut witness = execution.witness(s, from, &live)?;
            boolean(s, witness)?;
            let kind = match from {
                Origin::Entry => WitnessKind::Entry,
                Origin::Cut(_) if clauses.universals.is_empty() => WitnessKind::GroundCut,
                Origin::Cut(_) => WitnessKind::SampledCut,
            };
            for fact in &clauses.universals {
                fact.independent(s, &[domain, premise, witness])?;
                let (_, sample) = fact.instance(s, fact.bounds().0)?;
                witness = s.and2(witness, sample);
            }
            let context = ContextId {
                arena,
                index: parents.len(),
            };
            parents.push(Some(root_context.index));
            let ground = Ground {
                facts: clauses.universals,
                candidates: Vec::new(),
                context,
                dependencies: Arc::default(),
            };
            // The domain query already discharged the unrestricted entry.
            // A stricter entry constraint needs its own obligation and query.
            let witness_id =
                (!(exact && kind == WitnessKind::Entry && witness == all)).then(|| {
                    record_witness(
                        &mut obligations,
                        context,
                        from,
                        LiveExpr::new(s, witness),
                        kind,
                    )
                });
            let first_goal = obligations.len();
            let mut miter = Miter {
                from,
                first_goal,
                premises,
                segment: Segment::new(domain),
                details: Vec::new(),
            };
            let mut work = vec![(root, live, all, [false; N], true, ground)];
            while let Some((phase, live, path, moved, first, ground)) = work.pop() {
                if super::budget::terms_over_limit(s) {
                    return Err(Error::Solver(Reason::TermLimit));
                }
                let node = &self.phases[phase];
                let at = self.point(phase, &live);
                if node.boundary == Boundary::Exit
                    || (node.boundary == Boundary::Cut && !(first && from == Origin::Cut(phase)))
                {
                    let post = execution.annotation(s, at)?;
                    boolean(s, post.predicate)?;
                    let clauses = execution.clauses(s, at)?;
                    clauses.validate(s, None)?;
                    let goal = if node.boundary == Boundary::Exit {
                        Goal::Exit(phase)
                    } else {
                        let descent = Goal::Descent {
                            from: root,
                            to: phase,
                        };
                        let required = self.progress == Progress::Ranked || moved.contains(&false);
                        let valid = if matches!(from, Origin::Cut(_)) && required {
                            if source.rank.is_empty() || post.rank.is_empty() {
                                return Err(Error::MissingRank {
                                    from: root,
                                    to: phase,
                                });
                            }
                            measure::decreases(s, &source.rank, &post.rank)?
                        } else {
                            measure::defined(s, &post.rank)?
                        };
                        let invalid = s.not(valid);
                        let bad = s.and2(path, invalid);
                        miter.reject(phase, descent, String::new(), bad, &ground);
                        Goal::Invariant(phase)
                    };
                    let failed = s.not(post.predicate);
                    let bad = s.and2(path, failed);
                    miter.reject(phase, goal, String::new(), bad, &ground);
                    for (label, assertion) in clauses.facts {
                        let failed = s.not(assertion);
                        let bad = s.and2(path, failed);
                        miter.reject(phase, goal, label, bad, &ground);
                    }
                    for fact in &clauses.universals {
                        miter.universal(s, phase, goal, path, fact, &ground)?;
                    }
                    continue;
                }
                edge_budget = edge_budget
                    .checked_sub(node.edges.len())
                    .ok_or(Error::PathBudget { phase })?;
                if let Accounting::Attempt(attempt) = &mut options.accounting {
                    attempt.reserve(
                        Work {
                            ir_steps: execution.ir_steps(node.locations),
                            cfg_edges: node.edges.len() as u64,
                            ..Work::default()
                        },
                        Peaks {
                            live_nodes: s.len() as u64,
                            ..Peaks::default()
                        },
                    )?;
                }
                let mut arms = execution.execute(s, at, path)?.into_iter();
                let mut covered = s.ff();
                for (ordinal, edge) in node.edges.iter().enumerate() {
                    let arm = arms.next().ok_or(Error::MissingEdge {
                        phase,
                        arm: ordinal,
                    })?;
                    if arm.ordinal != ordinal || arm.edge != *edge {
                        return Err(Error::UnexpectedEdge {
                            phase,
                            arm: ordinal,
                        });
                    }
                    boolean(s, arm.guard)?;
                    covered = s.or2(covered, arm.guard);
                    let reach = s.and2(path, arm.guard);
                    let mut next = ground.clone();
                    next.context = ContextId {
                        arena,
                        index: parents.len(),
                    };
                    parents.push(Some(ground.context.index));
                    let prerequisites = miter.details.len();
                    let known = instances(s, &next.facts, &arm.candidates)?;
                    let mut reach = s.and2(reach, known);
                    for candidate in &arm.candidates {
                        if let Candidate::Explicit(name, term) = candidate {
                            let fact = next
                                .facts
                                .iter()
                                .find(|f| f.label() == name)
                                .ok_or_else(|| Error::UnknownUniversal(name.clone()))?;
                            let (bound, _) = fact.instance(s, *term)?;
                            let outside = s.not(bound);
                            let bad = s.and2(reach, outside);
                            miter.reject(
                                edge.target,
                                Goal::Assertion,
                                format!("{name}: lo <= index < hi"),
                                bad,
                                &next,
                            );
                        }
                    }
                    if exact {
                        next.candidates.extend(arm.candidates);
                    }
                    for (goal, bad, check) in arm.violations {
                        let (label, span) = match check {
                            Check::Named(label) => (label, None),
                            Check::Permission(p) => {
                                (p.label(), (p.bytes > 1).then_some((reach, p)))
                            }
                        };
                        let bad = s.and2(reach, bad);
                        miter.reject(edge.target, goal, label, bad, &next).span = span;
                    }
                    for fact in &arm.universals {
                        miter.universal(s, edge.target, Goal::Assertion, reach, fact, &next)?;
                    }
                    // Even an empty postcondition preserves unwritten state.
                    // Only call arms and points carrying guarded equalities depend on the prerequisites above.
                    if let Some(consequences) = arm.consequences {
                        // New IDs are strictly after the inherited prefix. Reuse
                        // its Arc unchanged for an unconditional consequence.
                        if prerequisites < miter.details.len() {
                            let added = (prerequisites..miter.details.len())
                                .map(|i| ObligationId(arena, first_goal + i));
                            next.dependencies =
                                ground.dependencies.iter().copied().chain(added).collect();
                        }
                        parents.push(Some(next.context.index));
                        next.context = ContextId {
                            arena,
                            index: parents.len() - 1,
                        };
                        for (_, term) in consequences.facts {
                            reach = s.and2(reach, term);
                        }
                        for fact in consequences.universals {
                            if next.facts.iter().any(|u| u.label() == fact.label()) {
                                return Err(Error::DuplicateLabel(fact.label().into()));
                            }
                            next.facts.push(fact);
                        }
                    }
                    let moved = std::array::from_fn(|i| moved[i] || edge.steps[i] != 0);
                    work.push((edge.target, arm.live, reach, moved, false, next));
                }
                if arms.next().is_some() {
                    return Err(Error::UnexpectedEdge {
                        phase,
                        arm: node.edges.len(),
                    });
                }
                let missing = s.not(covered);
                let bad = s.and2(path, missing);
                miter.reject(phase, Goal::Coverage(phase), String::new(), bad, &ground);
            }
            if exact {
                logic::validate(s, &[domain, premise, witness], None)?;
                logic::validate(s, &miter.segment.violations, None)?;
            }
            let partitioner = execution.partitioner();
            let partitioned = if let Some(partition) = partitioner {
                miter.partitions(
                    s,
                    &mut options,
                    context,
                    partition,
                    &mut queries,
                    &mut evidence,
                )?
            } else {
                false
            };
            if !partitioned {
                // A proposed subset that was SAT cannot supply a diagnosis.
                // Re-enter the original span/lane refinement path in full.
                s.reset_engine();
                let mut retry = usize::from(partitioner.is_some());
                let (roots, cert) = loop {
                    let bad = miter.segment.violation(s);
                    if exact {
                        logic::validate(s, &[domain, premise, bad, witness], None)?;
                    }
                    let roots = [domain, premise, bad];
                    telemetry::site(|| QuerySite {
                        kind: QueryKind::RejectAny,
                        attempt: if retry != 0 {
                            QueryAttempt::Retry(retry)
                        } else if miter.details.iter().any(|d| d.span.is_some()) {
                            QueryAttempt::FastSpan
                        } else {
                            QueryAttempt::Initial
                        },
                        from: Some(from),
                        goals: miter
                            .details
                            .iter()
                            .map(|d| (d.failure.to, d.failure.goal))
                            .collect(),
                        obligations: (0..miter.details.len())
                            .map(|i| ObligationId(arena, first_goal + i))
                            .collect(),
                        premises: miter.premises.iter().map(|x| x.0).collect(),
                        ..QuerySite::default()
                    });
                    let model = match options.check(s, &roots)? {
                        SolveResult::Unknown(reason) => return Err(Error::Solver(reason)),
                        SolveResult::Unsat(cert) => break (roots, cert),
                        SolveResult::Sat(model) if !exact => {
                            let goal = miter.segment.refuted_goal(s, &model);
                            return Err(Error::Refuted { from, goal });
                        }
                        SolveResult::Sat(model) => model,
                    };
                    let Some((i, model)) = miter.refutation(s, &mut options, premise, model)?
                    else {
                        retry += 1;
                        continue;
                    };
                    let Detail {
                        failure, ground, ..
                    } = &miter.details[i];
                    let mut error = failure.report(
                        s,
                        &model,
                        &[domain, premise, miter.segment.violations[i]],
                        &observed,
                        &ground.facts,
                        &ground.candidates,
                    );
                    if let Error::Diagnostic(diagnostic) = &mut error
                        && let Some((requested, replay)) = options.replay
                    {
                        // check_detailed bills all node growth on return, including
                        // expressions materialized by the replay itself.
                        let fuel = super::replay::Fuel::new(&options.accounting, requested, start);
                        let spent = replay(s, &model, diagnostic, failure.index, fuel);
                        if let Accounting::Attempt(attempt) = &mut options.accounting {
                            attempt.charge_batch(Work {
                                replay_steps: spent as u64,
                                ..Work::default()
                            })?;
                        }
                    }
                    return Err(error);
                };
                queries.push(
                    QueryPlan::live(
                        s,
                        &roots,
                        QueryPurpose::RejectAny(
                            (0..miter.details.len())
                                .map(|i| ObligationId(arena, first_goal + i))
                                .collect(),
                        ),
                    )
                    .with_occurrences(miter.premises.clone()),
                );
                evidence.push((from, cert));
            }
            let details = miter.details;
            if let Some(obligation) = witness_id {
                let roots = [domain, premise, witness];
                queries.push(
                    QueryPlan::live(s, &roots, QueryPurpose::Witness { kind, obligation })
                        .with_occurrences(miter.premises.clone()),
                );
                s.reset_engine();
                telemetry::site(|| QuerySite {
                    kind: QueryKind::Witness,
                    from: Some(from),
                    obligations: Box::new([obligation]),
                    premises: miter.premises.iter().map(|x| x.0).collect(),
                    ..QuerySite::default()
                });
                if options.query(s, &roots)?.is_none() {
                    return Err(Error::EmptyDomain(from));
                }
            }
            obligations.extend(details.into_iter().enumerate().map(|(i, d)| Obligation {
                id: ObligationId(arena, first_goal + i),
                context: d.ground.context,
                assertion: LiveExpr::new(s, miter.segment.violations[i]),
                dependencies: d.ground.dependencies,
                from,
                to: d.failure.to,
                goal: d.failure.goal,
                label: d.failure.clause,
                evidence: if s.bool_value(miter.segment.violations[i]) == Some(false) {
                    EvidenceKind::Direct
                } else {
                    EvidenceKind::Solver
                },
            }));
        }
        let contexts = ContextArena::freeze(arena, &parents)?;
        Ok(Checked {
            proposed,
            progress: self.progress,
            evidence,
            plan: ObligationPlan {
                contexts,
                obligations,
                queries,
            },
        })
    }
}
