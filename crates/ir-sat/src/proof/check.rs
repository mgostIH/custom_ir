//! One checker for a merged product or an explicitly composed phase CFG.
//! Only the domain and the source invariant are premises. Every incoming
//! invariant, progress condition and observation is a *goal*, including on
//! paths with no successor cut. A ground sample at a fresh cut is not
//! evidence of reachability or satisfiability of the full universal invariant.

use super::{
    AggregationRule, Annotation, Arm, AttemptBudget, Boundary, Clauses, ContextArena, ContextId,
    Cut, Diagnostic, Error, Goal, LiveExpr, Obligation, ObligationId, ObligationPlan, Origin,
    Peaks, PhaseGraph, Progress, QueryPlan, Segment, Universal, Work,
    diagnostic::Failure,
    expr::fresh_arena,
    logic::{self, Candidate, instances},
    measure,
    segment::boolean,
};
use sat_smt::{Model, Reason, SolveResult, Solver, Term, Terms, UnsatCert};
use std::sync::Arc;

/// Trusted lowering of a graph to machine transitions. `start(Cut(..))`
/// supplies arbitrary live words/arrays, not a sample from the entry path.
/// `annotation` is the same predicate and measure on fresh and incoming
/// states. Implementations must not add solver assertions or hide branches.
pub trait Execution<const N: usize> {
    type Live;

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

/// Evidence for the symbolic queries only. A theorem issuer must additionally
/// bind the actual graph, semantics, domain, observations and dependencies.
#[derive(Debug)]
pub struct Checked {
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
        s.set_tick_limit(Some(remaining));
        s.set_exhaustive_limit(s.config().exhaustive_limit.min(u128::from(remaining)));
        let result = s.check_sat_assuming(assumptions);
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
    Established(UnsatCert),
    Refuted(Goal),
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
        self.discharge_roots(s, &[self.domain, hypothesis, bad], witness, budget)
    }

    fn discharge_roots(
        &self,
        s: &mut Solver,
        roots: &[Term; 3],
        witness: Term,
        budget: QueryBudget,
    ) -> Result<Discharge, Reason> {
        let cert = match budget.check(s, roots) {
            SolveResult::Unsat(cert) => cert,
            SolveResult::Unknown(reason) => return Err(reason),
            SolveResult::Sat(model) => {
                let mut eval = model.evaluator(s);
                let goal = self
                    .violations
                    .iter()
                    .zip(&self.goals)
                    .find_map(|(&term, &goal)| (eval.eval_bool(term) == Some(true)).then_some(goal))
                    .unwrap_or(Goal::Assertion);
                return Ok(Discharge::Refuted(goal));
            }
        };
        // Image avoidance (when requested) is a witness constraint only.
        if budget.query(s, &[roots[0], roots[1], witness])?.is_none() {
            return Ok(Discharge::Empty);
        }
        Ok(Discharge::Established(cert))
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
    direct: bool,
}

struct Miter {
    from: Origin,
    segment: Segment,
    details: Vec<Detail>,
}

impl Miter {
    fn reject(
        &mut self,
        s: &Terms,
        to: usize,
        goal: Goal,
        label: String,
        bad: Term,
        ground: &Ground,
    ) {
        self.segment.reject(goal, bad);
        let label = if label.is_empty() {
            format!("{goal:?}")
        } else {
            label
        };
        self.details.push(Detail {
            failure: Failure::new(self.from, to, goal, label, None),
            ground: ground.clone(),
            direct: s.bool_value(bad) == Some(false),
        });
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
        for term in s.topological(&[holds]) {
            if matches!(s.kind(term), sat_smt::Kind::Select) {
                candidates.push(Candidate::ReadMem(s.arg(term, 1)));
            }
        }
        let premise = instances(s, &ground.facts, &candidates)?;
        let not = s.not(holds);
        let bad = s.and(&[path, premise, not]);
        self.reject(s, to, goal, fact.label().into(), bad, ground);
        if let Some(detail) = self.details.last_mut() {
            detail.failure.index = Some(j);
            detail.ground.candidates.extend(candidates);
        }
        Ok(())
    }
}

pub(super) type Replay<'a> = dyn FnMut(&mut Solver, &Model, &mut Diagnostic, Option<Term>) + 'a;

struct Options<'a> {
    budget: QueryBudget,
    attempt: Option<&'a mut AttemptBudget>,
    exact: Option<Term>,
    replay: Option<&'a mut Replay<'a>>,
}

impl Options<'_> {
    fn check(&mut self, s: &mut Solver, roots: &[Term]) -> Result<SolveResult, Error> {
        if let Some(attempt) = &mut self.attempt {
            Ok(attempt.query(s, roots)?)
        } else {
            Ok(self.budget.check(s, roots))
        }
    }

    fn query(&mut self, s: &mut Solver, roots: &[Term]) -> Result<Option<Model>, Error> {
        match self.check(s, roots)? {
            SolveResult::Unsat(_) => Ok(None),
            SolveResult::Sat(m) => Ok(Some(m)),
            SolveResult::Unknown(r) => Err(Error::Solver(r)),
        }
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
            execution,
            edge_budget,
            Options {
                budget,
                attempt: None,
                exact: None,
                replay: None,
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
        self.check_detailed(s, requested, proposed, execution, edge_budget, None)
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
        let result = self.run(
            s,
            requested,
            execution,
            edge_budget,
            Options {
                budget: QueryBudget::default(),
                attempt: Some(attempt),
                exact: Some(proposed),
                replay: None,
            },
        );
        attempt.charge_batch(Work {
            expression_nodes: (s.len() - start) as u64,
            ..Work::default()
        })?;
        let checked = result?;
        attempt.reserve(
            Work::default(),
            Peaks {
                live_nodes: s.len() as u64,
                retained_bytes: (size_of::<Checked>()
                    + checked.evidence.capacity() * size_of::<(Origin, UnsatCert)>()
                    + checked.plan.storage_bytes()) as u64,
            },
        )?;
        Ok(checked)
    }

    pub(super) fn check_detailed<'a>(
        &self,
        s: &mut Solver,
        requested: Term,
        proposed: Term,
        execution: &impl Execution<N>,
        edge_budget: usize,
        replay: Option<&'a mut Replay<'a>>,
    ) -> Result<Checked, Error> {
        self.run(
            s,
            requested,
            execution,
            edge_budget,
            Options {
                budget: QueryBudget::default(),
                attempt: None,
                exact: Some(proposed),
                replay,
            },
        )
    }

    fn run(
        &self,
        s: &mut Solver,
        domain: Term,
        execution: &impl Execution<N>,
        mut edge_budget: usize,
        mut options: Options<'_>,
    ) -> Result<Checked, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        boolean(s, domain)?;
        let arena = fresh_arena();
        let root_context = ContextId { arena, index: 0 };
        let mut parents = vec![None];
        let mut evidence = Vec::new();
        let mut obligations = Vec::new();
        let mut queries = Vec::new();
        let exact = options.exact.is_some();
        if let Some(proposed) = options.exact {
            let id = ObligationId(arena, 0);
            logic::domain(s, domain, proposed, |s, roots| {
                let rule = if roots.len() == 1 {
                    AggregationRule::Witness
                } else {
                    AggregationRule::RejectAny
                };
                queries.push(QueryPlan::live(
                    s,
                    roots,
                    rule,
                    if roots.len() == 1 {
                        Box::default()
                    } else {
                        Box::new([id])
                    },
                ));
                options.query(s, roots)
            })?;
            let missing = s.not(proposed);
            obligations.push(Obligation {
                id,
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
        }
        let cuts =
            self.phases.iter().enumerate().filter_map(|(i, phase)| {
                (phase.boundary == Boundary::Cut).then_some(Origin::Cut(i))
            });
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
            for (_, fact) in clauses.facts {
                premise = s.and2(premise, fact);
            }
            let mut witness = execution.witness(s, from, &live)?;
            boolean(s, witness)?;
            let sampled = !clauses.universals.is_empty();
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
            let witness_id = ObligationId(arena, obligations.len());
            let first_goal = obligations.len() + 1;
            let mut miter = Miter {
                from,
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
                        miter.reject(s, phase, descent, String::new(), bad, &ground);
                        Goal::Invariant(phase)
                    };
                    let failed = s.not(post.predicate);
                    let bad = s.and2(path, failed);
                    miter.reject(s, phase, goal, String::new(), bad, &ground);
                    for (label, assertion) in clauses.facts {
                        let failed = s.not(assertion);
                        let bad = s.and2(path, failed);
                        miter.reject(s, phase, goal, label, bad, &ground);
                    }
                    for fact in &clauses.universals {
                        miter.universal(s, phase, goal, path, fact, &ground)?;
                    }
                    continue;
                }
                edge_budget = edge_budget
                    .checked_sub(node.edges.len())
                    .ok_or(Error::PathBudget { phase })?;
                if let Some(attempt) = &mut options.attempt {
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
                                s,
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
                    for (goal, bad, label) in arm.violations {
                        let bad = s.and2(reach, bad);
                        miter.reject(s, edge.target, goal, label, bad, &next);
                    }
                    for fact in &arm.universals {
                        miter.universal(s, edge.target, Goal::Assertion, reach, fact, &next)?;
                    }
                    // Even an empty postcondition preserves unwritten state.
                    // Only call arms depend on the prerequisites above.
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
                miter.reject(s, phase, Goal::Coverage(phase), String::new(), bad, &ground);
            }
            let details = miter.details;
            let bad = miter.segment.violation(s);
            if exact {
                logic::validate(s, &[domain, premise, bad, witness], None)?;
            }
            let roots = [domain, premise, bad];
            queries.push(QueryPlan::live(
                s,
                &roots,
                AggregationRule::RejectAny,
                (0..details.len())
                    .map(|i| ObligationId(arena, first_goal + i))
                    .collect(),
            ));
            let cert = if !exact {
                match miter
                    .segment
                    .discharge_roots(s, &roots, witness, options.budget)?
                {
                    Discharge::Established(cert) => cert,
                    Discharge::Empty => return Err(Error::EmptyDomain(from)),
                    Discharge::Refuted(goal) => return Err(Error::Refuted { from, goal }),
                }
            } else {
                match options.check(s, &roots)? {
                    SolveResult::Unknown(reason) => return Err(Error::Solver(reason)),
                    SolveResult::Unsat(cert) => cert,
                    SolveResult::Sat(mut model) => {
                        let mut eval = model.evaluator(s);
                        let mut i = miter
                            .segment
                            .violations
                            .iter()
                            .position(|&t| eval.eval_bool(t) == Some(true))
                            .ok_or_else(|| {
                                Error::Solver(Reason::Internal("missing violated clause".into()))
                            })?;
                        // A downstream consequence can fail under a different
                        // valuation than its prerequisite. Locate the first
                        // refutable VC, not merely the first true in one model.
                        // This costs no extra queries on successful proofs.
                        let mut lo = 0;
                        while lo < i {
                            let mid = lo + (i - lo).div_ceil(2);
                            let earlier = s.or(&miter.segment.violations[lo..mid]);
                            if let Some(prior) = options.query(s, &[domain, premise, earlier])? {
                                model = prior;
                                i = mid - 1;
                            } else {
                                lo = mid;
                            }
                        }
                        let Detail {
                            failure, ground, ..
                        } = &details[i];
                        let mut error = failure.report(
                            s,
                            &model,
                            &[domain, premise, miter.segment.violations[i]],
                            &observed,
                            &ground.facts,
                            &ground.candidates,
                        );
                        if let Error::Diagnostic(diagnostic) = &mut error
                            && let Some(replay) = &mut options.replay
                        {
                            replay(s, &model, diagnostic, failure.index);
                        }
                        return Err(error);
                    }
                }
            };
            if exact && from == Origin::Entry && witness == all {
                queries[0].obligations = Box::new([witness_id]);
            } else {
                let roots = [domain, premise, witness];
                queries.push(QueryPlan::live(
                    s,
                    &roots,
                    AggregationRule::Witness,
                    Box::new([witness_id]),
                ));
                if exact && options.query(s, &roots)?.is_none() {
                    return Err(Error::EmptyDomain(from));
                }
            }
            let (label, witness_kind) = if sampled {
                (
                    "cut witness sampled at lower bounds",
                    EvidenceKind::SampledWitness,
                )
            } else {
                ("nonempty domain", EvidenceKind::Satisfiable)
            };
            obligations.push(Obligation {
                id: witness_id,
                context,
                assertion: LiveExpr::new(s, witness),
                dependencies: Arc::default(),
                from,
                to: root,
                goal: Goal::Coverage(root),
                label: label.into(),
                evidence: witness_kind,
            });
            obligations.extend(details.into_iter().enumerate().map(|(i, d)| Obligation {
                id: ObligationId(arena, first_goal + i),
                context: d.ground.context,
                assertion: LiveExpr::new(s, miter.segment.violations[i]),
                dependencies: d.ground.dependencies,
                from,
                to: d.failure.to,
                goal: d.failure.goal,
                label: d.failure.clause,
                evidence: if d.direct {
                    EvidenceKind::Direct
                } else {
                    EvidenceKind::Solver
                },
            }));
            evidence.push((from, cert));
        }
        let contexts = ContextArena::freeze(arena, &parents)?;
        Ok(Checked {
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
