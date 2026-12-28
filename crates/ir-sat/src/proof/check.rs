//! One checker for a merged product or an explicitly composed phase CFG.
//! Only the domain and the source invariant are premises. Every incoming
//! invariant, progress condition and observation is a *goal*, including on
//! paths with no successor cut. A ground sample at a fresh cut is not
//! evidence of reachability or satisfiability of the full universal invariant.

use super::{
    Annotation, Arm, Boundary, Clauses, Cut, Diagnostic, Error, Goal, Origin, PhaseGraph, Progress,
    Segment, Universal,
    diagnostic::Failure,
    logic::{self, Candidate, instances},
    measure,
    segment::boolean,
};
use sat_smt::{Model, Reason, SolveResult, Solver, Term, Terms, UnsatCert};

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

#[derive(Clone, Debug)]
pub struct Obligation {
    pub from: Origin,
    pub to: usize,
    pub goal: Goal,
    pub label: String,
    pub evidence: EvidenceKind,
}

/// Evidence for the symbolic queries only. A theorem issuer must additionally
/// bind the actual graph, semantics, domain, observations and dependencies.
#[derive(Debug)]
pub struct Checked {
    progress: Progress,
    evidence: Vec<(Origin, UnsatCert)>,
    obligations: Vec<Obligation>,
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
        &self.obligations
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
        let stats = s.stats();
        stats
            .cdcl_ticks
            .saturating_add(stats.linear_work)
            .saturating_add(stats.gates.saturating_mul(4))
            .saturating_add(u64::try_from(stats.exhaustive_points).unwrap_or(u64::MAX))
    }

    pub(crate) fn check(self, s: &mut Solver, assumptions: &[Term]) -> SolveResult {
        if s.over_limit() {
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
        let cert = match budget.check(s, &[self.domain, hypothesis, bad]) {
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
        if budget
            .query(s, &[self.domain, hypothesis, witness])?
            .is_none()
        {
            return Ok(Discharge::Empty);
        }
        Ok(Discharge::Established(cert))
    }
}

#[derive(Clone, Default)]
struct Ground {
    facts: Vec<Universal>,
    candidates: Vec<Candidate>,
}

struct Detail {
    failure: Failure,
    ground: Ground,
    direct: bool,
}

struct Miter {
    from: Origin,
    segment: Segment,
    details: Option<Vec<Detail>>,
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
        if let Some(details) = &mut self.details {
            let label = if label.is_empty() {
                format!("{goal:?}")
            } else {
                label
            };
            details.push(Detail {
                failure: Failure::new(self.from, to, goal, label, None),
                ground: ground.clone(),
                direct: s.bool_value(bad) == Some(false),
            });
        }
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
        if let Some(detail) = self.details.as_mut().and_then(|d| d.last_mut()) {
            detail.failure.index = Some(j);
            detail.ground.candidates.extend(candidates);
        }
        Ok(())
    }
}

pub(super) type Replay<'a> = dyn FnMut(&mut Solver, &Model, &mut Diagnostic, Option<Term>) + 'a;

struct Options<'a> {
    budget: QueryBudget,
    exact: Option<Term>,
    replay: Option<&'a mut Replay<'a>>,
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
        let mut checked = Checked {
            progress: self.progress,
            evidence: Vec::new(),
            obligations: Vec::new(),
        };
        let exact = options.exact.is_some();
        if let Some(proposed) = options.exact {
            logic::domain(s, domain, proposed)?;
            checked.obligations.push(Obligation {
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
            let ground = Ground {
                facts: clauses.universals,
                candidates: Vec::new(),
            };
            let mut miter = Miter {
                from,
                segment: Segment::new(domain),
                details: exact.then(Vec::new),
            };
            let mut work = vec![(root, live, all, [false; N], true, ground)];
            while let Some((phase, live, path, moved, first, ground)) = work.pop() {
                if s.over_limit() {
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
                    // Callee guarantees are only downstream of their guard,
                    // footprint and precondition obligations above.
                    for (_, term) in arm.consequences.facts {
                        reach = s.and2(reach, term);
                    }
                    for fact in arm.consequences.universals {
                        if next.facts.iter().any(|u| u.label() == fact.label()) {
                            return Err(Error::DuplicateLabel(fact.label().into()));
                        }
                        next.facts.push(fact);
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
            let budget = options.budget;
            let Some(details) = miter.details else {
                match miter.segment.discharge(s, premise, witness, budget)? {
                    Discharge::Established(cert) => checked.evidence.push((from, cert)),
                    Discharge::Empty => return Err(Error::EmptyDomain(from)),
                    Discharge::Refuted(goal) => return Err(Error::Refuted { from, goal }),
                }
                continue;
            };
            let bad = miter.segment.violation(s);
            logic::validate(s, &[domain, premise, bad, witness], None)?;
            let cert = match budget.check(s, &[domain, premise, bad]) {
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
                        if let Some(prior) = budget.query(s, &[domain, premise, earlier])? {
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
            };
            if !(from == Origin::Entry && witness == all)
                && budget.query(s, &[domain, premise, witness])?.is_none()
            {
                return Err(Error::EmptyDomain(from));
            }
            let (label, evidence) = if sampled {
                (
                    "cut witness sampled at lower bounds",
                    EvidenceKind::SampledWitness,
                )
            } else {
                ("nonempty domain", EvidenceKind::Satisfiable)
            };
            checked.obligations.push(Obligation {
                from,
                to: root,
                goal: Goal::Coverage(root),
                label: label.into(),
                evidence,
            });
            checked
                .obligations
                .extend(details.into_iter().map(|d| Obligation {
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
            checked.evidence.push((from, cert));
        }
        Ok(checked)
    }
}
