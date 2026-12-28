//! One checker for a merged product or an explicitly composed phase CFG.
//! Only the domain and the source invariant are premises. Every incoming
//! invariant, progress condition and observation is a *goal*, including on
//! paths with no successor cut. Fresh cuts are checked for non-vacuity.

use super::{
    Annotation, Arm, Boundary, Cut, Error, Goal, Origin, PhaseGraph, Progress, Segment, measure,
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
}

/// Evidence for the symbolic queries only. A theorem issuer must additionally
/// bind the actual graph, semantics, domain, observations and dependencies.
#[derive(Debug)]
pub struct Checked {
    progress: Progress,
    evidence: Vec<(Origin, UnsatCert)>,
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
        stats.cdcl_ticks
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

    pub(crate) fn query(self, s: &mut Solver, assumptions: &[Term]) -> Result<Option<Model>, Reason> {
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
        if budget.query(s, &[self.domain, hypothesis, witness])?.is_none() {
            return Ok(Discharge::Empty);
        }
        Ok(Discharge::Established(cert))
    }
}

impl<const N: usize> PhaseGraph<N> {
    /// Compile and check entry, then each cut in graph order. `edge_budget`
    /// bounds the total number of executed arms, including reconverging paths.
    /// Exhaustion rejects the entire plan, never just the last pending branch.
    /// The solver must have no active assertions: all shared premises belong
    /// in `domain`, both for refutation and for the non-vacuity witness.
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
        mut edge_budget: usize,
        budget: QueryBudget,
    ) -> Result<Checked, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        boolean(s, domain)?;
        let mut evidence = Vec::new();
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
            let all = s.tt();
            let source = match from {
                Origin::Entry => Annotation::assertion(all),
                Origin::Cut(_) => execution.annotation(s, self.point(root, &live))?,
            };
            boolean(s, source.predicate)?;
            let mut segment = Segment::new(domain);
            let mut work = vec![(root, live, all, [false; N], true)];
            while let Some((phase, live, path, moved, first)) = work.pop() {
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
                        segment.reject(descent, s.and2(path, invalid));
                        Goal::Invariant(phase)
                    };
                    let failed = s.not(post.predicate);
                    segment.reject(goal, s.and2(path, failed));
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
                    for (goal, bad) in arm.violations {
                        segment.reject(goal, s.and2(reach, bad));
                    }
                    let moved = std::array::from_fn(|i| moved[i] || edge.steps[i] != 0);
                    work.push((edge.target, arm.live, reach, moved, false));
                }
                if arms.next().is_some() {
                    return Err(Error::UnexpectedEdge {
                        phase,
                        arm: node.edges.len(),
                    });
                }
                segment.cover(s, phase, path, covered);
            }
            match segment.discharge(s, source.predicate, all, budget)? {
                Discharge::Established(cert) => evidence.push((from, cert)),
                Discharge::Empty => return Err(Error::EmptyDomain(from)),
                Discharge::Refuted(goal) => return Err(Error::Refuted { from, goal }),
            }
        }
        Ok(Checked {
            progress: self.progress,
            evidence,
        })
    }
}
