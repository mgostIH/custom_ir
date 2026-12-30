//! Opt-in, thread-scoped query observation. No record, clock or observer
//! belongs to the proof plan, a solver configuration or an attempt budget.
use super::{
    CheckTelemetry, Exhaustion, Goal, ObligationId, Origin, PremiseOccurrenceId, QueryId,
    QueryPurpose, RawQuery, Solver, SourceId, Work,
};
use sat_smt::{Reason, SolveResult, UnsatCert};
use std::{cell::RefCell, rc::Rc};

/// The caller knows whether the identical check is a fresh proof, a
/// deliberately mutated input, or live replay of an existing theorem.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QueryRun {
    Proof,
    Mutant,
    Recheck,
    Discovery,
    ProofProduction,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum QueryKind {
    #[default]
    Proof,
    RejectAny,
    Seed,
    Witness,
    Coverage,
    Lemma,
    Refinement,
    W6Sequence,
    W6Structure,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum QueryAttempt {
    #[default]
    Initial,
    FastSpan,
    ExactLane,
    Suffix,
    Diagnostic,
    Retry(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QueryOutcome {
    Sat,
    Unsat(UnsatCert),
    Unknown(Reason),
    Exhausted(Exhaustion),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct QuerySite {
    pub kind: QueryKind,
    pub attempt: QueryAttempt,
    pub from: Option<Origin>,
    /// Target and goal in original slot order, even for direct constants.
    pub goals: Box<[(usize, Goal)]>,
    pub obligations: Box<[ObligationId]>,
    pub premises: Box<[PremiseOccurrenceId]>,
    pub raw_query: Option<QueryId>,
    pub fixed_roots: usize,
    pub label: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QueryTelemetry {
    /// Observation sequence in this run, including failed queries and retries.
    pub id: QueryId,
    pub run: QueryRun,
    pub source: Option<SourceId>,
    pub site: QuerySite,
    pub original_roots: usize,
    pub outcome: QueryOutcome,
    pub work: Work,
    /// Exactly the last sat-smt check, including gauges and retired engine
    /// contributions. None for a refusal before entering sat-smt.
    pub solver: Option<CheckTelemetry>,
}

struct Session {
    run: QueryRun,
    sink: Rc<dyn Fn(&QueryTelemetry)>,
    source: Option<SourceId>,
    next: usize,
    site: Option<QuerySite>,
}

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

struct Restore(Option<Session>);
impl Drop for Restore {
    fn drop(&mut self) {
        SESSION.set(self.0.take());
    }
}

/// Stream records for the dynamic extent of `check` on the calling thread.
/// Nested scopes replace, then restore, the observer, including on unwind.
/// A sink receives no solver, budget, or mutable proof handles.
pub fn with_query_telemetry<T>(
    run: QueryRun,
    sink: impl Fn(&QueryTelemetry) + 'static,
    check: impl FnOnce() -> T,
) -> T {
    let _restore = Restore(SESSION.replace(Some(Session {
        run,
        sink: Rc::new(sink),
        source: None,
        next: 0,
        site: None,
    })));
    check()
}

pub(super) struct Subject(Option<SourceId>);
impl Drop for Subject {
    fn drop(&mut self) {
        SESSION.with_borrow_mut(|s| {
            if let Some(s) = s {
                s.source = self.0;
            }
        });
    }
}

pub(super) fn subject(source: impl FnOnce() -> SourceId) -> Subject {
    Subject(SESSION.with_borrow_mut(|s| s.as_mut().and_then(|s| s.source.replace(source()))))
}

/// Stage one site immediately before entering the common query boundary.
/// In particular the closure never clones goals or labels when disabled.
pub(super) fn site(build: impl FnOnce() -> QuerySite) {
    SESSION.with_borrow_mut(|s| {
        if let Some(s) = s {
            s.site = Some(build());
        }
    });
}

pub(super) fn kind(kind: QueryKind) {
    site(|| QuerySite {
        kind,
        ..QuerySite::default()
    });
}

pub(super) fn raw<T>(
    plan: &super::RawObligationPlan,
    q: &RawQuery,
    check: impl FnOnce() -> T,
) -> T {
    let _subject = subject(|| plan.source());
    site(|| QuerySite {
        kind: match q.plan.purpose() {
            QueryPurpose::Conjunction => QueryKind::Proof,
            QueryPurpose::RejectAny(_) => QueryKind::RejectAny,
            QueryPurpose::Witness { .. } => QueryKind::Witness,
        },
        raw_query: Some(q.id),
        from: q
            .plan
            .obligations()
            .first()
            .map(|id| plan.obligations()[id.index()].goal.from),
        goals: q
            .plan
            .obligations()
            .iter()
            .map(|id| {
                let goal = &plan.obligations()[id.index()].goal;
                (goal.to, goal.goal)
            })
            .collect(),
        fixed_roots: q.plan.roots().len() - q.plan.assumptions().len(),
        premises: q.premises.clone(),
        obligations: q.plan.obligations().into(),
        ..QuerySite::default()
    });
    check()
}

pub(super) fn observe(
    s: &mut Solver,
    roots: usize,
    check: impl FnOnce(&mut Solver) -> Result<SolveResult, Exhaustion>,
) -> Result<SolveResult, Exhaustion> {
    // Consume this query's metadata before any fallible solver code. A
    // caller may catch an unwind and issue another check in this session.
    let Some(site) = SESSION.with_borrow_mut(|s| s.as_mut().map(|s| s.site.take())) else {
        return check(s);
    };
    let before = Work::solver(s);
    let terms = s.len();
    let checks = s.stats().checks;
    let result = check(s);
    let mut work = Work::solver(s).delta_since(before);
    work.expression_nodes = s.len().saturating_sub(terms) as u64;
    // Never attribute stale last-check counters to a cancelled reservation.
    let solver = (s.stats().checks != checks).then(|| s.last_check_telemetry().clone());
    let outcome = match &result {
        Ok(SolveResult::Sat(_)) => QueryOutcome::Sat,
        Ok(SolveResult::Unsat(cert)) => QueryOutcome::Unsat(cert.clone()),
        Ok(SolveResult::Unknown(reason)) => QueryOutcome::Unknown(reason.clone()),
        Err(reason) => QueryOutcome::Exhausted(*reason),
    };
    emit(
        site.unwrap_or_default(),
        roots + s.assertions().len(),
        outcome,
        work,
        solver,
    );
    result
}

/// A well-typed query was refused while preparing its roots, before the
/// solver boundary. No solver work or previous check's gauges belong to it.
pub(super) fn refused(error: &super::Error, build: impl FnOnce() -> QuerySite) {
    if SESSION.with_borrow(Option::is_none) {
        return;
    }
    let outcome = if let super::Error::Resource(reason) = error {
        QueryOutcome::Exhausted(*reason)
    } else if let super::Error::Solver(reason) = error {
        QueryOutcome::Unknown(reason.clone())
    } else {
        return;
    };
    emit(build(), 1, outcome, Work::default(), None);
}

fn emit(
    site: QuerySite,
    original_roots: usize,
    outcome: QueryOutcome,
    work: Work,
    solver: Option<CheckTelemetry>,
) {
    // The sink itself is outside observation. A callback can start a nested
    // session without recursively reporting into the current one.
    let mut session = SESSION.take().expect("active observer");
    let record = QueryTelemetry {
        id: QueryId(0, session.next),
        run: session.run,
        source: session.source,
        site,
        original_roots,
        outcome,
        work,
        solver,
    };
    session.next += 1;
    let restore = Restore(Some(session));
    (restore.0.as_ref().expect("saved observer").sink)(&record);
}

#[test]
fn caught_check_panic_consumes_its_site() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let mut s = Solver::new();
    let mut attempt = super::lemma::unlimited();
    let records = Rc::new(RefCell::new(Vec::new()));
    let output = Rc::clone(&records);
    with_query_telemetry(
        QueryRun::Proof,
        move |record| output.borrow_mut().push(record.site.clone()),
        || {
            kind(QueryKind::Seed);
            let panic = catch_unwind(AssertUnwindSafe(|| {
                observe(&mut s, 1, |_| panic!("abandoned check"))
            }));
            assert!(panic.is_err());
            let yes = s.tt();
            attempt.query(&mut s, &[yes]).expect("unannotated check");
            super::vector::check_counterexample(&mut s, &mut attempt, yes).expect("vector check");
        },
    );
    let records = records.borrow();
    assert_eq!(records.len(), 2);
    assert_eq!(records[0], QuerySite::default());
    assert_eq!(records[1].kind, QueryKind::RejectAny);
    assert_eq!(records[1].label.as_deref(), Some("vector counterexample"));
}
