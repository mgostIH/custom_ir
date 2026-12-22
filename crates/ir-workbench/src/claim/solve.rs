use super::*;
pub fn entry_domains(ranges: Option<&ir_index::CallerRanges>) -> Result<Vec<(RegId, AbsVal)>, String> {
    ranges
        .into_iter()
        .flat_map(|c| &c.registers)
        .map(|f| Ok((RegId(f.register), f.domain().ok_or("invalid caller range")?)))
        .collect()
}

pub type CheckError = String;

#[derive(Clone, Copy, Default)]
pub struct QueryLimits<'a> {
    pub limits: Limits,
    pub budget: Option<&'a SolverBudget>,
    pub replay_steps: Option<usize>,
    pub require_reachable: bool,
    pub synthesize: bool,
    pub smt_witness_only: bool,
    pub ranges: &'a [(RegId, AbsVal)],
}
impl<'a> QueryLimits<'a> {
    pub fn scope<'i>(self, subject: &'a SubjectData<'i>) -> Result<Scope<'a, 'i>, String> {
        let mut scope = Scope::new(&subject.prepared, self.limits).with_entry_ranges(self.ranges)?;
        if let Some(calls) = &subject.calls {
            scope = scope.with_calls(calls)?;
        }
        if let Some(budget) = self.budget {
            scope = scope.with_solver_budget(budget);
        }
        if let Some(steps) = self.replay_steps {
            scope = scope.with_replay_steps(steps);
        }
        if !subject.prepared.ordinary_ram() {
            scope = scope.without_ram_values();
        }
        if self.smt_witness_only {
            scope = scope.with_smt_witness_only();
        }
        Ok(scope)
    }
}

/// The repeated-query allowance is snapshotted *after* shared preparation
/// and guard checks. A failed query is charged too.
pub struct QueryBatch<'a, 'i> {
    subject: Subject<'a, 'i>,
    limits: QueryLimits<'a>,
    allowance: Option<(usize, u64)>,
    extra_work: (usize, u64),
    outcome: Outcome,
}
impl<'a, 'i> QueryBatch<'a, 'i> {
    pub fn new(subject: Subject<'a, 'i>, limits: QueryLimits<'a>, count: usize) -> Self {
        let allowance = limits.budget.filter(|_| count > 1).map(SolverBudget::remaining);
        Self {
            subject,
            limits,
            allowance,
            extra_work: (0, 0),
            outcome: Outcome::Holds,
        }
    }
    pub fn check(&mut self, query: &CheckQuery<'_>) -> Result<CheckResult, CheckError> {
        let work = self.allowance.map(|(calls, ticks)| SolverBudget::new(calls, ticks));
        let limits = QueryLimits {
            budget: work.as_ref().or(self.limits.budget),
            ..self.limits
        };
        let result = match self.subject {
            Subject::Machine(s) => check_machine(s, query, limits),
            Subject::Ir(s) => check_ir(s, query, limits),
        };
        if let Some(budget) = work {
            let (calls, ticks) = budget.work();
            self.extra_work.0 = self.extra_work.0.saturating_add(calls);
            self.extra_work.1 = self.extra_work.1.saturating_add(ticks);
        }
        if let Ok(result) = &result {
            self.outcome = self.outcome.max(result.outcome());
        }
        result
    }
    pub fn extra_work(&self) -> (usize, u64) {
        self.extra_work
    }
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
}

pub(super) struct QueryContext<'a, 'i> {
    pub limits: QueryLimits<'a>,
    pub subject: Subject<'a, 'i>,
    pub returns: Option<&'a Frame>,
}
impl QueryContext<'_, '_> {
    pub(super) fn block(&self, scope: &Scope<'_, '_>, text: &str) -> Result<BlockId, String> {
        let id = query_block(
            scope,
            text,
            self.subject.names.as_ref(),
            self.returns,
            !self.subject.inlined.is_empty(),
        )?;
        if self.subject.aligned() {
            check_alignment(scope, [id])?;
        }
        Ok(id)
    }

    pub(super) fn operand(&self, scope: &Scope<'_, '_>, at: BlockId, text: &str) -> Result<(Operand, String), String> {
        resolve_operand(
            self.subject.names.as_ref(),
            self.subject.arch(),
            scope.function(),
            at,
            text,
        )
    }

    pub(super) fn entry(&self, witness: &Witness) -> String {
        witness_entry(witness, self.subject.arch())
    }
}

fn needs_returns(query: &CheckQuery<'_>) -> bool {
    match query {
        CheckQuery::Reach { block }
        | CheckQuery::Bounds { block, .. }
        | CheckQuery::Assert { block, .. }
        | CheckQuery::DependsOn { block, .. } => *block == "return",
        CheckQuery::Sink { selector } => matches!(*selector, "block:return" | "indirect"),
    }
}

pub(super) fn complete_reachability(
    scope: &Scope<'_, '_>,
    at: BlockId,
    required: bool,
    site: &mut SiteReachability,
    unknown: &mut Option<check::Unknown>,
    data: Option<&mut Value>,
) -> Result<(), String> {
    if required && *site == SiteReachability::Undetermined {
        let report = check::reach_site_with_options(
            scope,
            Site::Term(at),
            CheckOptions {
                require_reachable: true,
            },
        )?;
        *site = report.site_reachability;
        match report.verdict {
            Verdict::Witnessed(witness) => {
                if let Some(row) = data {
                    row["reachability_witness"] = witness_json(&witness);
                }
            }
            Verdict::Unknown(why) => *unknown = Some(why),
            Verdict::Proved => {}
        }
    }
    Ok(())
}

pub(super) struct Observation {
    pub sites: Vec<Site>,
    pub bounds: Option<(AbsVal, bool)>,
    pub facts: Value,
    pub data: Option<Value>,
    pub labels: (&'static str, &'static str),
    pub reachability: SiteReachability,
    pub reachability_unknown: Option<check::Unknown>,
}
impl Observation {
    fn new() -> Self {
        Self {
            bounds: None,
            sites: vec![],
            facts: json!({}),
            data: Some(json!({})),
            labels: ("unknown", "inconclusive"),
            reachability: SiteReachability::Undetermined,
            reachability_unknown: None,
        }
    }
}

pub fn check_machine(
    subject: &MachineSubject<'_>,
    query: &CheckQuery<'_>,
    limits: QueryLimits<'_>,
) -> Result<CheckResult, CheckError> {
    if query.observes_registers() {
        subject.require_registers(false)?;
    }
    run(Subject::Machine(subject), query, limits)
}
pub fn check_ir(
    subject: &IrSubject<'_>,
    query: &CheckQuery<'_>,
    limits: QueryLimits<'_>,
) -> Result<CheckResult, CheckError> {
    run(Subject::Ir(subject), query, limits)
}
fn run(
    subject: Subject<'_, '_>,
    query: &CheckQuery<'_>,
    mut limits: QueryLimits<'_>,
) -> Result<CheckResult, CheckError> {
    let budget;
    let budget = match limits.budget {
        Some(existing) => existing,
        None => {
            budget = SolverBudget::new(limits.limits.max_calls, limits.limits.max_ticks);
            &budget
        }
    };
    let before = budget.work();
    let trace = check::Synthesis::default();
    let scope = limits.scope(&subject)?.with_solver_budget(budget);
    let scope = if limits.synthesize {
        scope.with_synthesis(&trace)
    } else {
        scope
    };
    let returns = if needs_returns(query) {
        subject.machine().and_then(|s| s.return_frame().ok())
    } else {
        scope.frame()
    };
    let ctx = QueryContext {
        limits,
        subject,
        returns,
    };
    let mut obs = Observation::new();
    let (line, outcome, evidence) = match query {
        CheckQuery::Reach { block } => reach::run(&ctx, &scope, block, &mut obs)?,
        CheckQuery::Assert { block, clauses } => {
            if clauses.is_empty() || clauses.iter().any(Vec::is_empty) {
                return Err("empty assertion".into());
            }
            assertion::run(&ctx, &scope, block, clauses, &mut obs)?
        }
        CheckQuery::Bounds { block, operand } => bounds::run(&ctx, &scope, block, operand, &mut obs)?,
        CheckQuery::DependsOn { block, operand, input } => {
            dependency::run(&ctx, &scope, block, operand, input, &mut obs)?
        }
        CheckQuery::Sink { selector } => sinks::run(&ctx, &scope, selector, &mut obs)?,
    };
    let data = obs.data.as_mut().expect("query data");
    if let CheckQuery::Sink { selector } = query {
        data["query"] = "sink".into();
        data["selector"] = json!(selector);
        limits.require_reachable = false; // per-site requirement already aggregated
    } else {
        let (query, at, operand, input) = match query {
            CheckQuery::Reach { block } => ("reach", *block, None, None),
            CheckQuery::Bounds { block, operand } => ("bounds", *block, Some(*operand), None),
            CheckQuery::Assert { block, clauses } => ("assert", *block, Some(clauses[0][0].0), None),
            CheckQuery::DependsOn { block, operand, input } => ("depends_on", *block, Some(*operand), Some(*input)),
            CheckQuery::Sink { .. } => unreachable!("sink already recorded"),
        };
        data["query"] = query.into();
        data["block"] = at.into();
        data["operand"] = json!(operand);
        data["input"] = json!(input);
    }
    let mut result = finish(
        subject,
        limits,
        format!("{query:?}"),
        obs,
        evidence,
        outcome,
        line,
        &trace,
    )?;
    let after = budget.work();
    result.telemetry.work = (after.0 - before.0, after.1 - before.1);
    Ok(result)
}

pub(super) fn assessment<'a>(subject: Subject<'a, '_>) -> ControlAssessment<'a> {
    match subject {
        Subject::Machine(s) => assess_control(s),
        Subject::Ir(_) => ControlAssessment::Standalone,
    }
}

pub(super) fn reach_text(reach: &ReachabilityResult, multiline: bool) -> String {
    let separator = if multiline { "\n  " } else { "; " };
    let mut s = format!("{separator}site reachability: {}", reach.status().as_str());
    if let Some(requirement) = reach.requirement() {
        match requirement {
            "met" => s.push_str(" (required, met)"),
            "not_met" => s.push_str(" (required, not met)"),
            _ => {
                s.push_str(" (required, UNKNOWN");
                if let Some(why) = reach.reason() {
                    s.push_str(": ");
                    s.push_str(why);
                }
                s.push(')');
            }
        }
    }
    s
}

#[allow(clippy::too_many_arguments)]
fn finish(
    subject: Subject<'_, '_>,
    limits: QueryLimits<'_>,
    query: String,
    obs: Observation,
    evidence: Evidence,
    outcome: Outcome,
    mut line: String,
    trace: &check::Synthesis,
) -> Result<CheckResult, String> {
    let control = assessment(subject);
    let property = match &evidence {
        Evidence::Universal(p) | Evidence::Replayed(p, _) => *p,
        Evidence::Incomplete(_) => Property::Assertion,
    };
    let statement = BoundStatement::bind(subject, query, obs.sites, property, limits.ranges);
    let decision = decide(statement, obs.labels.1, obs.facts, evidence, &control)?;
    let reachability = ReachabilityResult::new(
        obs.reachability,
        limits.require_reachable,
        obs.reachability_unknown.map(|e| e.to_string()),
        &control,
    );
    let mut row = record(&decision, &reachability, subject.machine().is_some());
    if let Some(Value::Object(data)) = obs.data {
        row.as_object_mut().expect("record").extend(data);
    }
    let (verdict, method, outcome) = if let Some(issue) = decision.issue() {
        line = format!("UNKNOWN ({issue}); lifted CFG only: {line}");
        ("unknown", "inconclusive_open_cfg", Outcome::Unknown)
    } else {
        (obs.labels.0, obs.labels.1, outcome)
    };
    let outcome = reachability.apply(outcome);
    if !matches!(property, Property::SinkInventory | Property::SinkAbsence) {
        line += &reach_text(&reachability, line.contains('\n'));
    }
    row["site_reachability"] = reachability.status().as_str().into();
    if let Some(requirement) = reachability.requirement() {
        row["reachability_requirement"] = requirement.into();
    }
    if let Some(why) = reachability.reason() {
        row["reachability_reason"] = why.into();
    }
    let steps = if limits.synthesize {
        let steps = tactic_steps(trace, decision.issue().is_some());
        line += &explain_steps(&steps);
        row["tactics"] = json!(steps);
        steps
    } else {
        vec![]
    };
    row["verdict"] = verdict.into();
    row["evidence_kind"] = method.into();
    row["detail"] = json!(line);
    let bounds = if matches!(decision, Decision::Unknown(_)) {
        None
    } else {
        obs.bounds
    };
    Ok(CheckResult {
        bounds,
        decision,
        reachability,
        telemetry: QueryTelemetry { steps, work: (0, 0) },
        outcome,
        machine: subject.machine().is_some(),
        detail: line,
        record: row,
    })
}

pub fn check_registers(
    subject: &MachineSubject<'_>,
    site: Site,
    atoms: &[check::RegisterAtom],
    limits: QueryLimits<'_>,
) -> Result<CheckResult, CheckError> {
    subject.require_registers(true)?;
    let scope = limits.scope(subject)?;
    let mut obs = Observation::new();
    obs.sites.push(site);
    let query = format!(
        "registers before {site:?}: {:?}",
        atoms
            .iter()
            .map(|a| (a.register, a.width, a.cmp, &a.constant))
            .collect::<Vec<_>>()
    );
    let report = if subject.aligned {
        check_alignment_at(&scope, [site])
    } else {
        Ok(())
    }
    .and_then(|()| {
        check::assert_registers_before(
            &scope,
            site,
            atoms,
            CheckOptions {
                require_reachable: limits.require_reachable,
            },
        )
    });
    let (evidence, outcome) = match report {
        Err(reason) => (Evidence::Incomplete(Failure::Unsupported(reason)), Outcome::Unknown),
        Ok(report) => {
            obs.reachability = report.site_reachability;
            obs.reachability_unknown = report.reachability_unknown;
            let data = obs.data.as_mut().expect("register data");
            if let Some(w) = report.reachability_witness {
                data["reachability_witness"] = witness_json(&w);
            }
            match report.verdict {
                Verdict::Proved => {
                    obs.labels = ("proved", "bounded_proof");
                    (Evidence::Universal(Property::Assertion), Outcome::Holds)
                }
                Verdict::Witnessed(w) => {
                    obs.labels = ("refuted", "counterexample");
                    let mut registers = Vec::new();
                    for atom in atoms {
                        if !registers.contains(&atom.register.0) {
                            registers.push(atom.register.0);
                        }
                    }
                    data["counterexample"] = witness_json(&w);
                    data["counterexample"]["value_registers"] = json!(registers);
                    (
                        Evidence::Replayed(Property::Counterexample, vec![w.into_candidate()]),
                        Outcome::Refuted,
                    )
                }
                Verdict::Unknown(why) => (Evidence::Incomplete(Failure::Solver(why)), Outcome::Unknown),
            }
        }
    };
    finish(
        Subject::Machine(subject),
        limits,
        query,
        obs,
        evidence,
        outcome,
        "pre-effect register assertion".into(),
        &check::Synthesis::default(),
    )
}
