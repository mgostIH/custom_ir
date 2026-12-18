use super::*;

/// Account for a repeated query without debiting the other queries' allowance.
struct QueryWork<'a> {
    budget: SolverBudget,
    total: &'a mut (usize, u64),
}

impl Drop for QueryWork<'_> {
    fn drop(&mut self) {
        let (calls, ticks) = self.budget.work();
        self.total.0 = self.total.0.saturating_add(calls);
        self.total.1 = self.total.1.saturating_add(ticks);
    }
}

pub(crate) fn entry_domains(ranges: Option<&ir_index::CallerRanges>) -> Result<Vec<(RegId, AbsVal)>, String> {
    ranges
        .into_iter()
        .flat_map(|c| &c.registers)
        .map(|f| Ok((RegId(f.register), f.domain().ok_or("invalid caller range")?)))
        .collect()
}

pub(super) struct QueryContext<'a, 'i, 'q> {
    pub options: &'a Options<'q>,
    pub subject: &'a Subject<'a, 'i>,
    pub returns: Option<&'a Frame>,
}

impl QueryContext<'_, '_, '_> {
    pub(super) fn block(&self, scope: &Scope<'_, '_>, text: &str) -> Result<BlockId, String> {
        let id = query_block(scope, text, self.subject.names.as_ref(), self.returns, !self.subject.inlined.is_empty())?;
        if self.options.source.aligned() {
            check_alignment(scope, [id])?;
        }
        Ok(id)
    }

    pub(super) fn operand(&self, scope: &Scope<'_, '_>, at: BlockId, text: &str) -> Result<(Operand, String), String> {
        resolve_operand(self.subject.names.as_ref(), self.options.source.arch(), scope.function(), at, text)
    }

    pub(super) fn entry(&self, witness: &Witness) -> String {
        witness_entry(witness, self.options.source.arch())
    }
}

pub(super) struct Observation {
    pub data: Option<Value>,
    pub decision: (&'static str, &'static str),
    pub reachability: SiteReachability,
    pub reachability_unknown: Option<check::Unknown>,
    pub requires_closure: bool,
}

impl Observation {
    fn new(json: bool) -> Self {
        Self {
            data: json.then(|| json!({})),
            decision: ("unknown", "inconclusive"),
            reachability: SiteReachability::Undetermined,
            reachability_unknown: None,
            requires_closure: false,
        }
    }
}

pub(super) struct QueryOutput<'a> {
    pub records: Option<&'a mut Vec<Value>>,
    pub guards: Option<&'a mut Vec<Value>>,
    pub extra_work: &'a mut (usize, u64),
    pub seed: &'a mut Option<Value>,
}

pub(super) fn report_queries(
    out: &mut impl Write,
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
    ranges: Option<&ir_index::CallerRanges>,
    mut output: QueryOutput<'_>,
) -> Result<Outcome, String> {
    let domains = entry_domains(ranges)?;
    let scope = make_scope(subject, options, &domains)?;
    write_subject(out, options, subject, ranges)?;
    let frame = scope.frame();
    let strict_frame = if frame.is_none() && options.queries.iter().any(needs_returns) {
        options
            .source
            .abi()
            .map(|abi| {
                ir_analysis::frame::recover_with_contract(scope.function(), abi, FrameContract::StrictFlatMemory)
            })
            .transpose()?
    } else {
        None
    };
    let ctx = QueryContext { options, subject, returns: frame.or(strict_frame.as_ref()) };
    // Test closure only for universal machine claims. Opaque continuations
    // cannot invalidate a concrete run through the retained instructions.
    let closure_issue = std::cell::LazyCell::new(|| {
        options.source.abi().and_then(|abi| match open_transfer(subject, abi) {
            Ok(open) => open.map(|issue| issue.to_string()),
            Err(reason) => Some(format!("could not establish machine CFG closure: {reason}")),
        })
    });
    let mut outcome = report_guards(out, &scope, &ctx, || closure_issue.as_deref(), output.guards.take())?;
    // Each repeated query pays for preparation, not for the preceding query.
    let allowance = options.budget.filter(|_| options.queries.len() > 1).map(SolverBudget::remaining);
    let mut telemetry = options
        .telemetry
        .map(std::fs::File::create_new)
        .transpose()
        .map_err(|e| format!("cannot create tactic telemetry: {e}"))?;
    for query in options.queries {
        let work = allowance.map(|(calls, ticks)| QueryWork {
            budget: SolverBudget::new(calls, ticks),
            total: &mut *output.extra_work,
        });
        let scope = work.as_ref().map_or(scope, |work| scope.with_solver_budget(&work.budget));
        let trace = check::Synthesis::default();
        let scope = if options.synthesize { scope.with_synthesis(&trace) } else { scope };
        let report =
            QueryReport { out, records: output.records.as_deref_mut(), telemetry: telemetry.as_mut(), trace: &trace };
        let result = run_query(&ctx, &scope, query, || closure_issue.as_deref(), report, output.seed)?;
        outcome = outcome.max(result);
    }
    Ok(outcome)
}

fn make_scope<'a, 'i>(
    subject: &'a Subject<'_, 'i>,
    options: &'a Options<'_>,
    domains: &'a [(RegId, AbsVal)],
) -> Result<Scope<'a, 'i>, String> {
    let scope = Scope::new(&subject.prepared, options.limits).with_entry_ranges(domains)?;
    let scope = if let Some(calls) = &subject.guarded_calls { scope.with_guarded_calls(calls)? } else { scope };
    let scope = options.budget.map_or(scope, |budget| scope.with_solver_budget(budget));
    let scope = options.replay_steps.map_or(scope, |steps| scope.with_replay_steps(steps));
    let scope = if subject.summarized.is_empty() { scope } else { scope.with_receipt_projection() };
    let scope = if options.ordinary_ram { scope } else { scope.without_ram_values() };
    Ok(if options.seed.is_some() { scope.with_smt_witness_only() } else { scope })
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

fn report_guards<'a>(
    out: &mut impl Write,
    scope: &Scope<'_, '_>,
    ctx: &QueryContext<'_, '_, '_>,
    closure_issue: impl Fn() -> Option<&'a str>,
    mut guards: Option<&mut Vec<Value>>,
) -> Result<Outcome, String> {
    let summarized = &ctx.subject.summarized;
    let w = |e: std::io::Error| e.to_string();
    let entry = |witness: &Witness| ctx.entry(witness);
    let mut outcome = Outcome::Holds;
    // A guarded summary's false edge keeps the original call: reaching it means the
    // precondition can fail there, and that path stays inexact (fail closed).
    for call in summarized {
        if call.guarded && call.fallbacks.is_empty() {
            if let Some(events) = guards.as_deref_mut() {
                events.push(
                    json!({"entry":ir_analysis::Pc::from(call.entry),"pc":call.pc,"block":null,"status":"unlocated"}),
                );
            }
            writeln!(out, "precondition of {}: UNKNOWN (the guard-failure call was not located)", call.callee)
                .map_err(w)?;
            outcome = outcome.max(Outcome::Unknown);
        }
        for &fallback in &call.fallbacks {
            let verdict = check::reach(scope, fallback)?;
            let open = if matches!(verdict, Verdict::Proved) { closure_issue() } else { None };
            let (text, result, status) = match verdict {
                Verdict::Proved => match open {
                    Some(reason) => (
                        format!("UNKNOWN ({reason}); bb{} unreachable only in the lifted CFG", fallback.0),
                        Outcome::Unknown,
                        "unknown",
                    ),
                    None => (
                        format!("holds on every path (the original call at bb{} is unreachable)", fallback.0),
                        Outcome::Holds,
                        "unreachable",
                    ),
                },
                Verdict::Witnessed(witness) => (
                    format!(
                        "MAY FAIL: the original call at bb{} is reachable; witness {}",
                        fallback.0,
                        entry(&witness)
                    ),
                    Outcome::Unknown,
                    "reachable",
                ),
                Verdict::Unknown(why) => {
                    (format!("UNKNOWN ({why}) at the original call at bb{}", fallback.0), Outcome::Unknown, "unknown")
                }
            };
            if let Some(events) = guards.as_deref_mut() {
                let mut event =
                    json!({"entry":ir_analysis::Pc::from(call.entry),"pc":call.pc,"block":fallback.0,"status":status});
                if let Some(reason) = open {
                    event["reason"] = reason.into();
                    event["proof_scope"] = "lifted_cfg_only".into();
                    event["lifted_cfg_status"] = "unreachable".into();
                }
                events.push(event);
            }
            writeln!(out, "precondition of {}: {text}", call.callee).map_err(w)?;
            outcome = outcome.max(result);
        }
    }
    Ok(outcome)
}

struct QueryReport<'a, W> {
    out: &'a mut W,
    records: Option<&'a mut Vec<Value>>,
    telemetry: Option<&'a mut std::fs::File>,
    trace: &'a check::Synthesis,
}

fn run_query<'a>(
    ctx: &QueryContext<'_, '_, '_>,
    scope: &Scope<'_, '_>,
    query: &CheckQuery<'_>,
    closure: impl FnOnce() -> Option<&'a str>,
    report: QueryReport<'_, impl Write>,
    seed: &mut Option<Value>,
) -> Result<Outcome, String> {
    let QueryReport { out, records, telemetry, trace } = report;
    let options = ctx.options;
    if let CheckQuery::Sink { selector } = query {
        return run_sinks(out, ctx, scope, selector, closure(), records);
    }
    let mut obs = Observation::new(records.is_some());
    let (mut line, mut result) = match query {
        CheckQuery::Reach { block } => reach::run(ctx, scope, block, &mut obs, seed)?,
        CheckQuery::Bounds { block, operand } => bounds::run(ctx, scope, block, operand, &mut obs)?,
        CheckQuery::Assert { block, clauses } => assertion::run(ctx, scope, block, clauses, &mut obs)?,
        CheckQuery::DependsOn { block, operand, input } => {
            dependency::run(ctx, scope, block, operand, input, &mut obs)?
        }
        CheckQuery::Sink { .. } => unreachable!("handled above"),
    };
    let Observation { mut data, mut decision, mut reachability, mut reachability_unknown, requires_closure } = obs;
    let w = |e: std::io::Error| e.to_string();
    let open = if requires_closure { closure() } else { None };
    if let Some(reason) = open {
        if reachability == SiteReachability::Unreachable {
            reachability = SiteReachability::Undetermined;
            reachability_unknown = Some(check::Unknown::Incomplete(reason.to_owned()));
        }
        if let Some(row) = &mut data {
            row["reason"] = reason.into();
            row["proof_scope"] = "lifted_cfg_only".into();
            row["lifted_cfg_verdict"] = decision.0.into();
            for key in ["outer", "invariants", "strictly_increasing_backedge_lane"] {
                if let Some(value) = row.get_mut(key) {
                    let local = value.take();
                    row[format!("lifted_cfg_{key}")] = local;
                }
            }
            if matches!(query, CheckQuery::Bounds { .. }) {
                row["projection_exact"] = false.into();
            }
        }
        line = format!("UNKNOWN ({reason}); lifted CFG only: {line}");
        decision = ("unknown", "inconclusive_open_cfg");
        result = Outcome::Unknown;
    }
    append_reachability(
        &mut line,
        &mut result,
        reachability,
        options.require_reachable,
        reachability_unknown.as_ref(),
        data.as_mut(),
    );
    if options.synthesize {
        let steps = tactic_steps(trace, open.is_some());
        if let Some(file) = telemetry {
            for step in &steps {
                writeln!(file, "{step}").map_err(w)?;
            }
        }
        line += &explain_steps(&steps);
        if let Some(d) = &mut data {
            d["tactics"] = Value::Array(steps);
        }
    }
    if let (Some(rows), Some(mut row)) = (records, data) {
        let (query, at, operand, input) = match query {
            CheckQuery::Reach { block } => ("reach", *block, None, None),
            CheckQuery::Bounds { block, operand } => ("bounds", *block, Some(*operand), None),
            CheckQuery::Assert { block, clauses } => ("assert", *block, Some(clauses[0][0].0), None),
            CheckQuery::DependsOn { block, operand, input } => ("depends_on", *block, Some(*operand), Some(*input)),
            CheckQuery::Sink { .. } => unreachable!("sink already recorded"),
        };
        row["query"] = query.into();
        row["block"] = at.into();
        row["operand"] = json!(operand);
        row["input"] = json!(input);
        row["verdict"] = decision.0.into();
        row["evidence_kind"] = decision.1.into();
        row["detail"] = json!(line);
        rows.push(row);
    }
    writeln!(out, "{line}").map_err(w)?;
    Ok(result)
}

fn run_sinks(
    out: &mut impl Write,
    ctx: &QueryContext<'_, '_, '_>,
    scope: &Scope<'_, '_>,
    text: &str,
    open: Option<&str>,
    records: Option<&mut Vec<Value>>,
) -> Result<Outcome, String> {
    let options = ctx.options;
    let selector = match text {
        "trap" => sink::Selector::Trap,
        "device" => sink::Selector::Device,
        "indirect" => sink::Selector::Indirect,
        selector => {
            let label = selector
                .strip_prefix("block:")
                .ok_or("expected a sink selector: trap, device, indirect or block:bbN")?;
            sink::Selector::Block(ctx.block(scope, label)?)
        }
    };
    let mut sites = records.as_ref().map(|_| Vec::new());
    let result = report_sinks(
        out,
        scope,
        (selector, text),
        &ctx.subject.trampolines,
        options.source.arch(),
        ctx.returns,
        (options.source.aligned(), options.require_reachable),
        open,
        sites.as_mut(),
    )?;
    if let (Some(rows), Some(sites)) = (records, sites) {
        rows.push(json!({"query":"sink","selector":text,"verdict":match result {Outcome::Holds=>"reported",Outcome::Refuted=>"includes_unreachable",Outcome::Unknown=>"incomplete"},"evidence_kind":"local_site_analysis","sites":sites}));
    }

    Ok(result)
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
        let report = check::reach_site_with_options(scope, Site::Term(at), CheckOptions { require_reachable: true })?;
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

pub(super) fn append_reachability(
    line: &mut String,
    outcome: &mut Outcome,
    site: SiteReachability,
    required: bool,
    unknown: Option<&check::Unknown>,
    data: Option<&mut Value>,
) {
    use std::fmt::Write as _;
    let separator = if line.contains('\n') { "\n  " } else { "; " };
    let _ = write!(line, "{separator}site reachability: {}", site.as_str());
    let requirement = if required {
        match site {
            SiteReachability::Witnessed => {
                line.push_str(" (required, met)");
                Some("met")
            }
            SiteReachability::Unreachable => {
                line.push_str(" (required, not met)");
                *outcome = (*outcome).max(Outcome::Refuted);
                Some("not_met")
            }
            SiteReachability::Undetermined => {
                line.push_str(" (required, UNKNOWN");
                if let Some(why) = unknown {
                    let _ = write!(line, ": {why}");
                }
                line.push(')');
                *outcome = Outcome::Unknown;
                Some("undetermined")
            }
        }
    } else {
        None
    };
    if let Some(row) = data {
        row["site_reachability"] = site.as_str().into();
        if let Some(requirement) = requirement {
            row["reachability_requirement"] = requirement.into();
        }
        if let Some(why) = unknown {
            row["reachability_reason"] = why.to_string().into();
        }
    }
}
