use super::*;

/// Inductive projections can also stop while refining the enclosure.
pub(super) fn completion(report: &symabs::Report) -> Status {
    match report.status {
        Status::OuterOnly | Status::Complete if report.stopped.is_some() => Status::Partial,
        status @ (Status::Unreachable | Status::NotProjected | Status::Partial | Status::Complete | Status::OuterOnly) => status,
    }
}

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    at_text: &str,
    value_text: &str,
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
    let options = &ctx.limits;
    let arch = ctx.subject.arch();
    let aligned = ctx.subject.aligned();
    let facts = scope.facts();
    let returns = ctx.returns;
    let inlined = &ctx.subject.inlined;
    let value_text = value_text.trim();
    let exits = if at_text == "return" && register(value_text, arch).is_ok() {
        let exits = return_blocks(scope, returns, !inlined.is_empty(), None)
            .map_err(|e| e.to_string())?;
        if aligned {
            check_alignment(scope, exits.iter().copied())?;
        }
        exits
    } else {
        vec![ctx.block(scope, at_text)?]
    };
    let multi = exits.len() > 1;
    let mut joined = JoinedBounds::default();
    let mut shown = value_text.to_owned();
    for &at in &exits {
        if multi && !facts.reachable(at) {
            continue;
        }
        let (operand, label) = ctx.operand(scope, at, value_text)?;
        if !multi {
            shown = label;
        }
        if facts.operand(at, &operand).is_none() && facts.reachable(at) {
            return Err(format!("{shown} is not in scope at the terminator of bb{}", at.0));
        }
        joined.include(at, symabs::tighten(scope, at, &operand)?)?;
    }
    let report = joined;
    establish_reachability(scope, &report, options.require_reachable, multi, obs)?;
    obs.sites.extend(exits.iter().copied().map(Site::Term));
    write_bounds(&mut obs.facts, &report, &exits);
    let (decision, status, result) = bounds_status(&report);
    obs.labels = decision;
    obs.bounds = report
        .outer
        .map(|v| (v, report.status == Status::Complete && report.projection_exact));
    let location = if multi {
        format!(
            "return ({})",
            exits
                .iter()
                .map(|b| format!("bb{}", b.0))
                .collect::<Vec<_>>()
                .join(", ")
        )
    } else {
        shown_block(exits[0], at_text)
    };
    let mut text = format!("bounds {location}:{shown}: ");
    if let Some(outer) = report.outer {
        text += &render_bounds(outer);
        text += "; ";
    }
    text += &format!("{status}; {} solver calls", report.calls);
    if !report.witnesses.is_empty() {
        let shown: Vec<String> = report.witnesses.iter().take(8).map(|v| format!("{v:#x}")).collect();
        text += &format!("; witnesses {}", shown.join(", "));
    }
    let evidence = if result == Outcome::Unknown {
        obs.data.as_mut().expect("bounds data")["incomplete"] =
            json!({"scope":"lifted_cfg", "facts":obs.facts.take()});
        Evidence::Incomplete(
            report
                .stopped
                .map(Failure::Solver)
                .unwrap_or_else(|| Failure::Unsupported("not projected".into())),
        )
    } else if report.status == Status::Unreachable {
        Evidence::Universal(Property::Unreachable)
    } else {
        Evidence::Universal(Property::Bounds)
    };
    Ok((text, result, evidence))
}

fn establish_reachability(
    scope: &Scope<'_, '_>,
    report: &JoinedBounds,
    required: bool,
    multi: bool,
    obs: &mut solve::Observation,
) -> Result<(), String> {
    obs.reachability = if report.status == Status::Unreachable {
        SiteReachability::Unreachable
    } else if report.witnesses.is_empty() {
        SiteReachability::Undetermined
    } else {
        SiteReachability::Witnessed
    };
    if required && obs.reachability == SiteReachability::Undetermined {
        obs.reachability = SiteReachability::Unreachable;
        for &at in &report.possible {
            let mut site = SiteReachability::Undetermined;
            complete_reachability(
                scope,
                at,
                true,
                &mut site,
                &mut obs.reachability_unknown,
                obs.data.as_mut(),
            )?;
            if site == SiteReachability::Witnessed {
                obs.reachability = site;
                obs.reachability_unknown = None;
                if multi && let Some(d) = &mut obs.data {
                    d["witness_block"] = at.0.into();
                }
                break;
            }
            if site == SiteReachability::Undetermined {
                obs.reachability = site;
            }
        }
    }
    Ok(())
}

fn write_bounds(d: &mut Value, report: &JoinedBounds, exits: &[BlockId]) {
    if exits.len() > 1 {
        d["return_blocks"] = json!(exits.iter().map(|b| b.0).collect::<Vec<_>>());
    }
    d["outer"] = json!(report.outer.map(|v| json!({"width":v.width().bits(),"unsigned":v.unsigned(),"signed":v.signed(),"known_bits_zero_one":v.known_bits()})));
    d["solver_calls"] = report.calls.into();
    d["values"] = json!(report.witnesses);
    d["projection_exact"] = report.projection_exact.into();
    if let Some(why) = &report.stopped {
        d["stopped"] = json!(why.to_string());
    }
}

fn bounds_status(report: &JoinedBounds) -> ((&'static str, &'static str), String, Outcome) {
    let why = report
        .stopped
        .as_ref()
        .map_or_else(|| "no reason recorded".to_owned(), ToString::to_string);
    let decision = match report.status {
        Status::Unreachable if report.inductive => ("unreachable", "cutpoint_induction_unreachable"),
        Status::Unreachable => ("unreachable", "bounded_proof"),
        Status::NotProjected => ("not_projected", "inconclusive"),
        Status::Partial => ("unknown", "partial_projection"),
        Status::Complete => ("complete_bounds", "bounded_proof"),
        Status::OuterOnly => ("sound_outer_bounds", "inductive_projection"),
    };
    let (status, result) = match report.status {
        Status::Unreachable => ("unreachable (proved)".to_owned(), Outcome::Refuted),
        Status::NotProjected => (
            format!("not projected ({why}): value-analysis facts only"),
            Outcome::Unknown,
        ),
        Status::Partial => (format!("UNKNOWN: partial ({why}): bounds sound"), Outcome::Unknown),
        Status::Complete => ("complete: optimal for the projection".to_owned(), Outcome::Holds),
        Status::OuterOnly => ("outer only (inductive overapproximation)".to_owned(), Outcome::Holds),
    };
    (decision, status, result)
}

// Universal bounds join every potentially reachable exit. Exactness and
// completion require every contributing projection; a witness needs just one.
struct JoinedBounds {
    outer: Option<AbsVal>,
    status: Status,
    witnesses: Vec<u64>,
    possible: Vec<BlockId>,
    calls: usize,
    projection_exact: bool,
    inductive: bool,
    stopped: Option<check::Unknown>,
}

impl Default for JoinedBounds {
    fn default() -> Self {
        Self {
            outer: None,
            status: Status::Unreachable,
            witnesses: Vec::new(),
            possible: Vec::new(),
            calls: 0,
            projection_exact: true,
            inductive: false,
            stopped: None,
        }
    }
}

impl JoinedBounds {
    fn include(&mut self, at: BlockId, report: symabs::Report) -> Result<(), String> {
        self.calls += report.calls;
        self.inductive |= report.projection_origin == symabs::ProjectionOrigin::CutpointInduction;
        if report.status == Status::Unreachable {
            if self.possible.is_empty() {
                self.projection_exact = report.projection_exact;
            }
            return Ok(());
        }
        let status = completion(&report);
        let next = report.outer.ok_or("missing bounds for a possible return")?;
        self.outer = Some(if let Some(prev) = self.outer {
            if prev.width() != next.width() {
                return Err("register width differs between returns".into());
            }
            prev.join(next)
        } else {
            next
        });
        self.projection_exact = (self.possible.is_empty() || self.projection_exact) && report.projection_exact;
        self.possible.push(at);
        self.witnesses.extend(report.witnesses);
        let rank = |status| match status {
            Status::Unreachable => 0,
            Status::Complete => 1,
            Status::OuterOnly => 2,
            Status::Partial => 3,
            Status::NotProjected => 4,
        };
        if rank(status) > rank(self.status) {
            self.status = status;
        }
        if self.stopped.is_none() || matches!(report.stopped, Some(check::Unknown::Replay(_))) {
            self.stopped = report.stopped;
        }
        Ok(())
    }
}
