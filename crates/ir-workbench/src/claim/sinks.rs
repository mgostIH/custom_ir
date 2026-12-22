use super::*;
use std::fmt::Write;

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    text: &str,
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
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
    let reports = sink::analyze(scope, selector, &ctx.subject.trampolines, |at| {
        ctx.returns.is_some_and(|fr| machine_return(fr, at))
    })?;
    if ctx.subject.aligned() {
        check_alignment(
            scope,
            reports.iter().map(|r| match r.site {
                Site::Inst(b, _) | Site::Term(b) => b,
            }),
        )?;
    }
    let mut line = format!(
        "sink {text}: {} sites; per site, the backward slice of the site and its reported operands / all ops",
        reports.len()
    );
    if reports.is_empty() && !matches!(selector, sink::Selector::Block(_)) {
        let calls = scope
            .function()
            .blocks
            .iter()
            .filter(|block| destination(&block.term).is_some())
            .count();
        if calls != 0 {
            let _ = write!(
                line,
                "\n  0 local sites; {calls} un-inlined calls — inspect callees for transitive effects (or pass --inline-depth N on --real)"
            );
        }
    }
    if selector == sink::Selector::Trap {
        line.push_str(
            "\n  sites are explicit trap and trap_exit operations; floating-point exception traps are not enumerated",
        );
    }
    let control = solve::assessment(ctx.subject);
    let mut outcome = Outcome::Holds;
    let mut rows = Vec::with_capacity(reports.len());
    let mut failure = None;
    let mut reached = Vec::new();
    let mut universal = false;
    for report in reports {
        obs.sites.push(report.site);
        let site = match report.site {
            Site::Inst(block, index) => format!("bb{}[{index}]", block.0),
            Site::Term(block) => format!("bb{} terminator", block.0),
        };
        let size = report.slice_ops.map_or_else(
            || format!("slice size unavailable / {} ops", report.total_ops),
            |count| format!("{count} / {} ops", report.total_ops),
        );
        let _ = write!(line, "\n  {site} {} ({size}): ", report.kind);
        let mut facts = json!({});
        let mut witness = None;
        let mut shown = String::new();
        let (status, property, evidence) = match report.result {
            sink::Verdict::Reachable { witness: w, operands } => {
                let _ = write!(line, "REACHABLE; witness {}", witness_entry(&w, ctx.subject.arch()));
                witness = Some(witness_json(&w));
                obs.reachability = SiteReachability::Witnessed;
                if operands.is_empty() {
                    reached.push(w.clone());
                    (
                        SiteReachability::Witnessed,
                        Property::Reachable,
                        Evidence::Replayed(Property::Reachable, vec![w]),
                    )
                } else {
                    universal = true;
                    let mut incomplete = None;
                    for (label, values) in operands {
                        let (value, record) = match values {
                            sink::Values::Constants(values) => {
                                let values = values.iter().map(hex).collect::<Vec<_>>();
                                (format!("{{{}}}", values.join(", ")), json!({"constants":values}))
                            }
                            sink::Values::Unsigned { min, max } => (
                                format!("unsigned [{} .. {}]", hex(&min), hex(&max)),
                                json!({"unsigned":[hex(&min),hex(&max)]}),
                            ),
                            sink::Values::Unknown(why) => {
                                incomplete = Some(why.clone());
                                (format!("UNKNOWN ({why})"), json!({"unknown":why.to_string()}))
                            }
                        };
                        let _ = write!(shown, "\n    {label}: {value}");
                        facts["operands"][label.as_ref()] = record;
                    }
                    let evidence = if let Some(why) = incomplete {
                        failure = Some(why.clone());
                        Evidence::Incomplete(Failure::Solver(why))
                    } else {
                        Evidence::Universal(Property::SinkOperands)
                    };
                    (SiteReachability::Witnessed, Property::SinkOperands, evidence)
                }
            }
            sink::Verdict::Unreachable => {
                universal = true;
                (
                    SiteReachability::Unreachable,
                    Property::Unreachable,
                    Evidence::Universal(Property::Unreachable),
                )
            }
            sink::Verdict::Unknown(why) => {
                failure = Some(why.clone());
                let _ = write!(line, "UNKNOWN ({why})");
                (
                    SiteReachability::Undetermined,
                    Property::SinkInventory,
                    Evidence::Incomplete(Failure::Solver(why)),
                )
            }
        };
        let statement = BoundStatement::bind(
            ctx.subject,
            format!("sink {text}: {}", report.kind),
            vec![report.site],
            property,
            ctx.limits.ranges,
        );
        let decision = decide(statement, "local_site_analysis", facts, evidence, &control)?;
        let reach = ReachabilityResult::new(
            status,
            ctx.limits.require_reachable,
            decision
                .issue()
                .map(|i| i.to_string())
                .filter(|_| status != SiteReachability::Witnessed),
            &control,
        );
        let mut row = record(&decision, &reach, ctx.subject.machine().is_some());
        row["site"] = site.into();
        row["kind"] = report.kind.as_ref().into();
        row["site_reachability"] = reach.status().as_str().into();
        if let Some(w) = witness {
            row["reachability_witness"] = w;
        }
        if let Some(requirement) = reach.requirement() {
            row["reachability_requirement"] = requirement.into();
        }
        if let Some(why) = reach.reason() {
            row["reachability_reason"] = why.into();
        }
        rows.push(row);
        let local = match &decision {
            Decision::Unknown(c) => {
                if status == SiteReachability::Unreachable {
                    let _ = write!(line, "UNKNOWN ({}); unreachable only in the lifted CFG", c.reason());
                }
                Outcome::Unknown
            }
            Decision::Machine(_) | Decision::Conditional(_) | Decision::Lifted(_) | Decision::Witnessed(_) if property == Property::Unreachable => {
                line.push_str("UNREACHABLE (proved)");
                Outcome::Refuted
            }
            Decision::Machine(_) | Decision::Conditional(_) | Decision::Lifted(_) | Decision::Witnessed(_) => Outcome::Holds,
        };
        line += &solve::reach_text(&reach, false);
        if property == Property::SinkOperands
            && let Decision::Unknown(c) = &decision
        {
            let _ = write!(line, "\n    operand bounds UNKNOWN ({}); lifted CFG only:", c.reason());
        }
        line += &shown;
        outcome = outcome.max(reach.apply(local));
    }
    let evidence = if rows.is_empty() {
        Evidence::Universal(Property::SinkAbsence)
    } else if let Some(why) = failure {
        Evidence::Incomplete(Failure::Solver(why))
    } else if universal {
        Evidence::Universal(Property::SinkInventory)
    } else {
        Evidence::Replayed(Property::Reachable, reached)
    };
    obs.labels = (
        match outcome {
            Outcome::Holds => "reported",
            Outcome::Refuted => "includes_unreachable",
            Outcome::Unknown => "incomplete",
        },
        "local_site_analysis",
    );
    obs.data.as_mut().expect("site data")["sites"] = rows.into();
    Ok((line, outcome, evidence))
}
