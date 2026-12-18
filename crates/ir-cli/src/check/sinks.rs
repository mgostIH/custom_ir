use super::solve::append_reachability;
use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn report_sinks(
    out: &mut impl Write,
    scope: &Scope<'_, '_>,
    (selector, text): (sink::Selector, &str),
    trampolines: &BTreeMap<BlockId, (RegId, String)>,
    arch: Option<&dyn Lifter>,
    returns: Option<&Frame>,
    (aligned, required): (bool, bool),
    open: Option<&str>,
    mut records: Option<&mut Vec<Value>>,
) -> Result<Outcome, String> {
    let w = |e: std::io::Error| e.to_string();
    // A strict machine return needs no private-stack assumption. Saved-link
    // returns must satisfy the frame contract selected for this same function.
    let reports = sink::analyze(scope, selector, trampolines, |at| {
        returns.is_some_and(|fr| fr.machine_returns.contains_key(&at))
    })?;
    if aligned {
        check_alignment(
            scope,
            reports.iter().map(|r| match r.site {
                Site::Inst(b, _) | Site::Term(b) => b,
            }),
        )?;
    }
    writeln!(
        out,
        "sink {text}: {} sites; per site, the backward slice of the site and its reported operands / all ops",
        reports.len()
    )
    .map_err(w)?;
    if reports.is_empty()
        && matches!(selector, sink::Selector::Trap | sink::Selector::Device | sink::Selector::Indirect)
    {
        let calls = scope.function().blocks.iter().filter(|block| destination(&block.term).is_some()).count();
        if calls != 0 {
            writeln!(out, "  0 local sites; {calls} un-inlined calls — use --inline-depth or inspect callees for transitive effects").map_err(w)?;
        }
    }
    if selector == sink::Selector::Trap {
        writeln!(
            out,
            "  sites are explicit trap and trap_exit operations; floating-point exception traps are not enumerated"
        )
        .map_err(w)?;
    }
    let mut outcome = Outcome::Holds;
    for report in reports {
        let (result, row) = write_site(out, arch, report, required, open, records.is_some())?;
        if let (Some(rows), Some(row)) = (records.as_deref_mut(), row) {
            rows.push(row);
        }
        outcome = outcome.max(result);
    }
    Ok(outcome)
}

fn write_site(
    out: &mut impl Write,
    arch: Option<&dyn Lifter>,
    report: sink::Report,
    required: bool,
    open: Option<&str>,
    json: bool,
) -> Result<(Outcome, Option<Value>), String> {
    let w = |e: std::io::Error| e.to_string();
    let mut outcome = Outcome::Holds;
    let site = match report.site {
        Site::Inst(block, index) => format!("bb{}[{index}]", block.0),
        Site::Term(block) => format!("bb{} terminator", block.0),
    };
    let size = report.slice_ops.map_or_else(
        || format!("slice size unavailable / {} ops", report.total_ops),
        |count| format!("{count} / {} ops", report.total_ops),
    );
    write!(out, "  {site} {} ({size}): ", report.kind).map_err(w)?;
    let mut row = json.then(|| json!({"site":site, "kind":report.kind}));
    let scoped = open.filter(|_| match &report.result {
        sink::Verdict::Unreachable => true,
        sink::Verdict::Reachable { operands, .. } => !operands.is_empty(),
        sink::Verdict::Unknown(_) => false,
    });
    if let Some(reason) = scoped {
        outcome = Outcome::Unknown;
        if let Some(d) = &mut row {
            d["proof_scope"] = "lifted_cfg_only".into();
            d["reason"] = reason.into();
        }
    }
    let reachability = match &report.result {
        sink::Verdict::Reachable { witness, .. } => {
            if let Some(d) = &mut row {
                d["reachability_witness"] = witness_json(witness);
            }
            SiteReachability::Witnessed
        }
        sink::Verdict::Unreachable if scoped.is_some() => SiteReachability::Undetermined,
        sink::Verdict::Unreachable => SiteReachability::Unreachable,
        sink::Verdict::Unknown(_) => SiteReachability::Undetermined,
    };
    let mut suffix = String::new();
    let reason = if let sink::Verdict::Unknown(why) = &report.result { Some(why) } else { None };
    append_reachability(&mut suffix, &mut outcome, reachability, required, reason, row.as_mut());
    match report.result {
        sink::Verdict::Reachable { witness, operands } => {
            writeln!(out, "REACHABLE; witness {}{suffix}", witness_entry(&witness, arch)).map_err(w)?;
            if let Some(reason) = scoped {
                writeln!(out, "    operand bounds UNKNOWN ({reason}); lifted CFG only:").map_err(w)?;
            }
            for (label, values) in operands {
                let values = match values {
                    sink::Values::Constants(values) => {
                        format!("{{{}}}", values.iter().map(hex).collect::<Vec<_>>().join(", "))
                    }
                    sink::Values::Unsigned { min, max } => format!("unsigned [{} .. {}]", hex(&min), hex(&max)),
                    sink::Values::Unknown(why) => {
                        outcome = Outcome::Unknown;
                        format!("UNKNOWN ({why})")
                    }
                };
                writeln!(out, "    {label}: {values}").map_err(w)?;
            }
        }
        sink::Verdict::Unreachable => {
            if let Some(reason) = scoped {
                writeln!(out, "UNKNOWN ({reason}); unreachable only in the lifted CFG{suffix}").map_err(w)?;
            } else {
                writeln!(out, "UNREACHABLE (proved){suffix}").map_err(w)?;
                outcome = outcome.max(Outcome::Refuted);
            }
        }
        sink::Verdict::Unknown(why) => {
            writeln!(out, "UNKNOWN ({why}){suffix}").map_err(w)?;
            outcome = Outcome::Unknown;
        }
    }
    Ok((outcome, row))
}
