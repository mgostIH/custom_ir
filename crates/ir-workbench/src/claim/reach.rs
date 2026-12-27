use super::*;

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    at_text: &str,
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
    let options = &ctx.limits;
    let subject = ctx.subject;
    let aligned = ctx.subject.aligned();
    let facts = scope.facts();
    let (at, site) = if at_text.starts_with("0x") {
        let abi = ctx.subject.abi().ok_or("standalone IR has no machine PC provenance")?;
        let selector = guest_site(abi, at_text)?;
        let pc = selector.code().address().pc;
        let (at, site) = pc_site(&subject.provenance, facts, selector)?;
        if aligned {
            check_alignment_at(scope, [site])?;
        }
        if let Some(d) = &mut obs.data {
            d["pc"] = json!(format!("{pc:#x}"));
        }
        (at, site)
    } else if at_text == "return" {
        let literal = ctx.subject.names.as_ref().and_then(|n| n.blocks.get("return")).copied();
        let exits = match return_blocks(scope, ctx.returns, !ctx.subject.inlined.is_empty(), None) {
            Ok(exits) => exits,
            Err(
                cfg::ReturnSelectionError::NoExplicitReturn
                | cfg::ReturnSelectionError::IndirectExit,
            ) if literal.is_some() => {
                return_blocks(scope, ctx.returns, !ctx.subject.inlined.is_empty(), literal)
                    .map_err(|e| e.to_string())?
            }
            Err(e) => return Err(e.to_string()),
        };
        if aligned {
            check_alignment(scope, exits.iter().copied())?;
        }
        if exits.len() > 1 {
            return run_any_return(ctx, scope, &exits, obs);
        }
        (exits[0], Site::Term(exits[0]))
    } else {
        let at = ctx.block(scope, at_text)?;
        (at, Site::Term(at))
    };
    let report = check::reach_site_with_options(
        scope,
        site,
        CheckOptions {
            require_reachable: options.require_reachable,
        },
    )?;
    obs.reachability = report.site_reachability;
    obs.sites.push(site);
    let (text, result, evidence) = match (report.verdict, report.loop_proof) {
        // Reachability may be decided by abstract facts alone; don't call it SMT UNSAT.
        (Verdict::Witnessed(witness), _) => {
            obs.labels = ("reachable", "witness");
            if let Some(d) = &mut obs.data {
                d["witness"] = witness_json(&witness);
                d["replayed"] = true.into();
            }
            (
                format!("REACHABLE; witness {}", ctx.entry(&witness)),
                Outcome::Holds,
                Evidence::Replayed(Property::Reachable, vec![witness.into_candidate()]),
            )
        }
        (Verdict::Proved, Some(proof)) => {
            obs.labels = ("unreachable", "inductive_proof");
            obs.facts["invariants"] = json!(proof.invariants);
            (
                format!(
                    "UNREACHABLE (Houdini; {} solver calls); {}",
                    proof.calls,
                    proof.invariants.join("; ")
                ),
                Outcome::Refuted,
                Evidence::Universal(Property::Unreachable),
            )
        }
        (Verdict::Proved, None) => {
            obs.labels = ("unreachable", "bounded_proof");
            (
                "UNREACHABLE (proved)".to_owned(),
                Outcome::Refuted,
                Evidence::Universal(Property::Unreachable),
            )
        }
        (Verdict::Unknown(why), _) => {
            let text = format!("UNKNOWN ({why})");
            obs.reachability_unknown = Some(why.clone());
            (text, Outcome::Unknown, Evidence::Incomplete(Failure::Solver(why)))
        }
    };
    Ok((format!("reach {}: {text}", shown_block(at, at_text)), result, evidence))
}

fn run_any_return(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    exits: &[BlockId],
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
    let options = &ctx.limits;
    let mut first_unknown = None;
    let mut all_invariants = Vec::new();
    let mut total_calls = 0usize;
    let mut any_loop = false;
    for &at in exits {
        let site = Site::Term(at);
        let report = check::reach_site_with_options(
            scope,
            site,
            CheckOptions {
                require_reachable: options.require_reachable,
            },
        )?;
        obs.sites.push(site);
        match (report.verdict, report.loop_proof) {
            (Verdict::Witnessed(witness), _) => {
                obs.reachability = report.site_reachability;
                obs.labels = ("reachable", "witness");
                if let Some(d) = &mut obs.data {
                    d["witness"] = witness_json(&witness);
                    d["replayed"] = true.into();
                    d["return_block"] = json!(format!("bb{}", at.0));
                }
                let text = format!("REACHABLE (via bb{}); witness {}", at.0, ctx.entry(&witness));
                return Ok((
                    format!("reach return (any of {}): {text}", exits.len()),
                    Outcome::Holds,
                    Evidence::Replayed(Property::Reachable, vec![witness.into_candidate()]),
                ));
            }
            (Verdict::Unknown(why), _) => {
                if first_unknown.is_none() {
                    obs.reachability = report.site_reachability;
                    first_unknown = Some((at, why));
                }
            }
            (Verdict::Proved, Some(proof)) => {
                any_loop = true;
                total_calls += proof.calls;
                all_invariants.extend(proof.invariants);
            }
            (Verdict::Proved, None) => {}
        }
    }
    if let Some((at, why)) = first_unknown {
        let text = format!("UNKNOWN ({why}) at bb{}", at.0);
        obs.reachability_unknown = Some(why.clone());
        return Ok((
            format!("reach return (any of {}): {text}", exits.len()),
            Outcome::Unknown,
            Evidence::Incomplete(Failure::Solver(why)),
        ));
    }
    let blocks: Vec<_> = exits.iter().map(|b| format!("bb{}", b.0)).collect();
    obs.reachability = SiteReachability::Unreachable;
    if any_loop {
        obs.labels = ("unreachable", "inductive_proof");
        obs.facts["invariants"] = json!(all_invariants);
        Ok((
            format!(
                "reach return ({}): UNREACHABLE (Houdini; {total_calls} solver calls); {}",
                blocks.join(", "),
                all_invariants.join("; ")
            ),
            Outcome::Refuted,
            Evidence::Universal(Property::Unreachable),
        ))
    } else {
        obs.labels = ("unreachable", "bounded_proof");
        Ok((
            format!("reach return ({}): UNREACHABLE (proved)", blocks.join(", ")),
            Outcome::Refuted,
            Evidence::Universal(Property::Unreachable),
        ))
    }
}
