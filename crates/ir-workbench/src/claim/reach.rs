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
