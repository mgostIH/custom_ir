use super::*;

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_, '_>,
    scope: &Scope<'_, '_>,
    at_text: &str,
    obs: &mut solve::Observation,
    seed: &mut Option<Value>,
) -> Result<(String, Outcome), String> {
    let options = ctx.options;
    let subject = ctx.subject;
    let aligned = options.source.aligned();
    let facts = scope.facts();
    let (at, site) = if at_text.starts_with("0x") {
        let abi = options.source.abi().ok_or("standalone IR has no machine PC provenance")?;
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
    let report =
        check::reach_site_with_options(scope, site, CheckOptions { require_reachable: options.require_reachable })?;
    obs.reachability = report.site_reachability;
    obs.requires_closure = matches!(report.verdict, Verdict::Proved);
    let (text, result) = match (report.verdict, report.loop_proof) {
        // Reachability may be decided by abstract facts alone; don't call it SMT UNSAT.
        (Verdict::Witnessed(witness), _) => {
            obs.decision = ("reachable", "witness");
            if let Some(d) = &mut obs.data {
                d["witness"] = witness_json(&witness);
                d["replayed"] = true.into();
            }
            if let Some(output) = options.seed {
                let payload = reach_seed(options, subject, at_text, &witness)?;
                if let SeedOutput::File(path) = output {
                    publish_seed(path, &payload)?;
                }
                *seed = Some(payload);
            }
            (format!("REACHABLE; witness {}", ctx.entry(&witness)), Outcome::Holds)
        }
        (Verdict::Proved, Some(proof)) => {
            obs.decision = ("unreachable", "inductive_proof");
            if let Some(d) = &mut obs.data {
                d["invariants"] = json!(proof.invariants);
            }
            (
                format!("UNREACHABLE (Houdini; {} solver calls); {}", proof.calls, proof.invariants.join("; ")),
                Outcome::Refuted,
            )
        }
        (Verdict::Proved, None) => {
            obs.decision = ("unreachable", "bounded_proof");
            ("UNREACHABLE (proved)".to_owned(), Outcome::Refuted)
        }
        (Verdict::Unknown(why), _) => {
            let text = format!("UNKNOWN ({why})");
            obs.reachability_unknown = Some(why);
            (text, Outcome::Unknown)
        }
    };
    Ok((format!("reach {}: {text}", shown_block(at, at_text)), result))
}
