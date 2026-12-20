use super::*;

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    at_text: &str,
    value_text: &str,
    input_text: &str,
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
    let options = &ctx.limits;
    let names = ctx.subject.names.as_ref();
    let arch = ctx.subject.arch();
    let function = scope.function();
    let at = ctx.block(scope, at_text)?;
    obs.sites.push(Site::Term(at));
    let (output, shown) = ctx.operand(scope, at, value_text)?;
    let input = dependence_input(names, ctx.subject, function, input_text)?;
    let input_reg = if let dep::Input::Register(reg, _) = input {
        Some(reg)
    } else {
        None
    };
    let width = if let dep::Input::Register(reg, _) = input {
        arch.and_then(|isa| isa.register(reg)).map(|r| r.width)
    } else {
        None
    };
    let verdict = dep::analyze_with_register_width(scope, at, &output, input, width)?;
    let (status, result, evidence) = match verdict {
        dep::Verdict::UnreadRegister => {
            obs.reachability = SiteReachability::Witnessed;
            obs.labels = ("independent", "unread_input");
            let input_label = input_reg.map_or(Cow::Borrowed(input_text), |reg| register_name(arch, reg));
            (
                format!("INDEPENDENT (input register {input_label} is unread)"),
                Outcome::Holds,
                Evidence::Universal(Property::UnreadRegister),
            )
        }
        dep::Verdict::Independent => {
            obs.labels = ("independent", "bounded_proof");
            complete_reachability(
                scope,
                at,
                options.require_reachable,
                &mut obs.reachability,
                &mut obs.reachability_unknown,
                obs.data.as_mut(),
            )?;
            (
                "INDEPENDENT (proved: neither value nor execution dependence)".to_owned(),
                Outcome::Holds,
                Evidence::Universal(Property::Independent),
            )
        }
        dep::Verdict::Unreachable => {
            obs.reachability = SiteReachability::Unreachable;
            obs.labels = ("unreachable", "bounded_proof");
            (
                format!(
                    "UNREACHABLE (proved: no execution reaches bb{}, so no pair of runs observes the value)",
                    at.0
                ),
                Outcome::Refuted,
                Evidence::Universal(Property::Unreachable),
            )
        }
        dep::Verdict::ValueDependent { first, second } => {
            obs.reachability = SiteReachability::Witnessed;
            obs.labels = ("dependent", "counterexample");
            if let Some(d) = &mut obs.data {
                d["dependence_kind"] = "value".into();
                d["witnesses"] = json!([witness_json(&first), witness_json(&second)]);
                d["replayed"] = true.into();
            }
            let show = |w: &Witness| {
                let values = w.values.iter().map(hex).collect::<Vec<_>>().join(", ");
                format!("output [{values}]; {}", ctx.entry(w))
            };
            (
                format!(
                    "VALUE DEPENDENT\n  witness 1: {}\n  witness 2: {}",
                    show(&first),
                    show(&second)
                ),
                Outcome::Refuted,
                Evidence::Replayed(
                    Property::Dependent,
                    vec![first.into_candidate(), second.into_candidate()],
                ),
            )
        }
        dep::Verdict::ExecutionDependent { reaches, exits } => {
            obs.reachability = SiteReachability::Witnessed;
            obs.labels = ("dependent", "counterexample");
            if let Some(d) = &mut obs.data {
                d["dependence_kind"] = "execution".into();
                d["witnesses"] = json!([witness_json(&reaches), witness_json(&exits)]);
                d["witness_execution"] = json!(["reaches_site", "returns_without_site"]);
                d["replayed"] = true.into();
            }
            (
                format!(
                    "EXECUTION DEPENDENT\n  reaches site: {}\n  returns without site: {}",
                    ctx.entry(&reaches),
                    ctx.entry(&exits)
                ),
                Outcome::Refuted,
                Evidence::Replayed(
                    Property::Dependent,
                    vec![reaches.into_candidate(), exits.into_candidate()],
                ),
            )
        }
        dep::Verdict::Unknown(why) => {
            let text = format!("UNKNOWN ({why})");
            // A local obs.reachability query omits unresolved transfers that
            // the dependence query must consider as possible reentries.
            obs.reachability_unknown = Some(why.clone());
            (text, Outcome::Unknown, Evidence::Incomplete(Failure::Solver(why)))
        }
    };
    Ok((
        format!("depends-on {}:{shown}:{input_text}: {status}", shown_block(at, at_text)),
        result,
        evidence,
    ))
}
