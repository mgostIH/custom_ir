use super::*;

pub(super) fn run(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    at_text: &str,
    clauses: &[Vec<parse::AssertionAtom<'_>>],
    obs: &mut solve::Observation,
) -> Result<(String, Outcome, Evidence), String> {
    let options = &ctx.limits;
    let at = ctx.block(scope, at_text)?;
    obs.sites.push(Site::Term(at));
    let assertion = resolve_assertion(ctx, scope, at, clauses)?;
    let formula = assertion.formula();
    let shown = &assertion.shown;
    if let Some(d) = &mut obs.data {
        d["predicate"] = json!(shown);
    }
    let report = check::assert_formula_report(
        scope,
        at,
        &formula,
        CheckOptions {
            require_reachable: options.require_reachable,
        },
    )?;
    obs.reachability = report.site_reachability;
    obs.reachability_unknown = report.reachability_unknown;
    if let (Some(d), Some(witness)) = (&mut obs.data, &report.reachability_witness) {
        d["reachability_witness"] = witness_json(witness);
    }
    let (text, result, evidence) = describe_verdict(ctx, &assertion.operands, report.verdict, report.loop_proof, obs);
    Ok((
        format!("assert {}: {shown}: {text}", shown_block(at, at_text)),
        result,
        evidence,
    ))
}

type IndexedAtom<'a> = (usize, Cmp, &'a Operand2<'a>);

struct ResolvedAssertion<'a> {
    operands: Vec<Operand>,
    groups: Vec<Vec<IndexedAtom<'a>>>,
    shown: String,
}

impl ResolvedAssertion<'_> {
    fn formula(&self) -> Vec<Vec<(&Operand, Cmp, Rhs<'_>)>> {
        self.groups
            .iter()
            .map(|g| {
                g.iter()
                    .map(|&(i, cmp, r)| {
                        (
                            &self.operands[i],
                            cmp,
                            match r {
                                Operand2::Value(_) => Rhs::Value(&self.operands[i + 1]),
                                Operand2::Constant(c) => Rhs::Constant(c.clone()),
                            },
                        )
                    })
                    .collect()
            })
            .collect()
    }
}

fn resolve_assertion<'a>(
    ctx: &solve::QueryContext<'_, '_>,
    scope: &Scope<'_, '_>,
    at: BlockId,
    clauses: &'a [Vec<parse::AssertionAtom<'a>>],
) -> Result<ResolvedAssertion<'a>, String> {
    let mut operands = Vec::new();
    let mut groups = Vec::new();
    let mut names = Vec::new();
    for clause in clauses {
        let mut group = Vec::new();
        let mut labels = Vec::new();
        for &(lhs, cmp, ref right) in clause {
            let (value, name) = ctx.operand(scope, at, lhs).map_err(|error| {
                if lhs.ends_with('s')
                    && matches!(cmp, Cmp::Ult | Cmp::Ule | Cmp::Ugt | Cmp::Uge)
                    && error.starts_with("unknown value")
                {
                    format!("{error} (hint: add a space before signed operators like '%v s< 0')")
                } else {
                    error
                }
            })?;
            let index = operands.len();
            operands.push(value);
            let label = match right {
                Operand2::Constant(c) => literal(cmp, c),
                Operand2::Value(other) => {
                    let (v, label) = ctx.operand(scope, at, other)?;
                    operands.push(v);
                    label
                }
            };
            labels.push(format!("{name} {} {label}", cmp.symbol()));
            group.push((index, cmp, right));
        }
        names.push(labels.join(" && "));
        groups.push(group);
    }
    Ok(ResolvedAssertion {
        operands,
        groups,
        shown: names.join(" || "),
    })
}

fn describe_verdict(
    ctx: &solve::QueryContext<'_, '_>,
    operands: &[Operand],
    verdict: Verdict,
    proof: Option<check::LoopProof>,
    obs: &mut solve::Observation,
) -> (String, Outcome, Evidence) {
    match (verdict, proof) {
        (Verdict::Proved, Some(proof)) => {
            obs.labels = ("proved", "inductive_proof");
            {
                let d = &mut obs.facts;
                d["invariants"] = json!(proof.invariants);
                d["strictly_increasing_backedge_lane"] = json!(proof.increasing.map(|v| v.0));
            }
            let rank = proof.increasing.map_or(String::new(), |v| {
                format!("; backedge ranking: %{} strictly increases without wrap", v.0)
            });
            (
                format!(
                    "PROVED (Houdini; {} solver calls{rank}); {}",
                    proof.calls,
                    proof.invariants.join("; ")
                ),
                Outcome::Holds,
                Evidence::Universal(Property::LoopInvariant),
            )
        }
        (Verdict::Proved, None) => {
            obs.labels = ("proved", "bounded_proof");
            (
                "PROVED".to_owned(),
                Outcome::Holds,
                Evidence::Universal(Property::Assertion),
            )
        }
        (Verdict::Witnessed(witness), _) => {
            obs.labels = ("refuted", "counterexample");
            if let Some(d) = &mut obs.data {
                d["witness"] = witness_json(&witness);
                d["replayed"] = true.into();
            }
            let label = |operand: &Operand| match operand {
                Operand::Value(id) => format!("%{}", id.0),
                Operand::Imm(bits) => hex(bits),
            };
            let got: String = operands
                .iter()
                .zip(&witness.values)
                .map(|(operand, v)| format!("{} = {}; ", label(operand), hex(v)))
                .collect();
            (
                format!("COUNTEREXAMPLE {got}{}", ctx.entry(&witness)),
                Outcome::Refuted,
                Evidence::Replayed(Property::Counterexample, vec![witness.into_candidate()]),
            )
        }
        (Verdict::Unknown(why), _) => (
            format!("UNKNOWN ({why})"),
            Outcome::Unknown,
            Evidence::Incomplete(Failure::Solver(why)),
        ),
    }
}
