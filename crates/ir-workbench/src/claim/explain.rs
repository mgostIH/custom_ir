use super::*;
use ir_analysis::Pc;
use ir_sat::{
    prune,
    symabs::{ProjectionOrigin, Unreachability},
};
fn pc(source: &Provenance, at: BlockId) -> Option<Pc> {
    source
        .get(&Site::Term(at))
        .and_then(|bundle| bundle.last())
        .map(|inst| inst.address.into())
}

fn facts(facts: AbsVal) -> Value {
    json!({"width":facts.width().bits(), "unsigned":facts.unsigned(), "signed":facts.signed(), "known_bits_zero_one":facts.known_bits()})
}

fn first_pc(source: &Provenance, at: BlockId) -> Option<String> {
    source
        .range(Site::Inst(at, 0)..=Site::Inst(at, usize::MAX))
        .find_map(|(_, bundle)| bundle.first())
        .or_else(|| source.get(&Site::Term(at)).and_then(|bundle| bundle.first()))
        .map(|inst| format!("{:#x}", inst.address.pc))
}

fn reachability(
    subject: &MachineSubject<'_>,
    scope: &Scope<'_, '_>,
    at: BlockId,
    limits: QueryLimits<'_>,
) -> Result<Value, String> {
    let report = check::reach_site_report(scope, Site::Term(at))?;
    let item = match report.verdict {
        Verdict::Witnessed(w) => {
            return Ok(json!({"status":"witnessed","proof_class":"replayed_witness","witness":witness_json(&w)}));
        }
        Verdict::Unknown(why) => {
            return Ok(json!({"status":"undetermined","reason":why.to_string(),"proof_class":"inconclusive"}));
        }
        Verdict::Proved => {
            if report.loop_proof.is_some() {
                "inductive_proof"
            } else {
                "bounded_proof"
            }
        }
    };
    let statement = BoundStatement::bind(
        Subject::Machine(subject),
        format!("reach bb{}", at.0),
        vec![Site::Term(at)],
        Property::Unreachable,
        limits.ranges,
    );
    let decision = decide(
        statement,
        item,
        json!({}),
        Evidence::Universal(Property::Unreachable),
        &assess_control(subject),
    )?;
    Ok(match decision.issue() {
        Some(issue) => {
            json!({"status":"undetermined","reason":issue.to_string(),"proof_class":"inconclusive_open_cfg"})
        }
        None => json!({"status":"unreachable","proof_class":item}),
    })
}

pub struct BoundsExplanation {
    pub row: Value,
    pub tactics: Option<(&'static str, Vec<TacticStep>)>,
}

pub fn explain_bounds(
    subject: &MachineSubject<'_>,
    at: BlockId,
    selector: &str,
    limits: QueryLimits<'_>,
) -> Result<BoundsExplanation, String> {
    if !selector.trim().starts_with('%') {
        subject.require_registers(false)?;
    }
    let arch = subject.arch();
    let trace = check::Synthesis::default();
    let scope = limits.scope(subject)?;
    let scope = if limits.synthesize {
        scope.with_synthesis(&trace)
    } else {
        scope
    };
    if subject.aligned {
        check_alignment_at(&scope, [Site::Term(at)])?;
    }
    let (operand, shown) = resolve_operand(None, Some(arch), scope.function(), at, selector)?;
    let report = symabs::tighten(&scope, at, &operand)?;
    let origin = match report.projection_origin {
        ProjectionOrigin::None => "none",
        ProjectionOrigin::BoundedPath if report.projection_exact => "exact_bounded_path",
        ProjectionOrigin::BoundedPath => "inexact_bounded_path",
        ProjectionOrigin::CutpointInduction => "cutpoint_induction",
    };
    let unreachable_proof = match (report.projection_origin, report.unreachability) {
        (_, Some(Unreachability::ValueAnalysis)) => Some("value_analysis_unreachable"),
        (ProjectionOrigin::CutpointInduction, Some(_)) => Some("cutpoint_induction_unreachable"),
        (_, Some(Unreachability::StructuralContradiction)) => Some("bounded_path_structural_contradiction"),
        (_, Some(Unreachability::Unsat)) => Some("bounded_path_unsat"),
        (_, None) => None,
    };

    let method = unreachable_proof.unwrap_or_else(|| {
        if report.projection_origin == ProjectionOrigin::CutpointInduction {
            "cutpoint_induction"
        } else if report.unsat_refinement {
            "bounded_path_unsat"
        } else if report.structural_refinement {
            "bounded_path_structural_refinement"
        } else {
            "value_analysis_interval"
        }
    });
    let property = if report.status == Status::Unreachable {
        Property::Unreachable
    } else {
        Property::Bounds
    };
    let stmt = BoundStatement::bind(
        Subject::Machine(subject),
        format!("bounds bb{}:{selector}", at.0),
        vec![Site::Term(at)],
        property,
        limits.ranges,
    );
    let control = assess_control(subject);
    let status = bounds::completion(&report);
    let evidence = if matches!(status, Status::NotProjected | Status::Partial) {
        Evidence::Incomplete(
            report
                .stopped
                .clone()
                .map(Failure::Solver)
                .unwrap_or_else(|| Failure::Unsupported("not projected".into())),
        )
    } else {
        Evidence::Universal(property)
    };
    let mut projection = json!({
        "outer":report.outer.map(facts),"projection_exact":report.projection_exact,
        "projection_origin":origin,
        "structural_refinement":report.structural_refinement,"unsat_refinement":report.unsat_refinement,
        "unreachability_evidence":report.unreachability.map(|cause| match cause {
            Unreachability::ValueAnalysis => "value_analysis", Unreachability::StructuralContradiction => "structural_contradiction",
            Unreachability::Unsat => "unsat",
        }),
    });
    let incomplete = matches!(evidence, Evidence::Incomplete(_));
    let proof_facts = if incomplete { Value::Null } else { projection.take() };
    let decision = decide(stmt, method, proof_facts, evidence, &control)?;
    let reach = if let Some(proof) = unreachable_proof {
        let reach = ReachabilityResult::new(SiteReachability::Unreachable, false, None, &control);
        let mut row = reach.record();
        row["proof_class"] = if decision.issue().is_some() {
            "inconclusive_open_cfg"
        } else {
            proof
        }
        .into();
        row
    } else if report.witnesses.is_empty() {
        reachability(subject, &scope, at, limits)?
    } else {
        json!({"status":"witnessed","proof_class":"replayed_witness"})
    };
    let (label, proof) = match &decision {
        Decision::Unknown(_) if decision.issue().is_some() => ("open_cfg", "inconclusive_open_cfg"),
        Decision::Unknown(_) if status == Status::Partial => ("partial", "inconclusive"),
        Decision::Unknown(_) => ("not_projected", "inconclusive"),
        Decision::Machine(_) | Decision::Conditional(_) | Decision::Lifted(_) | Decision::Witnessed(_) => (
            match report.status {
                Status::Complete if report.projection_exact => "complete_bounds",
                Status::Complete | Status::OuterOnly | Status::Partial => "sound_outer_bounds",
                Status::Unreachable => "unreachable",
                Status::NotProjected => "not_projected",
            },
            method,
        ),
    };
    let mut row = record_with_reach(&decision,reach.clone(),true);
    if incomplete {
        row["incomplete"] = json!({"scope":"lifted_cfg","facts":projection});
    }
    let metadata = json!({"block":at.0,"pc":pc(&subject.provenance,at),"value":shown,"decision":label,"proof_class":proof,
        "site_reachability":reach,"witnessed_values":report.witnesses,"solver_calls":report.calls,
        "stopped":report.stopped.map(|why| why.to_string())});

    let Value::Object(metadata) = metadata else { unreachable!("bounds metadata") };
    row.as_object_mut().expect("record").extend(metadata);
    let tactics = if limits.synthesize {
        let scoped_out = incomplete || !matches!(control, ControlAssessment::Closed(_));
        let steps = tactic_steps(&trace, scoped_out);
        let scope = if scoped_out { "lifted_cfg" } else { "machine" };
        row["tactics"] = json!(steps);
        row["tactics_scope"] = json!(scope);
        Some((scope, steps))
    } else {
        None
    };
    Ok(BoundsExplanation { row, tactics })
}

pub fn explain_pruning(
    subject: &MachineSubject<'_>,
    at: Option<BlockId>,
    limits: QueryLimits<'_>,
) -> Result<Vec<Value>, String> {
    let scope = limits.scope(subject)?;
    let abi = subject.image.abi();
    if subject.aligned {
        check_alignment_at(
            &scope,
            at.into_iter()
                .chain(
                    (0..scope.function().blocks.len())
                        .filter(|_| at.is_none())
                        .map(|n| BlockId(n as u32)),
                )
                .map(Site::Term),
        )?;
    }
    let scope = &scope;
    let control = assess_control(subject);
    if control.issue().is_some() {
        return Ok(match at {
            Some(at) => vec![json!({"block":at.0,"pc":pc(&subject.provenance,at),
                "decision":"no_pruning_proof","proof_class":"inconclusive_open_cfg",
                "site_reachability":reachability(subject,scope,at,limits)?})],
            None => Vec::new(),
        });
    }
    let mut decisions = Vec::new();
    if subject.calls.is_some() {
        for (i, b) in scope.function().blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            if at.is_none_or(|a| a == id)
                && matches!(b.term, Term::BranchIf { .. })
                && let Some(live) = prune::constant_branch(scope, id)?
            {
                decisions.push((id, live));
            }
        }
    } else {
        let context = subject.entry.map(|at| at.context);
        let plan = if let Some(at) = at {
            prune::plan_branch(scope, &subject.provenance, abi, context, at)?
        } else {
            prune::plan(scope, &subject.provenance, abi, prune::Budget::default().sites, context)?
        };
        decisions.extend(plan.branch_decisions());
    }
    let mut rows = Vec::new();
    for (block, live_yes) in decisions {
        let Term::BranchIf { yes, no, .. } = &scope.function().blocks[block.0 as usize].term else {
            unreachable!("pruning emits branches only");
        };
        let rejected = if live_yes { no.block } else { yes.block };
        let stmt = BoundStatement::bind(
            Subject::Machine(subject),
            format!("prune bb{}", block.0),
            vec![Site::Term(block)],
            Property::ExcludedBranch,
            limits.ranges,
        );
        let decision = decide(
            stmt,
            "exact_projection_unsat_alternative",
            json!({"surviving_condition":live_yes}),
            Evidence::Universal(Property::ExcludedBranch),
            &control,
        )?;
        rows.push(json!({"status":decision.status(),"scope":"machine","block":block.0,"pc":pc(&subject.provenance,block),"decision":"pruned_edge",
            "surviving_condition":live_yes,"rejected_target":rejected.0,"rejected_target_pc":first_pc(&subject.provenance,rejected),
            "proof_class":"exact_projection_unsat_alternative","site_reachability":reachability(subject,scope,block,limits)?}));
    }
    if rows.is_empty()
        && let Some(at) = at
    {
        rows.push(json!({"block":at.0,"pc":pc(&subject.provenance,at),"decision":"no_pruning_proof", "proof_class":"inconclusive",
            "site_reachability":reachability(subject,scope,at,limits)?}));
    }
    Ok(rows)
}
