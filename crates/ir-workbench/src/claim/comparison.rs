use super::*;
use ir_sat::{
    compare::{self, Contract, Verdict},
    equiv::RamLimits,
    receipt::{Program, RamPlan},
    spec::{
        Contract as SpecContract, ExactLimits, SiteAxiomPlan,
        axioms::{AxiomVerdict, compare_with_axioms},
    },
};

/// Derived before rendering. Detached JSON is never an input to comparison.
pub struct PropertySummary {
    outcome: Outcome,
    reach: SiteReachability,
    bounds: Option<(AbsVal, bool)>,
}
impl CheckResult {
    pub fn summary(&self) -> PropertySummary {
        PropertySummary {
            outcome: self.outcome(),
            reach: self.reachability().status(),
            bounds: self.bounds,
        }
    }
}
fn unknown(kind: &str, reason: &str) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":kind,"reason":reason}})
}
pub fn compare_properties(kind: CheckKind, l: Option<&PropertySummary>, r: Option<&PropertySummary>) -> Value {
    let status = |side: &PropertySummary| match side.outcome {
        Outcome::Holds => Some(true),
        Outcome::Refuted => Some(false),
        Outcome::Unknown => None,
    };
    let (Some(a), Some(b)) = (l, r) else {
        return unknown("property", "at least one independent check was inconclusive");
    };
    match (status(a), status(b)) {
        (Some(_), Some(_))
            if !matches!(kind, CheckKind::Reach)
                && (a.reach != SiteReachability::Witnessed || b.reach != SiteReachability::Witnessed) =>
        {
            unknown("reachability", "both observation sites require concrete witnesses")
        }
        (Some(true), Some(true))
            if matches!(kind, CheckKind::Bounds) && a.bounds.map(|x| x.0) != b.bounds.map(|x| x.0) =>
        {
            if [a, b].iter().all(|row| row.bounds.is_some_and(|(_, exact)| exact)) {
                json!({"verdict":"DifferentBounds"})
            } else {
                json!({"verdict":"DifferentOuterBounds","note":"Unequal outer enclosures do not establish different reachable ranges."})
            }
        }
        (Some(true), Some(true)) => json!({"verdict":"Agreement"}),
        (Some(false), Some(false)) => json!({"verdict":"BothFailed"}),
        (Some(false), Some(true)) => json!({"verdict":"LeftFailed"}),
        (Some(true), Some(false)) => json!({"verdict":"RightFailed"}),
        _ => unknown("property", "at least one independent check was inconclusive"),
    }
}

/// RAM originals are relifted and preflighted as a unit. The RAM comparator
/// additionally checks SP and return-token recovery along feasible paths.
pub struct Originals(pub(super) RamPlan);
impl Originals {
    pub fn plan(&self) -> &RamPlan {
        &self.0
    }
}
#[derive(Clone, Copy)]
pub enum ComparisonBody<'a, 'i> {
    Ir(&'a Function),
    Machine(&'a MachineSubject<'i>),
    Originals(&'a Originals),
}
impl<'a> ComparisonBody<'a, '_> {
    fn calls(self) -> Option<&'a RamPlan> {
        if let Self::Originals(plan) = self {
            Some(&plan.0)
        } else {
            None
        }
    }
    pub fn function(self) -> &'a Function {
        match self {
            Self::Ir(f) => f,
            Self::Machine(s) => s.prepared.function(),
            Self::Originals(plan) => plan.0.original(),
        }
    }
}

pub fn compare<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<Verdict, String> {
    c.calls = [left.calls(), right.calls()];
    let verdict = compare::compare(left.function(), right.function(), c, limits);
    // A concrete divergence survives open control; absence of divergence does not.
    if matches!(verdict, Verdict::Divergent(_)) {
        return Ok(verdict);
    }
    for side in [SideCheck::new(left, c), SideCheck::new(right, c)]
        .into_iter()
        .flatten()
    {
        let SideCheck { control, stmt } = side;
        if matches!(verdict, Verdict::Equivalent(_)) {
            let decision = decide(
                stmt,
                "paired_projection",
                json!({}),
                Evidence::Universal(Property::Equivalent),
                &control,
            )?;
            if let Decision::Machine(_) = decision {
                continue;
            }
        }
        if let Some(issue) = control.issue() {
            return Ok(Verdict::Unknown {
                kind: "open_cfg",
                reason: issue.to_string(),
            });
        }
    }
    Ok(verdict)
}

struct SideCheck<'a> {
    control: ControlAssessment<'a>,
    stmt: BoundStatement,
}
impl<'a> SideCheck<'a> {
    fn new(side: ComparisonBody<'a, '_>, c: &Contract) -> Option<Self> {
        let ComparisonBody::Machine(s) = side else { return None };
        let stmt = BoundStatement::bind(
            Subject::Machine(s),
            format!("paired {:?} {:?}", c.observe, c.registers),
            vec![],
            Property::Equivalent,
            &[],
        );
        Some(Self {
            control: assess_control(s),
            stmt,
        })
    }
}

pub fn compare_axioms(
    l_prog: &Program,
    r_prog: &Program,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
    all_descs: Vec<Value>,
) -> Result<Value, String> {
    match compare_with_axioms(
        l_prog.original().function(),
        r_prog.original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            let premise_ids: Vec<String> = premises
                .iter()
                .map(|p| super::format::digest_hex(p.key().bytes()))
                .collect();
            Ok(json!({
                "verdict": "Equivalent",
                "trust": "Conditional", "status":"conditional", "scope":"machine",
                "premises": "Conditional",
                "premise_ids": premise_ids,
                "axioms": all_descs,
                "certificate": format!("{certificate:?}"),
            }))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(json!({
            "verdict": "Divergent", "status":"witnessed", "scope":"original_body_replay",
            "witness_provenance": "ReplayedOriginalBodies",
            "failure_kind": "ReplayedCounterexample",
            "binary_outputs": format!("{:?}", cex.binary_outputs),
            "spec_outputs": format!("{:?}", cex.spec_outputs),
            "axioms": all_descs,
        })),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok(json!({
            "verdict": "Unknown", "status":"unknown", "scope":"machine",
            "witness_provenance": "Abstract",
            "failure_kind": "AbstractCountermodel",
            "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
            "assignments": assignments.into_iter().map(|(k, v)| (k, json!(format!("{:#x}", v.low_u64())))).collect::<serde_json::Map<_, _>>(),
            "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
            "axioms": all_descs,
        })),
    }
}
