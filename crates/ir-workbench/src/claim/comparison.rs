use super::*;
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::{RamExit, RamLimits},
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
    let blocker = |index: usize, side: ComparisonBody<'_, '_>| -> Result<Option<String>, String> {
        let reason = match side {
            ComparisonBody::Ir(_) => return Ok(None),
            ComparisonBody::Originals(plan) => {
                let Err(why) = plan.0.check_control() else { return Ok(None) };
                why.to_string()
            }
            ComparisonBody::Machine(s) => {
                let control = assess_control(s);
                if matches!(verdict, Verdict::Equivalent(_)) {
                    let stmt = BoundStatement::bind(
                        Subject::Machine(s), format!("paired {:?} {:?}", c.observe, c.registers),
                        vec![], Property::Equivalent, &[],
                    );
                    if matches!(decide(stmt, "paired_projection", json!({}),
                        Evidence::Universal(Property::Equivalent), &control)?, Decision::Machine(_)) {
                        return Ok(None);
                    }
                } else if control.issue().is_none() {
                    return Ok(None);
                }
                control.issue().map_or_else(|| "conditional control".into(), |issue| issue.to_string())
            }
        };
        if let Verdict::Divergent(w) = &verdict {
            let runs = [&w.replay.left, &w.replay.right];
            let (run, other) = (runs[index], runs[1 - index]);
            // An unmatched event is evidence only on the side that actually
            // produced it. The shorter trace must have a certified end.
            if c.observe != Observe::Return && run.events.iter().enumerate().any(|(i, event)| {
                other.events.get(i) != Some(event) || run.host_state.get(&i) != other.host_state.get(&i)
            }) {
                return Ok(None);
            }
            if run.exit == RamExit::Fault {
                return Ok(None);
            }
            if let ComparisonBody::Machine(s) = side
                && let Some(Site::Term(block)) = w.replay.exit_sites[index]
                && s.return_frame().is_ok_and(|f| machine_return(f, block))
            {
                return Ok(None);
            }
        }
        Ok(Some(reason))
    };
    if let Some(reason) = blocker(0, left)? {
        return Ok(Verdict::Unknown { kind: "open_cfg", reason });
    }
    if let Some(reason) = blocker(1, right)? {
        return Ok(Verdict::Unknown { kind: "open_cfg", reason });
    }
    Ok(verdict)
}

/// Only a fresh lift from an admitted ELF can carry machine scope. Supplied
/// IR may use the SAT comparator directly, never this machine proof boundary.
/// ```compile_fail
/// use ir_workbench::claim::AxiomSubject;
/// fn forge(p: ir_sat::receipt::Program) -> AxiomSubject { p.into() }
/// ```
pub struct AxiomSubject {
    image: AdmittedImage,
    raw: Vec<u8>,
    program: Program,
}
impl AxiomSubject {
    pub fn elf(image: AdmittedImage, raw: Vec<u8>, entry: Address) -> Result<Self, String> {
        let ImageBytes::Elf(elf) = image.bytes() else { return Err("expected ELF image".into()) };
        if ir_image::hex_digest(arch_common::image_sha1(&raw)) != image.digest() {
            return Err("axiom image bytes differ from admitted image".into());
        }
        let program = receipts::x86_program(elf, &raw, entry, 4096).map_err(|why| why.to_string())?;
        Ok(Self { image, raw, program })
    }
    pub fn program(&self) -> &Program { &self.program }
    fn relift(&self, entry: Address) -> Result<Program, String> {
        let ImageBytes::Elf(elf) = self.image.bytes() else { return Err("expected ELF image".into()) };
        receipts::x86_program(elf, &self.raw, entry, 4096).map_err(|why| why.to_string())
    }
}

pub fn compare_axioms(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
    all_descs: Vec<Value>,
) -> Result<Value, String> {
    let mut bound = std::collections::BTreeSet::new();
    for (subject, plan) in [(left, contract.site_axioms.as_deref()), (right, r_plan.as_deref())] {
        let Some(plan) = plan else { continue };
        let body = subject.program().machine_body().expect("admitted ELF");
        for (&(owner, block), site) in &plan.sites {
            if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
                for (target, supplied) in targets.iter() {
                    let relifted = subject.relift(*target)?;
                    if supplied.as_ref() != relifted.original().function() {
                        return Err(format!("conditional dispatch target {target:?} does not match admitted image"));
                    }
                }
            }
            if owner.is_some() { continue; }
            if body.calls.get(&block).is_none_or(|call| call.source() != site.site())
                || !plan.premises.contains_key(&site.premise())
            {
                return Err("axiom does not bind an admitted call".into());
            }
            bound.insert(site.premise());
        }
    }
    if bound.is_empty() {
        return Ok(unknown("premises", "conditional comparison requires a bound call premise"));
    }
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            if !bound.is_subset(&premises) {
                return Ok(unknown("premises", "proof omitted a bound call premise"));
            }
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
