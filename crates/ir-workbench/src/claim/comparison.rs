use super::*;
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::{RamExit, RamLimits},
    receipt::{Axiom, Program, RamPlan},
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
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum CompareVerdict {
    Equivalent,
    Agreement,
    Divergent,
    DifferentBounds,
    DifferentOuterBounds,
    BothFailed,
    LeftFailed,
    RightFailed,
    Unknown,
}

impl CompareVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equivalent => "Equivalent",
            Self::Agreement => "Agreement",
            Self::Divergent => "Divergent",
            Self::DifferentBounds => "DifferentBounds",
            Self::DifferentOuterBounds => "DifferentOuterBounds",
            Self::BothFailed => "BothFailed",
            Self::LeftFailed => "LeftFailed",
            Self::RightFailed => "RightFailed",
            Self::Unknown => "Unknown",
        }
    }

    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Equivalent | Self::Agreement => 0,
            Self::Unknown => 2,
            Self::Divergent
            | Self::DifferentBounds
            | Self::DifferentOuterBounds
            | Self::BothFailed
            | Self::LeftFailed
            | Self::RightFailed => 1,
        }
    }
}

/// Typed comparison result carrying its verdict separately from rendered JSON.
pub struct Comparison {
    pub verdict: CompareVerdict,
    pub report: Value,
}

impl Comparison {
    pub fn new(verdict: CompareVerdict, report: Value) -> Self {
        Self { verdict, report }
    }
}

fn unknown_comparison(kind: &str, reason: &str) -> Comparison {
    Comparison::new(CompareVerdict::Unknown, unknown(kind, reason))
}

fn unknown(kind: &str, reason: &str) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":kind,"reason":reason}})
}
pub fn compare_properties(kind: CheckKind, l: Option<&PropertySummary>, r: Option<&PropertySummary>) -> Comparison {
    let status = |side: &PropertySummary| match side.outcome {
        Outcome::Holds => Some(true),
        Outcome::Refuted => Some(false),
        Outcome::Unknown => None,
    };
    let (Some(a), Some(b)) = (l, r) else {
        return unknown_comparison("property", "at least one independent check was inconclusive");
    };
    match (status(a), status(b)) {
        (Some(_), Some(_))
            if !matches!(kind, CheckKind::Reach)
                && (a.reach != SiteReachability::Witnessed || b.reach != SiteReachability::Witnessed) =>
        {
            unknown_comparison("reachability", "both observation sites require concrete witnesses")
        }
        (Some(true), Some(true))
            if matches!(kind, CheckKind::Bounds) && a.bounds.map(|x| x.0) != b.bounds.map(|x| x.0) =>
        {
            if [a, b].iter().all(|row| row.bounds.is_some_and(|(_, exact)| exact)) {
                Comparison::new(CompareVerdict::DifferentBounds, json!({"verdict":"DifferentBounds"}))
            } else {
                Comparison::new(
                    CompareVerdict::DifferentOuterBounds,
                    json!({"verdict":"DifferentOuterBounds","note":"Unequal outer enclosures do not establish different reachable ranges."}),
                )
            }
        }
        (Some(true), Some(true)) => Comparison::new(CompareVerdict::Agreement, json!({"verdict":"Agreement"})),
        (Some(false), Some(false)) => Comparison::new(CompareVerdict::BothFailed, json!({"verdict":"BothFailed"})),
        (Some(false), Some(true)) => Comparison::new(CompareVerdict::LeftFailed, json!({"verdict":"LeftFailed"})),
        (Some(true), Some(false)) => Comparison::new(CompareVerdict::RightFailed, json!({"verdict":"RightFailed"})),
        _ => unknown_comparison("property", "at least one independent check was inconclusive"),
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

    /// Runtime diagnostics follow the same machine-control checks as `compare`.
    /// They are not evidence and never affect the claim decision.
    pub fn compare_with_stats(
        self, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
    ) -> Result<(Verdict, compare::CompareStats), String> {
        compare_measured(self, right, c, limits)
    }
}

pub fn compare<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<Verdict, String> {
    compare_measured(left, right, c, limits).map(|(verdict, _)| verdict)
}

fn compare_measured<'a>(
    left: ComparisonBody<'a, '_>, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
) -> Result<(Verdict, compare::CompareStats), String> {
    let calls = [left.calls(), right.calls()];
    let specialized = |body: ComparisonBody<'_, '_>| matches!(body, ComparisonBody::Machine(s) if s.canonical_inputs);
    // Both sides constrain one domain. A specialized peer could exclude
    // an exception encoded in the bound original even on canonical inputs.
    if (!c.canonical_48 || calls.iter().any(Option::is_some)) && (specialized(left) || specialized(right)) {
        let reason = if c.canonical_48 {
            "comparison with bound originals requires retained address guards on both sides"
        } else {
            "exception-inclusive comparison requires retained address guards"
        };
        return Ok((Verdict::Unknown { kind: "contract", reason: reason.into() }, compare::CompareStats::default()));
    }
    c.calls = calls;
    c.assume_default_mxcsr = matches!(left, ComparisonBody::Machine(s) if s.mxcsr)
        || matches!(right, ComparisonBody::Machine(s) if s.mxcsr);
    let (verdict, mut stats) = compare::compare_with_stats(left.function(), right.function(), c, limits);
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
                    let decision = decide(stmt, "paired_projection", json!({}),
                        Evidence::Universal(Property::Equivalent), &control)?;
                    if matches!(decision, Decision::Machine(_))
                        || matches!(&decision, Decision::Conditional(cond) if cond.premises().all(|p| matches!(p, Premise::DefaultMxcsr)))
                    {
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
            if matches!(run.exit, RamExit::Fault | RamExit::Trap(_)) {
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
    let blocked = match blocker(0, left)? {
        Some(reason) => Some(reason),
        None => blocker(1, right)?,
    };
    if let Some(reason) = blocked {
        stats.projection_telemetry.discard_decisions();
        return Ok((Verdict::Unknown { kind: "open_cfg", reason }, stats));
    }
    Ok((verdict, stats))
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
        let program = receipts::x86_program(elf, &raw, entry, false, 4096).map_err(|why| why.to_string())?;
        Ok(Self { image, raw, program })
    }
    pub fn program(&self) -> &Program { &self.program }
    fn relift(&self, entry: Address) -> Result<Program, String> {
        let ImageBytes::Elf(elf) = self.image.bytes() else { return Err("expected ELF image".into()) };
        receipts::x86_program(elf, &self.raw, entry, false, 4096).map_err(|why| why.to_string())
    }
}

fn authenticate_plan(
    root: &Program,
    plan: &SiteAxiomPlan,
    mut relift: impl FnMut(Address) -> Result<Program, String>,
) -> Result<(), String> {
    let mut children = BTreeMap::new();
    for (&entry, supplied) in &plan.callee_bodies {
        let program = relift(entry)?;
        if entry != program.entry() || supplied.as_ref() != program.original().function() {
            return Err(format!("replay callee {entry:?} differs from admitted image"));
        }
        children.insert(entry, program);
    }
    let program = |owner| match owner {
        None => Ok(root),
        Some(entry) => children.get(&entry).ok_or("missing admitted callee owner"),
    };
    for (&(owner, block), &(resume, boundary)) in &plan.call_resumes {
        let caller = program(owner)?;
        if caller.boundary() != Some(boundary)
            || caller.machine_body().and_then(|b| b.calls.get(&block)).is_none_or(|call| call.resume() != resume)
        {
            return Err("replay return evidence differs from admitted call".into());
        }
    }
    for (&(owner, block), site) in &plan.sites {
        plan.check_machine_site(program(owner)?, owner, block)?;
        if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
            for (target, supplied) in targets {
                if plan.callee_bodies.get(target) != Some(supplied) {
                    return Err(format!("dispatch target {target:?} differs from authenticated replay body"));
                }
            }
        }
    }
    Ok(())
}

fn describe_plan(plan: &SiteAxiomPlan, side: &str, out: &mut Vec<Value>) -> Result<(), String> {
    let coord = |a: Address| json!({"context": a.context.0, "addr": format!("{:#x}", a.pc)});
    for (&(owner, _), site) in &plan.sites {
        let premise = site.premise();
        let (id, mut desc) = match &plan.premises[&premise] {
            Axiom::Pure(p) => (p.id, json!({"kind":"pure",
                "args":p.arguments.iter().map(|w| w.bits()).collect::<Vec<_>>(),
                "results":p.results.iter().map(|w| w.bits()).collect::<Vec<_>>()})),
            Axiom::Entropy(e) => (e.id, json!({"kind":"entropy", "width":e.width.bits(),
                "coupling":e.coupling,"status":e.status})),
            Axiom::ConditionalDispatch(d) => (d.id, json!({"kind":"conditional_dispatch",
                "targets":d.targets.iter().copied().map(coord).collect::<Vec<_>>()})),
            Axiom::External(_) => return Err("unsupported external call".into()),
        };
        desc["symbol_id"] = json!(super::format::digest_hex(id.key().bytes()));
        desc["premise_id"] = json!(super::format::digest_hex(premise.key().bytes()));
        desc["side"] = json!(side);
        desc["owner"] = json!(owner.map(coord));
        desc["site"] = coord(site.site());
        out.push(desc);
    }
    Ok(())
}

pub fn compare_axioms(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<Comparison, String> {
    let mut bound = std::collections::BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan) in [("left", left, contract.site_axioms.as_deref()), ("right", right, r_plan.as_deref())] {
        let Some(plan) = plan else { continue };
        authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        describe_plan(plan, side, &mut all_descs)?;
        bound.extend(plan.sites.values().map(|site| site.premise()));
    }
    if bound.is_empty() {
        return Ok(unknown_comparison("premises", "conditional comparison requires a bound call premise"));
    }
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            if bound != premises {
                return Ok(unknown_comparison("premises", "proof premises differ from bound calls"));
            }
            let premise_ids: Vec<String> = premises
                .iter()
                .map(|p| super::format::digest_hex(p.key().bytes()))
                .collect();
            Ok(Comparison::new(
                CompareVerdict::Equivalent,
                json!({
                    "verdict": "Equivalent",
                    "trust": "Conditional", "status":"conditional", "scope":"machine",
                    "premises": "Conditional",
                    "premise_ids": premise_ids,
                    "axioms": all_descs,
                    "certificate": format!("{certificate:?}"),
                }),
            ))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(Comparison::new(
            CompareVerdict::Divergent,
            json!({
                "verdict": "Divergent", "status":"witnessed", "scope":"original_body_replay",
                "witness_provenance": "ReplayedOriginalBodies",
                "failure_kind": "ReplayedCounterexample",
                "binary_outputs": format!("{:?}", cex.binary_outputs),
                "spec_outputs": format!("{:?}", cex.spec_outputs),
                "axioms": all_descs,
            }),
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok(Comparison::new(
            CompareVerdict::Unknown,
            json!({
                "verdict": "Unknown", "status":"unknown", "scope":"machine",
                "witness_provenance": "Abstract",
                "failure_kind": "AbstractCountermodel",
                "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
                "assignments": assignments.into_iter().map(|(k, v)| {
                    let text = match v.as_biguint() {
                        Some(u) => format!("0x{u:x}"),
                        None => format!("{:#x}", v.low_u64()),
                    };
                    (k, json!(text))
                }).collect::<serde_json::Map<_, _>>(),
                "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
                "axioms": all_descs,
            }),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_sat::{receipt::{MachineKind, PremiseId, PureSymbol, SymbolId}, spec::SiteAxiom};

    #[test]
    fn replay_checks_each_body_owner_resume_and_abi() -> Result<(), String> {
        let at = |pc| Address { context: ContextId(0), pc };
        let abi = &arch_common::abi::SYSV;
        let lift = |entry: Address| Program::linked(
            MachineKind::X86SysVElf64, abi, &ir_image::elf::analysis_lifter(false),
            entry.pc, &[0xe8, 0xfb, 0x0f, 0, 0, 0xc3], entry, &[entry, at(entry.pc + 5)],
        );
        let root = lift(at(0x1000))?;
        let child = lift(at(0x2000))?;
        let ax = Axiom::Pure(PureSymbol { id: SymbolId::new(1, 2), arguments: Box::new([]),
            results: Box::new([ir_core::ast::Width::B64]) });
        let premise = PremiseId::declaration(&ax);
        let mut plan = SiteAxiomPlan::default();
        plan.premises.insert(premise, ax);
        plan.callee_bodies.insert(child.entry(), Arc::new(child.original().function().clone()));
        for (owner, program) in [(None, &root), (Some(child.entry()), &child)] {
            let (&block, call) = program.machine_body().expect("machine").calls.first_key_value().expect("call");
            plan.call_resumes.insert((owner, block), (call.resume(), program.boundary().expect("boundary")));
            plan.sites.insert((owner, block), SiteAxiom::Pure {
                premise, site: call.source(), arg_regs: Box::new([]), result_regs: Box::new([abi.results[0]]),
                preserved: abi.callee_saved.into(), stack_pointer: Some(abi.stack_pointer),
                stack_adjust: i64::from(abi.call_return_stack_adjust),
            });
        }
        let check = |plan: &SiteAxiomPlan| authenticate_plan(&root, plan, lift);
        check(&plan)?;
        let mut forged = plan.clone();
        forged.callee_bodies.insert(child.entry(), Arc::new(root.original().function().clone()));
        assert!(check(&forged).is_err());
        let key = *plan.sites.last_key_value().expect("nested").0;
        let mut forged = plan.clone();
        forged.call_resumes.get_mut(&key).expect("resume").0.pc += 1;
        assert!(check(&forged).is_err());
        forged.call_resumes.remove(&key);
        assert!(check(&forged).is_err());
        for mutation in 0..4 {
            let mut forged = plan.clone();
            let SiteAxiom::Pure { site, result_regs, preserved, stack_adjust, .. } =
                forged.sites.get_mut(&key).expect("site") else { unreachable!() };
            match mutation {
                0 => site.pc += 1,
                1 => result_regs[0] = abi.stack_pointer,
                2 => *preserved = Box::new([]),
                _ => *stack_adjust = 0,
            }
            assert!(check(&forged).is_err());
        }
        Ok(())
    }
}
