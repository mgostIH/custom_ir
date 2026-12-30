use super::*;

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

pub(super) fn unknown_comparison(kind: &str, reason: &str) -> Comparison {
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
pub struct Originals {
    plan: RamPlan,
    mxcsr: bool,
}
impl Originals {
    pub(in crate::claim) fn new(plan: RamPlan, mxcsr: bool) -> Self {
        Self { plan, mxcsr }
    }
    pub fn plan(&self) -> &RamPlan {
        &self.plan
    }
    pub fn assumes_default_mxcsr(&self) -> bool {
        self.mxcsr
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
        if let Self::Originals(orig) = self {
            Some(&orig.plan)
        } else {
            None
        }
    }
    pub(super) fn assumes_default_mxcsr(self) -> Option<bool> {
        match self {
            Self::Ir(_) => None,
            Self::Machine(s) => Some(s.mxcsr),
            Self::Originals(orig) => Some(orig.mxcsr),
        }
    }
    pub fn function(self) -> &'a Function {
        match self {
            Self::Ir(f) => f,
            Self::Machine(s) => s.prepared.function(),
            Self::Originals(orig) => orig.plan.original(),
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

pub(super) fn compare_measured<'a>(
    left: ComparisonBody<'a, '_>, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
) -> Result<(Verdict, compare::CompareStats), String> {
    compare_measured_with_policy(left, right, c, limits, None)
}

pub(super) fn compare_measured_with_policy<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
    snapshot_policy: Option<SnapshotSidePolicy>,
) -> Result<(Verdict, compare::CompareStats), String> {
    let calls = [left.calls(), right.calls()];
    if c.disjoint_io.is_some() {
        let mismatched = |body: ComparisonBody<'_, '_>, side: &compare::Side<'_>| {
            matches!(body, ComparisonBody::Machine(machine)
                if side.table.is_some() || side.image.spans() != machine.image().numeric().spans())
        };
        if mismatched(left, &c.sides[0]) || mismatched(right, &c.sides[1]) {
            return Err("disjoint I/O requires the subject's immutable image".into());
        }
    }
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
    if let (Some(l_mxcsr), Some(r_mxcsr)) = (left.assumes_default_mxcsr(), right.assumes_default_mxcsr())
        && l_mxcsr != r_mxcsr
    {
        return Err("left and right comparison subjects have mismatched default-MXCSR policies".into());
    }
    c.calls = calls;
    c.assume_default_mxcsr = snapshot_policy.map_or_else(
        || left.assumes_default_mxcsr().unwrap_or(false) || right.assumes_default_mxcsr().unwrap_or(false),
        |policy| policy.default_mxcsr,
    );
    let (verdict, mut stats) = compare::compare_with_stats(left.function(), right.function(), c, limits);
    let blocker = |index: usize, side: ComparisonBody<'_, '_>| -> Result<Option<String>, String> {
        let reason = match side {
            ComparisonBody::Ir(_) => return Ok(None),
            ComparisonBody::Originals(orig) => {
                let Err(why) = orig.plan.check_control() else { return Ok(None) };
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
