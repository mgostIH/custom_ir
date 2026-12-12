//! Opt-in L3 presentation of image-bound machine summaries. This never changes the
//! discovery artifact or upgrades empirical differential evidence to a theorem.
mod guards;
mod inline;
mod inputs;
mod liveness;
mod tidy;
pub(crate) mod state;
pub use inputs::CalleeInputs;
pub use state::{analyze, StatefulCall, StatefulDisposition};

use std::{collections::{BTreeMap, BTreeSet, HashSet, VecDeque}, fmt};

use arch_common::Abi;
use ir_core::{ast::*, provenance::{Address, Provenance, Site}, verify::verify};

use crate::{extract::destination, project::{
    BoundSummaries, BoundSummary, SummaryContract, SummaryStack, ValuePrecondition, Verification,
}};

pub const ABI_REGISTER_PROJECTION_CONTRACT: &str = "normal memory (no fault register snapshots); normal returns expose ABI result and preserved registers, not the full register bank; live continuation register uses and opaque observations are preserved";
pub const ABI_PRIVATE_PROJECTION_CONTRACT: &str = "normal memory; ABI result and preserved registers are observable, not other registers after return; uncovered calls and their external events only consume declared ABI arguments, link, SP and preserved inputs (no undeclared scratch/flags); projected callee stack bytes below a word-aligned call SP are mapped nonfaulting plain RAM, do not alias any nonprivate observation, and are not observed by bus tracing, callbacks, interrupts or after return";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Projection {
    /// ABI return observation, with no stack-effect forgiveness. Uncovered calls are opaque.
    NoPrivateStack,
    /// Also project ABI-unobservable writes, assuming ABI-only inputs at uncovered
    /// direct calls and ordinary unobserved callee stack.
    AbiPrivate,
}

impl Projection {
    pub const fn contract(self) -> &'static str {
        match self {
            Self::NoPrivateStack => ABI_REGISTER_PROJECTION_CONTRACT,
            Self::AbiPrivate => ABI_PRIVATE_PROJECTION_CONTRACT,
        }
    }
}

impl fmt::Display for Projection {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Self::NoPrivateStack => "ABI registers, no private stack",
            Self::AbiPrivate => "ABI-private projection",
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ApplicationMode {
    /// Bound to an exact proof receipt (SAT/DRAT, sat-smt UNSAT, exhaustive or
    /// inductive). This crate does not replay the proof.
    Exact,
    /// Bound to differential evidence only; not an all-input proof.
    Empirical,
}

impl From<&Verification> for ApplicationMode {
    fn from(verification: &Verification) -> Self {
        if verification.is_exact() { Self::Exact } else { Self::Empirical }
    }
}

impl fmt::Display for ApplicationMode {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Self::Exact => "exact proof receipt (not independently rechecked)",
            Self::Empirical => "empirical Cranelift differential receipt (not a proof)",
        })
    }
}

#[derive(Debug)]
pub struct Application {
    pub callee: Address,
    /// Site in the input prepared artifact, not in the rewritten CFG.
    pub site: Site,
    pub pc: Option<Address>,
    pub mode: ApplicationMode,
    pub projection: Projection,
    /// True if the false edge still executes the original machine call.
    pub guarded: bool,
    pub contract: SummaryContract,
    pub reason: String,
}

#[derive(Debug)]
pub struct RetainedCall {
    pub callee: Option<Address>,
    pub site: Site,
    pub pc: Option<Address>,
    pub reason: String,
    pub continuation: Option<ContinuationObservation>,
}

/// Observations that survive in the continuation after a proposed projection.
#[derive(Debug)]
pub struct ContinuationObservation {
    pub block: BlockId,
    pub registers: Vec<RegId>,
    pub host_observations: Vec<&'static str>,
}

#[derive(Debug)]
pub struct Substitution {
    pub provenance: Provenance,
    pub applied: Vec<Application>,
    pub retained: Vec<RetainedCall>,
}

struct Plan<'a> {
    callee: Address,
    summary: &'a BoundSummary,
    unresolved: Vec<&'a ValuePrecondition>,
    reason: String,
}

type CallPlans<'a> = (Vec<Option<Plan<'a>>>, BTreeMap<BlockId, RetainedCall>, Vec<Option<&'a BoundSummary>>);

/// Rebind a verified scalar spec at each eligible call under ABI result observation,
/// without discarding private-stack effects. Use `substitute_with_projection` to
/// explicitly opt into the additional private-callee-frame contract.
pub fn substitute(f: &mut Function, source: &Provenance, abi: &Abi<'_>, summaries: &BoundSummaries) -> Result<Substitution, String> {
    substitute_with_projection(f, source, abi, summaries, Projection::NoPrivateStack)
}

/// Build the independent projected artifact. On an error the input function is unchanged.
pub fn substitute_with_projection(
    f: &mut Function, source: &Provenance, abi: &Abi<'_>, summaries: &BoundSummaries, projection: Projection,
) -> Result<Substitution, String> {
    substitute_with_inputs(f, source, abi, summaries, projection, &CalleeInputs::default())
}

/// As [`substitute_with_projection`], with optional argument-use evidence from
/// independently discovered support bodies in the same machine image.
pub fn substitute_with_inputs(
    f: &mut Function, source: &Provenance, abi: &Abi<'_>, summaries: &BoundSummaries,
    projection: Projection, inputs: &CalleeInputs,
) -> Result<Substitution, String> {
    substitute_observing_writes(f, source, abi, summaries, projection, inputs, false)
}

/// Run the same eligibility and continuation-liveness checks as L3 without
/// constructing or cleaning up a projected function. Sites refer to the input.
pub fn explain_calls(
    f: &Function, source: &Provenance, abi: &Abi<'_>, summaries: &BoundSummaries,
    projection: Projection, inputs: &CalleeInputs,
) -> Result<(Vec<Application>, Vec<RetainedCall>), String> {
    let (plans, retained, _) = plan_calls(f, source, abi, summaries, projection, inputs)?;
    let eligible = plans.into_iter().enumerate().filter_map(|(n, plan)| {
        let plan = plan?;
        let site = Site::Term(BlockId(n as u32));
        Some(Application {
            callee: plan.callee, site, pc: call_pc(source, site),
            mode: ApplicationMode::from(&plan.summary.record.verification), projection,
            guarded: !plan.unresolved.is_empty(), contract: plan.summary.record.contract.clone(),
            reason: plan.reason,
        })
    }).collect();
    Ok((eligible, retained.into_values().collect()))
}

fn call_pc(source: &Provenance, site: Site) -> Option<Address> {
    source.get(&site).and_then(|b| b.first()).map(|i| i.address)
}

fn plan_calls<'a>(
    f: &Function, source: &Provenance, abi: &Abi<'_>, summaries: &'a BoundSummaries,
    projection: Projection, inputs: &CalleeInputs,
) -> Result<CallPlans<'a>, String> {
    verify(f)?;
    let mut plans: Vec<Option<Plan<'_>>> = (0..f.blocks.len()).map(|_| None).collect();
    let mut retained = BTreeMap::new();
    let mut register_widths: BTreeMap<_, _> = f.blocks.iter().flat_map(|b| &b.insts)
        .filter_map(|inst| register_width(&inst.op)).collect();
    let mut validated = BTreeMap::new();
    let mut guard_analysis = None;
    let mut guard_error = None;
    let pc = |site| call_pc(source, site);
    for (n, block) in f.blocks.iter().enumerate() {
        if !matches!(block.term, Term::Call { .. }) { continue; }
        let id = BlockId(n as u32);
        let site = Site::Term(id);
        let callee = destination(&block.term);
        let result = (|| {
            let callee = callee.ok_or("call target or execution context is not direct")?;
            let summary = summaries.get(&callee).ok_or("no bound summary for this target and execution context")?;
            validated.entry(callee).or_insert_with(|| validate(summary, abi, projection)).as_ref().map_err(Clone::clone)?;
            if summary.record.stack_return_adjust().is_some() && crate::frame::is_tail_call(f, &block.term) {
                return Err("stack-return receipt requires a call with a machine continuation".into());
            }
            let contract = &summary.record.contract;
            for binding in contract.parameters.iter().chain(&contract.results) {
                if register_widths.get(&RegId(binding.register)).is_some_and(|w: &Width| w.bits() != binding.width) {
                    return Err(format!("register r{} has a different width in the caller", binding.register));
                }
            }
            let mut unresolved = Vec::new();
            let mut evidence = Vec::new();
            if !contract.preconditions.is_empty() {
                if guard_analysis.is_none() && guard_error.is_none() {
                    match guards::GuardAnalysis::new(f, abi) {
                        Ok(analysis) => guard_analysis = Some(analysis),
                        Err(error) => guard_error = Some(error),
                    }
                }
                for guard in &contract.preconditions {
                    let status = guard_analysis.as_ref().map_or(Ok(guards::Status::Unknown), |a| a.status(id, guard))?;
                    let description = guards::describe(guard);
                    match status {
                        guards::Status::Impossible => return Err(format!("{description}: {}", guards::message(status))),
                        guards::Status::Unknown => unresolved.push(guard),
                        guards::Status::Holds => {}
                    }
                    evidence.push(format!("{description}: {}", guards::message(status)));
                }
                if let Some(error) = &guard_error { evidence.push(format!("static guard analysis unavailable ({error})")); }
            }
            let reason = if evidence.is_empty() { "typed summary has no value precondition".into() } else { evidence.join("; ") };
            for binding in contract.parameters.iter().chain(&contract.results) {
                register_widths.insert(RegId(binding.register), Width::new(binding.width).ok_or("invalid receipt register width")?);
            }
            Ok(Plan { callee, summary, unresolved, reason })
        })();
        match result {
            Ok(plan) => plans[n] = Some(plan),
            Err(reason) => { retained.insert(id, RetainedCall { callee, site, pc: pc(site), reason, continuation: None }); }
        }
    }
    drop(guard_analysis);
    let calls = liveness::Calls { abi, summaries, inputs };
    let covered: Vec<_> = plans.iter().map(|plan| plan.as_ref()
        .filter(|p| p.unresolved.is_empty()).map(|p| p.summary)).collect();
    if plans.iter().any(Option::is_some) {
        for (n, continuation) in liveness::reject(f, projection, &calls, &covered, &mut plans)? {
            let id = BlockId(n as u32);
            let site = Site::Term(id);
            let reason = if continuation.registers.is_empty() {
                format!("continuation can expose the unmodeled register bank at an opaque event or transfer ({})",
                    continuation.host_observations.join(", "))
            } else {
                let names: Vec<_> = continuation.registers.iter().map(|reg| format!("r{}", reg.0)).collect();
                format!("continuation may observe unmodeled register outputs: {}", names.join(", "))
            };
            retained.insert(id, RetainedCall { callee: destination(&f.blocks[n].term), site, pc: pc(site), reason,
                continuation: Some(continuation) });
        }
    }
    Ok((plans, retained, covered))
}

pub(crate) fn substitute_observing_writes(
    f: &mut Function, source: &Provenance, abi: &Abi<'_>, summaries: &BoundSummaries,
    projection: Projection, inputs: &CalleeInputs, preserve_writes: bool,
) -> Result<Substitution, String> {
    let (plans, mut retained, covered) = plan_calls(f, source, abi, summaries, projection, inputs)?;
    let pc = |site| call_pc(source, site);
    let calls = liveness::Calls { abi, summaries, inputs };
    let mut provenance = source.clone();
    let mut applied = Vec::new();
    let trim_writes = projection == Projection::AbiPrivate && !preserve_writes;
    if plans.iter().any(Option::is_some) || trim_writes {
        let mut view = f.clone();
        let mut fallbacks = Vec::new();
        if plans.iter().any(Option::is_some) {
            let mut fresh = Fresh::new(&view);
            for (n, plan) in plans.into_iter().enumerate().filter_map(|(n, plan)| Some((n, plan?))) {
                let site = Site::Term(BlockId(n as u32));
                let fallback = inline::materialize(&mut view, &mut provenance, BlockId(n as u32), &mut fresh, &plan, abi, inputs)?;
                let record = &plan.summary.record;
                let mode = ApplicationMode::from(&record.verification);
                let reason = match record.stack_return_adjust() {
                    Some(adjust) => format!("{}; normal stack return pops {adjust} bytes from the intact call slot", plan.reason),
                    None => plan.reason,
                };
                if let Some(fallback) = fallback { fallbacks.push((applied.len(), fallback)); }
                applied.push(Application {
                    callee: plan.callee, site, pc: pc(site), mode, projection, guarded: false,
                    contract: record.contract.clone(), reason,
                });
            }
        }
        let mut origins = if applied.is_empty() {
            (0..view.blocks.len()).map(|n| BlockId(n as u32)).collect()
        } else {
            let no_readonly = ir_passes::ReadOnlyImage::new(&[])?;
            let canonicalize = if preserve_writes { ir_passes::canonicalize_observing_registers_with_sources }
                else { ir_passes::canonicalize_with_sources };
            let cleaned = canonicalize(&mut view, &provenance, &no_readonly)?;
            provenance = cleaned.provenance;
            cleaned.terminators
        };
        if trim_writes {
            let mut cleaned = false;
            loop {
                let trimmed = liveness::trim_writes(&mut view, &mut provenance, &calls, &origins, &covered)?;
                if cleaned && !trimmed { break; }
                // Cleanup can fold a branch or discard a block that demanded a write.
                tidy::clean(&mut view, &mut provenance, &mut origins)?;
                cleaned = true;
            }
        }
        let calls: HashSet<_> = origins.into_iter().zip(&view.blocks).filter_map(|(origin, b)| {
            matches!(b.term, Term::Call { .. }).then_some(origin)
        }).collect();
        retained.retain(|site, _| calls.contains(site));
        for (i, fallback) in fallbacks {
            let record = &mut applied[i];
            if calls.contains(&fallback) {
                record.guarded = true;
                record.reason.push_str("; guard failure executes the original call");
                let Site::Term(original) = record.site else { unreachable!("application is a call terminator"); };
                retained.insert(original, RetainedCall {
                    callee: Some(record.callee), site: record.site, pc: record.pc,
                    reason: "original call remains on guard failure".into(),
                    continuation: None,
                });
            } else {
                record.reason.push_str("; regenerated SSA eliminated the fallback");
            }
        }
        *f = view;
    }
    Ok(Substitution { provenance, applied, retained: retained.into_values().collect() })
}

fn register_width(op: &Op) -> Option<(RegId, Width)> {
    if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = *op { Some((reg, width)) } else { None }
}

/// Whether L3 substitutes `summary` at direct calls under the ABI-private projection
/// (`Err` names why calls to it are kept): the receipt-level conditions, before any
/// call-site guard or continuation-liveness check.
pub fn substitutable(summary: &BoundSummary, abi: &Abi<'_>) -> Result<(), String> {
    validate(summary, abi, Projection::AbiPrivate)
}

fn validate(summary: &BoundSummary, abi: &Abi<'_>, projection: Projection) -> Result<(), String> {
    let record = &summary.record;
    let c = &record.contract;
    if record.guarded_return.is_some() {
        return Err("guarded postcondition is not an executable result model".into());
    }
    record.check_call_return(abi)?;
    if let SummaryStack::AbiPrivate { below_sp } = c.stack
        && projection != Projection::AbiPrivate
    {
        return Err(format!("callee needs the ABI-private stack projection ({below_sp} bytes below call SP)"));
    }
    validate_scalar_projection(summary)?;
    let s = summary.scalar_spec()?;
    let bindings_match = |widths: &mut dyn Iterator<Item = Width>, b: &[crate::project::RegisterBinding], allowed: &dyn Fn(RegId) -> bool| {
        b.iter().map(|p| p.width).eq(widths.map(Width::bits))
            && b.iter().all(|p| allowed(RegId(p.register)))
            && b.iter().map(|p| p.register).collect::<BTreeSet<_>>().len() == b.len()
    };
    // A result is an ABI result or argument register (see `VerifiedSummary::validate_abi`).
    let result = |reg: RegId| abi.results.contains(&reg) || abi.args.contains(&reg);
    if !bindings_match(&mut s.params.iter().map(|p| p.width), &c.parameters, &|reg| abi.args.contains(&reg))
        || !bindings_match(&mut s.returns.iter().copied(), &c.results, &result)
    {
        return Err("spec and typed ABI register bindings disagree".into());
    }
    let stack_return = record.stack_return_adjust().is_some();
    if abi.callee_saved.iter().any(|r| (!stack_return || *r != abi.stack_pointer) && !c.preserved.contains(&r.0))
        || (!stack_return && !c.preserved.contains(&abi.stack_pointer.0))
    {
        let omitted: BTreeSet<_> = abi.callee_saved.iter().copied().chain([abi.stack_pointer])
            .filter(|r| (!stack_return || *r != abi.stack_pointer) && !c.preserved.contains(&r.0))
            .map(|r| r.0).collect();
        return Err(format!("receipt does not preserve all ABI callee-saved registers or model required SP behavior: missing register IDs {omitted:?}"));
    }
    if c.preconditions.iter().any(|g| !c.parameters.iter().any(|p| p.register == g.register && p.width == g.width)) {
        return Err("guard does not bind a typed spec parameter".into());
    }
    Ok(())
}

/// Check the total scalar computation and the effects it projects away.
/// A consumer that preserves physical registers must check those separately.
pub(crate) fn validate_scalar_projection(summary: &BoundSummary) -> Result<(), String> {
    summary.require_stack_return_replay()?;
    let footprint = &summary.record.footprint;
    summary.bus_admits()?;
    if !footprint.memory_reads.is_empty() && !summary.immutable_reads {
        return Err("summary absolute reads lack exact immutable image coverage; keep executable call for L2".into());
    }
    if !footprint.memory_writes.is_empty() || !footprint.relative_reads.is_empty() || !footprint.relative_writes.is_empty()
        || footprint.unknown_memory_read || footprint.unknown_memory_write || footprint.may_trap
    {
        let causes = [
            (!footprint.memory_writes.is_empty(), "absolute writes"),
            (!footprint.relative_reads.is_empty(), "register-relative reads"),
            (!footprint.relative_writes.is_empty(), "register-relative writes"),
            (footprint.unknown_memory_read, "unknown memory reads"),
            (footprint.unknown_memory_write, "unknown memory writes"),
            (footprint.may_trap, "possible trap"),
        ].into_iter().filter_map(|(present, cause)| present.then_some(cause)).collect::<Vec<_>>();
        return Err(format!("summary has nonprivate memory or observable effects ({}); keep executable call for L2", causes.join(", ")));
    }
    let s = summary.scalar_spec()?;
    verify(s)?;
    let mut indegree = vec![0usize; s.blocks.len()];
    for block in &s.blocks {
        if !matches!(block.term, Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_))
            || block.insts.iter().any(|i| !i.op.is_total_pure())
        {
            return Err("spec is not total pure scalar IR; keep executable call for L2".into());
        }
        for edge in block.term.edges() { indegree[edge.block.0 as usize] += 1; }
    }
    let mut next = VecDeque::from([0]);
    let mut seen = 0;
    if indegree[0] == 0 {
        while let Some(n) = next.pop_front() {
            seen += 1;
            for edge in s.blocks[n].term.edges() {
                let i = edge.block.0 as usize;
                indegree[i] -= 1;
                if indegree[i] == 0 { next.push_back(i); }
            }
        }
    }
    if seen != s.blocks.len() { return Err("spec has a cycle; total return was not established".into()); }
    Ok(())
}

struct Fresh { used: HashSet<ValueId>, next: u64 }

impl Fresh {
    fn new(f: &Function) -> Self {
        let used = f.params.iter().chain(f.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|binding| binding.id).collect();
        Self { used, next: 0 }
    }

    fn binding(&mut self, width: Width) -> Result<Binding, String> {
        loop {
            let id = ValueId(u32::try_from(self.next).map_err(|_| "SSA identifier space exhausted")?);
            self.next += 1;
            if !self.used.contains(&id) { return Ok(Binding { id, width }); }
        }
    }

    fn emit(&mut self, insts: &mut Vec<Inst>, width: Width, op: Op, args: Vec<Operand>) -> Result<Operand, String> {
        let binding = self.binding(width)?;
        insts.push(Inst { results: vec![binding], op, args });
        Ok(Operand::Value(binding.id))
    }
}

#[cfg(test)]
mod tests;
