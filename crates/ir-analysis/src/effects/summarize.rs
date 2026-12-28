//! Interprocedural effect transfer and convergence.

use super::address::MemoryRegion;
use super::coalesce::{insert_bounded, insert_region};
use super::local::{Call, Callee, Imports, local};
use super::registers;
use super::summary::{Effects, PROPAGATED_REGIONS, Transfers, UnknownCause, UnknownCauses};
use arch_common::Abi;
use crate::Analysis;
use crate::module::components::callee_first;
use ir_core::ast::{BlockId, Function, RegId};
use ir_core::memory::MemoryContract;
use ir_core::provenance::{Address, Provenance};
use std::collections::{BTreeMap, VecDeque};

pub(super) const MAX_WORK: usize = 2_000_000;

/// Reports reject `Invalid` summaries; pseudocode falls back to strict output (`pseudo.rs`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SummaryError {
    BudgetExceeded,
    Invalid(String),
}

impl std::fmt::Display for SummaryError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::BudgetExceeded => "effect summary work budget exceeded",
            Self::Invalid(reason) => reason,
        })
    }
}

impl std::error::Error for SummaryError {}

impl From<SummaryError> for String {
    fn from(error: SummaryError) -> Self {
        match error {
            SummaryError::BudgetExceeded => error.to_string(),
            SummaryError::Invalid(reason) => reason,
        }
    }
}

impl From<String> for SummaryError {
    fn from(reason: String) -> Self { Self::Invalid(reason) }
}

impl From<&str> for SummaryError {
    fn from(reason: &str) -> Self { Self::Invalid(reason.into()) }
}

pub struct Budget(pub(super) usize);

impl Budget {
    pub fn spend(&mut self, work: usize) -> Result<(), SummaryError> {
        self.0 = self.0.checked_sub(work).ok_or(SummaryError::BudgetExceeded)?;
        Ok(())
    }
}

pub(super) struct Work {
    pending: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Work {
    pub(super) fn new(size: usize) -> Self {
        Self {
            pending: VecDeque::new(),
            queued: vec![false; size],
        }
    }

    pub(super) fn push(&mut self, id: usize) {
        if !std::mem::replace(&mut self.queued[id], true) {
            self.pending.push_back(id);
        }
    }

    pub(super) fn pop(&mut self) -> Option<usize> {
        let id = self.pending.pop_front()?;
        self.queued[id] = false;
        Some(id)
    }
}

fn add_flag(current: &mut bool, incoming: bool) -> bool {
    incoming && !std::mem::replace(current, true)
}

#[derive(Clone, Copy)]
struct TransferPolicy {
    keep_origins: bool,
    legacy_register_inputs: bool,
}

/// SP and the ABI callee-saved registers: what frame recovery keeps across every call.
#[derive(Clone, Copy)]
struct Kept<'a> {
    stack: RegId,
    callee_saved: &'a [RegId],
}

impl Kept<'_> {
    fn contains(self, reg: RegId) -> bool {
        reg == self.stack || self.callee_saved.contains(&reg)
    }
}

/// Import `from`, the summary of the callee at `call`, into `into`. With
/// `merge` (a callee outside this function's component, whose summary is
/// final), a region past the caller's limit merges into a nearby one.
#[allow(clippy::too_many_arguments)]
fn transfer(
    into: &mut Effects,
    from: &Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    merge: bool,
    policy: TransferPolicy,
    budget: &mut Budget,
) -> Result<bool, SummaryError> {
    let stack = kept.stack;
    let TransferPolicy { keep_origins, legacy_register_inputs } = policy;
    budget.spend(
        1 + (if legacy_register_inputs { from.register_inputs.len() } else { 0 })
            + from.register_outputs.len()
            + from.memory_reads.len()
            + from.memory_writes.len()
            + if keep_origins {
                from.transitive_callees.len() + from.immutable_reads.len()
            } else {
                0
            },
    )?;
    let before = (
        into.register_inputs.len(),
        into.register_outputs.len(),
        into.nested_clobbers.len(),
        into.transitive_callees.len(),
        into.immutable_reads.len(),
    );
    if legacy_register_inputs {
        into.register_inputs.extend(
            from.register_inputs.iter().filter(|&r| !call.overwritten.contains(r)),
        );
    }
    into.register_outputs.extend(&from.register_outputs);
    for &reg in from.register_outputs.iter().filter(|&&r| !call.preserves(from, r)) {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    if keep_origins {
        into.transitive_callees.extend(&from.transitive_callees);
        into.immutable_reads.extend(&from.immutable_reads);
    }
    let mut changed = before
        != (
            into.register_inputs.len(),
            into.register_outputs.len(),
            into.nested_clobbers.len(),
            into.transitive_callees.len(),
            into.immutable_reads.len(),
        );
    let (indirect, unknown_read, unknown_write) = from.coverage_for(call.token);
    changed |= add_flag(&mut into.unresolved_indirect, indirect);
    changed |= add_flag(&mut into.device_read, from.device_read);
    changed |= add_flag(&mut into.device_write, from.device_write);
    changed |= add_flag(&mut into.trap, from.trap);
    changed |= add_flag(&mut into.host_observer, from.host_observer_for(call.token));
    changed |= add_flag(&mut into.arch_host_observer, from.arch_host_observer_for(call.token));
    changed |= add_flag(&mut into.barrier, from.barrier);
    changed |= add_flag(&mut into.trap_resumes, from.trap_resumes);
    changed |= add_flag(&mut into.read_input, from.read_input);
    changed |= add_flag(&mut into.register_observer, from.register_observer);
    changed |= add_flag(&mut into.unknown_call, from.unknown_call);
    changed |= add_flag(&mut into.unknown_memory_read, unknown_read);
    changed |= add_flag(&mut into.unknown_memory_write, unknown_write);
    // What arises at this call, noted at its terminator as well.
    let mut arose = UnknownCauses::default();
    changed |= widen_pruned(into, call, from.normal_return_only, &mut arose);
    changed |= add_flag(&mut into.normal_return_only, from.normal_return_only);
    changed |= add_flag(&mut into.may_retire, from.may_retire);
    if !from.mode_matches(call.token) {
        arose.both(UnknownCause::LinkMode);
    }
    changed |= add_flag(&mut into.guarded, from.guarded);
    changed |= add_flag(&mut into.range_specialized, from.range_specialized);
    changed |= add_flag(&mut into.declared, from.declared);
    changed |= add_flag(&mut into.proved_receipt, from.proved_receipt);
    changed |= add_flag(&mut into.linked, from.linked);
    let retires = match from.allocator {
        Some(crate::project::contracts::Allocation::Release { pointer, null_noop }) => Some((RegId(pointer), null_noop)),
        Some(crate::project::contracts::Allocation::Resize { old, .. }) => Some((RegId(old), false)),
        Some(crate::project::contracts::Allocation::Allocate { .. } | crate::project::contracts::Allocation::AlignedOut { .. }) | None => None,
    };
    let retired = |source: MemoryRegion, at: Option<MemoryRegion>| retires.is_some_and(|(reg, null_noop)| {
        source.base.register() == Some(reg) && at.is_some_and(|r| matches!(r.base, super::RegionBase::Fresh(_))
            || null_noop && r.base == super::RegionBase::Global(0) && r.offset == 0)
    });
    for &read in &from.memory_reads {
        call.rebase(read, stack, |region| {
            if retired(read, region) { return; }
            let region = region.filter(|r| r.within_fresh());
            changed |= insert_bounded(&mut into.memory_reads, &mut into.unknown_memory_read, &mut arose.read,
                region, (limits.0, merge), UnknownCause::CalleeRebase);
        });
    }
    for &write in &from.memory_writes {
        call.rebase(write, stack, |region| {
            if retired(write, region) { return; }
            let region = region.filter(|r| r.within_fresh());
            changed |= insert_bounded(&mut into.memory_writes, &mut into.unknown_memory_write, &mut arose.write,
                region, (limits.1, merge), UnknownCause::CalleeRebase);
        });
    }
    into.note_at_call(call.block, arose);
    Ok(changed)
}

/// A trampoline call with proved targets: the trampoline's register writes,
/// then each target's summary entered with the call's registers, but for those
/// the trampoline writes (a region based on one gets no place).
fn transfer_through(
    effects: &mut [Effects],
    (caller, call): (usize, &Call<'_>),
    imports: Option<Imports<'_>>,
    (kept, limits, component): (Kept<'_>, (usize, usize), &[usize]),
    policy: TransferPolicy,
    budget: &mut Budget,
) -> Result<bool, SummaryError> {
    let summary = |effects: &[Effects], callee: &Callee| -> Result<Effects, String> {
        Ok(match *callee {
            Callee::Resident(i) => effects[i].clone(),
            Callee::Imported(addr, key) => imports.and_then(|m| m.get(addr, key)).ok_or("missing callee effects")?.clone(),
        })
    };
    let trampoline = summary(effects, &call.callee)?;
    let written = &trampoline.register_outputs;
    budget.spend(1 + written.len() + if policy.legacy_register_inputs { trampoline.register_inputs.len() } else { 0 })?;
    let into = &mut effects[caller];
    let before = (into.register_inputs.len(), into.register_outputs.len(), into.nested_clobbers.len());
    if policy.legacy_register_inputs {
        into.register_inputs.extend(trampoline.register_inputs.iter().filter(|r| !call.overwritten.contains(r)));
    }
    into.register_outputs.extend(written);
    for &reg in written {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    let mut changed = before != (into.register_inputs.len(), into.register_outputs.len(), into.nested_clobbers.len());
    let concrete = trampoline.arch_host_observer_for(call.token);
    changed |= add_flag(&mut into.arch_host_observer, concrete);
    changed |= add_flag(&mut into.host_observer, concrete);
    let entered = Call {
        regs: call.regs.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &loc)| (reg, loc)).collect(),
        elements: call.elements.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &element)| (reg, element)).collect(),
        alternatives: call.alternatives.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &places)| (reg, places)).collect(),
        overwritten: call.overwritten.clone(),
        returning_writes: None,
        through: Vec::new(),
        ..*call
    };
    for (_, callee) in &call.through {
        let from = summary(effects, callee)?;
        let merge = match *callee {
            Callee::Resident(i) => component[caller] != component[i],
            Callee::Imported(..) => true,
        };
        changed |= transfer(&mut effects[caller], &from, &entered, kept, limits, merge, policy, budget)?;
    }
    Ok(changed)
}

fn widen_pruned(into: &mut Effects, call: &Call<'_>, pruned: bool, arose: &mut UnknownCauses) -> bool {
    if !pruned || (into.can_return && call.returning_scope) { return false; }
    arose.both(UnknownCause::UnknownCall);
    add_flag(&mut into.unknown_call, true)
        | add_flag(&mut into.host_observer, true)
        | add_flag(&mut into.unknown_memory_read, true)
        | add_flag(&mut into.unknown_memory_write, true)
}

fn transfer_self(
    into: &mut Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    scratch: &mut Vec<Option<MemoryRegion>>,
    budget: &mut Budget,
) -> Result<bool, SummaryError> {
    // All non-memory information from a self-edge is already included. Stage only
    // the rebased regions so a single edge observes the previous iteration's set.
    // The nested activation writes what this one may write and, by induction on
    // the recursion depth, restores what this one proves it restores.
    budget.spend(into.register_outputs.len())?;
    let unrestored: Vec<_> = into.register_outputs.iter().copied().filter(|&r| !call.preserves(into, r)).collect();
    let before = into.nested_clobbers.len();
    for reg in unrestored {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    let mut changed = into.nested_clobbers.len() != before;
    let mut arose = UnknownCauses::default();
    changed |= widen_pruned(into, call, into.normal_return_only, &mut arose);
    if !into.mode_matches(call.token) {
        changed |= add_flag(&mut into.unresolved_indirect, true);
        changed |= add_flag(&mut into.host_observer, true);
        changed |= add_flag(&mut into.unknown_memory_read, true);
        changed |= add_flag(&mut into.unknown_memory_write, true);
        arose.both(UnknownCause::LinkMode);
    }
    for (regions, unknown, causes, limit) in [
        (
            &mut into.memory_reads,
            &mut into.unknown_memory_read,
            &mut arose.read,
            limits.0,
        ),
        (
            &mut into.memory_writes,
            &mut into.unknown_memory_write,
            &mut arose.write,
            limits.1,
        ),
    ] {
        budget.spend(1 + regions.len())?;
        for &region in regions.iter() {
            call.rebase(region, kept.stack, |placed| scratch.push(placed));
        }
        for region in scratch.drain(..) {
            changed |= insert_region(regions, unknown, causes, region, limit, UnknownCause::CalleeRebase);
        }
    }
    into.note_at_call(call.block, arose);
    Ok(changed)
}

/// Summarize the exact verified functions and ABI used for `analysis`. Unmodeled
/// addresses, missing callees, and widened regions are explicitly unknown.
/// An admitted bound footprint contributes conditional byte envelopes and
/// register may-effects; a rejected call stays unknown.
/// Register values across calls follow the ABI's callee-saved and stack-return conventions.
pub fn summarize(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
) -> Result<BTreeMap<Address, Effects>, SummaryError> {
    summarize_with_memory(functions, analysis, abi, MemoryContract::Normal)
}

/// As [`summarize`], with an explicit fault-register observation contract.
pub fn summarize_with_memory(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    memory: MemoryContract,
) -> Result<BTreeMap<Address, Effects>, SummaryError> {
    summarize_bodies(functions, analysis, abi, None, &Transfers::default(), None, (memory, None), false)
        .map(|run| run.effects)
}

/// Summarize a report view whose detached body is an observation root, never a
/// machine callee. The original, callable entry remains a separate body.
pub fn summarize_detached(
    functions: &dyn crate::body::BodyTable<Function>, analysis: &Analysis, abi: &Abi<'_>, memory: MemoryContract, detached: Address,
) -> Result<BTreeMap<Address, Effects>, SummaryError> {
    summarize_bodies(functions, analysis, abi, None, &Transfers::default(), None, (memory, Some(detached)), false)
        .map(|run| run.effects)
}

pub(super) struct Run<'a> {
    pub(super) effects: BTreeMap<Address, Effects>,
    pub(super) calls: Vec<Vec<Call<'a>>>,
    pub(super) components: Vec<Vec<usize>>,
    pub(super) component: Vec<usize>,
}

pub(super) fn summarize_impl<'a>(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    imports: Option<Imports<'_>>,
    transfers: &Transfers,
    sources: Option<&dyn crate::body::BodyTable<Provenance>>,
    memory: MemoryContract,
) -> Result<Run<'a>, SummaryError> {
    summarize_bodies(functions, analysis, abi, imports, transfers, sources, (memory, None), false)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn summarize_verified_impl<'a>(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    imports: Option<Imports<'_>>,
    transfers: &Transfers,
    sources: Option<&dyn crate::body::BodyTable<Provenance>>,
    memory: MemoryContract,
) -> Result<Run<'a>, SummaryError> {
    summarize_bodies(functions, analysis, abi, imports, transfers, sources, (memory, None), true)
}

#[allow(clippy::too_many_arguments)]
fn summarize_bodies<'a>(
    functions: &dyn crate::body::BodyTable<Function>,
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    imports: Option<Imports<'_>>,
    transfers: &Transfers,
    sources: Option<&dyn crate::body::BodyTable<Provenance>>,
    (memory, detached): (MemoryContract, Option<Address>),
    already_verified: bool,
) -> Result<Run<'a>, SummaryError> {
    let keep_origins = imports.is_none();
    let may_project = !analysis.declared_noreturn.is_empty() || imports.is_some_and(Imports::has_pruned_footprints);
    if abi.pointer_width.bits() > 64 {
        return Err("effect summary pointer width exceeds 64 bits".into());
    }
    let indices: BTreeMap<_, _> = functions.keys().copied().enumerate()
        .filter_map(|(i, key)| (Some(key) != detached).then_some((key, i))).collect();
    let mut budget = Budget(MAX_WORK);
    if !already_verified {
        for (&key, f) in functions {
            ir_core::verify::verify(f).map_err(|e| format!("{key:?}: {e}"))?;
        }
    }
    // Callees before their callers along static calls, so a walk reads what
    // a finished resident callee returns. Any order is sound: a callee not
    // walked yet gives no return origin. This one only adds precision.
    let static_edges: Vec<Vec<usize>> = functions.values().map(|f| f.blocks.iter()
        .filter_map(|b| crate::extract::destination(&b.term).and_then(|target| indices.get(&target).copied()))
        .collect()).collect();
    let bodies: Vec<_> = functions.iter().collect();
    let mut done: Vec<Option<(Effects, Vec<Call<'a>>)>> = (0..functions.len()).map(|_| None).collect();
    for n in callee_first(&static_edges).into_iter().flatten() {
        let (&key, f) = bodies[n];
        let resident = |target: Address| done[indices[&target]].as_ref().map(|(e, _)| e);
        let walked = local((key, f), analysis, abi, &indices, imports, &resident, sources, &mut budget, transfers, memory, may_project)?;
        let mut walked = walked;
        walked.0.proved_receipt = analysis.receipt_types.contains(&key)
            || analysis.ranges[&key].remainder_uses().iter()
                .any(|site| site.claim.scoped.basis.trust == crate::value::RemainderTrust::ProvedReceipt);
        done[n] = Some(walked);
    }
    let (mut effects, mut calls): (Vec<_>, Vec<_>) = done.into_iter().map(|walked| walked.expect("every function walked")).unzip();
    let mut register_graph = registers::Graph::default();
    let register_target = |callee, token| {
        let (target, open, mode_matches) = match callee {
            Callee::Resident(i) => (registers::Target::Resident(i), false, effects[i].mode_matches(token)),
            Callee::Imported(a, key) => {
                let e = imports.expect("imported call").of(a, key);
                (registers::Target::Imported(e), !e.inputs_closed_for(token), e.mode_matches(token))
            }
        };
        registers::CallTarget { target, open, mode_matches }
    };
    for (i, ((&key, f), sites)) in functions.iter().zip(&calls).enumerate() {
        let mut sites = sites.iter().filter(|call| !call.observation_only).peekable();
        let dead = |block: BlockId| transfers.dead.contains(&(key, block));
        let exits = registers::Exits {
            incomplete: transfers.incomplete.contains(&key) && !transfers.register_cfg_complete.contains(&key),
            dead: &dead,
        };
        let fixed_bit = effects[i].fixed_return.map(|fixed| fixed.bit);
        register_graph.add_for_effects(f, Some(&analysis.ranges[&key]), Some(&analysis.frames[&key]),
            memory, exits, fixed_bit, |block| {
                match sites.next_if(|call| call.block == block) {
                    Some(call) if transfers.trampolines.contains_key(&(key, block)) => {
                        let trampoline = register_target(call.callee, call.token);
                        let open = match trampoline.target {
                            registers::Target::Resident(_) => transfers.incomplete.contains(&call.target)
                                && !transfers.register_cfg_complete.contains(&call.target),
                            registers::Target::Imported(_) => false,
                            registers::Target::Unknown => true,
                        };
                        let unknown = call.through.is_empty().then_some(registers::DispatchTarget {
                            address: None, call: registers::CallTarget::unconditioned(registers::Target::Unknown),
                        });
                        registers::Callees::Dispatch {
                            prefix: registers::DispatchPrefix { target: trampoline.target, open },
                            targets: call.through.iter().map(move |&(address, callee)| registers::DispatchTarget {
                                address: Some(address), call: register_target(callee, call.token),
                            }).chain(unknown),
                        }
                    }
                    Some(call) => {
                        registers::Callees::Direct(register_target(call.callee, call.token))
                    }
                    None => registers::Callees::Direct(registers::CallTarget::unconditioned(registers::Target::Unknown)),
                }
            });
    }
    let dispatch_body = |body: usize| {
        let (&key, f) = bodies[body];
        Some((f, &analysis.ranges[&key]))
    };
    let legacy_register_inputs = apply_register_facts(&mut effects, register_graph.solve_dispatch(false, dispatch_body));
    let policy = TransferPolicy { keep_origins, legacy_register_inputs };
    let limits: Vec<_> = effects
        .iter()
        .map(|e| {
            (
                e.memory_reads.len() + PROPAGATED_REGIONS,
                e.memory_writes.len() + PROPAGATED_REGIONS,
            )
        })
        .collect();
    let edges: Vec<Vec<_>> = calls
        .iter()
        .map(|sites| sites.iter().flat_map(|site| std::iter::once(&site.callee).chain(site.through.iter().map(|(_, callee)| callee)))
            .filter_map(|callee| match callee {
                Callee::Resident(i) => Some(*i),
                Callee::Imported(..) => None,
            }).collect())
        .collect();
    let components = callee_first(&edges);
    let mut component = vec![0; effects.len()];
    for (id, members) in components.iter().enumerate() {
        for &member in members {
            component[member] = id;
        }
    }
    let mut callers = vec![Vec::new(); effects.len()];
    for (caller, callees) in edges.into_iter().enumerate() {
        for callee in callees {
            if component[caller] == component[callee] {
                callers[callee].push(caller);
            }
        }
    }
    let mut work = Work::new(effects.len());
    let mut scratch = Vec::new();
    let kept = Kept { stack: abi.stack_pointer, callee_saved: abi.callee_saved };
    for members in &components {
        for &caller in members {
            work.push(caller);
        }
        while let Some(caller) = work.pop() {
            let mut changed = false;
            for call in &calls[caller] {
                if call.observation_only {
                    let observed = std::iter::once(&call.callee).chain(call.through.iter().map(|(_, callee)| callee))
                        .any(|callee| {
                            let e = match *callee {
                                Callee::Resident(i) => &effects[i],
                                Callee::Imported(addr, key) => imports.expect("imported call").of(addr, key),
                            };
                            e.arch_host_observer_for(call.token)
                        });
                    changed |= add_flag(&mut effects[caller].arch_host_observer, observed);
                    continue;
                }
                match call.callee {
                    _ if !call.through.is_empty() => {
                        changed |= transfer_through(&mut effects, (caller, call), imports, (kept, limits[caller], &component),
                            policy, &mut budget)?;
                    }
                    Callee::Imported(addr, key) => {
                        let from = imports.and_then(|m| m.get(addr, key)).ok_or("missing callee effects")?;
                        changed |= transfer(
                            &mut effects[caller], from, call, kept,
                            limits[caller], true, policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(callee) if caller != callee => {
                        let [into, from] = effects.get_disjoint_mut([caller, callee])
                            .expect("distinct resident function indices");
                        changed |= transfer(
                            into, from, call, kept,
                            limits[caller], component[caller] != component[callee], policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(_) => {
                        changed |= transfer_self(
                            &mut effects[caller], call, kept,
                            limits[caller], &mut scratch, &mut budget,
                        )?;
                    }
                }
                let e = &mut effects[caller];
                if e.nested_saved_clobber && !e.restored_outputs.is_empty() {
                    // The frame proof that made these writes restorations no longer holds.
                    let restored = std::mem::take(&mut e.restored_outputs);
                    e.register_outputs.extend(restored);
                    changed = true;
                }
            }
            if changed {
                for &parent in &callers[caller] {
                    work.push(parent);
                }
            }
        }
    }
    for e in &mut effects {
        if !e.out_write_safe(e.out_write_mode()) { e.out_writes.clear(); }
        if !e.register_transfer_safe() { e.must_write_regs.clear(); }
        if let Some(fixed) = &mut e.fixed_return {
            fixed.bounded = Some((e.unresolved_indirect, e.unknown_memory_read, e.unknown_memory_write));
            e.unresolved_indirect = true;
            e.unknown_memory_read = true;
            e.unknown_memory_write = true;
            e.unknown_causes.both(UnknownCause::ModeFixedReturn);
        }
    }
    for sites in &mut calls {
        sites.retain(|call| !call.observation_only);
    }
    Ok(Run { effects: functions.keys().copied().zip(effects).collect(), calls, components, component })
}

/// Returns whether legacy may-input propagation is needed.
pub(super) fn apply_register_facts(effects: &mut [Effects], facts: Option<Vec<registers::Summary>>) -> bool {
    if let Some(facts) = facts {
        for (e, facts) in effects.iter_mut().zip(facts) {
            e.register_inputs = facts.inputs;
            e.direct_inputs = facts.direct_inputs;
            e.direct_inputs_incomplete = facts.direct_inputs_incomplete;
            e.register_inputs_open = facts.inputs_open;
            e.raw_register_inputs = facts.raw_inputs;
            e.must_write_regs = facts.kills;
            e.can_return = facts.can_return;
            e.register_observer |= facts.opaque;
            e.opaque_overwritten_regs = facts.opaque_overwritten;
            e.dispatch_writes = facts.dispatch_writes;
        }
        false
    } else {
        // Keep local witnesses and legacy may-input propagation. Neither is
        // a complete direct-input analysis or a register transfer proof.
        for e in effects {
            e.can_return = true;
            e.register_observer = true;
            e.direct_inputs.clone_from(&e.register_inputs);
            e.direct_inputs_incomplete = true;
            e.register_inputs_open = true;
        }
        true
    }
}
