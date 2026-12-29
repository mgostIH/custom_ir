//! Replay only the model's actual entry projection. The reference interpreter
//! chooses all branches and performs every architectural operation. Cut state
//! and candidate invariants are not an execution oracle.

use super::{
    Classification, Diagnostic, EntryContract, Error, Exhaustion, GhostRole, Goal,
    LiveReplayIdentity, Origin, Procedure, ReplayWitness, State, SubjectKey, Work,
    budget::terms_over_limit, check::Accounting, diagnostic::value,
};
pub use crate::receipt::CoupledReplay;
use crate::{
    receipt::{self, Refusal},
    word,
};
use ir_core::{
    ast::{Access, Bits, BlockId, Endian, RegId, Term as Terminator, TrapReason, Width},
    provenance::Site,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use sat_smt::{Model, Solver, Term, Terms};
use std::collections::{BTreeMap, BTreeSet};

/// Shared original-body replay entry points. `compare` and `cuts` use the
/// native contract host; `entry` and `coupled` use the receipt invocation
/// stack and host. Neither accepts replacement summaries or symbolic states.
pub struct ReplayService;

/// Diagnostic comparison only, not scoped replay evidence.
#[derive(Debug)]
pub struct OriginalReplay {
    pub actual: crate::spec::Observations,
    pub expected: crate::spec::Observations,
    pub choices: Vec<crate::spec::ChoiceEntry>,
}

impl OriginalReplay {
    pub fn differs(&self) -> bool {
        self.actual != self.expected
    }
}

struct Host<'a> {
    plan: &'a Procedure<'a>,
    s: &'a mut Solver,
    model: &'a Model,
    state: State,
    notification: Option<TrapReason>,
    path: Vec<receipt::CallOccurrence>,
}

fn concrete(s: &Terms, model: &Model, term: Term) -> Result<Bits, String> {
    let value = model
        .eval_bv(s, term)
        .ok_or("entry model is missing a scalar")?;
    word::bits_of(&value)
}

impl Host<'_> {
    fn witness(
        &self,
        block: BlockId,
        clause: String,
        index: Option<Term>,
        trap: Option<TrapReason>,
    ) -> ReplayWitness {
        let mut values = Vec::new();
        for (&id, &t) in &self.plan.entry.values {
            if let Some(v) = value(self.s, self.model, t) {
                values.push((format!("input.%{}", id.0), v));
            }
        }
        for (i, &t) in self.state.returns.iter().enumerate() {
            if let Some(v) = value(self.s, self.model, t) {
                values.push((format!("return.{i}"), v));
            }
        }
        ReplayWitness {
            block,
            clause,
            index: index.and_then(|t| value(self.s, self.model, t)),
            trap,
            values,
        }
    }

    fn transfer(
        &mut self,
        address: u64,
        access: Access,
        store: Option<&Bits>,
    ) -> Result<Option<Bits>, String> {
        let count = u64::from(access.width.bits() / 8);
        if !address.is_multiple_of(u64::from(access.align))
            || self
                .plan
                .target()
                .profile()
                .canonicalize_data_span(address, count)
                != Ok(address)
        {
            return Err(format!("invalid replay transfer at {address:#x}"));
        }
        let mut bytes = match store {
            Some(bits) => bits.to_le_bytes(),
            None => vec![0; count as usize],
        };
        for i in 0..count {
            let at = self.s.bv_u64(address + i, 64);
            let lane = match access.endian {
                Endian::Little => i,
                Endian::Big => count - 1 - i,
            } as usize;
            if store.is_some() {
                let byte = self.s.bv_u64(u64::from(bytes[lane]), 8);
                self.state.ram = self.s.store(self.state.ram, at, byte);
            } else {
                let byte = self.s.select(self.state.ram, at);
                bytes[lane] = concrete(self.s, self.model, byte)?.low_u64() as u8;
            }
        }
        Ok(store
            .is_none()
            .then(|| Bits::from_le_bytes(access.width, &bytes)))
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, _) => {
                concrete(self.s, self.model, self.state.registers[&id]).map(Some)
            }
            Event::WriteReg(id, bits) => {
                self.state
                    .registers
                    .insert(id, word::constant(self.s, bits));
                Ok(None)
            }
            Event::ReadMem(address, access) => self.transfer(address, access, None),
            Event::WriteMem(address, access, bits) => self.transfer(address, access, Some(bits)),
            Event::Trap(reason) => {
                self.notification = Some(reason);
                Ok(None)
            }
            Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)
            | Event::Barrier(_) => Err("unavailable host response".into()),
        }
    }
}

impl receipt::BoundaryHost for Host<'_> {
    fn register_value(&mut self, id: RegId, width: Width) -> Result<u64, Refusal> {
        let term = self.state.reg(id).map_err(|_| Refusal::AbiMismatch)?;
        let value = concrete(self.s, self.model, term)?;
        if value.width() != width {
            return Err(Refusal::AbiMismatch);
        }
        Ok(value.low_u64())
    }
    fn check_pointer(&self, at: u64) -> Result<(), Refusal> {
        receipt::check_machine_pointer(self.plan.program.machine(), at)
    }
    fn stack_range(&self, sp: u64, len: u64) -> Result<(), Refusal> {
        if self.plan.target().profile().canonicalize_data_span(sp, len) != Ok(sp) {
            return Err(Refusal::AbiMismatch);
        }
        Ok(())
    }
    fn slot(&mut self, sp: u64) -> Result<u64, Refusal> {
        let access = Access {
            width: Width::B64,
            endian: Endian::Little,
            align: 1,
        };
        Ok(self
            .transfer(sp, access, None)?
            .ok_or(Refusal::AbiMismatch)?
            .low_u64())
    }
    fn path(&mut self) -> &mut Vec<receipt::CallOccurrence> {
        &mut self.path
    }
}

/// Diagnostic only. Incomplete enumeration cannot authorize any observation.
#[derive(Debug, Eq, PartialEq)]
pub enum QuantifiedReplayValidation {
    Validated,
    Inconclusive(String),
}

impl EntryContract {
    /// Evaluate *all* entry facts under the same frozen model as replay.
    /// No sampled cut, candidate index or model of the seed is substituted.
    pub fn validate_replay(
        &self,
        s: &mut Solver,
        model: &Model,
        remaining: &mut usize,
    ) -> QuantifiedReplayValidation {
        use QuantifiedReplayValidation::{Inconclusive, Validated};
        if terms_over_limit(s)
            || self.scalar(s).ok().and_then(|t| model.eval_bool(s, t)) != Some(true)
        {
            return Inconclusive("model does not satisfy the requested entry domain".into());
        }
        for u in self.universals() {
            if u.independent(s, &[]).is_err() {
                return Inconclusive("foreign entry universal".into());
            }
            let (lo, hi) = u.bounds();
            let width = s.width(lo);
            if width > 64 {
                return Inconclusive("entry index too wide for replay".into());
            }
            let bound = |t| model.eval_bv(s, t).map(|v| u128::from(v.low_u64()));
            let Some(start) = bound(lo) else {
                return Inconclusive("missing lower bound".into());
            };
            let Some(end) = hi.map_or(Some(1u128 << width), bound) else {
                return Inconclusive("missing upper bound".into());
            };
            if end.saturating_sub(start) > *remaining as u128 {
                return Inconclusive(format!("entry replay budget cannot validate {}", u.label()));
            }
            for i in start..end {
                *remaining -= 1;
                let index = s.bv_u64(i as u64, width);
                let Ok((_, term)) = u.instance(s, index) else {
                    return Inconclusive("invalid replay instance".into());
                };
                if terms_over_limit(s) || model.eval_bool(s, term) != Some(true) {
                    return Inconclusive(format!("unvalidated requested {} at {i}", u.label()));
                }
            }
        }
        Validated
    }
}

/// The receipt dispatcher owns suspended callers and verifies real return
/// tokens. Its resolver is made from the original programs, not post-states.
fn originals(plan: &Procedure<'_>) -> Result<receipt::OriginalBodies, String> {
    let entry = plan.program.entry();
    let mut programs = BTreeMap::from([(entry, plan.program.clone())]);
    let mut pending: Vec<_> = plan.calls.values().map(|c| c.callee()).collect();
    while let Some(callee) = pending.pop() {
        if let std::collections::btree_map::Entry::Vacant(slot) = programs.entry(callee.address()) {
            slot.insert(callee.program().clone());
            pending.extend(callee.children());
        }
    }
    // Only the invocation stack uses this flat host. The logical contract
    // above, not a projected receipt domain, validates the concrete input.
    let domain = receipt::wire::Domain {
        registers: vec![],
        regions: vec![],
        gba: false,
        target: None,
        requires: None,
    };
    let observation = receipt::Observation {
        registers: Box::default(),
        returned: plan.program.original().function().returns.clone().into(),
        words: Box::default(),
        exits: receipt::ExitObservation::NormalOnly,
        host: receipt::HostContract {
            address: receipt::AddressRule::Flat64,
            immutable_write: receipt::ImmutableWrite::FaultWholeAccess,
            fault: receipt::FaultPolicy::ObservableFirstAccess,
            stack: receipt::StackPolicy::Flat,
            events: receipt::EventPolicy::OrderedHost,
            memory: receipt::MemoryObservation::PublicAtEventsAndFinal,
            mapping: domain.key(),
            policy_version: receipt::VERSION.memory,
        },
    };
    let bodies = receipt::OriginalBodies::new(
        entry,
        programs.into_values(),
        observation,
        domain,
        Default::default(),
    )
    .map_err(|e| e.to_string())?;
    let identity: &LiveReplayIdentity = bodies.identity();
    if identity.originals().first() != Some(&SubjectKey::new(plan.program)) {
        return Err("unbound original replay root".into());
    }
    Ok(bodies)
}

fn run(
    plan: &Procedure<'_>,
    s: &mut Solver,
    model: &Model,
    requested: &EntryContract,
    j: Option<Term>,
    limit: usize,
    remaining: &mut usize,
) -> Result<ReplayWitness, String> {
    if let QuantifiedReplayValidation::Inconclusive(reason) =
        requested.validate_replay(s, model, remaining)
    {
        return Err(reason);
    }
    let bodies = (!plan.calls.is_empty())
        .then(|| originals(plan))
        .transpose()?;
    let mut stack = bodies
        .as_ref()
        .map(|b| receipt::InvocationStack::new(b, receipt::wire::MAX_DEPTH));
    let f = plan.program.original().function();
    let args = f
        .params
        .iter()
        .map(|p| concrete(s, model, plan.entry.values[&p.id]))
        .collect::<Result<Vec<_>, _>>()?;
    let mut machine = Executable::new(f)?.start(&args)?;
    let mut host = Host {
        plan,
        s,
        model,
        state: plan.entry.clone(),
        notification: None,
        path: Vec::new(),
    };
    let exit_block = loop {
        let site = machine.site().ok_or("interpreter stopped before exit")?;
        let (Site::Term(block) | Site::Inst(block, _)) = site;
        *remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| format!("entry replay exhausted {limit} steps at bb{}", block.0))?;
        if terms_over_limit(host.s) {
            return Err("entry replay exhausted term budget".into());
        }
        let step = machine.step(&mut host)?;
        let Step::Exit(exit) = step else {
            if let Some(reason) = host.notification.take() {
                let current = stack.as_ref().map_or(f, receipt::InvocationStack::function);
                if *remaining != 0
                    && machine.site() == Some(Site::Term(block))
                    && current.blocks[block.0 as usize].term == Terminator::TrapExit(reason)
                {
                    continue;
                }
                return Ok(host.witness(block, "trap unreachable".into(), None, Some(reason)));
            }
            continue;
        };
        if let Some(stack) = &mut stack {
            if stack
                .advance(&mut machine, site, &exit, &mut host)
                .map_err(|e| format!("original callee replay: {e}"))?
            {
                continue;
            }
            if stack.nested() && !matches!(exit, Exit::Trap(_)) {
                return Err("original callee did not return to the linked continuation".into());
            }
        }
        match exit {
            Exit::Return(bits) => {
                host.state.returns = bits.iter().map(|v| word::constant(host.s, v)).collect()
            }
            Exit::IndirectJump(address) => {
                host.state.transfer = Some((
                    host.s.bv_u64(u64::from(address.context.0), 32),
                    host.s.bv_u64(address.pc, 64),
                ))
            }
            Exit::Trap(reason) => {
                return Ok(host.witness(block, "trap exit unreachable".into(), None, Some(reason)));
            }
            Exit::Call(address) => {
                return Err(format!(
                    "entry replay requires call dispatch at {:#x}",
                    address.pc
                ));
            }
        }
        break block;
    };
    let pairs = plan
        .exit
        .machine_pairs(&host.state)
        .map_err(|e| e.to_string())?;
    // A bad assignment to a logical witness does not refute an existential.
    // Re-evaluate only independently stated machine observations.
    let mut logical = BTreeSet::new();
    for (name, &term) in plan.exit.ghosts.slots() {
        if plan.exit.ghosts.role(name).map_err(|e| e.to_string())? != GhostRole::Imported {
            logical.insert(term);
        }
    }
    let post = plan
        .ensures
        .bind_visible(host.s, &pairs, &logical)
        .map_err(|e| e.to_string())?;
    let skipped = post.facts.len() != plan.ensures.assertions().len()
        || post.universals.len() != plan.ensures.universals().len();
    for (name, term) in post.facts {
        if model.eval_bool(host.s, term) == Some(false) {
            return Ok(host.witness(exit_block, name, None, None));
        }
    }
    for u in post.universals {
        let (lo, _) = u.bounds();
        let candidate = j.filter(|&t| host.s.sort(t) == host.s.sort(lo));
        for index in candidate.into_iter().chain([lo]) {
            let (_, holds) = u.instance(host.s, index).map_err(|e| e.to_string())?;
            if model.eval_bool(host.s, holds) == Some(false) {
                return Ok(host.witness(exit_block, u.label().to_owned(), Some(index), None));
            }
        }
    }
    if skipped {
        return Err(
            "failed witness construction without an independent machine discrepancy".into(),
        );
    }
    Err(
        "entry reached exit without reproducing a postcondition violation at the model index"
            .into(),
    )
}

/// Budget at the terminal failure, including unpaid induction nodes. Search
/// the monotone preflight only when the requested replay cap does not fit.
pub(super) fn fuel(
    accounting: &Accounting<'_>,
    requested: usize,
    pending_nodes: usize,
) -> Result<usize, Error> {
    let Accounting::Attempt(attempt) = accounting else {
        return Ok(requested);
    };
    let fits = |steps| match attempt.preflight(Work {
        expression_nodes: pending_nodes as u64,
        replay_steps: steps as u64,
        ..Work::default()
    }) {
        Ok(()) => Ok(true),
        Err(Exhaustion::BudgetExceeded("replay_steps" | "score")) => Ok(false),
        Err(other) => Err(Error::Resource(other)),
    };
    if fits(requested)? {
        return Ok(requested);
    }
    let (mut lo, mut hi) = (0, requested);
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if fits(mid)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Ok(lo)
}

pub(super) fn attempt(
    plan: &Procedure<'_>,
    s: &mut Solver,
    model: &Model,
    diagnostic: &mut Diagnostic,
    requested: &EntryContract,
    j: Option<Term>,
    limit: usize,
) -> usize {
    let mut remaining = limit;
    let result = if limit == 0 {
        Err("entry replay exhausted its step budget before validation".into())
    } else {
        run(plan, s, model, requested, j, limit, &mut remaining)
    };
    let result = if terms_over_limit(s) {
        Err("entry replay exhausted term budget".into())
    } else {
        result
    };
    match result {
        Ok(witness) => {
            diagnostic.classification = Classification::EntryReplayedCounterexample;
            diagnostic.replay = Some(witness);
        }
        Err(reason) => {
            diagnostic.classification = Classification::InconclusiveReplay;
            diagnostic.reason = Some(reason);
        }
    }
    limit - remaining
}

pub(super) fn missing(name: &str) -> Error {
    Error::Diagnostic(Box::new(Diagnostic {
        classification: Classification::InconclusiveReplay,
        from: Origin::Entry,
        to: 0,
        goal: Goal::Assertion,
        clause: name.to_owned(),
        values: Vec::new(),
        index: None,
        universals: Vec::new(),
        hints: Vec::new(),
        reason: Some(format!("missing original callee: {name}")),
        replay: None,
    }))
}
