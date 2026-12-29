//! Replay only the model's actual entry projection. The reference interpreter
//! chooses all branches and performs every architectural operation. Cut state
//! and candidate invariants are not an execution oracle.

use super::{
    AttemptBudget, Classification, Diagnostic, EntryContract, Error, GhostRole, Goal,
    LiveReplayIdentity, Origin, Procedure, ReplayWitness, State, SubjectKey, Work,
    budget::terms_over_limit, check::Accounting, diagnostic::value, logic, native::Native,
};
pub use crate::receipt::CoupledReplay;
use crate::{
    receipt::{self, Refusal},
    word,
};
use ir_core::{
    ast::{
        Access, Bits, BlockId, Endian, Op, Operand, RegId, Term as Terminator, TrapReason, Width,
    },
    provenance::Site,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use sat_smt::{Kind, Model, Solver, Term, Terms};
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
        let mut fuel = Fuel {
            attempt: None,
            start: 0,
            limit: *remaining,
            spent: 0,
        };
        let result = self.validate_model(s, model, &mut fuel);
        *remaining -= fuel.spent;
        result
    }

    fn validate_model(
        &self,
        s: &mut Solver,
        model: &Model,
        fuel: &mut Fuel<'_>,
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
            if !usize::try_from(end.saturating_sub(start)).is_ok_and(|n| fuel.fits(s, n, 0)) {
                return Inconclusive(format!("entry replay budget cannot validate {}", u.label()));
            }
            for i in start..end {
                if !fuel.fits(s, 1, 1) {
                    return Inconclusive(format!(
                        "entry replay budget cannot validate {}",
                        u.label()
                    ));
                }
                fuel.spent += 1;
                let index = s.bv_u64(i as u64, width);
                // The concrete enumeration already establishes the guard.
                let term = match fuel.bind(s, model, u.body(), &[(u.binder(), index)]) {
                    Ok(t) => t,
                    Err(reason) => return Inconclusive(reason),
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
    native: &Native<'_, '_>,
    s: &mut Solver,
    model: &Model,
    requested: &EntryContract,
    j: Option<Term>,
    fuel: &mut Fuel<'_>,
) -> Result<ReplayWitness, String> {
    let plan = native.plan;
    if let QuantifiedReplayValidation::Inconclusive(reason) =
        requested.validate_model(s, model, fuel)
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
        if !fuel.fits(host.s, 1, 0) {
            return Err(format!(
                "entry replay exhausted {} steps at bb{}",
                fuel.spent, block.0
            ));
        }
        let current = stack.as_ref().map_or(f, receipt::InvocationStack::function);
        let body = &current.blocks[block.0 as usize];
        // Replay RAM is an entry variable plus concrete stores: an address
        // and a select per read, or an address, byte and store per write.
        let nodes = match site {
            Site::Inst(_, i) => {
                let op = &body.insts[i].op;
                if let Op::ReadMem(a) | Op::WriteMem(a) = op {
                    let per_byte = if matches!(op, Op::WriteMem(_)) { 3 } else { 2 };
                    per_byte * usize::from(a.width.bits() / 8)
                } else {
                    usize::from(matches!(op, Op::WriteReg(..)))
                }
            }
            Site::Term(_) => match &body.term {
                Terminator::Return(values) if !fuel.fits(host.s, 1, values.len()) => {
                    let known = native.replay_returns.as_ref().map(|r| r.borrow());
                    values
                        .iter()
                        .enumerate()
                        .filter(|(i, operand)| {
                            let bits = match operand {
                                Operand::Imm(v) => Some(v),
                                Operand::Value(id) => machine.value(*id),
                            };
                            let cached = known
                                .as_ref()
                                .and_then(|r| r.get(*i))
                                .and_then(|&t| host.s.bv_value(t));
                            !cached
                                .zip(bits)
                                .is_some_and(|(v, bits)| *v == word::bv_of(bits))
                        })
                        .count()
                }
                Terminator::Return(values) => values.len(),
                // A machine call/return may check one eight-byte stack slot.
                Terminator::Call { .. } => 16 * usize::from(stack.is_some()),
                Terminator::IndirectJump { .. } if stack.as_ref().is_some_and(|s| s.nested()) => 16,
                Terminator::IndirectJump { .. } => 2,
                Terminator::Jump(_) | Terminator::BranchIf { .. } | Terminator::TrapExit(_) => 0,
            },
        };
        if nodes != 0 && !fuel.fits(host.s, 1, nodes) {
            return Err(format!(
                "entry replay exhausted its expression budget at bb{}",
                block.0
            ));
        }
        if terms_over_limit(host.s) {
            return Err("entry replay exhausted term budget".into());
        }
        fuel.spent += 1;
        let step = machine.step(&mut host)?;
        let Step::Exit(exit) = step else {
            if let Some(reason) = host.notification.take() {
                if fuel.fits(host.s, 1, 0)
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
    let mut pairs = plan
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
    let mut skipped = false;
    for (name, term) in plan.ensures.assertions() {
        if !logic::visible(host.s, *term, &logical) {
            skipped = true;
            continue;
        }
        let term = fuel.bind(host.s, model, *term, &pairs)?;
        if model.eval_bool(host.s, term) == Some(false) {
            return Ok(host.witness(exit_block, name.clone(), None, None));
        }
    }
    for u in plan.ensures.universals() {
        if !u.visible(host.s, &logical) {
            skipped = true;
            continue;
        }
        let (lo, hi) = u.bounds();
        let lo = fuel.bind(host.s, model, lo, &pairs)?;
        let hi = hi
            .map(|t| fuel.bind(host.s, model, t, &pairs))
            .transpose()?;
        let candidate = j.filter(|&t| host.s.sort(t) == host.s.sort(lo));
        for index in candidate.into_iter().chain([lo]) {
            let bound = |t| model.eval_bv(host.s, t).ok_or("missing replay index");
            let i = bound(index)?;
            if i.ult(&bound(lo)?) || hi.map(bound).transpose()?.is_some_and(|end| !i.ult(&end)) {
                continue;
            }
            // One simultaneous substitution keeps the index local; no
            // fresh symbolic declaration is needed for a concrete replay.
            pairs.push((u.binder(), index));
            let holds = fuel.bind(host.s, model, u.body(), &pairs)?;
            pairs.pop();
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

pub(super) struct Fuel<'a> {
    attempt: Option<&'a AttemptBudget>,
    start: usize,
    limit: usize,
    spent: usize,
}

impl<'a> Fuel<'a> {
    pub(super) fn new(accounting: &'a Accounting<'_>, limit: usize, start: usize) -> Self {
        let attempt = match accounting {
            Accounting::Attempt(a) => Some(&**a),
            Accounting::SolverLifetime(_) => None,
        };
        Self {
            attempt,
            start,
            limit,
            spent: 0,
        }
    }

    fn fits(&self, s: &Terms, steps: usize, nodes: usize) -> bool {
        steps <= self.limit - self.spent
            && self.attempt.is_none_or(|a| {
                a.preflight(Work {
                    expression_nodes: (s.len() - self.start).saturating_add(nodes) as u64,
                    replay_steps: (self.spent + steps) as u64,
                    ..Work::default()
                })
                .is_ok()
            })
    }

    // General symbolic substitution can expand a single rewrite into
    // many nodes. If the remaining arena need not fit, ground scalar
    // operands first and preflight each constructor independently.
    fn bind(
        &self,
        s: &mut Solver,
        model: &Model,
        root: Term,
        pairs: &[(Term, Term)],
    ) -> Result<Term, String> {
        if pairs.is_empty() {
            return Ok(root);
        }
        if self.fits(s, 0, u32::MAX as usize) {
            return Ok(s.substitute_pairs(&[root], pairs)[0]);
        }
        let order = s.topological(&[root]);
        let mut bound: BTreeMap<_, _> = pairs.iter().copied().collect();
        if !order.iter().any(|t| bound.contains_key(t)) {
            return Ok(root);
        }
        let check = |s: &Terms, n| {
            self.fits(s, 0, n)
                .then_some(())
                .ok_or("entry replay exhausted its expression budget")
        };
        let mut args = Vec::new();
        for t in order {
            let mut value = if let Some(&v) = bound.get(&t) {
                v
            } else if s.args(t).is_empty() {
                t
            } else {
                args.clear();
                args.extend(s.args(t).iter().map(|&a| (a, bound[&a])));
                // Concrete shifts/rotates can split and concatenate two
                // literals. Other scalar folds and unexpanded array ops
                // produce at most one node.
                let split = matches!(
                    s.kind(t),
                    Kind::BvShl | Kind::BvLshr | Kind::BvAshr | Kind::BvRol | Kind::BvRor
                );
                check(s, if split { 3 } else { 1 })?;
                s.substitute_pairs(&[t], &args)[0]
            };
            if s.sort(value).is_bv() && s.bv_value(value).is_none() {
                check(s, 1)?;
                let literal = model.eval_bv(s, value).ok_or("missing replay value")?;
                value = s.bv(literal);
            } else if s.sort(value).is_bool() && s.bool_value(value).is_none() {
                check(s, 1)?;
                let literal = model
                    .eval_bool(s, value)
                    .ok_or("missing replay predicate")?;
                value = s.bool_val(literal);
            }
            bound.insert(t, value);
        }
        Ok(bound[&root])
    }
}

pub(super) fn attempt(
    native: &Native<'_, '_>,
    s: &mut Solver,
    model: &Model,
    diagnostic: &mut Diagnostic,
    requested: &EntryContract,
    j: Option<Term>,
    mut fuel: Fuel<'_>,
) -> usize {
    let result = if !fuel.fits(s, 1, 0) {
        Err("entry replay exhausted its step budget before validation".into())
    } else {
        run(native, s, model, requested, j, &mut fuel)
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
    fuel.spent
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
