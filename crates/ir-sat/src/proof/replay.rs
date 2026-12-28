//! Replay only the model's actual entry projection. The reference interpreter
//! chooses all branches and performs every architectural operation. Cut state
//! and candidate invariants are not an execution oracle.

use super::{Classification, Diagnostic, Procedure, ReplayWitness, State, diagnostic::value};
use crate::word;
use ir_core::{
    ast::{Access, Bits, BlockId, Endian, Term as Terminator, TrapReason},
    provenance::Site,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use sat_smt::{Model, Solver, Term, Terms};

/// Shared original-body replay entry points. `compare` and `cuts` use the
/// native contract host; `entry` and `coupled` use the receipt invocation
/// stack and host. Neither accepts replacement summaries or symbolic states.
pub struct ReplayService;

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

#[derive(Debug)]
pub struct CoupledReplay {
    pub first: crate::receipt::ReplayedRun,
    pub second: crate::receipt::ReplayedRun,
    pub differs: bool,
}

struct Host<'a> {
    plan: &'a Procedure<'a>,
    s: &'a mut Terms,
    model: &'a Model,
    state: State,
    notification: Option<TrapReason>,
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

fn run(
    plan: &Procedure<'_>,
    s: &mut Terms,
    model: &Model,
    requested: Term,
    j: Option<Term>,
    limit: usize,
) -> Result<ReplayWitness, String> {
    if model.eval_bool(s, requested) != Some(true) {
        return Err("model does not satisfy the requested entry domain".into());
    }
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
    };
    let mut remaining = limit;
    let exit_block = loop {
        let block = match machine.site() {
            Some(Site::Term(b) | Site::Inst(b, _)) => b,
            None => return Err("interpreter stopped before exit".into()),
        };
        let update = plan.points.get(&block).filter(|p| !p.updates.is_empty());
        let mut before = None;
        if let Some(point) = update {
            let mut snapshot = host.state.clone();
            for &id in point.state.values.keys() {
                let bits = machine
                    .value(id)
                    .ok_or_else(|| format!("missing replay SSA %{}", id.0))?;
                snapshot.values.insert(id, word::constant(host.s, bits));
            }
            before = Some(snapshot);
        }
        let mut ordinal = 0;
        let result = loop {
            remaining = remaining
                .checked_sub(1)
                .ok_or_else(|| format!("entry replay exhausted {limit} steps at bb{}", block.0))?;
            match machine
                .step_with_branch(&mut host, |branch| ordinal = usize::from(!branch.taken))?
            {
                Step::Advanced(Site::Inst(..)) => {
                    let Some(reason) = host.notification.take() else {
                        continue;
                    };
                    // Op::Trap is a notification, not a terminator. Prefer
                    // the actual paired exit if we can execute it; otherwise
                    // this event alone refutes the no-trap obligation.
                    if remaining != 0
                        && machine.site() == Some(Site::Term(block))
                        && f.blocks[block.0 as usize].term == Terminator::TrapExit(reason)
                    {
                        continue;
                    }
                    return Ok(host.witness(block, "trap unreachable".into(), None, Some(reason)));
                }
                Step::Advanced(Site::Term(_)) => break None,
                Step::Exit(exit) => break Some(exit),
            }
        };
        if let (Some(point), Some(before)) = (update, before) {
            point
                .apply(host.s, &before, ordinal, &mut host.state)
                .map_err(|e| e.to_string())?;
        }
        match result {
            None => continue,
            Some(Exit::Return(bits)) => {
                host.state.returns = bits.iter().map(|v| word::constant(host.s, v)).collect()
            }
            Some(Exit::IndirectJump(address)) => {
                host.state.transfer = Some((
                    host.s.bv_u64(u64::from(address.context.0), 32),
                    host.s.bv_u64(address.pc, 64),
                ))
            }
            Some(Exit::Trap(reason)) => {
                return Ok(host.witness(block, "trap exit unreachable".into(), None, Some(reason)));
            }
            Some(Exit::Call(address)) => {
                return Err(format!(
                    "entry replay requires call dispatch at {:#x}",
                    address.pc
                ));
            }
        }
        break block;
    };
    let pairs = plan.exit.pairs(&host.state).map_err(|e| e.to_string())?;
    let post = plan
        .ensures
        .bind(host.s, &pairs)
        .map_err(|e| e.to_string())?;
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
    Err(
        "entry reached exit without reproducing a postcondition violation at the model index"
            .into(),
    )
}

pub(super) fn attempt(
    plan: &Procedure<'_>,
    s: &mut Solver,
    model: &Model,
    diagnostic: &mut Diagnostic,
    requested: Term,
    j: Option<Term>,
    limit: usize,
) {
    match run(plan, s, model, requested, j, limit) {
        Ok(witness) => {
            diagnostic.classification = Classification::EntryReplayedCounterexample;
            diagnostic.replay = Some(witness);
        }
        Err(reason) => {
            diagnostic.classification = Classification::InconclusiveReplay;
            diagnostic.reason = Some(reason);
        }
    }
}
