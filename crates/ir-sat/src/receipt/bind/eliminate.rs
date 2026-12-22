//! An admitted executable is not a summary. Keep its exact, closed proof and
//! the interface it proved together, and lend them only to the actual site.
use super::*;
use crate::spec::{self, BinaryExit, Contract, Output};
use arch_common::call::ReturnStorage;
use sat_smt::Terms;

#[derive(Debug)]
pub(in crate::receipt) struct Producer {
    checked: Checked<Executable, Closed>,
    interface: Arc<interface::Interface>,
    address: AddressRule,
    omitted: BTreeSet<RegId>,
    input_events: bool,
}

impl Producer {
    pub(in crate::receipt) fn checked(
        source: &Checked<Executable, Closed>, interface: &Arc<interface::Interface>,
        contract: &Contract, observation: &Observation,
    ) -> Option<Self> {
        let claim = source.statement().claim();
        let evidence = source.evidence();
        if claim.exits.termination != Termination::Total
            || !matches!(claim.effects.control, ControlEffect::Closed(_))
            || !evidence.premises().is_empty()
            || ![ObligationKind::Control, ObligationKind::Frame, ObligationKind::Exit,
                ObligationKind::Coverage, ObligationKind::Fault, ObligationKind::Trace, ObligationKind::Postcondition]
                .iter().all(|kind| evidence.obligations().iter().any(|o| &o.kind == kind))
            || !matches!((contract.binary_exit, claim.exits.boundary),
                (BinaryExit::Return, None) | (BinaryExit::MachineReturn, Some(_)))
            || !contract.binary_args.is_empty() || contract.site_axioms.is_some()
            || observation.host.address != contract.address_rule()
            || contract.outputs.iter().any(|(out, rhs)| matches!(out, Output::Return(_)) || !matches!(rhs, Output::Return(_)))
            || spec::pure_acyclic(interface.spec.function()).is_err()
        { return None; }
        // Non-writes are preservation by construction, including across nested
        // calls. A Defined effect by itself is never an equality theorem.
        let mut omitted = BTreeSet::new();
        let mut input_events = false;
        let nested = contract.calls.iter().flat_map(|plan| plan.bodies.programs.values().map(|p| p.original().function()));
        for f in std::iter::once(claim.model.function()).chain(nested) {
            for i in f.blocks.iter().flat_map(|b| &b.insts) {
                match i.op {
                    Op::WriteReg(r, _) => { omitted.insert(r); }
                    Op::ReadInput(0, Width::B16) if contract.symbolic_undefined_flags => input_events = true,
                    Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Observe(_) | Op::Havoc(_) => return None,
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
                    | Op::ReadMem(_) | Op::WriteMem(_) | Op::Trap(_) => (),
                }
            }
        }
        for r in &contract.preserved { omitted.remove(r); }
        for (out, _) in &contract.outputs {
            if let Output::Register(r) = out { omitted.remove(r); }
        }
        if let Some(machine) = contract.machine.as_ref().and_then(Program::machine_body) {
            omitted.remove(&machine.sp);
        }
        Some(Self { checked: source.retain(), interface: Arc::clone(interface), address: observation.host.address, omitted, input_events })
    }

    pub(super) fn authorize<'a>(&'a self, owner: &'a OriginalBodies, site: &'a Invocation,
        entry: Snapshot<'a>, mut live: impl Iterator<Item = RegId>, hidden_inputs: bool,
    ) -> Result<Elimination<'a>, &'static str> {
        let claim = self.checked.statement().claim();
        let program = &owner.programs[&site.site().linked_target];
        if !std::ptr::eq(claim.model.as_ref(), program.original()) || claim.exits.boundary != site.boundary().return_boundary
            || self.address != owner.observation.host.address || self.input_events && !hidden_inputs {
            return Err("observer_mismatch");
        }
        if !self.interface.contract.registers.keys().all(|r| entry.regs.contains_key(r)) {
            return Err("missing_input");
        }
        if live.any(|r| self.omitted.contains(&r)) { return Err("live_clobber"); }
        Ok(Elimination { producer: self, site, entry, owner })
    }
}

pub(crate) struct Snapshot<'a> {
    pub regs: &'a transition::Bank,
    pub ram: Term,
    pub path: Term,
}

/// No Clone, public constructor, wire representation or detached lookup by key.
/// The snapshot includes the raw link/return slot and SP, after CALL setup.
pub(crate) struct Elimination<'a> {
    producer: &'a Producer,
    site: &'a Invocation,
    owner: &'a OriginalBodies,
    pub entry: Snapshot<'a>,
}

impl Elimination<'_> {
    pub(crate) fn contract(&self) -> &Contract { &self.producer.interface.contract }
    pub(crate) fn footprint(&self, write: bool) -> &[ByteSpan] {
        let effects = &self.producer.checked.statement().claim().effects;
        let bounds = if write {
            match &effects.writes { WriteEffect::Preserve => return &[], WriteEffect::MayWrite(b) => b }
        } else { &effects.reads };
        match bounds {
            ByteFootprint::Empty => &[], ByteFootprint::Bounded(spans) => spans,
            ByteFootprint::All => unreachable!("only precise producer bounds"),
        }
    }
    pub(crate) fn evaluate(&self, s: &mut Terms, args: &[Term]) -> Result<Vec<(Output, Term)>, String> {
        let values = spec::apply_pure(s, self.producer.interface.spec.function(), args)?;
        let mut results = Vec::with_capacity(self.contract().outputs.len() + 1);
        for &(to, rhs) in &self.contract().outputs {
            let Output::Return(n) = rhs else { unreachable!("checked scalar mapping") };
            results.push((to, values[n]));
        }
        let program = &self.owner.programs[&self.site.site().linked_target];
        if let Some(machine) = program.machine_body() {
            let sp = self.entry.regs[&machine.sp];
            let after = match self.site.boundary().return_boundary.expect("machine call").storage() {
                ReturnStorage::Stack { adjust, .. } => transition::memory::add(s, sp, adjust.into()),
                ReturnStorage::Link { .. } => sp,
            };
            results.push((Output::Register(machine.sp), after));
        }
        Ok(results)
    }

    /// Project an immutable, descriptive record after the call site decision.
    /// Does not expose `Elimination<'_>` or grant proof authority.
    pub(crate) fn describe(
        &self,
        caller_entry: Address,
        call_block: BlockId,
        guard_status: GuardStatus,
        original_used: bool,
    ) -> ApplicationRecord {
        let statement = self.producer.checked.statement();
        let claim = statement.claim();
        ApplicationRecord::new(
            statement.subject().id(),
            caller_entry,
            call_block,
            self.site.site().linked_target,
            self.producer.address,
            self.producer.checked.evidence().premises().clone(),
            guard_status,
            claim.exits.termination,
            claim.effects.reads.clone(),
            claim.effects.writes.clone(),
            original_used,
        )
    }
}

impl CallPlan {
    pub(crate) fn authorize<'a>(&'a self, at: Address, block: BlockId, entry: Snapshot<'a>,
        live: &BTreeSet<RegId>, contract: &Contract,
    ) -> Result<Elimination<'a>, &'static str> {
        let site = self.site(at, block).ok_or("unbound_site")?;
        let producer = site.producer.as_ref().ok_or("ineligible_producer")?;
        if producer.address != contract.address_rule() || producer.interface.contract.binary_bus != contract.binary_bus {
            return Err("address_mismatch");
        }
        producer.authorize(&self.bodies, &site.invocation, entry, live.iter().copied(), contract.symbolic_undefined_flags)
    }

    pub(crate) fn guard_registers(&self, at: Address, block: BlockId) -> impl Iterator<Item = RegId> {
        self.site(at, block).and_then(|b| b.producer.as_ref()).into_iter()
            .flat_map(|p| p.interface.contract.registers.keys().copied())
    }
}
