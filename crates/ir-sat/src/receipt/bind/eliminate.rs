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
    /// Registers that `claim.model` (or a nested callee) may read before a
    /// guaranteed full-width write. Required in `entry.regs` so elimination
    /// never succeeds where `force_original` would drop a path on a missing
    /// `Op::ReadReg`.
    read_before_write: BTreeSet<RegId>,
    input_events: bool,
}

/// Conservative backward may-read-before-full-write over one function's CFG.
/// At each `Term::Call`, looks up the callee's summarized read-before-write set
/// via `call_reads`, or falls back to `fallback_reads` if the site is unbound.
fn may_read_before_full_write(
    f: &Function,
    widths: Option<&BTreeMap<RegId, Width>>,
    mut call_reads: impl FnMut(BlockId) -> BTreeSet<RegId>,
) -> BTreeSet<RegId> {
    let n = f.blocks.len();
    if n == 0 {
        return BTreeSet::new();
    }
    let mut preds = vec![Vec::new(); n];
    let mut block_reads = vec![BTreeSet::new(); n];
    let mut block_kills = vec![BTreeSet::new(); n];
    for (idx, b) in f.blocks.iter().enumerate() {
        for edge in b.term.edges() {
            preds[edge.block.0 as usize].push(idx);
        }
        let reads = &mut block_reads[idx];
        let kills = &mut block_kills[idx];
        if matches!(b.term, ir_core::ast::Term::Call { .. }) {
            reads.extend(call_reads(BlockId(idx as u32)));
        }
        for inst in b.insts.iter().rev() {
            match inst.op {
                Op::ReadReg(r, _) => {
                    reads.insert(r);
                }
                Op::WriteReg(r, w) if widths.is_none_or(|m| m.get(&r) == Some(&w)) => {
                    reads.remove(&r);
                    kills.insert(r);
                }
                Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Fp(_)
                | Op::ReadMem(_)
                | Op::WriteMem(_)
                | Op::ReadInput(..)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Barrier(_)
                | Op::Observe(_)
                | Op::Havoc(_)
                | Op::Trap(_)
                | Op::WriteReg(..) => (),
            }
        }
    }
    let mut live_in = vec![BTreeSet::new(); n];
    let mut work: std::collections::VecDeque<_> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let mut next = block_reads[i].clone();
        for edge in f.blocks[i].term.edges() {
            for r in &live_in[edge.block.0 as usize] {
                if !block_kills[i].contains(r) {
                    next.insert(*r);
                }
            }
        }
        let old = live_in[i].len();
        live_in[i].append(&mut next);
        if live_in[i].len() != old {
            for &pred in &preds[i] {
                if !std::mem::replace(&mut queued[pred], true) {
                    work.push_back(pred);
                }
            }
        }
    }
    live_in.into_iter().next().unwrap_or_default()
}

/// Compute per-callee may-read-before-full-write sets excluding `plan.root()`.
fn compute_read_before_write(
    root: &Function,
    root_widths: Option<&BTreeMap<RegId, Width>>,
    calls: Option<&CallPlan>,
) -> BTreeSet<RegId> {
    let Some(plan) = calls else {
        return may_read_before_full_write(root, root_widths, |_| BTreeSet::new());
    };
    let plan_root = plan.root();
    let mut fallback_reads = BTreeSet::new();
    for (&at, p) in &plan.bodies.programs {
        if at == plan_root {
            continue;
        }
        for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, _) = i.op {
                fallback_reads.insert(r);
            }
        }
    }
    let mut callee_reads: BTreeMap<Address, BTreeSet<RegId>> = BTreeMap::new();
    loop {
        let mut changed = false;
        for (&at, p) in &plan.bodies.programs {
            if at == plan_root {
                continue;
            }
            let widths = p.machine_body().map(|m| &m.registers);
            let next = may_read_before_full_write(p.original().function(), widths, |block| {
                plan.site(at, block)
                    .and_then(|s| callee_reads.get(&s.program.entry()).cloned())
                    .unwrap_or_else(|| fallback_reads.clone())
            });
            if callee_reads.get(&at) != Some(&next) {
                callee_reads.insert(at, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    may_read_before_full_write(root, root_widths, |block| {
        plan.site(plan_root, block)
            .and_then(|s| callee_reads.get(&s.program.entry()).cloned())
            .unwrap_or_else(|| fallback_reads.clone())
    })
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
        let nested = contract.calls.iter().flat_map(|plan| {
            let root = plan.root();
            plan.bodies.programs.iter().filter(move |&(&at, _)| at != root).map(|(_, p)| p.original().function())
        });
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
        let widths = contract.machine.as_ref().and_then(Program::machine_body).map(|m| &m.registers);
        let read_before_write = compute_read_before_write(claim.model.function(), widths, contract.calls.as_deref());
        for r in &contract.preserved { omitted.remove(r); }
        for (out, _) in &contract.outputs {
            if let Output::Register(r) = out { omitted.remove(r); }
        }
        if let Some(machine) = contract.machine.as_ref().and_then(Program::machine_body) {
            omitted.remove(&machine.sp);
        }
        Some(Self {
            checked: source.retain(),
            interface: Arc::clone(interface),
            address: observation.host.address,
            omitted,
            read_before_write,
            input_events,
        })
    }

    pub(super) fn materializes(&self, reg: RegId) -> bool {
        let c = &self.interface.contract;
        c.outputs.iter().any(|(out, _)| matches!(out, Output::Register(r) if *r == reg))
            || c.machine.as_ref().and_then(Program::machine_body).is_some_and(|m| m.sp == reg)
    }

    pub(super) fn required_entry_registers(&self) -> BTreeSet<RegId> {
        let mut regs = self.read_before_write.clone();
        let c = &self.interface.contract;
        // Constrained entry-register guards genuinely read the register value.
        // Unconstrained `WordInit::Full(_)` entries are skipped by `child_guard`
        // and only demanded if read before a full-width kill (`read_before_write`)
        // or referenced by `spec_args`, `regions`, `outputs`, footprints,
        // `requires`, or `machine.sp`.
        for (&r, init) in &c.registers {
            if !matches!(init, crate::spec::WordInit::Full(_)) {
                regs.insert(r);
            }
        }
        let add_span = |regs: &mut BTreeSet<RegId>, span: &ByteSpan| {
            if let Base::EntryReg(r) = span.base {
                regs.insert(r);
            }
        };
        for src in &c.spec_args {
            match src {
                crate::spec::Source::Register(r) => { regs.insert(*r); }
                crate::spec::Source::Memory(w) => add_span(&mut regs, &w.span),
                crate::spec::Source::Constant(_) => {}
            }
        }
        for region in &c.regions {
            add_span(&mut regs, &region.span);
        }
        let effects = &self.checked.statement().claim().effects;
        for bounds in [&effects.reads, match &effects.writes { WriteEffect::Preserve => &ByteFootprint::Empty, WriteEffect::MayWrite(b) => b }] {
            if let ByteFootprint::Bounded(spans) = bounds {
                for span in spans {
                    add_span(&mut regs, span);
                }
            }
        }
        for (out, _) in &c.outputs {
            if let Output::Memory(w) = out {
                add_span(&mut regs, &w.span);
            }
        }
        if let Some(pre) = &c.requires {
            for req in &pre.conjuncts {
                let Requirement::Predicate(pred) = req else { continue };
                for arg in pred.arguments() {
                    match arg {
                        ValueSource::Register { when: Moment::Entry, reg } => { regs.insert(*reg); }
                        ValueSource::Bytes { when: Moment::Entry, range, .. } => add_span(&mut regs, range),
                        ValueSource::Constant(_)
                        | ValueSource::Register { when: Moment::Exit, .. }
                        | ValueSource::Bytes { when: Moment::Exit, .. }
                        | ValueSource::Parameter(_) => {}
                    }
                }
            }
        }
        if let Some(machine) = c.machine.as_ref().and_then(Program::machine_body) {
            regs.insert(machine.sp);
        }
        regs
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
        if !self.required_entry_registers().iter().all(|r| entry.regs.contains_key(r)) {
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
        let regs = self
            .site(at, block)
            .and_then(|b| b.producer.as_ref())
            .map(|p| p.required_entry_registers())
            .unwrap_or_default();
        regs.into_iter()
    }
}
