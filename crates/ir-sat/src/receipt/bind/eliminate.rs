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
        self.required_entry_registers_metered(&mut |_| Some(()))
            .expect("unbounded walk cannot fail")
    }

    pub(super) fn required_entry_registers_metered(
        &self,
        spend: &mut impl FnMut(usize) -> Option<()>,
    ) -> Option<BTreeSet<RegId>> {
        spend(self.read_before_write.len())?;
        let mut regs = self.read_before_write.clone();
        let c = &self.interface.contract;
        // Constrained entry-register guards genuinely read the register value.
        // Unconstrained `WordInit::Full(_)` entries are skipped by `child_guard`
        // and only demanded if read before a full-width kill (`read_before_write`)
        // or referenced by `spec_args`, `regions`, `outputs`, footprints,
        // `requires`, or `machine.sp`.
        spend(c.registers.len())?;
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
        spend(c.spec_args.len())?;
        for src in &c.spec_args {
            match src {
                crate::spec::Source::Register(r) => { regs.insert(*r); }
                crate::spec::Source::Memory(w) => add_span(&mut regs, &w.span),
                crate::spec::Source::Constant(_) => {}
            }
        }
        spend(c.regions.len())?;
        for region in &c.regions {
            add_span(&mut regs, &region.span);
        }
        let effects = &self.checked.statement().claim().effects;
        for bounds in [&effects.reads, match &effects.writes { WriteEffect::Preserve => &ByteFootprint::Empty, WriteEffect::MayWrite(b) => b }] {
            if let ByteFootprint::Bounded(spans) = bounds {
                spend(spans.len())?;
                for span in spans {
                    add_span(&mut regs, span);
                }
            }
        }
        spend(c.outputs.len())?;
        for (out, _) in &c.outputs {
            if let Output::Memory(w) = out {
                add_span(&mut regs, &w.span);
            }
        }
        if let Some(pre) = &c.requires {
            spend(pre.conjuncts.len())?;
            for req in &pre.conjuncts {
                let Requirement::Predicate(pred) = req else { continue };
                spend(pred.arguments().len())?;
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
        Some(regs)
    }

    pub(super) fn authorize_scalar<'a>(
        &'a self,
        owner: &'a OriginalBodies,
        site: &'a Invocation,
        entry: Snapshot<'a>,
        live: impl FnOnce() -> Option<Demand>,
        s: &Terms,
        ctx: ScalarContext,
    ) -> Result<ScalarProjection<'a>, &'static str> {
        use crate::spec::Bus;
        if ctx.canonical_48 || owner.observation.host.address != AddressRule::Flat64 {
            return Err("canonical_address");
        }
        if ctx.private_stack || owner.observation.host.stack != StackPolicy::Flat {
            return Err("private_stack");
        }
        if ctx.has_overlay {
            return Err("overlay");
        }
        let program = ctx.call.program(owner, site)?;
        let claim = self.checked.statement().claim();
        let evidence = self.checked.evidence();
        let c = &self.interface.contract;
        if ctx.machine_call
            || program.machine_body().is_some()
            || !matches!(program.origin(), Origin::SuppliedIr { .. })
            || c.machine.is_some()
            || c.binary_exit != BinaryExit::Return
            || claim.exits.boundary.is_some()
        {
            return Err("machine_activation");
        }
        if c.binary_bus != Bus::Flat
            || self.address != AddressRule::Flat64
            || c.address_rule() != AddressRule::Flat64
        {
            return Err("address_mismatch");
        }
        if claim.exits.termination != Termination::Total
            || !matches!(claim.effects.control, ControlEffect::Closed(_))
            || !evidence.premises().is_empty()
        {
            return Err("not_closed_total");
        }
        if self.input_events || c.symbolic_undefined_flags {
            return Err("eventful_callee");
        }
        if c.calls.is_some() {
            return Err("nested_call");
        }
        if c.requires.is_some() {
            return Err("precondition");
        }
        if c.dynamic_layout() {
            return Err("dynamic_layout");
        }
        for block in &claim.model.function().blocks {
            for inst in &block.insts {
                match inst.op {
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
                    | Op::ReadReg(..)
                    | Op::WriteReg(..) => (),
                    Op::ReadMem(_) | Op::WriteMem(_) => return Err("memory_effect"),
                    Op::ReadInput(..)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..)
                    | Op::Barrier(_)
                    | Op::Observe(_)
                    | Op::Havoc(_) => return Err("eventful_callee"),
                    Op::Trap(_) => return Err("trap_op"),
                    Op::Fp(_) => return Err("unmodeled_op"),
                }
            }
            match block.term {
                ir_core::ast::Term::Jump(_)
                | ir_core::ast::Term::BranchIf { .. }
                | ir_core::ast::Term::Return(_) => (),
                ir_core::ast::Term::Call { .. } => return Err("nested_call"),
                ir_core::ast::Term::IndirectJump { .. } | ir_core::ast::Term::TrapExit(_) => {
                    return Err("non_scalar_exit");
                }
            }
        }
        if !c.regions.is_empty()
            || claim.effects.reads != ByteFootprint::Empty
            || claim.effects.writes != WriteEffect::Preserve
        {
            return Err("memory_effect");
        }
        if c.registers.values().any(|init| !matches!(init, spec::WordInit::Full(_))) {
            return Err("conditional_register");
        }
        self.authorize_registers(owner, site, entry, live, s)
    }

    /// The producer constructor requires a closed, total proof including
    /// control, coverage, frame, exit, fault, trace and postcondition. Narrow
    /// that capability to this exact machine and its single ABI read. The
    /// returned candidate still owes the host the dynamic entry guard.
    pub(super) fn authorize_machine_leaf<'a>(
        &'a self, owner: &'a OriginalBodies, site: &'a Invocation, entry: Snapshot<'a>,
        live: impl FnOnce() -> Option<Demand>, s: &Terms, ctx: ScalarContext,
    ) -> Result<ScalarProjection<'a>, &'static str> {
        use ir_core::ast::{Endian, Term as Exit, TrapReason};
        let program = ctx.call.program(owner, site)?;
        let c = &self.interface.contract;
        let claim = self.checked.statement().claim();
        let body = program.machine_body().ok_or("machine_activation")?;
        if !ctx.machine_call || program.machine() != MachineKind::X86SysVElf64
            || c.binary_exit != BinaryExit::MachineReturn || c.binary_bus != spec::Bus::Flat
            || c.machine.as_ref().is_none_or(|p| !std::ptr::eq(p.original(), program.original()))
            || body.home != 0
            || !matches!(program.boundary().map(|b| b.storage()),
                Some(ReturnStorage::Stack { sp, offset: 0, width: Width::B64, adjust: 8, endian: Endian::Little })
                    if sp == body.sp)
        {
            return Err("machine_abi");
        }
        if !ctx.canonical_48 || self.address != AddressRule::X86Canonical48 || c.address_rule() != self.address {
            return Err("address_mismatch");
        }
        if !ctx.private_stack || !matches!(owner.observation.host.stack,
            StackPolicy::HiddenWindow { sp, below, .. } if sp == body.sp && below.get() >= 8)
        {
            return Err("private_stack");
        }
        if self.input_events { return Err("eventful_callee"); }
        if c.calls.is_some() || !body.calls.is_empty() { return Err("nested_call"); }
        if let Some(pre) = &c.requires {
            for requirement in &pre.conjuncts {
                let Requirement::Predicate(p) = requirement else { return Err("precondition") };
                if !p.arguments().iter().all(|arg| matches!(arg,
                    ValueSource::Constant(_) | ValueSource::Register { when: Moment::Entry, .. }))
                {
                    return Err("precondition");
                }
            }
        }
        if c.outputs.iter().any(|(out, _)| matches!(out, Output::Register(r) if *r == body.sp)) {
            return Err("stack_output");
        }
        let slot = |span: &ByteSpan| span.base == Base::EntrySp && span.displacement == 0 && span.len.get() == 8;
        if !matches!(c.regions.as_slice(), [r] if slot(&r.span) && r.kind == spec::RegionKind::Ram
            && r.bytes.iter().all(|b| b.free == 255))
            || claim.effects.writes != WriteEffect::Preserve
            || !matches!(&claim.effects.reads, ByteFootprint::Bounded(spans)
                if !spans.is_empty() && spans.iter().all(slot))
        {
            return Err("memory_effect");
        }
        let mut returns = false;
        // A lossless memory instruction has a separate address-trap block,
        // often visited before the access. Diagnose the actual memory effect
        // independently of block order, without licensing its trap.
        let mut forbidden_trap = false;
        for (i, block) in claim.model.function().blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            let ret = body.ordinary_ret(Site::Term(id));
            match block.term {
                Exit::Jump(_) | Exit::BranchIf { .. } => (),
                Exit::IndirectJump { .. } if ret => returns = true,
                // LOSSLESS x86 RET raises #GP (2) or #SS (3) on bad addresses.
                // Only those authenticated guards, not arbitrary Arch traps,
                // are covered by the canonical slot and token obligation.
                Exit::TrapExit(TrapReason::Arch(2 | 3)) if ret && block.insts.len() == 1 => (),
                Exit::TrapExit(_) => forbidden_trap = true,
                Exit::Call { .. } => return Err("nested_call"),
                Exit::Return(_) | Exit::IndirectJump { .. } => return Err("non_abi_return"),
            }
            for (j, inst) in block.insts.iter().enumerate() {
                let from_ret = || body.ordinary_ret(Site::Inst(id, j));
                match inst.op {
                    Op::ReadMem(a) if from_ret() && a.width == Width::B64
                        && a.endian == Endian::Little && a.align == 1 => (),
                    Op::ReadMem(_) | Op::WriteMem(_) => return Err("memory_effect"),
                    Op::Trap(reason @ TrapReason::Arch(2 | 3)) if from_ret() && ret
                        && block.term == Exit::TrapExit(reason) => (),
                    Op::Trap(_) => forbidden_trap = true,
                    Op::WriteReg(r, _) if r == body.sp && !from_ret() => return Err("stack_output"),
                    Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..)
                    | Op::Observe(_) | Op::Havoc(_) | Op::Barrier(_) => return Err("eventful_callee"),
                    Op::Fp(_) => return Err("unmodeled_op"),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::ReadReg(..) | Op::WriteReg(..) => (),
                }
            }
        }
        if forbidden_trap { return Err("trap_op"); }
        if !returns { return Err("non_abi_return"); }
        self.authorize_registers(owner, site, entry, live, s)
    }

    fn authorize_registers<'a>(
        &'a self, owner: &'a OriginalBodies, site: &'a Invocation, entry: Snapshot<'a>,
        live: impl FnOnce() -> Option<Demand>, s: &Terms,
    ) -> Result<ScalarProjection<'a>, &'static str> {
        use spec::Source;
        let c = &self.interface.contract;
        let spec_fn = self.interface.spec.function();
        // `apply_pure` lowers every reachable block regardless of constant-false
        // branches. Preflight `word.rs` width-sensitive expansions and total
        // estimated lowering cost before allocating any terms or running liveness.
        if !spec_lowering_supported(spec_fn, c) {
            return Err("spec_lowering_unsupported");
        }
        if c.spec_args.len() != spec_fn.params.len() {
            return Err("width_mismatch");
        }
        for src in &c.spec_args {
            match src {
                Source::Constant(_) | Source::Register(_) => (),
                Source::Memory(_) => return Err("memory_effect"),
            }
        }
        let mut out_regs = BTreeSet::new();
        for &(out, rhs) in &c.outputs {
            let (Output::Register(r), Output::Return(idx)) = (out, rhs) else {
                return Err("memory_output");
            };
            if idx >= spec_fn.returns.len() || !out_regs.insert(r) {
                return Err("width_mismatch");
            }
        }
        // Check body identity, inputs, and widths before invoking bounded liveness.
        let elimination = self.authorize(owner, site, entry, std::iter::empty(), false)?;
        let entry = &elimination.entry;
        for (&r, init) in &c.registers {
            let Some(&term) = entry.regs.get(&r) else {
                return Err("missing_input");
            };
            if s.width(term) != u32::from(init.width().bits()) {
                return Err("width_mismatch");
            }
        }
        for (src, param) in c.spec_args.iter().zip(&spec_fn.params) {
            let want = u32::from(param.width.bits());
            match src {
                Source::Constant(bits) if u32::from(bits.width().bits()) == want => (),
                Source::Register(r) if entry.regs.get(r).is_some_and(|&t| s.width(t) == want) => (),
                Source::Constant(_) | Source::Register(_) | Source::Memory(_) => {
                    return Err("width_mismatch");
                }
            }
        }
        for &(out, rhs) in &c.outputs {
            let (Output::Register(r), Output::Return(idx)) = (out, rhs) else {
                return Err("memory_output");
            };
            let want = u32::from(spec_fn.returns[idx].bits());
            if entry.regs.get(&r).is_none_or(|&t| s.width(t) != want) {
                return Err("width_mismatch");
            }
        }
        let demand = if self.omitted.is_empty() {
            Demand::empty()
        } else {
            live().ok_or("liveness_budget")?
        };
        if self.omitted.iter().any(|&r| demand.contains(r)) { return Err("live_clobber"); }
        Ok(ScalarProjection { elimination })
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

/// Cofinite register-demand set over the register universe.
/// `All { except }` represents `Universe \ except`, keeping host-event blocks
/// (`All { except: {} }`) O(1) in memory and union time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Demand {
    Set(BTreeSet<RegId>),
    All { except: BTreeSet<RegId> },
}

impl Demand {
    pub(super) fn empty() -> Self {
        Self::Set(BTreeSet::new())
    }

    pub(super) fn all() -> Self {
        Self::All { except: BTreeSet::new() }
    }

    pub(super) fn contains(&self, reg: RegId) -> bool {
        match self {
            Self::Set(set) => set.contains(&reg),
            Self::All { except } => !except.contains(&reg),
        }
    }

    pub(super) fn insert(&mut self, reg: RegId) {
        match self {
            Self::Set(set) => {
                set.insert(reg);
            }
            Self::All { except } => {
                except.remove(&reg);
            }
        }
    }

    pub(super) fn remove(&mut self, reg: RegId) {
        match self {
            Self::Set(set) => {
                set.remove(&reg);
            }
            Self::All { except } => {
                except.insert(reg);
            }
        }
    }

    pub(super) fn extend_set(&mut self, regs: &BTreeSet<RegId>) {
        match self {
            Self::Set(set) => set.extend(regs.iter().copied()),
            Self::All { except } => {
                for r in regs {
                    except.remove(r);
                }
            }
        }
    }

    pub(super) fn cost(&self) -> usize {
        match self {
            Self::Set(set) => set.len(),
            Self::All { except } => except.len(),
        }
    }

    pub(super) fn without(&self, kill: &BTreeSet<RegId>, spend: &mut impl FnMut(usize) -> Option<()>) -> Option<Self> {
        spend(self.cost().saturating_add(kill.len()))?;
        Some(match self {
            Self::Set(set) => Self::Set(set.difference(kill).copied().collect()),
            Self::All { except } => Self::All {
                except: except.union(kill).copied().collect(),
            },
        })
    }

    pub(super) fn intersect(&self, other: &Self, spend: &mut impl FnMut(usize) -> Option<()>) -> Option<Self> {
        spend(self.cost().saturating_add(other.cost()))?;
        Some(match (self, other) {
            (Self::Set(a), Self::Set(b)) => Self::Set(a.intersection(b).copied().collect()),
            (Self::Set(a), Self::All { except }) => Self::Set(a.difference(except).copied().collect()),
            (Self::All { except }, Self::Set(b)) => Self::Set(b.difference(except).copied().collect()),
            (Self::All { except: a }, Self::All { except: b }) => Self::All {
                except: a.union(b).copied().collect(),
            },
        })
    }

    pub(super) fn union_with(&mut self, other: &Self, spend: &mut impl FnMut(usize) -> Option<()>) -> Option<bool> {
        spend(self.cost().saturating_add(other.cost()))?;
        Some(match (self, other) {
            (Self::Set(a), Self::Set(b)) => {
                let before = a.len();
                a.extend(b.iter().copied());
                a.len() != before
            }
            (slot @ Self::Set(_), Self::All { except: eb }) => {
                let Self::Set(a) = slot else { unreachable!() };
                let except: BTreeSet<RegId> = eb.difference(a).copied().collect();
                *slot = Self::All { except };
                true
            }
            (Self::All { except: ea }, Self::Set(b)) => {
                let before = ea.len();
                for r in b {
                    ea.remove(r);
                }
                ea.len() != before
            }
            (Self::All { except: ea }, Self::All { except: eb }) => {
                let before = ea.len();
                ea.retain(|r| eb.contains(r));
                ea.len() != before
            }
        })
    }
}

const MAX_SPEC_WIDTH: u32 = 512;
const MAX_WIDTH_LINEAR_OP: u32 = 256;
const MAX_SPEC_LOWERING_COST: u64 = 16_384;
const MAX_SPEC_LOWERING_LIMBS: u64 = 16_384;

fn bv_limbs(width: u32) -> u64 {
    u64::from(width.div_ceil(64))
}

fn charge_spec(total_cost: &mut u64, total_limbs: &mut u64, cost: u64, limbs: u64) -> bool {
    let Some(next_cost) = total_cost.checked_add(cost) else { return false };
    let Some(next_limbs) = total_limbs.checked_add(limbs) else { return false };
    if next_cost > MAX_SPEC_LOWERING_COST || next_limbs > MAX_SPEC_LOWERING_LIMBS {
        return false;
    }
    *total_cost = next_cost;
    *total_limbs = next_limbs;
    true
}

fn binary_lowering_cost(op: ir_core::ast::Binary, limbs: u64) -> u64 {
    match op {
        ir_core::ast::Binary::Mul
        | ir_core::ast::Binary::UDiv
        | ir_core::ast::Binary::SDiv
        | ir_core::ast::Binary::URem
        | ir_core::ast::Binary::SRem
        | ir_core::ast::Binary::Rol
        | ir_core::ast::Binary::Ror => limbs.saturating_mul(limbs).max(2),
        ir_core::ast::Binary::Add
        | ir_core::ast::Binary::Sub
        | ir_core::ast::Binary::And
        | ir_core::ast::Binary::Or
        | ir_core::ast::Binary::Xor
        | ir_core::ast::Binary::Shl
        | ir_core::ast::Binary::LShr
        | ir_core::ast::Binary::AShr
        | ir_core::ast::Binary::Eq
        | ir_core::ast::Binary::Ne
        | ir_core::ast::Binary::ULt
        | ir_core::ast::Binary::ULe
        | ir_core::ast::Binary::SLt
        | ir_core::ast::Binary::SLe => limbs.max(2),
    }
}

/// Preflight pure-spec lowering before allocating any `sat-smt` terms:
/// - enforces a single scalar width cap (`MAX_SPEC_WIDTH = 512`, <= 8 limbs) on
///   every param, return, block param, result, operand/constant, and `spec_args`
///   constant (which also excludes `Adc`/`Sbb` >= `sat_smt::MAX_WIDTH`);
/// - bounds width-linear ops (`Popcnt`, `Clz`, `Ctz`, `LaneMap`, `ByteSelect`),
///   quadratic-limb ops (`Mul`/`Div`/`Rem`/`Rol`/`Ror`, including inside
///   `LaneMap`), and `Select`/`ZExt`/`SExt`/`Concat` leaf fanout across RPO.
fn spec_lowering_supported(spec_fn: &Function, c: &Contract) -> bool {
    // All predicates and the output formula share one lowering allowance.
    let mut spent = (0, 0);
    if let Some(pre) = &c.requires {
        for requirement in &pre.conjuncts {
            let Requirement::Predicate(pred) = requirement else { return false };
            let constants = pred.arguments().iter().filter_map(|arg| {
                if let ValueSource::Constant(bits) = arg { Some(bits.width()) } else { None }
            });
            if !formula_fits(pred.body().function(), constants, &mut spent) { return false; }
        }
    }
    let constants = c.spec_args.iter().filter_map(|src| {
        if let spec::Source::Constant(bits) = src { Some(bits.width()) } else { None }
    });
    formula_fits(spec_fn, constants, &mut spent)
}

fn formula_fits(spec_fn: &Function, constants: impl Iterator<Item = Width>, spent: &mut (u64, u64)) -> bool {
    let (mut total_cost, mut total_limbs) = *spent;
    let check_width = |w: Width| -> bool { u32::from(w.bits()) <= MAX_SPEC_WIDTH };
    let charge_operand = |cost: &mut u64, limbs: &mut u64, op: &ir_core::ast::Operand| -> bool {
        match op {
            ir_core::ast::Operand::Imm(bits) => {
                let w = u32::from(bits.width().bits());
                w <= MAX_SPEC_WIDTH && charge_spec(cost, limbs, 1, bv_limbs(w))
            }
            ir_core::ast::Operand::Value(_) => charge_spec(cost, limbs, 1, 0),
        }
    };
    for &w in spec_fn.params.iter().map(|p| &p.width).chain(&spec_fn.returns) {
        if !check_width(w) || !charge_spec(&mut total_cost, &mut total_limbs, 1, bv_limbs(u32::from(w.bits()))) {
            return false;
        }
    }
    for width in constants {
        let w = u32::from(width.bits());
        if w > MAX_SPEC_WIDTH || !charge_spec(&mut total_cost, &mut total_limbs, 1, bv_limbs(w)) {
            return false;
        }
    }
    // Verify widths on every block, even unreachable ones.
    for block in &spec_fn.blocks {
        if block.params.iter().any(|p| !check_width(p.width)) {
            return false;
        }
        for inst in &block.insts {
            if inst.results.iter().any(|r| !check_width(r.width)) {
                return false;
            }
            match &inst.op {
                Op::Const(bits) if !check_width(bits.width()) => return false,
                Op::Extract { width, .. } | Op::ZExt(width) | Op::SExt(width) | Op::Trunc(width)
                    if !check_width(*width) =>
                {
                    return false;
                }
                Op::LaneMap { lane, .. } if !check_width(*lane) => return false,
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
                | Op::ByteSelect => (),
                Op::Fp(_)
                | Op::ReadReg(..)
                | Op::WriteReg(..)
                | Op::ReadMem(_)
                | Op::WriteMem(_)
                | Op::ReadInput(..)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Barrier(_)
                | Op::Observe(_)
                | Op::Havoc(_)
                | Op::Trap(_) => return false,
            }
        }
    }
    let rank = crate::frontier::rpo_ranks(spec_fn);
    let mut order: Vec<usize> = (0..spec_fn.blocks.len())
        .filter(|&b| rank[b] < spec_fn.blocks.len())
        .collect();
    order.sort_by_key(|&b| rank[b]);
    let mut leaves: BTreeMap<ir_core::ast::ValueId, u64> = spec_fn
        .params
        .iter()
        .map(|p| (p.id, 1))
        .collect();
    let mut incoming: Vec<Vec<Vec<u64>>> = vec![Vec::new(); spec_fn.blocks.len()];
    let leaf_of = |leaves: &BTreeMap<ir_core::ast::ValueId, u64>, op: &ir_core::ast::Operand| -> u64 {
        match op {
            ir_core::ast::Operand::Imm(_) => 1,
            ir_core::ast::Operand::Value(id) => leaves.get(id).copied().unwrap_or(1),
        }
    };
    for block_index in order {
        let block = &spec_fn.blocks[block_index];
        if !charge_spec(&mut total_cost, &mut total_limbs, 1, 0) {
            return false;
        }
        let arrivals = std::mem::take(&mut incoming[block_index]);
        for (pi, param) in block.params.iter().enumerate() {
            let p_limbs = bv_limbs(u32::from(param.width.bits()));
            let merged = arrivals
                .iter()
                .fold(0u64, |acc, args| acc.saturating_add(args.get(pi).copied().unwrap_or(1)))
                .max(1);
            if !charge_spec(&mut total_cost, &mut total_limbs, merged, p_limbs.saturating_mul(merged)) {
                return false;
            }
            leaves.insert(param.id, merged);
        }
        for inst in &block.insts {
            for arg in &inst.args {
                if !charge_operand(&mut total_cost, &mut total_limbs, arg) {
                    return false;
                }
            }
            let Some(res) = inst.results.first() else {
                return false;
            };
            let res_w = u32::from(res.width.bits());
            let res_limbs = bv_limbs(res_w);
            let mut out_leaves = 1u64;
            let (op_cost, op_limbs) = match &inst.op {
                Op::Const(bits) => (1, bv_limbs(u32::from(bits.width().bits()))),
                Op::Unary(ir_core::ast::Unary::Not | ir_core::ast::Unary::Neg) => {
                    out_leaves = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    (out_leaves.max(1), res_limbs.saturating_mul(out_leaves))
                }
                Op::Unary(ir_core::ast::Unary::Popcnt) => {
                    if res_w > MAX_WIDTH_LINEAR_OP {
                        return false;
                    }
                    out_leaves = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    (
                        u64::from(res_w).saturating_mul(4).saturating_mul(out_leaves),
                        u64::from(res_w).saturating_mul(res_limbs).saturating_mul(out_leaves),
                    )
                }
                Op::Unary(ir_core::ast::Unary::Clz | ir_core::ast::Unary::Ctz) => {
                    if res_w > MAX_WIDTH_LINEAR_OP {
                        return false;
                    }
                    out_leaves = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    (
                        u64::from(res_w).saturating_mul(4).saturating_mul(out_leaves),
                        u64::from(res_w).saturating_mul(res_limbs).saturating_mul(out_leaves),
                    )
                }
                Op::Binary(b) => {
                    out_leaves = inst
                        .args
                        .iter()
                        .fold(1u64, |acc, a| acc.saturating_mul(leaf_of(&leaves, a)));
                    (
                        binary_lowering_cost(*b, res_limbs).saturating_mul(out_leaves),
                        res_limbs.saturating_mul(out_leaves),
                    )
                }
                Op::Adc | Op::Sbb => {
                    if res_w >= sat_smt::MAX_WIDTH {
                        return false;
                    }
                    out_leaves = inst
                        .args
                        .iter()
                        .fold(1u64, |acc, a| acc.saturating_mul(leaf_of(&leaves, a)));
                    (10u64.saturating_mul(out_leaves), res_limbs.saturating_mul(2).saturating_mul(out_leaves))
                }
                Op::Select => {
                    let lc = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    let lt = inst.args.get(1).map_or(1, |a| leaf_of(&leaves, a));
                    let lf = inst.args.get(2).map_or(1, |a| leaf_of(&leaves, a));
                    out_leaves = lc.saturating_mul(lt.saturating_add(lf));
                    (out_leaves.max(2), res_limbs.saturating_mul(out_leaves))
                }
                Op::Extract { .. } | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => {
                    out_leaves = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    (out_leaves.max(1), res_limbs.saturating_mul(out_leaves))
                }
                Op::Concat => {
                    let la = inst.args.first().map_or(1, |a| leaf_of(&leaves, a));
                    let lb = inst.args.get(1).map_or(1, |a| leaf_of(&leaves, a));
                    out_leaves = la.saturating_mul(lb);
                    (out_leaves.max(1), res_limbs.saturating_mul(out_leaves))
                }
                Op::LaneMap { lane, op } => {
                    let lane_w = u32::from(lane.bits());
                    if lane_w == 0 || res_w / lane_w > MAX_WIDTH_LINEAR_OP {
                        return false;
                    }
                    let lanes = u64::from(res_w / lane_w);
                    let lane_limbs = bv_limbs(lane_w);
                    out_leaves = inst
                        .args
                        .iter()
                        .fold(1u64, |acc, a| acc.saturating_mul(leaf_of(&leaves, a)));
                    (
                        lanes
                            .saturating_mul(binary_lowering_cost(*op, lane_limbs).saturating_add(3))
                            .saturating_mul(out_leaves),
                        lanes.saturating_mul(lane_limbs).saturating_mul(out_leaves),
                    )
                }
                Op::ByteSelect => {
                    let count = u64::from(res_w / 8);
                    if count > u64::from(MAX_WIDTH_LINEAR_OP) {
                        return false;
                    }
                    out_leaves = inst
                        .args
                        .iter()
                        .fold(1u64, |acc, a| acc.saturating_mul(leaf_of(&leaves, a)));
                    (
                        count.saturating_mul(6).saturating_add(4).saturating_mul(out_leaves),
                        bv_limbs(MAX_SPEC_WIDTH).saturating_add(count).saturating_mul(out_leaves),
                    )
                }
                Op::Fp(_)
                | Op::ReadReg(..)
                | Op::WriteReg(..)
                | Op::ReadMem(_)
                | Op::WriteMem(_)
                | Op::ReadInput(..)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Barrier(_)
                | Op::Observe(_)
                | Op::Havoc(_)
                | Op::Trap(_) => return false,
            };
            if !charge_spec(&mut total_cost, &mut total_limbs, op_cost, op_limbs) {
                return false;
            }
            for r in &inst.results {
                leaves.insert(r.id, out_leaves);
            }
        }
        if let ir_core::ast::Term::BranchIf { cond, .. } = &block.term
            && !charge_operand(&mut total_cost, &mut total_limbs, cond)
        {
            return false;
        }
        let mut push_edge = |edge: &ir_core::ast::Edge| -> bool {
            let mut edge_leaves = Vec::with_capacity(edge.args.len());
            for arg in &edge.args {
                if !charge_operand(&mut total_cost, &mut total_limbs, arg) {
                    return false;
                }
                edge_leaves.push(leaf_of(&leaves, arg));
            }
            incoming[edge.block.0 as usize].push(edge_leaves);
            true
        };
        match &block.term {
            ir_core::ast::Term::Jump(edge) => {
                if !push_edge(edge) {
                    return false;
                }
            }
            ir_core::ast::Term::BranchIf { yes, no, .. } => {
                if !push_edge(yes) || !push_edge(no) {
                    return false;
                }
            }
            ir_core::ast::Term::Return(vals) => {
                for val in vals {
                    if !charge_operand(&mut total_cost, &mut total_limbs, val) {
                        return false;
                    }
                }
            }
            ir_core::ast::Term::IndirectJump { .. }
            | ir_core::ast::Term::Call { .. }
            | ir_core::ast::Term::TrapExit(_) => return false,
        }
    }
    *spent = (total_cost, total_limbs);
    true
}

#[derive(Clone, Copy, Debug)]
pub(super) struct CallSiteId {
    pub owner: Address,
    pub block: BlockId,
    pub target: Address,
}

impl CallSiteId {
    fn program<'a>(self, owner: &'a OriginalBodies, site: &Invocation) -> Result<&'a Program, &'static str> {
        if site.boundary().continuation.caller != self.owner
            || site.boundary().continuation.site != Site::Term(self.block)
            || site.site().site != Site::Term(self.block)
            || site.boundary().target != self.target || site.site().linked_target != self.target
        {
            return Err("observer_mismatch");
        }
        owner.programs.get(&self.target).ok_or("observer_mismatch")
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ScalarContext {
    pub call: CallSiteId,
    pub canonical_48: bool,
    pub private_stack: bool,
    pub has_overlay: bool,
    pub machine_call: bool,
}

/// Private, site-bound register lowering. The post-CALL guard must be
/// discharged before a machine candidate can commit any update.
pub(super) struct ScalarProjection<'a> {
    elimination: Elimination<'a>,
}

impl ScalarProjection<'_> {
    pub(super) fn register_guard(&self, s: &mut Terms) -> Result<Term, String> {
        use spec::WordInit;
        let mut guard = s.tt();
        for (reg, init) in &self.elimination.contract().registers {
            let value = self.elimination.entry.regs[reg];
            let ok = match init {
                WordInit::Full(_) => continue,
                WordInit::Fixed(bits) => {
                    let fixed = crate::word::constant(s, bits);
                    s.eq(value, fixed)
                }
                WordInit::Range { lo, hi } => {
                    let lo = crate::word::constant(s, lo);
                    let hi = crate::word::constant(s, hi);
                    let lower = s.bvule(lo, value);
                    let upper = s.bvule(value, hi);
                    s.and2(lower, upper)
                }
            };
            guard = s.and2(guard, ok);
        }
        if let Some(pre) = &self.elimination.contract().requires {
            for requirement in &pre.conjuncts {
                let Requirement::Predicate(p) = requirement else { return Err("non-register guard".into()) };
                let mut args = Vec::with_capacity(p.arguments().len());
                for arg in p.arguments() {
                    args.push(match arg {
                        ValueSource::Register { when: Moment::Entry, reg } => self.elimination.entry.regs[reg],
                        ValueSource::Constant(bits) => crate::word::constant(s, bits),
                        ValueSource::Bytes { .. } | ValueSource::Parameter(_)
                        | ValueSource::Register { when: Moment::Exit, .. } => return Err("non-register guard".into()),
                    });
                }
                let bit = spec::apply_pure(s, p.body().function(), &args)?[0];
                let ok = crate::word::is_set(s, bit);
                guard = s.and2(guard, ok);
            }
        }
        Ok(guard)
    }

    pub(super) fn evaluate_registers(&self, s: &mut Terms) -> Result<Vec<(RegId, Term)>, String> {
        let c = self.elimination.contract();
        let mut args = Vec::with_capacity(c.spec_args.len());
        for arg in &c.spec_args {
            args.push(match arg {
                spec::Source::Constant(bits) => crate::word::constant(s, bits),
                spec::Source::Register(r) => self.elimination.entry.regs[r],
                spec::Source::Memory(_) => {
                    return Err("memory argument in scalar projection".into());
                }
            });
        }
        let raw = self.elimination.evaluate(s, &args)?;
        let mut updates = Vec::with_capacity(raw.len());
        for (out, value) in raw {
            let Output::Register(r) = out else {
                return Err("non-register output in scalar projection".into());
            };
            updates.push((r, value));
        }
        Ok(updates)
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
