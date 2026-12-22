//! A RAM projection must preserve *all* accesses, including fault prefixes and
//! writes unobserved by the producing specification. Only unconditional, flat,
//! event-free theorems with complete outputs can bypass the original body.
use super::*;
use crate::{compare::{Contract, Observe, Side}, equiv::PrivateStack};
use std::num::NonZeroU64;
use arch_common::call::{ReturnStorage, TokenRule};
use ir_core::ast::{Operand, Term as Exit};
use sat_smt::Terms;

#[derive(Debug)]
struct SitePlan {
    admitted: bool,
    invocation: Invocation,
    decision: BindingDecision,
    producer: Option<Arc<Producer>>,
}

#[derive(Debug)]
pub struct RamPlan {
    pub(crate) bodies: OriginalBodies,
    sites: BTreeMap<(Address, BlockId), SitePlan>,
}

#[derive(Clone, Copy)]
pub enum RamHost<'a> {
    Direct(Option<PrivateStack>),
    Comparison(&'a Contract<'a>, &'a Side<'a>),
}

fn domain() -> wire::Domain {
    wire::Domain { registers: vec![], regions: vec![], gba: false, target: None, requires: None }
}

impl RamHost<'_> {
    fn observation(self, root: &Program, programs: &BTreeMap<Address, Program>) -> Result<Observation, Refusal> {
        let mut host = HostContract {
            address: AddressRule::Flat64,
            immutable_write: ImmutableWrite::FaultWholeAccess,
            fault: FaultPolicy::ObservableKind,
            stack: StackPolicy::Flat,
            events: EventPolicy::OrderedHost,
            memory: MemoryObservation::PublicAtEventsAndFinal,
            mapping: domain().key(),
            policy_version: VERSION.memory,
        };
        let (stack, residue, registers) = match self {
            Self::Direct(stack) => {
                let mut bank = BTreeSet::new();
                for inst in programs.values().flat_map(|p| &p.original().function().blocks).flat_map(|b| &b.insts) {
                    if let Op::ReadReg(r, _) | Op::WriteReg(r, _) = inst.op { bank.insert(r); }
                }
                (stack, 0, bank.into_iter().collect())
            }
            Self::Comparison(c, side) => {
                if c.canonical_48 { host.address = AddressRule::X86Canonical48; }
                host.fault = FaultPolicy::ObservableFirstAccess;
                if c.observe == Observe::Return { host.events = EventPolicy::TrapNotifications; }
                if c.observe != Observe::Ram { host.memory = MemoryObservation::None; }
                host.mapping = ram_mapping(side.image.0, side.table.as_ref().map(|t| (t.base, t.bytes.as_slice())),
                    &c.entry_widths, &c.zero_extend);
                (c.private_stack, c.entry_stack_residue, c.registers.iter().copied().collect())
            }
        };
        if let Some(stack) = stack {
            // `HiddenWindow` encodes a zero-residue power-of-two alignment; when
            // a nonzero residue is declared (e.g. SysV `rsp % 16 == 8`), pass the
            // exact greatest power-of-two divisor implied by `sp % align == residue`.
            let effective_align = if residue == 0 {
                stack.alignment
            } else {
                stack.alignment.min(1u64 << residue.trailing_zeros())
            };
            host.stack = StackPolicy::HiddenWindow {
                sp: stack.sp,
                below: NonZeroU64::new(stack.frame).ok_or(Refusal::HostMismatch)?,
                align: NonZeroU64::new(effective_align).ok_or(Refusal::HostMismatch)?,
            };
        }
        Ok(Observation { host, registers, words: Box::default(), exits: ExitObservation::AllFinite,
            returned: root.original().function().returns.clone().into() })
    }
}
impl Plan {
    pub fn ram_calls(&self, root: &Program, host: RamHost<'_>) -> Result<RamPlan, Refusal> {
        let d = domain();
        let (programs, bindings) = self.select_sites(root, &d)?;
        let obs = host.observation(root, &programs)?;
        let bodies = OriginalBodies::collect(root.entry(), programs.into_values(), obs, d, Precondition::default(), true)?;
        RamPlan::bind(bodies, bindings, Some(self))
    }
}
impl RamPlan {
    /// Original bodies have no claim, certificate or projection authority.
    pub fn originals(
        root: Program,
        children: impl IntoIterator<Item = Program>,
    ) -> Result<Self, Refusal> {
        let entry = root.entry();
        let mut programs = BTreeMap::from([(entry, root)]);
        for p in children {
            if programs.insert(p.entry(), p).is_some() { return Err(Refusal::BodyMismatch); }
        }
        let obs = RamHost::Direct(None).observation(&programs[&entry], &programs)?;
        let bodies = OriginalBodies::collect(entry, programs.into_values(), obs, domain(), Precondition::default(), true)?;
        let mut bindings = BTreeMap::new();
        for (&owner, p) in &bodies.programs {
            for (i, b) in p.original().function().blocks.iter().enumerate() {
                if let Exit::Call {
                    context: Operand::Imm(cx),
                    target: Operand::Imm(pc),
                    ..
                } = &b.term
                {
                    let at = Address {
                        context: ir_core::ast::ContextId(cx.low_u64() as u32),
                        pc: pc.low_u64(),
                    };
                    if bodies.programs.contains_key(&at) {
                        bindings.insert((owner, BlockId(i as u32)), at);
                    }
                }
            }
        }
        Self::bind(bodies, bindings, None)
    }
    fn bind(
        bodies: OriginalBodies,
        bindings: BTreeMap<(Address, BlockId), Address>,
        plan: Option<&Plan>,
    ) -> Result<Self, Refusal> {
        let mut sites = BTreeMap::new();
        for ((caller, block), target) in bindings {
            let invocation = bodies.invocation(caller, block, target)?;
            let child = &bodies.programs[&target];
            let f = child.original().function();
            if !f.params.is_empty()
                || !f.returns.is_empty()
                || invocation.boundary().return_boundary != child.boundary()
            {
                return Err(Refusal::AbiMismatch);
            }
            let mut decision = BindingDecision {
                invocation: invocation.id(),
                target,
                applied: None,
                proof: None,
                discharged: false,
            };
            if let Some(Admission::Closed(c)) = plan.and_then(|p| p.receipt(target))
                && c.statement().claim().model.function() == f {
                decision.applied = Some(c.statement().id());
                decision.proof = Some(c.evidence().root());
            }
            sites.insert(
                (caller, block),
                SitePlan {
                    admitted: plan.is_some(),
                    invocation,
                    decision,
                    producer: plan.and_then(|p| p.producers.get(&target)).cloned(),
                },
            );
        }
        Ok(Self { bodies, sites })
    }
    pub(crate) fn lift_policy(&self) -> arch_common::X86LiftPolicy {
        self.bodies.programs[&self.root()].lift_policy()
    }
    pub fn original(&self) -> &Function {
        self.bodies.programs[&self.bodies.entry]
            .original()
            .function()
    }
    pub fn decisions(&self) -> impl Iterator<Item = &BindingDecision> {
        self.sites.values().filter(|s| s.admitted).map(|s| &s.decision)
    }
    pub fn observation(&self) -> &Observation { &self.bodies.observation }
    pub fn resolves(&self, block: BlockId, target: Address) -> bool {
        self.sites
            .get(&(self.bodies.entry, block))
            .is_some_and(|s| s.decision.target == target)
    }
    /// Structural preflight only. RAM comparison separately proves token and
    /// SP recovery on each feasible return, including the root's dynamic RET.
    pub fn check_call_coverage(&self) -> Result<(), Refusal> {
        for (&addr, p) in &self.bodies.programs {
            for (n, b) in p.original().function().blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                if crate::prune::synthetic_exit(b) {
                    return Err(Refusal::OpenControl);
                }
                match b.term {
                    Exit::Call { .. } if !self.sites.contains_key(&(addr, id)) => {
                        return Err(Refusal::UnresolvedTarget);
                    }
                    Exit::IndirectJump { .. }
                        if !p.machine_body().is_some_and(|m| {
                            m.ordinary_ret(Site::Term(id))
                                || (p.machine() == MachineKind::GbaAapcs
                                    && m.provenance
                                        .get(&Site::Term(id))
                                        .and_then(|b| b.first())
                                        .and_then(arch_common::registers::gba::return_encoding).is_some())
                        }) =>
                    {
                        return Err(Refusal::OpenControl);
                    }
                    Exit::Return(_)
                    | Exit::Call { .. }
                    | Exit::Jump(_)
                    | Exit::BranchIf { .. }
                    | Exit::IndirectJump { .. }
                    | Exit::TrapExit(_) => (),
                }
            }
        }
        Ok(())
    }
    /// The RAM engine proves dynamic entry/return tokens and SP recovery
    /// for each feasible activation. Additionally require complete call
    /// coverage and disjoint machine windows across the entire call graph.
    pub fn check_control(&self) -> Result<(), Refusal> {
        self.check_call_coverage()?;
        if self.root_stack().is_none() && self.root_interwork().is_none() {
            return Err(Refusal::OpenControl);
        }
        let mut extents = Vec::new();
        for program in self.bodies.programs.values() {
            let Origin::Machine(mapped) = program.origin() else { return Err(Refusal::BodyMismatch) };
            if program.original().function().blocks.iter().any(|b| matches!(b.term, Exit::Return(_))) {
                return Err(Refusal::OpenControl);
            }
            extents.extend(mapped.extents.iter().map(|e| (e.start, e.bytes.get(), mapped.entry)));
        }
        extents.sort_unstable();
        let mut active = None;
        for (start, bytes, owner) in extents {
            let end = start.pc.checked_add(bytes).ok_or(Refusal::MappingMismatch)?;
            if let Some((context, past, previous)) = active
                && context == start.context && start.pc < past
            {
                if previous != owner { return Err(Refusal::OpenControl); }
                active = Some((context, past.max(end), owner));
            } else {
                active = Some((start.context, end, owner));
            }
        }
        Ok(())
    }

    pub(crate) fn root_stack(&self) -> Option<RegId> {
        let root = &self.bodies.programs[&self.root()];
        match root.boundary()?.storage() {
            ReturnStorage::Stack { sp, .. } => Some(sp),
            ReturnStorage::Link { .. } => None,
        }
    }
    pub(crate) fn root_interwork(&self) -> Option<(RegId, RegId)> {
        let root = &self.bodies.programs[&self.root()];
        let boundary = root.boundary()?;
        let ReturnStorage::Link { reg } = boundary.storage() else { return None };
        let sp = root.machine_body()?.sp;
        matches!(boundary.rule(), TokenRule::Interwork { .. }).then_some((reg, sp))
    }
    pub(crate) fn functions(&self) -> impl Iterator<Item = &Function> {
        self.bodies
            .programs
            .values()
            .map(|p| p.original().function())
    }
    pub(crate) fn root(&self) -> Address {
        self.bodies.entry
    }
    pub(crate) fn validate(&self, root: &Function, host: RamHost<'_>) -> Result<(), String> {
        if !std::ptr::eq(root, self.original()) {
            return Err("contract: RAM application owner mismatch".into());
        }
        // A resolver containing originals alone has no projection authority.
        if self.decisions().next().is_some() {
            let obs = host.observation(&self.bodies.programs[&self.root()], &self.bodies.programs)
                .map_err(|why| why.to_string())?;
            if obs.id() != self.observation().id() { return Err("contract: RAM application host mismatch".into()); }
        }
        Ok(())
    }
    pub(crate) fn enter(
        &self,
        owner: Address,
        block: BlockId,
        regs: &transition::Bank,
        ram: Term,
    ) -> Option<RamActivation> {
        let site = self.sites.get(&(owner, block))?;
        let target = site.decision.target;
        let mut saved = BTreeMap::new();
        if let Some(m) = self.bodies.programs[&target].machine_body() {
            saved.insert(m.sp, regs[&m.sp]);
            if let ReturnStorage::Link { reg } = site.invocation.boundary().return_boundary?.storage()
            {
                saved.insert(reg, regs[&reg]);
            }
        }
        Some(RamActivation {
            owner,
            block,
            target,
            saved,
            ram,
        })
    }
    pub(crate) fn function(&self, call: &RamActivation) -> &Function {
        self.bodies.programs[&call.target].original().function()
    }
    pub(crate) fn project(&self, call: &RamActivation, s: &mut Terms, path: Term,
        regs: &mut transition::Bank, ram: &mut Term) -> Result<bool, String> {
        use crate::spec::{Bus, Output, RegionKind, Source, WordInit};
        let site = &self.sites[&(call.owner, call.block)];
        let Some(producer) = &site.producer else { return Ok(false) };
        let snapshot = Snapshot { regs, ram: *ram, path };
        let Ok(e) = producer.authorize(&self.bodies, &site.invocation, snapshot, regs.keys().copied(), false)
            else { return Ok(false) };
        let c = e.contract();
        // Direct RAM has no private window, overlays or device mapping here.
        // On this subdomain, completion excludes all alignment/wrap faults.
        if call.machine() || c.binary_bus != Bus::Flat || c.address_rule() != AddressRule::Flat64
            || c.requires.is_some() || c.dynamic_layout()
            || c.registers.iter().any(|(r, v)| {
                !matches!(v, WordInit::Full(_))
                    || regs.get(r).is_none_or(|&t| s.width(t) != u32::from(v.width().bits()))
            })
            || c.regions.iter().any(|r| r.kind != RegionKind::Ram || r.bytes.iter().any(|b| b.free != 255))
            || e.footprint(true).iter().any(|span| !c.outputs.iter().any(|(o, _)|
                matches!(o, Output::Memory(m) if m.span == *span))) {
            return Ok(false);
        }
        let mut args = Vec::with_capacity(c.spec_args.len());
        for arg in &c.spec_args {
            args.push(match arg {
                Source::Constant(bits) => crate::word::constant(s, bits),
                Source::Register(r) => e.entry.regs[r],
                Source::Memory(w) => {
                    let p = s.bv_u64(w.absolute_address()?, 64);
                    transition::memory::read(s, e.entry.ram, p, w.span.len.get(), w.endian)
                }
            });
        }
        let mut written: Vec<(u64, u64)> = Vec::new();
        for (out, _) in &e.contract().outputs {
            if let Output::Memory(m) = out {
                let base = m.absolute_address()?;
                let end = base.checked_add(m.span.len.get()).ok_or("wrapping output span")?;
                if written.iter().any(|&(lo, hi)| base < hi && lo < end) {
                    return Ok(false);
                }
                written.push((base, end));
            }
        }
        for (out, v) in e.evaluate(s, &args)? {
            match out {
                Output::Register(r) => { regs.insert(r, v); }
                Output::Memory(m) => {
                    let base = m.absolute_address()?;
                    let n = m.span.len.get();
                    for i in 0..n {
                        let shift = (if m.endian == ir_core::ast::Endian::Little { i } else { n - 1 - i }) as u32 * 8;
                        let byte = s.extract(v, shift + 7, shift);
                        let p = s.bv_u64(base + i, 64);
                        *ram = s.store(*ram, p, byte);
                    }
                }
                Output::Return(_) => unreachable!("call has no SSA results"),
            }
        }
        Ok(true)
    }
    pub(crate) fn boundary_registers(&self) -> impl Iterator<Item = (RegId, Width)> + '_ {
        self.sites.values().flat_map(|site| {
            let m = self.bodies.programs[&site.decision.target].machine_body();
            let link = match site.invocation.boundary().return_boundary.map(|b| b.storage()) {
                Some(ReturnStorage::Link { reg }) => Some(reg),
                Some(ReturnStorage::Stack { .. }) | None => None,
            };
            m.into_iter().flat_map(move |m| {
                std::iter::once(m.sp)
                    .chain(link)
                    .map(|r| (r, m.registers[&r]))
            })
        })
    }
}

pub(crate) struct RamActivation {
    pub owner: Address,
    pub block: BlockId,
    pub target: Address,
    saved: transition::Bank,
    ram: Term,
}
impl RamActivation {
    pub fn machine(&self) -> bool {
        !self.saved.is_empty()
    }
    pub fn resume(&self, plan: &RamPlan) -> Address {
        plan.sites[&(self.owner, self.block)]
            .invocation
            .site()
            .resume
    }
    /// Check the state *after* CALL setup and before any callee instruction,
    /// even if that instruction faults or never returns.
    pub fn entry_condition(&self, plan: &RamPlan, s: &mut Terms, canonical: bool) -> Term {
        use transition::memory::{fits, read};
        let Some(m) = plan.bodies.programs[&self.target].machine_body() else { return s.tt() };
        let sp = low(s, self.saved[&m.sp], 64);
        let modulus = s.bv_u64(u64::from(m.stack.modulus), 64);
        let residue = s.bvurem(sp, modulus);
        let aligned = eq64(s, residue, u64::from(m.stack.residue));
        let resume = self.resume(plan);
        let boundary = plan.sites[&(self.owner, self.block)].invocation.boundary();
        let Some(boundary) = boundary.return_boundary else { return s.ff() };
        let valid = match boundary.storage() {
            ReturnStorage::Stack { adjust, endian, .. } => {
                let size = u64::from(adjust) + u64::from(m.home.max(1));
                let room = if canonical { stack_range_valid(s, sp, u32::from(m.home)) } else { fits(s, sp, size) };
                let raw = read(s, self.ram, sp, u64::from(adjust), endian);
                let token = eq64(s, raw, resume.pc);
                s.and2(room, token)
            }
            ReturnStorage::Link { reg } => boundary::token_matches(s, boundary, self.saved[&reg], resume),
        };
        s.and2(aligned, valid)
    }
    pub fn condition(
        &self,
        plan: &RamPlan,
        s: &mut Terms,
        block: BlockId,
        jump: (Term, Term),
        end: (&transition::Bank, Term),
        value: impl FnOnce(&mut Terms, &Operand) -> Result<Term, Refusal>,
    ) -> Result<Term, Refusal> {
        let boundary = plan.sites[&(self.owner, self.block)].invocation.boundary();
        boundary::return_condition(
            s,
            &plan.bodies.programs[&self.target],
            boundary.return_boundary.ok_or(Refusal::AbiMismatch)?,
            boundary.continuation.resume,
            Site::Term(block),
            jump,
            (&self.saved, self.ram),
            end,
            false,
            plan.bodies.observation.host.address == AddressRule::X86Canonical48,
            value,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn thumb_program(halfwords: &[u16]) -> Result<Program, Refusal> {
        let bytes: Vec<u8> = halfwords.iter().flat_map(|h| h.to_le_bytes()).collect();
        let entry = Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0000 };
        let sites: Vec<_> = (0..halfwords.len())
            .map(|i| Address { context: arch_common::registers::gba::THUMB, pc: 0x0800_0000 + (i as u64) * 2 })
            .collect();
        Program::linked(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            0x0800_0000,
            &bytes,
            entry,
            &sites,
        )
        .map_err(Refusal::Invalid)
    }

    #[test]
    fn thumb_bx_r1_preflight_admits_r0_to_r7_and_excludes_bx_pc() -> Result<(), Refusal> {
        // Positive: `push {lr}; pop {r1}; bx r1` (agbcc epilogue `0x4708`).
        let ok = thumb_program(&[0xb500, 0xbc02, 0x4708])?;
        let plan = RamPlan::originals(ok, [])?;
        assert!(plan.check_call_coverage().is_ok());

        // Negative: `bx pc` (`0x4778`) is NOT a valid return encoding and is refused in preflight.
        let bx_pc = thumb_program(&[0x4778])?;
        let bad_plan = RamPlan::originals(bx_pc, [])?;
        assert_eq!(bad_plan.check_call_coverage().err(), Some(Refusal::OpenControl));
        Ok(())
    }

    #[test]
    fn thumb_non_lr_bx_r1_is_refused_by_ram_equivalence() -> Result<(), String> {
        use crate::equiv::{RamContract, RamLimits, verify_ram_equivalence};
        // Good: `push {lr}; pop {r1}; bx r1` returns to caller LR with restored SP.
        let good = thumb_program(&[0xb500, 0xbc02, 0x4708]).map_err(|e| e.to_string())?;
        // Bad 1: `adds r1, r0, #0; bx r1` (ARMv4T mov r1, r0) jumps to a non-LR target!
        let bad_target = thumb_program(&[0x1c01, 0x4708]).map_err(|e| e.to_string())?;
        // Bad 2: `push {lr}; ldr r1, [sp]; bx r1` returns to LR without restoring SP!
        let bad_sp = thumb_program(&[0xb500, 0x9900, 0x4708]).map_err(|e| e.to_string())?;
        let good_plan = RamPlan::originals(good, []).map_err(|e| e.to_string())?;
        let bad_target_plan = RamPlan::originals(bad_target, []).map_err(|e| e.to_string())?;
        let bad_sp_plan = RamPlan::originals(bad_sp, []).map_err(|e| e.to_string())?;
        assert!(bad_target_plan.check_call_coverage().is_ok());
        assert!(bad_sp_plan.check_call_coverage().is_ok());

        let stack = Some(crate::equiv::PrivateStack { sp: arch_common::registers::gba::SP, frame: 16, alignment: 4 });
        // Self-equivalence on valid `push {lr}; pop {r1}; bx r1` proves cleanly (`Ok(None)`).
        let ans_ok = verify_ram_equivalence(
            good_plan.original(),
            good_plan.original(),
            &RamContract { calls: [Some(&good_plan), Some(&good_plan)], private_stack: stack },
            RamLimits::default(),
        )?;
        assert!(ans_ok.is_none(), "expected proved (None) for valid agbcc epilogue, got {ans_ok:?}");

        // Non-LR `bx r1` MUST NOT prove equivalent to the valid return!
        let ans_bad_target = verify_ram_equivalence(
            good_plan.original(),
            bad_target_plan.original(),
            &RamContract { calls: [Some(&good_plan), Some(&bad_target_plan)], private_stack: stack },
            RamLimits::default(),
        );
        assert!(!matches!(ans_bad_target, Ok(None)), "non-LR bx r1 must not prove equivalent: {ans_bad_target:?}");

        // Wrong-SP `bx r1` MUST NOT prove equivalent to the valid return!
        let ans_bad_sp = verify_ram_equivalence(
            good_plan.original(),
            bad_sp_plan.original(),
            &RamContract { calls: [Some(&good_plan), Some(&bad_sp_plan)], private_stack: stack },
            RamLimits::default(),
        );
        assert!(!matches!(ans_bad_sp, Ok(None)), "wrong-SP bx r1 must not prove equivalent: {ans_bad_sp:?}");
        Ok(())
    }
}
