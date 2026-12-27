//! A RAM projection must preserve *all* accesses, including fault prefixes and
//! writes unobserved by the producing specification. An entry guard must
//! follow from the current host path; it never becomes a new assumption.
use super::*;
use crate::{compare::{Contract, Observe, Projection, ProjectionHost, RamError, RamFailure, Side}, equiv::PrivateStack};
use std::collections::VecDeque;
use std::num::NonZeroU64;
use arch_common::call::{ReturnBoundary, ReturnStorage, TokenRule};
use ir_core::ast::{Operand, Term as Exit, TrapReason};
use sat_smt::Terms;

fn is_full_width_write(widths: Option<&BTreeMap<RegId, Width>>, reg: RegId, width: Width) -> bool {
    widths.is_none_or(|m| m.get(&reg) == Some(&width))
}

const LIVENESS_WORK_BUDGET: usize = 64_000;

fn spend_liveness(budget: &mut usize, cost: usize) -> Option<()> {
    *budget = budget.checked_sub(cost.max(1))?;
    Some(())
}

type SharedRegSet = std::rc::Rc<BTreeSet<RegId>>;
type CallLiveInfo = (SharedRegSet, std::rc::Rc<CalleeLiveSummary>);

#[derive(Clone)]
struct CalleeLiveSummary {
    reads: eliminate::Demand,
    exit_pass: eliminate::Demand,
}

#[derive(Debug)]
struct SitePlan {
    admitted: bool,
    invocation: Invocation,
    decision: BindingDecision,
    producer: Result<Arc<Producer>, &'static str>,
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
            let producer = match plan.and_then(|p| p.receipt(target)) {
                Some(Admission::Closed(c)) if c.statement().claim().model.function() == f => {
                    decision.applied = Some(c.statement().id());
                    decision.proof = Some(c.evidence().root());
                    if c.statement().claim().exits.termination != Termination::Total {
                        Err("not_closed_total")
                    } else {
                        plan.and_then(|p| p.producers.get(&target)).cloned().ok_or("no_executable_producer")
                    }
                }
                Some(Admission::Closed(_)) => Err("observer_mismatch"),
                Some(Admission::Conditional(_)) => Err("not_closed_total"),
                None => Err("no_receipt"),
            };
            sites.insert(
                (caller, block),
                SitePlan {
                    admitted: plan.is_some(),
                    invocation,
                    decision,
                    producer,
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

    /// Deterministic digest binding root entry, every resolved program body and
    /// loader placement, and every call-site binding decision.
    pub fn subject_fingerprint(&self) -> [u8; 20] {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"custom-ir-ram-plan-subject-v1\0");
        buf.extend_from_slice(&self.bodies.entry.context.0.to_le_bytes());
        buf.extend_from_slice(&self.bodies.entry.pc.to_le_bytes());
        buf.extend_from_slice(&(self.bodies.programs.len() as u64).to_le_bytes());
        for (&addr, prog) in &self.bodies.programs {
            buf.extend_from_slice(&addr.context.0.to_le_bytes());
            buf.extend_from_slice(&addr.pc.to_le_bytes());
            buf.push(prog.machine() as u8);
            match prog.machine_body() {
                Some(body) => {
                    buf.push(1);
                    buf.extend_from_slice(&body.base.to_le_bytes());
                    buf.extend_from_slice(&body.mapped_start.to_le_bytes());
                    buf.extend_from_slice(&body.mapped_len.to_le_bytes());
                    buf.extend_from_slice(&(body.ordinary_rets().len() as u64).to_le_bytes());
                    for site in body.ordinary_rets() {
                        match site {
                            ir_core::provenance::Site::Inst(b, i) => {
                                buf.push(0);
                                buf.extend_from_slice(&b.0.to_le_bytes());
                                buf.extend_from_slice(&(*i as u64).to_le_bytes());
                            }
                            ir_core::provenance::Site::Term(b) => {
                                buf.push(1);
                                buf.extend_from_slice(&b.0.to_le_bytes());
                            }
                        }
                    }
                }
                None => buf.push(0),
            }
            let ir = prog.original().function().to_string();
            buf.extend_from_slice(&arch_common::image_sha1(ir.as_bytes()));
        }
        buf.extend_from_slice(&(self.sites.len() as u64).to_le_bytes());
        for (&(owner, block), site) in &self.sites {
            buf.extend_from_slice(&owner.context.0.to_le_bytes());
            buf.extend_from_slice(&owner.pc.to_le_bytes());
            buf.extend_from_slice(&block.0.to_le_bytes());
            buf.push(u8::from(site.admitted));
            buf.extend_from_slice(&site.decision.target.context.0.to_le_bytes());
            buf.extend_from_slice(&site.decision.target.pc.to_le_bytes());
        }
        arch_common::image_sha1(&buf)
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
    fn root_live_exit(&self) -> BTreeSet<RegId> {
        let mut live: BTreeSet<RegId> = self.bodies.observation.registers.iter().copied().collect();
        let root = &self.bodies.programs[&self.root()];
        if let Some(m) = root.machine_body() {
            live.insert(m.sp);
        }
        if let Some(ReturnStorage::Link { reg }) = root.boundary().map(|b| b.storage()) {
            live.insert(reg);
        }
        live
    }
    fn live_after_call(
        &self,
        call_owner: Address,
        call_block: BlockId,
        callers: &[(Address, BlockId)],
        budget: &mut usize,
    ) -> Option<eliminate::Demand> {
        use eliminate::Demand;
        let obs_slice = &self.bodies.observation.registers;
        spend_liveness(budget, obs_slice.len().saturating_mul(2))?;
        let obs_regs: BTreeSet<RegId> = obs_slice.iter().copied().collect();
        let mut cache: BTreeMap<Address, std::rc::Rc<CalleeLiveSummary>> = BTreeMap::new();
        let mut guard_cache: BTreeMap<Address, SharedRegSet> = BTreeMap::new();
        let mut after = Demand::Set(self.root_live_exit());
        let mut expected_owner = self.root();
        for &(owner, block) in callers {
            spend_liveness(budget, 1)?;
            if owner != expected_owner {
                return Some(Demand::all());
            }
            let Some(site) = self.sites.get(&(owner, block)) else {
                return Some(Demand::all());
            };
            let Some(Exit::Call { continuation, .. }) = self.bodies.programs[&owner]
                .original()
                .function()
                .blocks
                .get(block.0 as usize)
                .map(|b| &b.term)
            else {
                return Some(Demand::all());
            };
            let mut visiting = BTreeSet::from([owner]);
            let (live_in, _, _) = self.analyze_live(
                owner,
                Some(&after),
                &obs_regs,
                &mut visiting,
                &mut cache,
                &mut guard_cache,
                budget,
            )?;
            after = live_in.into_iter().nth(continuation.block.0 as usize)?;
            expected_owner = site.decision.target;
        }
        if call_owner != expected_owner || !self.sites.contains_key(&(call_owner, call_block)) {
            return Some(Demand::all());
        }
        let Some(Exit::Call { continuation, .. }) = self.bodies.programs[&call_owner]
            .original()
            .function()
            .blocks
            .get(call_block.0 as usize)
            .map(|b| &b.term)
        else {
            return Some(Demand::all());
        };
        let mut visiting = BTreeSet::from([call_owner]);
        let (live_in, _, _) = self.analyze_live(
            call_owner,
            Some(&after),
            &obs_regs,
            &mut visiting,
            &mut cache,
            &mut guard_cache,
            budget,
        )?;
        live_in.into_iter().nth(continuation.block.0 as usize)
    }
    fn summarize_live_callee(
        &self,
        at: Address,
        obs_regs: &BTreeSet<RegId>,
        visiting: &mut BTreeSet<Address>,
        cache: &mut BTreeMap<Address, std::rc::Rc<CalleeLiveSummary>>,
        guard_cache: &mut BTreeMap<Address, SharedRegSet>,
        budget: &mut usize,
    ) -> Option<(std::rc::Rc<CalleeLiveSummary>, bool)> {
        use eliminate::Demand;
        use std::rc::Rc;
        spend_liveness(budget, 1)?;
        if let Some(cached) = cache.get(&at) {
            return Some((Rc::clone(cached), false));
        }
        if !self.bodies.programs.contains_key(&at) || !visiting.insert(at) {
            return Some((
                Rc::new(CalleeLiveSummary {
                    reads: Demand::all(),
                    exit_pass: Demand::all(),
                }),
                true,
            ));
        }
        let (gen_in, ep_in, hit_cycle) =
            self.analyze_live(at, None, obs_regs, visiting, cache, guard_cache, budget)?;
        visiting.remove(&at);
        let summary = Rc::new(CalleeLiveSummary {
            reads: gen_in.into_iter().next().unwrap_or_else(Demand::empty),
            exit_pass: ep_in.into_iter().next().unwrap_or_else(Demand::empty),
        });
        if !hit_cycle {
            cache.insert(at, Rc::clone(&summary));
        }
        Some((summary, hit_cycle))
    }
    fn site_guard_regs(
        &self,
        site: &SitePlan,
        guard_cache: &mut BTreeMap<Address, SharedRegSet>,
        budget: &mut usize,
    ) -> Option<SharedRegSet> {
        use std::rc::Rc;
        let target = site.decision.target;
        spend_liveness(budget, 1)?;
        if let Some(cached) = guard_cache.get(&target) {
            return Some(Rc::clone(cached));
        }
        let mut guard = if let Ok(producer) = &site.producer {
            let mut spend = |c| spend_liveness(budget, c);
            producer.required_entry_registers_metered(&mut spend)?
        } else {
            BTreeSet::new()
        };
        if let Some(target_prog) = self.bodies.programs.get(&target) {
            if let Some(m) = target_prog.machine_body() {
                guard.insert(m.sp);
            }
            if let Some(ReturnStorage::Link { reg }) = target_prog.boundary().map(|b| b.storage()) {
                guard.insert(reg);
            }
        }
        let guard = Rc::new(guard);
        guard_cache.insert(target, Rc::clone(&guard));
        Some(guard)
    }
    #[allow(clippy::too_many_arguments)]
    fn analyze_live(
        &self,
        at: Address,
        exit_live: Option<&eliminate::Demand>,
        obs_regs: &BTreeSet<RegId>,
        visiting: &mut BTreeSet<Address>,
        cache: &mut BTreeMap<Address, std::rc::Rc<CalleeLiveSummary>>,
        guard_cache: &mut BTreeMap<Address, SharedRegSet>,
        budget: &mut usize,
    ) -> Option<(Vec<eliminate::Demand>, Vec<eliminate::Demand>, bool)> {
        use eliminate::Demand;
        use std::rc::Rc;
        let program = &self.bodies.programs[&at];
        let f = program.original().function();
        let widths = program.machine_body().map(|m| &m.registers);
        let n = f.blocks.len();
        spend_liveness(budget, n)?;
        let mut preds = vec![Vec::new(); n];
        let mut gen_reads = vec![Demand::empty(); n];
        let mut ep_reads = vec![Demand::empty(); n];
        let mut kills = vec![BTreeSet::new(); n];
        let mut call_cont = vec![None; n];
        let mut call_info: Vec<Option<CallLiveInfo>> = vec![None; n];
        let mut hit_cycle = false;
        spend_liveness(budget, exit_live.map_or(0, Demand::cost))?;
        let mut return_regs = exit_live.cloned().unwrap_or_else(Demand::empty);
        if let Some(m) = program.machine_body() {
            return_regs.insert(m.sp);
        }
        if let Some(ReturnStorage::Link { reg }) = program.boundary().map(|b| b.storage()) {
            return_regs.insert(reg);
        }
        for (idx, b) in f.blocks.iter().enumerate() {
            spend_liveness(budget, 1 + b.insts.len())?;
            for edge in b.term.edges() {
                spend_liveness(budget, 1)?;
                preds[edge.block.0 as usize].push(idx);
            }
            match &b.term {
                Exit::Return(_) | Exit::IndirectJump { .. } => {
                    // A proven ordinary RET has the caller's exit demand,
                    // unlike an arbitrary indirect transfer. Its target and
                    // stack reads are still generated by the scan below.
                    if matches!(b.term, Exit::IndirectJump { .. })
                        && !program.machine_body().is_some_and(|m| m.ordinary_ret(Site::Term(BlockId(idx as u32))))
                    {
                        gen_reads[idx] = Demand::all();
                    }
                    if exit_live.is_some() {
                        let mut spend = |c| spend_liveness(budget, c);
                        gen_reads[idx].union_with(&return_regs, &mut spend)?;
                    } else {
                        ep_reads[idx] = Demand::all();
                    }
                }
                Exit::TrapExit(TrapReason::Arch(_)) => {
                    spend_liveness(budget, obs_regs.len())?;
                    gen_reads[idx].extend_set(obs_regs);
                }
                Exit::TrapExit(_) => {
                    gen_reads[idx] = Demand::all();
                    if exit_live.is_none() {
                        ep_reads[idx] = Demand::all();
                    }
                }
                Exit::Call { continuation, .. } => {
                    call_cont[idx] = Some(continuation.block.0 as usize);
                }
                Exit::Jump(_) | Exit::BranchIf { .. } => (),
            }
            for inst in b.insts.iter().rev() {
                match inst.op {
                    Op::ReadReg(r, _) => {
                        gen_reads[idx].insert(r);
                    }
                    Op::WriteReg(r, w) if is_full_width_write(widths, r, w) => {
                        gen_reads[idx].remove(r);
                        ep_reads[idx].remove(r);
                        kills[idx].insert(r);
                    }
                    Op::DeviceRead(..)
                    | Op::DeviceWrite(..)
                    | Op::Barrier(_)
                    | Op::Observe(_)
                    | Op::Havoc(_) => {
                        gen_reads[idx] = Demand::all();
                    }
                    Op::Trap(TrapReason::Arch(_))
                    | Op::ReadInput(..)
                    | Op::ReadMem(_)
                    | Op::WriteMem(_)
                    | Op::Fp(_)
                    | Op::Const(_)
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
                    | Op::WriteReg(..) => (),
                    Op::Trap(_) => {
                        gen_reads[idx] = Demand::all();
                    }
                }
            }
            if call_cont[idx].is_some() {
                if let Some(site) = self.sites.get(&(at, BlockId(idx as u32))) {
                    let site_guard = self.site_guard_regs(site, guard_cache, budget)?;
                    let (summary, cyc) = self.summarize_live_callee(
                        site.decision.target,
                        obs_regs,
                        visiting,
                        cache,
                        guard_cache,
                        budget,
                    )?;
                    hit_cycle |= cyc;
                    call_info[idx] = Some((site_guard, summary));
                } else {
                    call_info[idx] = Some((
                        Rc::new(BTreeSet::new()),
                        Rc::new(CalleeLiveSummary {
                            reads: Demand::all(),
                            exit_pass: Demand::all(),
                        }),
                    ));
                }
            }
        }
        let mut gen_in = vec![Demand::empty(); n];
        let mut ep_in = vec![Demand::empty(); n];
        let mut work: VecDeque<_> = (0..n).rev().collect();
        let mut queued = vec![true; n];
        while let Some(i) = work.pop_front() {
            spend_liveness(budget, 1)?;
            queued[i] = false;
            let (gen_out, ep_out) = if let Some(cont) = call_cont[i] {
                let (site_guard, summary) = call_info[i].as_ref().expect("precomputed call info");
                spend_liveness(budget, site_guard.len())?;
                let mut g = Demand::empty();
                g.extend_set(site_guard);
                let mut spend = |c| spend_liveness(budget, c);
                g.union_with(&summary.reads, &mut spend)?;
                let pass_gen = gen_in[cont].intersect(&summary.exit_pass, &mut spend)?;
                g.union_with(&pass_gen, &mut spend)?;
                let ep = ep_in[cont].intersect(&summary.exit_pass, &mut spend)?;
                (g, ep)
            } else {
                let mut g = Demand::empty();
                let mut ep = Demand::empty();
                let mut spend = |c| spend_liveness(budget, c);
                for edge in f.blocks[i].term.edges() {
                    let succ = edge.block.0 as usize;
                    g.union_with(&gen_in[succ], &mut spend)?;
                    ep.union_with(&ep_in[succ], &mut spend)?;
                }
                (g, ep)
            };
            let mut spend = |c| spend_liveness(budget, c);
            let gen_after_kill = gen_out.without(&kills[i], &mut spend)?;
            spend(gen_reads[i].cost())?;
            let mut next_gen = gen_reads[i].clone();
            next_gen.union_with(&gen_after_kill, &mut spend)?;
            let ep_after_kill = ep_out.without(&kills[i], &mut spend)?;
            spend(ep_reads[i].cost())?;
            let mut next_ep = ep_reads[i].clone();
            next_ep.union_with(&ep_after_kill, &mut spend)?;
            let changed_gen = gen_in[i].union_with(&next_gen, &mut spend)?;
            let changed_ep = ep_in[i].union_with(&next_ep, &mut spend)?;
            if changed_gen || changed_ep {
                for &pred in &preds[i] {
                    spend_liveness(budget, 1)?;
                    if !std::mem::replace(&mut queued[pred], true) {
                        work.push_back(pred);
                    }
                }
            }
        }
        Some((gen_in, ep_in, hit_cycle))
    }
    /// The executor has already enforced `entry_condition` on this snapshot,
    /// even for forced-original execution. Only commit after checking *all*
    /// effects, including the synthesized SP increment.
    pub(crate) fn project_comparison(
        &self, call: &RamActivation, callers: &[(Address, BlockId)], host: ProjectionHost,
        s: &mut sat_smt::Solver, regs: &mut transition::Bank,
    ) -> Result<Projection, RamError> {
        let site = &self.sites[&(call.owner, call.block)];
        let producer = match &site.producer {
            Ok(p) => p,
            Err(reason) => return Ok(Projection::Original(reason)),
        };
        let ctx = eliminate::ScalarContext {
            call: eliminate::CallSiteId { owner: call.owner, block: call.block, target: call.target },
            canonical_48: host.canonical_48,
            private_stack: host.window.is_some(),
            has_overlay: host.has_overlay,
            machine_call: call.machine(),
        };
        let snapshot = Snapshot { regs, ram: call.ram, path: host.path };
        let live = || {
            let mut budget = LIVENESS_WORK_BUDGET;
            self.live_after_call(call.owner, call.block, callers, &mut budget)
        };
        let candidate = if call.machine() {
            producer.authorize_machine_leaf(&self.bodies, &site.invocation, snapshot, live, s, ctx)
        } else {
            producer.authorize_scalar(&self.bodies, &site.invocation, snapshot, live, s, ctx)
        };
        let proj = match candidate {
            Ok(proj) => proj,
            Err(reason) => return Ok(Projection::Original(reason)),
        };
        if let Some(body) = self.bodies.programs[&call.target].machine_body() {
            // The comparison domain excludes both images and both explicit
            // overlays throughout this window. A call outside it is not
            // licensed by the receipt, even if its raw RAM token matches.
            let (lo, size, _) = host.window.expect("authorized private stack");
            let sp = call.saved[&body.sp];
            let offset = s.bvsub(sp, lo);
            let room = s.bv_u64(size - 8, 64);
            let contained = s.bvule(offset, room);
            if !host.discharges(s, contained)? {
                return Ok(Projection::Original("slot_outside_private_stack"));
            }
            if !arch_common::registers::x86::canonical(call.resume(self).pc) {
                return Ok(Projection::Original("noncanonical_resume"));
            }
            let guard = proj.register_guard(s)?;
            if !host.discharges(s, guard)? { return Ok(Projection::Original("entry_guard")); }
        }
        let updates = proj.evaluate_registers(s)?;
        if s.over_limit() { return Err(RamFailure::SolverBudget.error("solver term budget exhausted")); }
        for &(r, value) in &updates {
            if regs.get(&r).is_none_or(|&existing| s.sort(existing) != s.sort(value)) {
                return Ok(Projection::Original("width_mismatch"));
            }
        }
        regs.extend(updates);
        Ok(Projection::Applied)
    }
    pub(crate) fn project(&self, call: &RamActivation, s: &mut Terms, path: Term,
        regs: &mut transition::Bank, ram: &mut Term) -> Result<bool, String> {
        use crate::spec::{Bus, Output, RegionKind, Source, WordInit};
        let site = &self.sites[&(call.owner, call.block)];
        let Ok(producer) = &site.producer else { return Ok(false) };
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
    fn entry_token_matches(
        &self, s: &mut sat_smt::Solver, boundary: ReturnBoundary, resume: Address,
        read_entry: impl FnOnce(&mut sat_smt::Solver, Term, Term, ir_core::ast::Access) -> Result<Term, RamError>,
    ) -> Result<Term, RamError> {
        let raw = match boundary.storage() {
            ReturnStorage::Stack { sp, width, endian, .. } => {
                if !matches!(boundary.rule(), TokenRule::Exact { .. }) { return Ok(s.ff()); }
                let sp = low(s, self.saved[&sp], 64);
                read_entry(s, sp, self.ram, ir_core::ast::Access { width, endian, align: 1 })?
            }
            ReturnStorage::Link { reg } => self.saved[&reg],
        };
        // One width, context and PC check for both storage conventions.
        Ok(boundary::token_matches(s, boundary, raw, resume))
    }

    /// Check the state *after* CALL setup and before any callee instruction,
    /// even if that instruction faults or never returns.
    pub fn entry_condition(
        &self, plan: &RamPlan, s: &mut sat_smt::Solver, canonical: bool,
        read_entry: impl FnOnce(&mut sat_smt::Solver, Term, Term, ir_core::ast::Access) -> Result<Term, RamError>,
    ) -> Result<Term, RamError> {
        use transition::memory::fits;
        let Some(m) = plan.bodies.programs[&self.target].machine_body() else { return Ok(s.tt()) };
        let sp = low(s, self.saved[&m.sp], 64);
        let modulus = s.bv_u64(u64::from(m.stack.modulus), 64);
        let residue = s.bvurem(sp, modulus);
        let aligned = eq64(s, residue, u64::from(m.stack.residue));
        let resume = self.resume(plan);
        let boundary = plan.sites[&(self.owner, self.block)].invocation.boundary();
        let Some(boundary) = boundary.return_boundary else { return Ok(s.ff()) };
        let token = self.entry_token_matches(s, boundary, resume, read_entry)?;
        let room = match boundary.storage() {
            ReturnStorage::Stack { adjust, .. } => {
                let size = u64::from(adjust) + u64::from(m.home.max(1));
                if canonical { stack_range_valid(s, sp, u32::from(m.home)) } else { fits(s, sp, size) }
            }
            ReturnStorage::Link { .. } => s.tt(),
        };
        Ok(s.and(&[aligned, room, token]))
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

    #[test]
    fn stack_entry_token_uses_effective_bytes_and_exact_context() -> Result<(), String> {
        use crate::compare::{RomPool, SegmentWork, Table};
        use ir_core::ast::ContextId;
        let target = arch_common::MachineTarget::X86_SYSV;
        let pc = target.pc(ContextId(0), 0x401005).map_err(|e| e.to_string())?;
        let resume = pc.address();
        let boundary = target.return_boundary(pc).map_err(|e| e.to_string())?;
        let slot = 0x700008;
        let mut s = sat_smt::Solver::with_config(Default::default());
        let mut ram = s.declare_array("ram", 64, 8);
        for (i, byte) in resume.pc.to_le_bytes().into_iter().enumerate() {
            let at = s.bv_u64(slot + i as u64, 64);
            let value = s.bv_u64(byte.into(), 8);
            ram = s.store(ram, at, value);
        }
        let activation = RamActivation {
            owner: resume, block: BlockId(0), target: resume,
            saved: [(arch_common::registers::x86::RSP, s.bv_u64(slot, 64))].into(), ram,
        };
        // Raw RAM holds the correct return PC. A one-byte overlay changes
        // just its high byte, before any callee instruction has executed.
        let overlay = Side { table: Some(Table { base: slot + 7, bytes: vec![1] }), ..Default::default() };
        for (at, side, expected) in [
            (resume, None, true), (resume, Some(&overlay), false),
            (Address { context: ContextId(1), ..resume }, None, false),
        ] {
            let valid = activation.entry_token_matches(&mut s, boundary, at, |s, address, ram, access| {
                SegmentWork::default().read(s, address, ram, access, side, &mut RomPool::default())
            })?;
            assert_eq!(s.bool_value(valid), Some(expected), "{at:?} {side:?}");
        }
        Ok(())
    }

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

    fn supplied_prog(pc: u64, src: &str) -> Result<Program, Refusal> {
        let f = ir_core::text::parse(src).map_err(Refusal::Invalid)?;
        Program::supplied(
            Address { context: ir_core::ast::ContextId(0), pc },
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            f,
        )
        .map_err(Refusal::Invalid)
    }

    fn x86_supplied_prog(pc: u64, src: &str) -> Result<Program, Refusal> {
        let f = ir_core::text::parse(src).map_err(Refusal::Invalid)?;
        Program::supplied(
            Address { context: ir_core::ast::ContextId(0), pc },
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            f,
        )
        .map_err(Refusal::Invalid)
    }

    fn publish_and_admit(reqs: &[Request]) -> Result<Plan, Refusal> {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "custom-ir-r82b-ram-unit-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        std::fs::create_dir(&dir)?;
        let res = (|| {
            publish(&dir, reqs)?;
            admit(&dir, reqs)
        })();
        let _ = std::fs::remove_dir_all(&dir);
        res
    }

    fn base_scalar_contract() -> crate::spec::Contract {
        crate::spec::Contract {
            registers: [(RegId(0), crate::spec::WordInit::Full(Width::B8))].into(),
            spec_args: vec![crate::spec::Source::Register(RegId(0))],
            outputs: vec![(crate::spec::Output::Register(RegId(0)), crate::spec::Output::Return(0))],
            ..Default::default()
        }
    }

    fn bind_comparison(
        plan: &Plan,
        root: &Program,
        c: &crate::compare::Contract<'_>,
    ) -> Result<RamPlan, Refusal> {
        plan.ram_calls(root, RamHost::Comparison(c, &c.sides[0]))
    }

    fn seed_regs(s: &mut Terms, spec: &[(RegId, u32)]) -> transition::Bank {
        spec.iter()
            .map(|&(r, w)| (r, s.declare_bv(&format!("r{}", r.0), w)))
            .collect()
    }

    #[test]
    fn eliminated_callee_replay_exhaustion_is_a_budget_refusal() -> Result<(), Refusal> {
        use crate::spec::{ExactError, ExactLimits, Verdict, exact_checked};
        use ir_core::text::parse;
        let leaf = supplied_prog(4, "fn @leaf() -> () { entry: jump a\n a: jump b\n b: jump c
            c: jump d\n d: write_reg[0,bv8] 1:bv8\n ret }")?;
        let mut contract = base_scalar_contract();
        let plan = publish_and_admit(&[Request::verification(
            leaf, parse("fn @one(%x:bv8) -> bv8 { entry: ret 1:bv8 }")?,
            contract.clone(), ExactMethod::ExactSmtUnsat,
        )?])?;
        let root = supplied_prog(0, "fn @root() -> () { entry: call 0:bv32,4:bv64,done\n done: ret }")?;
        contract.calls = Some(std::sync::Arc::new(plan.calls(&root, &contract)?));
        let spec = parse("fn @zero(%x:bv8) -> bv8 { entry: ret 0:bv8 }")?;
        let run = |max_blocks| exact_checked(root.original().function(), &spec, &contract,
            ExactLimits { max_blocks, ..Default::default() }, &mut Vec::new(), None);
        let err = run(4).expect_err("projection fits but replay executes all seven original blocks");
        assert!(matches!(&err, ExactError::Budget(why) if why.contains("original-body replay")), "{err:?}");
        assert_eq!(Refusal::from(err), Refusal::Budget("exact solver"));
        assert!(matches!(run(7)?, Verdict::Counterexample(_)));
        Ok(())
    }

    #[test]
    fn scalar_projection_refusal_reasons_hit_exact_conditions() -> Result<(), String> {
        use crate::spec::{Byte, Output, RegionKind, Source, WordInit};
        use sat_smt::Solver;
        let root_src = "fn @root() -> () { entry: call 0:bv32, 4:bv64, done\n done: ret }";
        let leaf_src = "fn @leaf() -> () {
            entry:
              %x:bv8 = read_reg[0, bv8]
              %y:bv8 = add %x, 1:bv8
              write_reg[3, bv8] 7:bv8
              write_reg[17, bv1] 1:bv1
              write_reg[0, bv8] %y
              ret
        }";
        let spec_src = "fn @inc(%x:bv8) -> bv8 { entry: %y:bv8 = add %x, 1:bv8\n ret %y }";
        let root = supplied_prog(0, root_src).map_err(|e| e.to_string())?;
        let leaf = supplied_prog(4, leaf_src).map_err(|e| e.to_string())?;
        let req = Request::verification(
            leaf.clone(),
            ir_core::text::parse(spec_src)?,
            base_scalar_contract(),
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let plan = publish_and_admit(&[req]).map_err(|e| e.to_string())?;
        let cmp = crate::compare::Contract::default();
        let ram_plan = bind_comparison(&plan, &root, &cmp).map_err(|e| e.to_string())?;
        let caller = root.entry();
        let target = leaf.entry();
        let site = &ram_plan.sites[&(caller, BlockId(0))];
        let producer = site.producer.as_ref().expect("eligible producer");
        let mut s = Solver::default();
        let path = s.tt();
        let mem = s.declare_array("mem", 64, 8);
        let regs = seed_regs(&mut s, &[(RegId(0), 8), (RegId(3), 8), (RegId(17), 1)]);
        let ok_ctx = eliminate::ScalarContext {
            call: eliminate::CallSiteId { owner: caller, block: BlockId(0), target },
            canonical_48: false,
            private_stack: false,
            has_overlay: false,
            machine_call: false,
        };
        let snap = || Snapshot { regs: &regs, ram: mem, path };
        let empty_live = || Some(eliminate::Demand::empty());
        let live_of = |r: RegId| move || Some(eliminate::Demand::Set(BTreeSet::from([r])));

        // Baseline positive check succeeds and evaluates r0 without mutating memory.
        let proj = producer
            .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), empty_live, &s, ok_ctx)
            .map_err(|e| e.to_string())?;
        let updates = proj.evaluate_registers(&mut s)?;
        assert_eq!(updates.len(), 1);
        assert_eq!(updates[0].0, RegId(0));

        // 1. Wrong owner.
        let mut bad = ok_ctx;
        bad.call.owner = Address { context: ir_core::ast::ContextId(0), pc: 99 };
        let mut live_called = false;
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), || { live_called = true; Some(eliminate::Demand::empty()) }, &s, bad)
                .err(),
            Some("observer_mismatch")
        );
        assert!(!live_called, "cheap owner check must precede liveness");

        // 2. Wrong invocation (block and target).
        let mut bad = ok_ctx;
        bad.call.block = BlockId(1);
        assert_eq!(
            producer.authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), empty_live, &s, bad).err(),
            Some("observer_mismatch")
        );
        let mut bad = ok_ctx;
        bad.call.target = Address { context: ir_core::ast::ContextId(0), pc: 8 };
        assert_eq!(
            producer.authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), empty_live, &s, bad).err(),
            Some("observer_mismatch")
        );

        // 3. Changed body (re-parsed distinct OwnedVerifiedFunction bound with old Producer).
        let changed_leaf = supplied_prog(4, &leaf_src.replace("add %x, 1:bv8", "add %x, 2:bv8"))
            .map_err(|e| e.to_string())?;
        let changed_bodies = OriginalBodies::collect(
            root.entry(),
            [root.clone(), changed_leaf],
            ram_plan.bodies.observation.clone(),
            ram_plan.bodies.domain.clone(),
            Precondition::default(),
            true,
        )
        .map_err(|e| e.to_string())?;
        let changed_inv = changed_bodies
            .invocation(caller, BlockId(0), target)
            .map_err(|e| e.to_string())?;
        assert_eq!(
            producer
                .authorize_scalar(&changed_bodies, &changed_inv, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("observer_mismatch")
        );

        // 4. Missing entry input (must fail before liveness is invoked).
        let mut missing_regs = regs.clone();
        missing_regs.remove(&RegId(0));
        let missing_snap = Snapshot { regs: &missing_regs, ram: mem, path };
        let mut live_called = false;
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, missing_snap, || { live_called = true; Some(eliminate::Demand::empty()) }, &s, ok_ctx)
                .err(),
            Some("missing_input")
        );
        assert!(!live_called, "missing_input must precede liveness");

        // 5. Live omitted 8-bit register, 1-bit flag, Demand::all(), and exhausted liveness budget.
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), live_of(RegId(3)), &s, ok_ctx)
                .err(),
            Some("live_clobber")
        );
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), live_of(RegId(17)), &s, ok_ctx)
                .err(),
            Some("live_clobber")
        );
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), || Some(eliminate::Demand::all()), &s, ok_ctx)
                .err(),
            Some("live_clobber")
        );
        assert_eq!(
            producer
                .authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), || None, &s, ok_ctx)
                .err(),
            Some("liveness_budget")
        );

        // 6. Machine activation flag.
        let mut bad = ok_ctx;
        bad.machine_call = true;
        assert_eq!(
            producer.authorize_scalar(&ram_plan.bodies, &site.invocation, snap(), empty_live, &s, bad).err(),
            Some("machine_activation")
        );

        // 7. canonical_48 bound consistently in RamHost::Comparison.
        let cmp_c48 = crate::compare::Contract { canonical_48: true, ..Default::default() };
        let plan_c48 = bind_comparison(&plan, &root, &cmp_c48).map_err(|e| e.to_string())?;
        let site_c48 = &plan_c48.sites[&(caller, BlockId(0))];
        assert_eq!(
            site_c48
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&plan_c48.bodies, &site_c48.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("canonical_address")
        );

        // 8. Private stack window bound consistently in RamHost::Comparison.
        let cmp_stack = crate::compare::Contract {
            private_stack: Some(crate::equiv::PrivateStack { sp: RegId(4), frame: 16, alignment: 8 }),
            ..Default::default()
        };
        let plan_stack = bind_comparison(&plan, &root, &cmp_stack).map_err(|e| e.to_string())?;
        let site_stack = &plan_stack.sites[&(caller, BlockId(0))];
        assert_eq!(
            site_stack
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&plan_stack.bodies, &site_stack.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("private_stack")
        );

        // 9. Incompatible overlay (Table and ReadOnlyImage).
        let mut cmp_tbl = crate::compare::Contract::default();
        cmp_tbl.sides[0].table = Some(crate::compare::Table { base: 0x4000, bytes: vec![1, 2] });
        let plan_tbl = bind_comparison(&plan, &root, &cmp_tbl).map_err(|e| e.to_string())?;
        let site_tbl = &plan_tbl.sites[&(caller, BlockId(0))];
        let mut bad = ok_ctx;
        bad.has_overlay = true;
        assert_eq!(
            site_tbl
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&plan_tbl.bodies, &site_tbl.invocation, snap(), empty_live, &s, bad)
                .err(),
            Some("overlay")
        );

        // 10. Eventful callee (symbolic_undefined_flags + ReadInput(0, B16)).
        let ev_leaf = x86_supplied_prog(
            4,
            "fn @ev() -> () { entry: %u:bv16 = read_input[0, bv16]\n write_reg[0, bv8] 1:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let ev_root = x86_supplied_prog(0, root_src).map_err(|e| e.to_string())?;
        let ev_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            symbolic_undefined_flags: true,
            ..Default::default()
        };
        let ev_req = Request::verification(
            ev_leaf,
            ir_core::text::parse("fn @one() -> bv8 { entry: ret 1:bv8 }")?,
            ev_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let ev_plan = publish_and_admit(&[ev_req]).map_err(|e| e.to_string())?;
        let ev_ram = bind_comparison(&ev_plan, &ev_root, &cmp).map_err(|e| e.to_string())?;
        let ev_site = &ev_ram.sites[&(caller, BlockId(0))];
        assert_eq!(
            ev_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&ev_ram.bodies, &ev_site.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("eventful_callee")
        );

        // 11. Memory-reading callee.
        let rd_leaf = supplied_prog(
            4,
            "fn @rd() -> () { entry: %b:bv8 = read_mem[bv8, le, align=1] 16:bv64\n write_reg[0, bv8] %b\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let span16 = ByteSpan::absolute(16, 1).expect("span");
        let rd_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
            regions: vec![crate::spec::Region { span: span16, bytes: vec![Byte::ANY], kind: RegionKind::Ram }],
            spec_args: vec![Source::Memory(crate::spec::MemoryWord { span: span16, endian: ir_core::ast::Endian::Little })],
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            ..Default::default()
        };
        let rd_req = Request::verification(
            rd_leaf,
            ir_core::text::parse("fn @id(%b:bv8) -> bv8 { entry: ret %b }")?,
            rd_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let rd_plan = publish_and_admit(&[rd_req]).map_err(|e| e.to_string())?;
        let rd_ram = bind_comparison(&rd_plan, &root, &cmp).map_err(|e| e.to_string())?;
        let rd_site = &rd_ram.sites[&(caller, BlockId(0))];
        assert_eq!(
            rd_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&rd_ram.bodies, &rd_site.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("memory_effect")
        );

        // 12. Memory-writing callee.
        let wr_leaf = supplied_prog(
            4,
            "fn @wr() -> () { entry: write_mem[bv8, le, align=1] 16:bv64, 7:bv8\n write_reg[0, bv8] 1:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let wr_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
            regions: vec![crate::spec::Region { span: span16, bytes: vec![Byte::ANY], kind: RegionKind::Ram }],
            outputs: vec![
                (Output::Register(RegId(0)), Output::Return(0)),
                (Output::Memory(crate::spec::MemoryWord { span: span16, endian: ir_core::ast::Endian::Little }), Output::Return(1)),
            ],
            ..Default::default()
        };
        let wr_req = Request::verification(
            wr_leaf,
            ir_core::text::parse("fn @pair() -> (bv8, bv8) { entry: ret 1:bv8, 7:bv8 }")?,
            wr_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let wr_plan = publish_and_admit(&[wr_req]).map_err(|e| e.to_string())?;
        let wr_ram = bind_comparison(&wr_plan, &root, &cmp).map_err(|e| e.to_string())?;
        let wr_site = &wr_ram.sites[&(caller, BlockId(0))];
        assert_eq!(
            wr_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&wr_ram.bodies, &wr_site.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("memory_effect")
        );

        // 13. Precondition (requires != None) and conditional register init.
        let pred_fn = ir_core::text::parse("fn @is_zero(%x:bv8) -> bv1 { entry: %z:bv1 = eq %x, 0:bv8\n ret %z }")?;
        let pred = Predicate::check(
            Arc::new(OwnedVerifiedFunction::verify(pred_fn).map_err(|e| e.to_string())?),
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
            Moment::Entry,
            &[(RegId(0), Width::B8)].into(),
            &[],
        )
        .map_err(|e| e.to_string())?;
        let pre_leaf = supplied_prog(
            4,
            "fn @id_r0() -> () { entry: %x:bv8 = read_reg[0, bv8]\n write_reg[0, bv8] %x\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let pre_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            requires: Some(Precondition { conjuncts: Box::new([Requirement::Predicate(pred)]) }),
            ..Default::default()
        };
        let pre_req = Request::verification(
            pre_leaf,
            ir_core::text::parse("fn @zero() -> bv8 { entry: ret 0:bv8 }")?,
            pre_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let pre_plan = publish_and_admit(&[pre_req]).map_err(|e| e.to_string())?;
        let pre_ram = bind_comparison(&pre_plan, &root, &cmp).map_err(|e| e.to_string())?;
        let pre_site = &pre_ram.sites[&(caller, BlockId(0))];
        assert_eq!(
            pre_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&pre_ram.bodies, &pre_site.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("precondition")
        );

        let fixed_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Fixed(Bits::from_u64(Width::B8, 3)))].into(),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            ..Default::default()
        };
        let fixed_leaf = supplied_prog(
            4,
            "fn @id_r0() -> () { entry: %x:bv8 = read_reg[0, bv8]\n write_reg[0, bv8] %x\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let fixed_req = Request::verification(
            fixed_leaf,
            ir_core::text::parse("fn @three() -> bv8 { entry: ret 3:bv8 }")?,
            fixed_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let fixed_plan = publish_and_admit(&[fixed_req]).map_err(|e| e.to_string())?;
        let fixed_ram = bind_comparison(&fixed_plan, &root, &cmp).map_err(|e| e.to_string())?;
        let fixed_site = &fixed_ram.sites[&(caller, BlockId(0))];
        assert_eq!(
            fixed_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&fixed_ram.bodies, &fixed_site.invocation, snap(), empty_live, &s, ok_ctx)
                .err(),
            Some("conditional_register")
        );

        // 14. Unlowerable/oversized pure specs (`bv65535` `adc`, `clz`, `udiv`,
        // `lane_map` `udiv`, and `zext` fanout from a 16-leaf `bv8` `ite`) behind
        // constant-false branches refuse before liveness or term allocation.
        let wide_leaf = supplied_prog(
            4,
            "fn @one_leaf() -> () { entry: write_reg[0, bv8] 1:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let mut ite16_body = String::from(
            "fn @ite16_zext(%x:bv8) -> bv8 {\nentry:\n  br_if 0:bv1, dead, live\ndead:\n",
        );
        // Build a 16-leaf binary tree of `select` over `bv8` inputs using unique numeric names.
        for i in 0..8usize {
            let a = i * 2;
            let b = a + 1;
            ite16_body.push_str(&format!("  %p{i}:bv1 = eq %x, {i}:bv8\n"));
            ite16_body.push_str(&format!("  %l{i}:bv8 = select %p{i}, {a}:bv8, {b}:bv8\n"));
        }
        for i in 0..4usize {
            let a = i * 2;
            let b = a + 1;
            ite16_body.push_str(&format!("  %q{i}:bv1 = eq %x, {}:bv8\n", i + 8));
            ite16_body.push_str(&format!("  %m{i}:bv8 = select %q{i}, %l{a}, %l{b}\n"));
        }
        for i in 0..2usize {
            let a = i * 2;
            let b = a + 1;
            ite16_body.push_str(&format!("  %s{i}:bv1 = eq %x, {}:bv8\n", i + 12));
            ite16_body.push_str(&format!("  %n{i}:bv8 = select %s{i}, %m{a}, %m{b}\n"));
        }
        ite16_body.push_str("  %t:bv1 = eq %x, 14:bv8\n  %tree:bv8 = select %t, %n0, %n1\n");
        let mut ite16_wide = ite16_body.clone();
        ite16_wide.push_str("  %w:bv1024 = zext[bv1024] %tree\n  ret 0:bv8\nlive:\n  ret 1:bv8\n}");
        let mut ite16_fanout = ite16_body.clone();
        // Every individual op is <= 512 bits (8 limbs), but 140 zext[bv512] over a 16-leaf
        // select tree exceeds MAX_SPEC_LOWERING_LIMBS (140 * 8 * 16 = 17,920 > 16,384).
        for i in 0..140usize {
            ite16_fanout.push_str(&format!("  %z{i}:bv512 = zext[bv512] %tree\n"));
        }
        ite16_fanout.push_str("  ret 0:bv8\nlive:\n  ret 1:bv8\n}");
        let mut ite16_not_fanout = ite16_body.clone();
        ite16_not_fanout.push_str("  %inv:bv8 = not %tree\n");
        for i in 0..140usize {
            ite16_not_fanout.push_str(&format!("  %z{i}:bv512 = zext[bv512] %inv\n"));
        }
        ite16_not_fanout.push_str("  ret 0:bv8\nlive:\n  ret 1:bv8\n}");
        let mut ite16_concat_fanout = ite16_body;
        // Cartesian product of two 16-leaf trees -> 256 leaves; 100 concat[bv16] exceeds limb cap.
        ite16_concat_fanout.push_str("  %inv:bv8 = not %tree\n  %pair:bv16 = concat %tree, %inv\n");
        for i in 0..70usize {
            ite16_concat_fanout.push_str(&format!("  %c{i}:bv16 = add %pair, {i}:bv16\n"));
        }
        ite16_concat_fanout.push_str("  ret 0:bv8\nlive:\n  ret 1:bv8\n}");
        let mut udiv_chain = String::from("fn @wide_udiv() -> bv8 {\nentry:\n  br_if 0:bv1, dead, live\ndead:\n");
        for i in 0..1_000usize {
            udiv_chain.push_str(&format!("  %u{i}:bv65535 = udiv 1:bv65535, 1:bv65535\n"));
        }
        udiv_chain.push_str("  ret 0:bv8\nlive:\n  ret 1:bv8\n}");
        for (wide_spec, needs_arg) in [
            (
                "fn @wide_adc() -> bv8 {
                    entry: br_if 0:bv1, dead, live
                    dead:
                      %r:bv65535, %c:bv1, %o:bv1 = adc 0:bv65535, 0:bv65535, 0:bv1
                      ret 0:bv8
                    live:
                      ret 1:bv8
                }".to_owned(),
                false,
            ),
            (
                "fn @wide_clz() -> bv8 {
                    entry: br_if 0:bv1, dead, live
                    dead:
                      %x:bv65535 = clz 0:bv65535
                      ret 0:bv8
                    live:
                      ret 1:bv8
                }".to_owned(),
                false,
            ),
            (udiv_chain, false),
            (
                "fn @wide_lanemap() -> bv8 {
                    entry: br_if 0:bv1, dead, live
                    dead:
                      %x:bv65535 = lane_map[bv65535, udiv] 1:bv65535, 1:bv65535
                      ret 0:bv8
                    live:
                      ret 1:bv8
                }".to_owned(),
                false,
            ),
            (ite16_wide, true),
            (ite16_fanout, true),
            (ite16_not_fanout, true),
            (ite16_concat_fanout, true),
        ] {
            let wide_c = crate::spec::Contract {
                registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
                spec_args: if needs_arg { vec![Source::Register(RegId(0))] } else { vec![] },
                outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
                ..Default::default()
            };
            let wide_req = Request::verification(
                wide_leaf.clone(),
                ir_core::text::parse(&wide_spec)?,
                wide_c,
                ExactMethod::ExactSmtUnsat,
            )
            .map_err(|e| e.to_string())?;
            let wide_plan = publish_and_admit(&[wide_req]).map_err(|e| e.to_string())?;
            let wide_ram = bind_comparison(&wide_plan, &root, &cmp).map_err(|e| e.to_string())?;
            let wide_site = &wide_ram.sites[&(caller, BlockId(0))];
            let terms_before = s.len();
            let mut live_called = false;
            assert_eq!(
                wide_site
                    .producer
                    .as_ref()
                    .expect("producer")
                    .authorize_scalar(&wide_ram.bodies, &wide_site.invocation, snap(), || { live_called = true; Some(eliminate::Demand::empty()) }, &s, ok_ctx)
                    .err(),
                Some("spec_lowering_unsupported")
            );
            assert!(!live_called, "spec lowering check must precede liveness");
            assert_eq!(s.len(), terms_before, "preflight must allocate zero terms");
        }

        // 15. Width mismatch on second output refuses in `authorize_scalar` before
        // evaluation (and before liveness), leaving `bad_regs` untouched in `project_comparison`.
        let pair_leaf = supplied_prog(
            4,
            "fn @pair_regs() -> () { entry: write_reg[0, bv8] 5:bv8\n write_reg[1, bv8] 9:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let pair_c = crate::spec::Contract {
            registers: [(RegId(0), WordInit::Full(Width::B8)), (RegId(1), WordInit::Full(Width::B8))].into(),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0)), (Output::Register(RegId(1)), Output::Return(1))],
            ..Default::default()
        };
        let pair_req = Request::verification(
            pair_leaf,
            ir_core::text::parse("fn @pair_spec() -> (bv8, bv8) { entry: ret 5:bv8, 9:bv8 }")?,
            pair_c,
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let pair_plan = publish_and_admit(&[pair_req]).map_err(|e| e.to_string())?;
        let pair_ram = bind_comparison(&pair_plan, &root, &cmp).map_err(|e| e.to_string())?;
        let pair_site = &pair_ram.sites[&(caller, BlockId(0))];
        let mut bad_regs = seed_regs(&mut s, &[(RegId(0), 8), (RegId(1), 16)]);
        let before = bad_regs.clone();
        let bad_snap = Snapshot { regs: &bad_regs, ram: mem, path };
        let mut live_called = false;
        assert_eq!(
            pair_site
                .producer
                .as_ref()
                .expect("producer")
                .authorize_scalar(&pair_ram.bodies, &pair_site.invocation, bad_snap, || { live_called = true; Some(eliminate::Demand::empty()) }, &s, ok_ctx)
                .err(),
            Some("width_mismatch")
        );
        assert!(!live_called, "width_mismatch must precede liveness");
        let call = pair_ram.enter(caller, BlockId(0), &bad_regs, mem).expect("enter");
        let host = ProjectionHost { domain: s.tt(), path, canonical_48: false, window: None, has_overlay: false };
        let projected = pair_ram.project_comparison(&call, &[], host, &mut s, &mut bad_regs)?;
        assert_eq!(projected, Projection::Original("width_mismatch"));
        assert_eq!(bad_regs, before, "failed projection must not partially mutate registers");
        Ok(())
    }

    #[test]
    fn nested_and_host_liveness_tracks_omitted_clobbers() -> Result<(), String> {
        let leaf = supplied_prog(
            8,
            "fn @leaf() -> () { entry: write_reg[3, bv8] 7:bv8\n write_reg[0, bv8] 1:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let mid = supplied_prog(
            4,
            "fn @mid() -> () { entry: call 0:bv32, 8:bv64, done\n done: ret }",
        )
        .map_err(|e| e.to_string())?;
        let leaf_req = Request::verification(
            leaf.clone(),
            ir_core::text::parse("fn @one() -> bv8 { entry: ret 1:bv8 }")?,
            crate::spec::Contract {
                registers: [(RegId(0), crate::spec::WordInit::Full(Width::B8))].into(),
                outputs: vec![(crate::spec::Output::Register(RegId(0)), crate::spec::Output::Return(0))],
                ..Default::default()
            },
            ExactMethod::ExactSmtUnsat,
        )
        .map_err(|e| e.to_string())?;
        let plan = publish_and_admit(&[leaf_req]).map_err(|e| e.to_string())?;
        let mid_map = BTreeMap::from([(mid.entry(), mid.clone()), (leaf.entry(), leaf)]);

        // Build RamPlans containing root -> mid -> leaf under three root continuations.
        let check_live = |root_src: &str, observe_r3: bool, device_in_root: bool| -> Result<bool, String> {
            let root = supplied_prog(0, root_src).map_err(|e| e.to_string())?;
            let mut c = crate::compare::Contract::default();
            if observe_r3 {
                c.registers.insert(RegId(3));
            }
            if device_in_root {
                c.observe = crate::compare::Observe::Events;
            }
            let mut programs = mid_map.clone();
            programs.insert(root.entry(), root.clone());
            let obs = RamHost::Comparison(&c, &c.sides[0]).observation(&root, &programs).map_err(|e| e.to_string())?;
            let bodies = OriginalBodies::collect(root.entry(), programs.into_values(), obs, domain(), Precondition::default(), true)
                .map_err(|e| e.to_string())?;
            let bindings = BTreeMap::from([
                ((root.entry(), BlockId(0)), mid.entry()),
                ((mid.entry(), BlockId(0)), Address { context: ir_core::ast::ContextId(0), pc: 8 }),
            ]);
            let rp = RamPlan::bind(bodies, bindings, Some(&plan)).map_err(|e| e.to_string())?;
            let callers = [(root.entry(), BlockId(0))];
            let mut budget = LIVENESS_WORK_BUDGET;
            let live = rp
                .live_after_call(mid.entry(), BlockId(0), &callers, &mut budget)
                .expect("within budget");
            Ok(live.contains(RegId(3)))
        };
        assert!(check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: %x:bv8 = read_reg[3, bv8]\n ret }", false, false)?);
        assert!(!check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: write_reg[3, bv8] 0:bv8\n %x:bv8 = read_reg[3, bv8]\n ret }", false, false)?);
        assert!(check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: device_write[2, bv8] 0:bv8\n ret }", false, true)?);
        assert!(!check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: write_reg[3, bv8] 0:bv8\n device_write[2, bv8] 0:bv8\n ret }", false, true)?);
        assert!(check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: trap_exit[2] }", true, false)?);
        assert!(!check_live("fn @r() -> () { entry: call 0:bv32, 4:bv64, d\n d: write_reg[3, bv8] 0:bv8\n trap_exit[2] }", true, false)?);
        Ok(())
    }

    #[test]
    fn demand_all_scales_with_device_writes_handles_cycles_and_respects_budget() -> Result<(), String> {
        use eliminate::Demand;
        // Build a caller with 2,000 device_write blocks behind a constant-false branch.
        let count = 2_000usize;
        let mut src = String::from(
            "fn @many() -> () {\nentry:\n  call 0:bv32, 4:bv64, gate\ngate:\n  br_if 0:bv1, d0, done\n",
        );
        for i in 0..count {
            let next = if i + 1 < count { format!("d{}", i + 1) } else { "done".into() };
            src.push_str(&format!("d{i}:\n  device_write[2, bv8] 0:bv8\n  jump {next}\n"));
        }
        src.push_str("done:\n  ret\n}");
        let root = supplied_prog(0, &src).map_err(|e| e.to_string())?;
        let leaf = supplied_prog(
            4,
            "fn @leaf() -> () { entry: write_reg[3, bv8] 7:bv8\n write_reg[0, bv8] 1:bv8\n ret }",
        )
        .map_err(|e| e.to_string())?;
        let rp = RamPlan::originals(root, [leaf]).map_err(|e| e.to_string())?;
        let mut budget = LIVENESS_WORK_BUDGET;
        let demand = rp
            .live_after_call(rp.root(), BlockId(0), &[], &mut budget)
            .expect("2,000 device_write blocks stay well within O(1)-demand budget");
        assert_eq!(demand, Demand::all());
        assert!(demand.contains(RegId(3)));
        assert!(demand.contains(RegId(999)));

        // Exhausting the work meter fails closed to None (concrete fallback).
        let mut tiny = 16usize;
        assert!(rp.live_after_call(rp.root(), BlockId(0), &[], &mut tiny).is_none());

        // Demand::All propagates cleanly through a mutual cycle (A -> B -> A).
        let cyc_root = supplied_prog(
            0,
            "fn @r() -> () { entry: call 0:bv32, 4:bv64, after\n after: call 0:bv32, 8:bv64, done\n done: ret }",
        )
        .map_err(|e| e.to_string())?;
        let cyc_leaf = supplied_prog(4, "fn @leaf() -> () { entry: ret }").map_err(|e| e.to_string())?;
        let cyc_a = supplied_prog(8, "fn @a() -> () { entry: call 0:bv32, 12:bv64, done\n done: ret }")
            .map_err(|e| e.to_string())?;
        let cyc_b = supplied_prog(12, "fn @b() -> () { entry: call 0:bv32, 8:bv64, done\n done: ret }")
            .map_err(|e| e.to_string())?;
        let cyc_rp = RamPlan::originals(cyc_root, [cyc_leaf, cyc_a, cyc_b]).map_err(|e| e.to_string())?;
        let mut cyc_budget = LIVENESS_WORK_BUDGET;
        let cyc_demand = cyc_rp
            .live_after_call(cyc_rp.root(), BlockId(0), &[], &mut cyc_budget)
            .expect("mutual cycle terminates cleanly");
        assert_eq!(cyc_demand, Demand::all());

        // Demand::All minus a killed register propagates properly across loops and calls.
        let loop_root = supplied_prog(
            0,
            "fn @lr() -> () {
                entry: call 0:bv32, 4:bv64, head
                head:
                  write_reg[3, bv8] 0:bv8
                  br_if 0:bv1, dev, head
                dev:
                  device_write[2, bv8] 0:bv8
                  jump head
            }",
        )
        .map_err(|e| e.to_string())?;
        let loop_leaf = supplied_prog(4, "fn @leaf() -> () { entry: ret }").map_err(|e| e.to_string())?;
        let loop_rp = RamPlan::originals(loop_root, [loop_leaf]).map_err(|e| e.to_string())?;
        let mut loop_budget = LIVENESS_WORK_BUDGET;
        let loop_demand = loop_rp
            .live_after_call(loop_rp.root(), BlockId(0), &[], &mut loop_budget)
            .expect("loop demand converges");
        assert!(!loop_demand.contains(RegId(3)));
        assert!(loop_demand.contains(RegId(4)));
        // Repeated calls to a multi-register callee share one Rc summary without deep cloning.
        // Build with an empty comparison observation set so root exit demands nothing and
        // r0..r49 must genuinely propagate from the callee summary.
        let mut wide_callee = String::from("fn @wide() -> () {\nentry:\n");
        for r in 0..50u16 {
            wide_callee.push_str(&format!("  %v{r}:bv8 = read_reg[{r}, bv8]\n"));
        }
        wide_callee.push_str("  ret\n}");
        let wide_prog = supplied_prog(4, &wide_callee).map_err(|e| e.to_string())?;
        let mut multi_caller = String::from("fn @mc() -> () {\nentry:\n");
        for i in 0..20usize {
            let next = if i + 1 < 20 { format!("c{}", i + 1) } else { "done".into() };
            if i > 0 {
                multi_caller.push_str(&format!("c{i}:\n"));
            }
            multi_caller.push_str(&format!("  call 0:bv32, 4:bv64, {next}\n"));
        }
        multi_caller.push_str("done:\n  ret\n}");
        let mc_prog = supplied_prog(0, &multi_caller).map_err(|e| e.to_string())?;
        let empty_cmp = crate::compare::Contract::default();
        let mc_programs = BTreeMap::from([(mc_prog.entry(), mc_prog.clone()), (wide_prog.entry(), wide_prog)]);
        let mc_obs = RamHost::Comparison(&empty_cmp, &empty_cmp.sides[0])
            .observation(&mc_prog, &mc_programs)
            .map_err(|e| e.to_string())?;
        let mc_bodies = OriginalBodies::collect(
            mc_prog.entry(),
            mc_programs.into_values(),
            mc_obs,
            domain(),
            Precondition::default(),
            true,
        )
        .map_err(|e| e.to_string())?;
        let mc_bindings: BTreeMap<_, _> = (0..20u32)
            .map(|i| ((mc_prog.entry(), BlockId(i)), Address { context: ir_core::ast::ContextId(0), pc: 4 }))
            .collect();
        let mc_rp = RamPlan::bind(mc_bodies, mc_bindings, None).map_err(|e| e.to_string())?;
        assert!(mc_rp.bodies.observation.registers.is_empty());
        let mut cache = BTreeMap::new();
        let mut guard_cache = BTreeMap::new();
        let mut visiting = BTreeSet::new();
        let obs = BTreeSet::new();
        let mut rc_budget = LIVENESS_WORK_BUDGET;
        let target = Address { context: ir_core::ast::ContextId(0), pc: 4 };
        let (s1, cyc1) = mc_rp
            .summarize_live_callee(target, &obs, &mut visiting, &mut cache, &mut guard_cache, &mut rc_budget)
            .expect("first summary");
        let (s2, cyc2) = mc_rp
            .summarize_live_callee(target, &obs, &mut visiting, &mut cache, &mut guard_cache, &mut rc_budget)
            .expect("cached summary");
        assert!(!cyc1 && !cyc2);
        assert!(std::rc::Rc::ptr_eq(&s1, &s2), "cached callee summaries must share one Rc");

        let mut mc_budget = LIVENESS_WORK_BUDGET;
        let mc_demand = mc_rp
            .live_after_call(mc_rp.root(), BlockId(0), &[], &mut mc_budget)
            .expect("20 calls to 50-reg callee fit within budget");
        let total_spent = LIVENESS_WORK_BUDGET - mc_budget;
        assert!(mc_demand.contains(RegId(0)) && mc_demand.contains(RegId(49)));
        assert!(!mc_demand.contains(RegId(50)));
        // Measure exact preprocessing cost (obs setup + callee summary + caller block scan)
        // so `mid_budget` provably clears preprocessing and expires during the fixpoint loop.
        let mut pre_budget = LIVENESS_WORK_BUDGET;
        let mut pre_cache = BTreeMap::new();
        let mut pre_guard = BTreeMap::new();
        let mut pre_visiting = BTreeSet::from([mc_rp.root()]);
        let _ = mc_rp
            .summarize_live_callee(target, &obs, &mut pre_visiting, &mut pre_cache, &mut pre_guard, &mut pre_budget)
            .expect("callee summary fits");
        let prep_spent = (LIVENESS_WORK_BUDGET - pre_budget) + 80;
        assert!(prep_spent < total_spent, "prep={prep_spent} total={total_spent}");
        let mut mid_budget = prep_spent + 100;
        assert!(mid_budget < total_spent);
        assert!(
            mc_rp.live_after_call(mc_rp.root(), BlockId(0), &[], &mut mid_budget).is_none(),
            "metered union over cached summary must fail closed during fixpoint transfer"
        );

        // Producer guard walk with many unused constant spec arguments is metered and Rc-cached.
        let const_count = 64usize;
        let mut c_params = Vec::with_capacity(const_count);
        let mut c_args = Vec::with_capacity(const_count);
        for i in 0..const_count {
            c_params.push(format!("%c{i}:bv8"));
            c_args.push(crate::spec::Source::Constant(Bits::from_u64(Width::B8, i as u64)));
        }
        let g_spec = format!("fn @consts({}) -> bv8 {{ entry: ret 1:bv8 }}", c_params.join(", "));
        let g_leaf = supplied_prog(4, "fn @gl() -> () { entry: write_reg[0, bv8] 1:bv8\n ret }")
            .map_err(|e| e.to_string())?;
        let g_c = crate::spec::Contract {
            registers: [(RegId(0), crate::spec::WordInit::Full(Width::B8))].into(),
            spec_args: c_args,
            outputs: vec![(crate::spec::Output::Register(RegId(0)), crate::spec::Output::Return(0))],
            ..Default::default()
        };
        let g_req = Request::verification(g_leaf.clone(), ir_core::text::parse(&g_spec)?, g_c, ExactMethod::ExactSmtUnsat)
            .map_err(|e| e.to_string())?;
        let g_plan = publish_and_admit(&[g_req]).map_err(|e| e.to_string())?;
        let g_root = supplied_prog(
            0,
            "fn @gr() -> () { entry: call 0:bv32, 4:bv64, b1\n b1: call 0:bv32, 4:bv64, done\n done: ret }",
        )
        .map_err(|e| e.to_string())?;
        let g_rp = bind_comparison(&g_plan, &g_root, &empty_cmp).map_err(|e| e.to_string())?;
        let g_site0 = &g_rp.sites[&(g_root.entry(), BlockId(0))];
        let g_site1 = &g_rp.sites[&(g_root.entry(), BlockId(1))];
        let mut g_cache = BTreeMap::new();
        let mut g_budget = 20usize;
        assert!(
            g_rp.site_guard_regs(g_site0, &mut g_cache, &mut g_budget).is_none(),
            "guard walk over 64 constant spec_args must fail closed under tight budget"
        );
        let mut g_budget = LIVENESS_WORK_BUDGET;
        let g0 = g_rp.site_guard_regs(g_site0, &mut g_cache, &mut g_budget).expect("first guard walk");
        let after_first = g_budget;
        let g1 = g_rp.site_guard_regs(g_site1, &mut g_cache, &mut g_budget).expect("cached guard walk");
        assert!(std::rc::Rc::ptr_eq(&g0, &g1), "repeated calls must share Rc guard set");
        assert_eq!(after_first - g_budget, 1, "cached guard lookup must cost only 1 unit");
        Ok(())
    }
}
