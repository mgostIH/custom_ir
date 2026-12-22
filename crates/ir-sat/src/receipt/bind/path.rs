//! Normal-path projection. The original implementation is the executable
//! residual: an interface proved under a narrower host is not a replacement
//! for unobserved writes. A relation may forget state, never invent a return.
use super::*;
use crate::path::query::{Answer, QueryBudget};
use ir_analysis::view::PreparedFunction;
use ir_core::ast::{Operand, Term as Exit, ValueId};
use ir_passes::ReadOnlyImage;
use sat_smt::{Solver, Terms};

pub struct PathPlan {
    owner: Arc<()>,
    plan: Arc<Plan>,
    pub(crate) bodies: OriginalBodies,
    sites: BTreeMap<BlockId, PathSite>,
}

pub struct PathSite {
    invocation: Invocation,
    relation: Option<Checked<NormalReturns, Closed>>,
    ranges: Vec<(RegId, Width, Bits, Bits)>,
    control: ControlEffect,
    refusal: Option<Refusal>,
}

impl PathSite {
    pub fn invocation(&self) -> &Invocation { &self.invocation }
    pub fn relation(&self) -> Option<&Checked<NormalReturns, Closed>> { self.relation.as_ref() }
    pub fn guards(&self) -> &[(RegId, Width, Bits, Bits)] { &self.ranges }
    pub fn control(&self) -> &ControlEffect { &self.control }
    pub fn refusal(&self) -> Option<&Refusal> { self.refusal.as_ref() }
    pub(crate) fn guard(&self, s: &mut Terms, values: impl Iterator<Item=Term>) -> Term {
        let mut g = s.tt();
        for ((_, _, lo, hi), v) in self.ranges.iter().zip(values) {
            let l = crate::word::constant(s, lo);
            let h = crate::word::constant(s, hi);
            let lower = s.bvule(l, v);
            let upper = s.bvule(v, h);
            g = s.and(&[g, lower, upper]);
        }
        g
    }
}

impl Plan {
    pub fn path_calls(self: &Arc<Self>, root: &Program, prepared: &PreparedFunction<'_, '_>) -> Result<PathPlan, Refusal> {
        if !prepared.ordinary_ram() { return Err(Refusal::HostMismatch); }
        if root.original().function() != prepared.function() { return Err(Refusal::BodyMismatch); }
        self.bind_path(root, prepared)
    }

    /// Add only terminal register observations. No instruction or continuation
    /// of the executable subject changes; replay observes the original bank.
    pub fn path_subject<'a,'i>(self: &Arc<Self>, root: &Program, image: &'a ReadOnlyImage<'i>, abi: &arch_common::Abi<'_>)
        -> Result<(PreparedFunction<'a,'i>,PathPlan), Refusal> {
        use ir_core::ast::{Binding,Inst};
        let machine = root.machine_body().ok_or(Refusal::BodyMismatch)?;
        let bank: Vec<_> = machine.registers.iter().map(|(&r,&w)|(r,w)).collect();
        if ir_analysis::receipt::abi_key(abi,&bank) != root.abi() { return Err(Refusal::AbiMismatch); }
        let mut f = root.original().function().clone();
        let mut next = f.params.iter().chain(f.blocks.iter().flat_map(|b|b.params.iter()
            .chain(b.insts.iter().flat_map(|i|&i.results)))).map(|p|p.id.0).max().unwrap_or(0);
        let mut observed = BTreeSet::new();
        let mut work = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(p) = work.pop() {
            if !seen.insert(p.entry()) { continue; }
            for b in &p.original().function().blocks {
                for i in &b.insts {
                    if let Op::ReadReg(r,_) | Op::WriteReg(r,_) = i.op { observed.insert(r); }
                }
                if let Some(target) = ir_analysis::extract::destination(&b.term)
                    && let Some(child) = self.programs.get(&target) { work.push(child); }
            }
        }
        for b in &mut f.blocks {
            // Path queries project normal execution. Appending reads after a
            // terminal notification would turn it into an apparent callback
            // with a live continuation for frame/escape recovery.
            if matches!(b.term, Exit::TrapExit(_)) { continue; }
            for &r in &observed {
                let width = *machine.registers.get(&r).ok_or(Refusal::AbiMismatch)?;
                next = next.checked_add(1).ok_or(Refusal::Budget("register observations"))?;
                b.insts.push(Inst { op:Op::ReadReg(r,width), args:vec![],results:vec![Binding { id:ValueId(next),width }] });
            }
        }
        let prepared = PreparedFunction::new(std::borrow::Cow::Owned(f),image,Some(abi),true).map_err(Refusal::Invalid)?;
        let plan = self.bind_path(root,&prepared)?;
        Ok((prepared,plan))
    }

    fn bind_path(self: &Arc<Self>, root: &Program, prepared: &PreparedFunction<'_, '_>) -> Result<PathPlan, Refusal> {
        let domain = wire::Domain { registers: vec![], regions: vec![], gba: false, target: None, requires: None };
        let obs = Observation {
            registers: Box::default(), words: Box::default(), returned: prepared.function().returns.clone().into(),
            exits: ExitObservation::NormalOnly,
            host: HostContract { address: AddressRule::Flat64, immutable_write: ImmutableWrite::IgnoreCoveredBytes,
                fault: FaultPolicy::NormalExecutions, stack: StackPolicy::Flat, events: EventPolicy::HiddenHost,
                memory: MemoryObservation::None, mapping: domain.key(), policy_version: VERSION.memory },
        };
        let (bodies, bindings) = self.resolve_sites(root, obs, domain, Precondition::default())?;
        let mut sites = BTreeMap::new();
        for (&(caller, block), &at) in &bindings {
            if caller != root.entry() { continue; }
            let invocation = bodies.invocation(caller, block, at)?;
            let mut relation = self.postcondition(at);
            let mut refusal = match self.receipt(at) {
                Some(Admission::Closed(_)) => None,
                _ => Some(Refusal::UnavailableProof),
            };
            let mut ranges = Vec::new();
            if let Some(r) = &relation {
                let domain = &self.contracts[&at].1;
                let proof = if r.statement().claim().exits.termination != Termination::Total
                    || bindings.keys().any(|&(caller, _)| caller == at)
                    || domain.requires.is_some()
                    // A relative window can couple even an unread byte to a
                    // register interval or SP. PathSite checks no such alias guard.
                    // Allow only the unconstrained EntrySp return window when every
                    // region is Ram so plain MachineReturn theorems still transport.
                    || domain.regions.iter().any(|r| match r.span.base {
                        Base::Absolute(_) => false,
                        Base::EntryReg(_) => true,
                        Base::EntrySp => {
                            r.kind != wire::RegionKind::Ram
                                || r.bytes.iter().any(|&(_, free)| free != u8::MAX)
                                || domain.regions.iter().any(|other| other.kind != wire::RegionKind::Ram)
                        }
                    })
                {
                    Err(Refusal::UnsupportedOperation)
                } else { transport(&self.programs[&at], domain, &r.statement().claim().predicate) };
                if let Err(reason) = proof {
                    refusal = Some(reason);
                    relation = None;
                } else {
                    for reg in &domain.registers {
                        if let wire::RegisterInit::Range { lo, hi } = &reg.init {
                            let lo = wire::decode_bits_le(reg.width, lo)?;
                            let hi = wire::decode_bits_le(reg.width, hi)?;
                            ranges.push((reg.reg, reg.width, lo, hi));
                        } else if let wire::RegisterInit::Fixed { .. } = &reg.init {
                            // Fixed registers are proof-point controls, not range guards.
                        }
                    }
                }
            }
            let control = closed_control(&bodies, &invocation, &bindings).unwrap_or(ControlEffect::Open);
            sites.insert(block, PathSite { invocation, relation, ranges, control, refusal });
        }
        Ok(PathPlan { plan: Arc::clone(self), owner: Arc::clone(prepared.owner()), bodies, sites })
    }
}

// A guard with one such successor cannot distinguish two normal paths.
// Do not use this exception for synthetic exits or a resumable notification.
fn trap_sink(b: &ir_core::ast::Block) -> bool {
    use ir_core::ast::TrapReason::Arch;
    matches!(b.term, Exit::TrapExit(Arch(_))) && b.insts.iter().all(|i| matches!(i.op, Op::Trap(Arch(_))))
}

// A structural two-run proof. Couple the variable entry registers; fixed
// proof-point registers and ALL loads may differ. If no branch or observed
// predicate argument can distinguish the runs, a normal path in the consumer
// is covered by the checked completion proof. This transports no other effect.
fn transport(p: &Program, d: &wire::Domain, predicate: &Predicate) -> Result<(), Refusal> {
    let f = p.original().function();
    let mut clean: BTreeSet<_> = d.registers.iter()
        .filter(|v| !matches!(v.init, wire::RegisterInit::Fixed { .. }))
        .map(|v| v.reg).collect();
    // Stack-window validity and link-token validity also restrict these
    // entry cells beyond their intervals. Never couple them by range alone.
    if let Some(body) = p.machine_body() {
        clean.remove(&body.sp);
        if let Some(arch_common::call::ReturnStorage::Link { reg }) = p.boundary().map(|b| b.storage()) {
            clean.remove(&reg);
        }
    }
    let mut dirty = BTreeSet::new();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(r, _) = i.op && !clean.contains(&r) { dirty.insert(r); }
    }
    let mut incoming = vec![None; f.blocks.len()];
    incoming[0] = Some(dirty);
    let mut values = BTreeSet::new();
    let mut exits = BTreeSet::<RegId>::new();
    let tainted = |v: &Operand, set: &BTreeSet<ValueId>| matches!(v, Operand::Value(id) if set.contains(id));
    let mut work = 1_000_000usize;
    loop {
        let mut changed = false;
        let before = values.len();
        for (n,b) in f.blocks.iter().enumerate() {
            let Some(mut dirty) = incoming[n].clone() else { continue };
            work = work.checked_sub(b.insts.len()+1).ok_or(Refusal::Budget("predicate transport"))?;
            for i in &b.insts {
                let dependent = i.args.iter().any(|a| tainted(a, &values));
                let unknown = match i.op {
                    Op::ReadMem(_) => true,
                    Op::ReadReg(reg, _) => dirty.contains(&reg),
                    Op::WriteReg(reg, _) => {
                        if dependent { dirty.insert(reg); } else { dirty.remove(&reg); }
                        false
                    }
                    Op::Trap(ir_core::ast::TrapReason::Arch(_)) if trap_sink(b) => false,
                    Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Havoc(_) | Op::Observe(_) | Op::Fp(_) | Op::Trap(_) => return Err(Refusal::UnsupportedOperation),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::WriteMem(_) => dependent,
                };
                if unknown { values.extend(i.results.iter().map(|r| r.id)); }
            }
            if matches!(&b.term, Exit::BranchIf { cond, .. } if tainted(cond, &values))
                && !b.term.edges().any(|e| trap_sink(&f.blocks[e.block.0 as usize]))
            {
                return Err(Refusal::UnprovedGuard);
            }
            // Every unbound call is excluded by the checked completion proof;
            // a bound child needs its own relational transport proof.
            if matches!(b.term, Exit::Call { .. }) { continue; }
            if matches!(b.term, Exit::Return(_) | Exit::IndirectJump { .. }) { exits.extend(&dirty); }
            for e in b.term.edges() {
                let target = e.block.0 as usize;
                let dst = &mut incoming[target];
                changed |= dst.is_none();
                let joined = dst.get_or_insert_with(BTreeSet::new);
                let prior = joined.len();
                joined.extend(&dirty);
                changed |= prior != joined.len();
                for (a, v) in e.args.iter().zip(&f.blocks[target].params) {
                    if tainted(a, &values) { values.insert(v.id); }
                }
            }
        }
        if !changed && before == values.len() { break; }
    }
    for arg in predicate.arguments() {
        let ValueSource::Register { when, reg } = arg else { return Err(Refusal::UnsupportedObservation) };
        if !clean.contains(reg) || *when == Moment::Exit && exits.contains(reg) { return Err(Refusal::UnprovedGuard); }
    }
    Ok(())
}

// Closure concerns all transfers, not the existence of a result theorem.
// A bare IR return is closed only under the explicit IR convention. Machine
// stack returns need the strict affine return-slot proof, not a jump label.
fn closed_control(bodies: &OriginalBodies, invocation: &Invocation, bindings: &BTreeMap<(Address, BlockId), Address>) -> Option<ControlEffect> {
    use arch_common::call::{ReturnStorage, TokenRule};
    let mut work = vec![invocation.site().linked_target];
    let mut seen = BTreeSet::new();
    let mut visited = BTreeSet::new();
    while let Some(at) = work.pop() {
        if !seen.insert(at) { continue; }
        let p = &bodies.programs[&at];
        let f = p.original().function();
        let machine = p.machine_body();
        let frame = if let Some(m) = machine {
            visited.extend(m.provenance.values().flat_map(|s| s.iter().map(|i| i.address)));
            match p.boundary()?.storage() {
                ReturnStorage::Stack { .. } => Some(ir_analysis::frame::check_stack_return(f, p.stack_abi()?).ok()?),
                ReturnStorage::Link { reg } => {
                    // A leaf that never changes SP or the incoming link needs
                    // no affine stack proof. Check the exact decoded transfer
                    // below; machine_return also checks each live activation.
                    if at != invocation.site().linked_target || f.blocks.iter().any(|b|
                        matches!(b.term, Exit::Call { .. }) || b.insts.iter().any(|i|
                            matches!(i.op, Op::WriteReg(r, _) if r == reg || r == m.sp))) { return None; }
                    None
                }
            }
        } else { visited.insert(at); None };
        for (i,b) in f.blocks.iter().enumerate() {
            let block = BlockId(i as u32);
            if trap_sink(b) { continue; }
            if b.insts.iter().any(|i| matches!(i.op, Op::Trap(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Havoc(_) | Op::Observe(_))) { return None; }
            match b.term {
                Exit::Jump(_) | Exit::BranchIf { .. } => (),
                Exit::Return(_) if machine.is_none() => (),
                Exit::Call { .. } => work.push(*bindings.get(&(at,block))?),
                Exit::IndirectJump { .. } if frame.as_ref().is_some_and(|fr| fr.machine_returns.contains_key(&block)) && machine?.ordinary_ret(Site::Term(block)) => (),
                Exit::IndirectJump { ref context, ref target } if machine.is_some() => {
                    let def = |arg: &Operand| {
                        let Operand::Value(id) = arg else { return None };
                        let ir_core::verified::DefSite::InstResult { block, inst } = p.original().value_def(*id)?.site else { return None };
                        Some(&f.blocks[block.0 as usize].insts[inst])
                    };
                    let boundary = invocation.boundary();
                    let resume = boundary.continuation.resume;
                    let convention = boundary.return_boundary?;
                    let ReturnStorage::Link { reg } = convention.storage() else { return None };
                    let pc = convention.target().pc(resume.context, resume.pc).ok()?;
                    convention.encode_resume(pc).ok()?;
                    let (raw, width) = match convention.rule() {
                        TokenRule::Exact { context: mode } => {
                            if !matches!(context, Operand::Imm(v) if v.low_u64() == u64::from(mode.0)) { return None; }
                            (target, Width::B64)
                        }
                        TokenRule::Interwork { .. } => {
                            let raw = return_token(context, target, reg, def)?;
                            if matches!(context, Operand::Imm(v) if v.low_u64() != u64::from(resume.context.0)) { return None; }
                            (raw, Width::B32)
                        }
                    };
                    if def(raw)?.op != Op::ReadReg(reg, width) { return None; }
                }
                Exit::IndirectJump { .. } | Exit::TrapExit(_) | Exit::Return(_) => return None,
            }
        }
    }
    if let Some(m) = bodies.programs[&bodies.entry].machine_body()
        && m.provenance.values().flat_map(|bundle| bundle.iter()).any(|i| visited.contains(&i.address)) { return None; }
    Some(ControlEffect::Closed(visited.into_iter().collect()))
}

pub(crate) struct PathState {
    pub path: Term,
    pub regs: transition::Bank,
    pub ram: Term,
    pub reads: Vec<Term>,
    pub losses: Vec<(Term,crate::path::Cause)>,
    pub inputs: Vec<crate::path::InputTerm>,
}
impl PathPlan {
    pub(crate) fn original(&self) -> &ir_core::ast::Function { self.bodies.programs[&self.bodies.entry].original().function() }
    pub(crate) fn complete_stack(&self, w: &mut crate::check::Witness) {
        if let Some(m) = self.bodies.programs[&self.bodies.entry].machine_body() {
            let base = match self.machine() {
                MachineKind::GbaAapcs => 0x0300_7f00,
                MachineKind::MipsO32N64 => 0xffff_ffff_803f_f000,
                MachineKind::X86Win64Pe32Plus | MachineKind::X86SysVElf64 => 0x4000_0000,
            };
            w.registers.entry(m.sp).or_insert_with(|| Bits::from_u64(m.registers[&m.sp],base+u64::from(m.stack.residue)));
        }
    }
    pub(crate) fn machine(&self) -> MachineKind { self.bodies.programs[&self.bodies.entry].machine() }
    pub fn plan(&self) -> &Plan { &self.plan }
    pub fn proof_nodes(&self, block: BlockId) -> impl Iterator<Item=&Admission> {
        let mut work = self.site(block).and_then(|b|self.plan.receipt(b.invocation.site().linked_target)).into_iter().map(Admission::root).collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        while let Some(k) = work.pop() {
            if !seen.insert(k) { continue; }
            if let Some((_,a)) = self.plan.entries().find(|(_,a)| a.root()==k) {
                let deps = match a {
                    Admission::Closed(c) => c.evidence().dependencies(),
                    Admission::Conditional(c) => c.evidence().dependencies(),
                };
                work.extend(deps.iter().map(|d| d.proof));
            }
        }
        self.plan.entries().filter_map(move |(_,a)|seen.contains(&a.root()).then_some(a))
    }
    pub fn sites(&self) -> impl Iterator<Item=(BlockId, &PathSite)> { self.sites.iter().map(|(&b,s)| (b,s)) }
    pub fn site(&self, block: BlockId) -> Option<&PathSite> { self.sites.get(&block) }
    pub(crate) fn validate(&self, prepared: &PreparedFunction<'_, '_>) -> Result<(), Refusal> {
        if !Arc::ptr_eq(&self.owner, prepared.owner()) { return Err(Refusal::BodyMismatch); }
        Ok(())
    }
    pub(crate) fn registers(&self) -> BTreeMap<RegId, Width> {
        let mut regs = BTreeMap::new();
        for p in self.bodies.programs.values() {
            for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
                if let Op::ReadReg(r,w) | Op::WriteReg(r,w) = i.op { regs.insert(r,w); }
            }
            if let Some(m) = p.machine_body() { regs.insert(m.sp,m.registers[&m.sp]); }
        }
        for site in self.sites.values() {
            for &(r,w,_,_) in &site.ranges { regs.insert(r,w); }
        }
        regs
    }
    pub(crate) fn lower(&self, block: BlockId, solver: &mut Solver, budget: &mut QueryBudget<'_>, image: &ReadOnlyImage<'_>, state: &mut PathState) -> Result<(), Refusal> {
        let site = self.site(block).ok_or(Refusal::UnresolvedTarget)?;
        let transition = Transition::new(&self.bodies);
        let mut e = Engine::new(&transition)?;
        let mut solve = |s: &mut Solver, t| match budget.solve(s,&[t])? {
            Answer::Sat(_) => Ok(true), Answer::Unsat => Ok(false), Answer::Unknown(_) => Err(Refusal::Budget("path application")),
        };
        e.path_host = Some(transition::PathHost { solve: &mut solve, readonly: image.ranges(), reads: vec![], losses: vec![], inputs: vec![], stack: vec![CallOccurrence { site: *site.invocation.site(), occurrence: 0 }] });
        std::mem::swap(&mut e.s, solver);
        let entry = State { path: state.path, regs: std::mem::take(&mut state.regs), ram: state.ram,
            accesses: vec![], host_ordinal: 0, source_ordinals: BTreeMap::new(), events: vec![] };
        let result = e.path_application(&self.plan,site, &entry);
        std::mem::swap(&mut e.s, solver);
        let host = e.path_host.take().expect("path host");
        state.inputs = host.inputs;
        state.reads = host.reads;
        state.losses = host.losses;
        let post = result?;
        state.regs = post.regs;
        state.ram = post.ram;
        state.path = post.path;
        Ok(())
    }
}

impl Engine<'_> {
    fn path_application(&mut self, plan: &Plan, site: &PathSite, entry: &State) -> Result<State, Refusal> {
        let at = site.invocation.site().linked_target;
        let p = &self.plan.bodies.programs[&at];
        self.active.extend([self.plan.bodies.entry, at]);
        let mut residual = entry.clone();
        let mut arms = Vec::new();
        if let Some(relation) = site.relation() {
            let guard = site.guard(&mut self.s, site.guards().iter().map(|(r, ..)| entry.regs[r]));
            let yes = self.s.and2(entry.path, guard);
            let no = self.s.not(guard);
            residual.path = self.s.and2(entry.path, no);
            if self.feasible(yes)? {
                let mut post = self.top(entry)?;
                let projection = ProjectionProof { observation: self.plan.bodies.observation.clone() };
                let binding = Application { receipt: relation, invocation: &site.invocation, projection: &projection,
                    owner: PlanOwner::new(plan,self,entry) };
                binding.owner.validate(plan,self,entry)?;
                let predicate = self.predicate(entry, Some(&post), constrain(&binding))?;
                post.path = self.s.and2(yes, predicate);
                arms.push(post);
                self.path_host.as_mut().expect("path host").losses.push((yes,crate::path::Cause::NormalRelation));
            }
        }
        if self.feasible(residual.path)? {
            // Never drop a feasible complement. Unsupported paths are top for
            // universal queries and carry loss; publication still needs replay.
            match self.bind(&site.invocation, p, &residual) {
                Ok(paths) => for end in paths {
                    match end.stop {
                        Stop::Return(_) => arms.push(end.state),
                        Stop::Indirect(..) => {
                            self.path_host.as_mut().expect("path host").losses.push((end.state.path,crate::path::Cause::IndirectExit));
                            arms.push(self.top(&end.state)?);
                        }
                        Stop::Fault(..) | Stop::Trap(_) => (),
                    }
                },
                Err(Refusal::UnsupportedOperation | Refusal::OpenControl | Refusal::UnavailableComplement | Refusal::UnresolvedTarget | Refusal::HostMismatch) => {
                    self.path_host.as_mut().expect("path host").inputs.clear();
                    arms.push(self.top(&residual)?);
                    self.path_host.as_mut().expect("path host").losses.push((residual.path,crate::path::Cause::OriginalResidual));
                }
                Err(e) => return Err(e),
            }
        }
        let mut merged = entry.clone();
        merged.path = self.s.ff();
        for arm in arms {
            for (reg, v) in &mut merged.regs { *v = self.s.ite(arm.path, arm.regs[reg], *v); }
            merged.ram = self.s.ite(arm.path, arm.ram, merged.ram);
            merged.path = self.s.or2(merged.path,arm.path);
        }
        Ok(merged)
    }
    fn top(&mut self, entry: &State) -> Result<State, Refusal> {
        let mut post = entry.clone();
        for word in post.regs.values_mut() {
            let n = self.s.width(*word);
            *word = self.s.declare_bv("relation_register",n);
        }
        self.may_write(&mut post, &ByteFootprint::All)?;
        Ok(post)
    }
}
