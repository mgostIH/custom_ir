//! Execute original bodies only. Call machines already own their continuation
//! bindings when `step` yields Call. Neither SSA nor the host is reconstructed.
use super::*;
use crate::{proof::LiveReplayIdentity, spec};
use arch_common::call::{CallBoundary, Continuation, ReturnBoundary, ReturnStorage, TokenRule};
use ir_core::{
    ast::{Access, Endian, Op, Operand, Term, TrapReason, Width},
    verified::DefSite,
};
use ir_eval::{Executable as Interpreter, Exit as Transfer, Machine, Step};
use std::sync::OnceLock;

pub(super) mod environment;
mod paired;
use environment::Environment;
pub use paired::{CoupledReplay, InputCoupling};
pub(crate) use paired::coupled_draws;

#[derive(Clone, Copy, Debug)]
pub struct ReplayLimits {
    pub steps: u64,
    /// Number of simultaneously active callees, excluding the root.
    pub depth: usize,
}
impl Default for ReplayLimits {
    fn default() -> Self {
        Self {
            steps: 100_000,
            depth: 128,
        }
    }
}

#[derive(Clone, Copy)]
enum ReplyConsumption {
    Complete,
    PairedPrefix,
}

#[derive(Debug)]
pub struct OriginalBodies {
    pub(super) entry: Address,
    pub(super) programs: BTreeMap<Address, Program>,
    ids: BTreeMap<Address, Key<SubjectTag>>,
    identity: OnceLock<LiveReplayIdentity>,
    pub(super) observation: Observation,
    pub(super) domain: wire::Domain,
    pub(super) premises: Precondition,
    pub(super) binary_args: Box<[spec::Source]>,
}

impl OriginalBodies {
    /// No receipt is required to test a conjecture. The identity includes the
    /// whole immutable resolver, even for computed/recursive calls.
    pub fn new(
        entry: Address,
        programs: impl IntoIterator<Item = Program>,
        observation: Observation,
        domain: wire::Domain,
        premises: Precondition,
    ) -> Result<Self, Refusal> {
        if observation.host.mapping != domain.key() { return Err(Refusal::MappingMismatch); }
        Self::collect(entry, programs, observation, domain, premises, false)
    }

    // RAM plans bind a streamed, layered immutable mapping rather than a
    // finite verification domain. Only the internal RAM projector calls this.
    pub(super) fn collect(
        entry: Address, programs: impl IntoIterator<Item = Program>, observation: Observation,
        domain: wire::Domain, premises: Precondition, ram: bool,
    ) -> Result<Self, Refusal> {
        let mut selected = BTreeMap::new();
        let mut ids = BTreeMap::new();
        for p in programs {
            let at = p.entry();
            ids.insert(at, Subject::new(&p, &observation, &[], &[])?.id());
            if selected.insert(at, p).is_some() {
                return Err(Refusal::BodyMismatch);
            }
        }
        let root = *ids.get(&entry).ok_or(Refusal::BodyMismatch)?;
        let bound = replay_subject(root, &ids, &premises);
        ids.insert(entry, bound);
        let bodies = Self {
            entry,
            programs: selected,
            ids,
            identity: OnceLock::new(),
            observation,
            domain,
            premises,
            binary_args: Box::default(),
        };
        bodies.validate(ram)?;
        Ok(bodies)
    }

    pub(super) fn admitted(
        entry: Address,
        selected: BTreeMap<Address, (Program, Key<SubjectTag>)>,
        observation: Observation,
        domain: wire::Domain,
        premises: Precondition,
    ) -> Result<Self, Refusal> {
        if observation.host.mapping != domain.key() { return Err(Refusal::MappingMismatch); }
        let (programs, ids) = selected
            .into_iter()
            .map(|(at, (p, id))| ((at, p), (at, id)))
            .unzip();
        let bodies = Self {
            entry,
            programs,
            ids,
            identity: OnceLock::new(),
            observation,
            domain,
            premises,
            binary_args: Box::default(),
        };
        bodies.validate(false)?;
        Ok(bodies)
    }

    pub(super) fn bind_args(&mut self, args: &[spec::Source]) {
        if !args.is_empty() {
            self.binary_args = args.into();
            let bound = replay_subject(self.subject(), &self.ids, &self.premises);
            self.ids.insert(self.entry, bound);
            self.identity.take();
        }
    }

    fn validate(&self, ram: bool) -> Result<(), Refusal> {
        let root = self
            .programs
            .get(&self.entry)
            .ok_or(Refusal::BodyMismatch)?;
        let o = &self.observation;
        o.host.validate()?;
        let dynamic = matches!(o.host.stack, StackPolicy::ReturnWindow { .. });
        if dynamic && (!matches!(root.boundary().map(|b| b.storage()), Some(ReturnStorage::Stack { .. }))
            || self.domain.target.is_some()) {
            return Err(Refusal::HostMismatch);
        }
        if self.domain.gba != (o.host.address == AddressRule::GbaPhysical)
            || self.domain.gba && root.machine() != MachineKind::GbaAapcs
            || o.host.address == AddressRule::MipsSignExtended32
                && root.machine() != MachineKind::MipsO32N64
            || matches!(o.host.stack, StackPolicy::AbiPrivateLocals)
            || o.exits != ExitObservation::NormalOnly && root.machine_body().is_some()
                && self.domain.target.is_none() && !dynamic && !ram
                && !(matches!(root.boundary().map(|b| b.storage()), Some(ReturnStorage::Link { .. }))
                    && self.premises.conjuncts.iter().any(|r| matches!(r, Requirement::ValidReturnToken))
                    && self.premises.conjuncts.iter().any(|r| matches!(r, Requirement::StackCongruent)))
        {
            return Err(Refusal::HostMismatch);
        }
        if o.returned.as_ref() != root.original().function().returns
            || !o.registers.is_sorted_by(|a, b| a < b)
            || (o.host.memory != MemoryObservation::Selected && !o.words.is_empty())
        {
            return Err(Refusal::UnsupportedObservation);
        }
        for p in self.programs.values() {
            if p.machine() != root.machine() || p.abi() != root.abi() {
                return Err(Refusal::AbiMismatch);
            }
            match (root.origin(), p.origin()) {
                (Origin::SuppliedIr { .. }, Origin::SuppliedIr { .. }) => (),
                (Origin::Machine(a), Origin::Machine(b)) => {
                    if a.image != b.image {
                        return Err(Refusal::ImageMismatch);
                    }
                    if a.policy != b.policy {
                        return Err(Refusal::Invalid("inconsistent machine lifting policies".into()));
                    }
                    if root.machine_body().map(|b| b.base) != p.machine_body().map(|b| b.base) {
                        return Err(Refusal::MappingMismatch);
                    }
                }
                _ => return Err(Refusal::BodyMismatch),
            }
        }
        Ok(())
    }

    pub fn subject(&self) -> Key<SubjectTag> {
        self.ids[&self.entry]
    }
    pub fn identity(&self) -> &LiveReplayIdentity {
        self.identity.get_or_init(|| {
            LiveReplayIdentity::from_resolver(self.subject(), self.entry, &self.programs)
        })
    }
    pub fn original(&self, at: Address) -> Option<&OwnedVerifiedFunction> {
        self.programs.get(&at).map(Program::original)
    }
    pub(crate) fn programs(&self) -> &BTreeMap<Address, Program> {
        &self.programs
    }
    pub fn invocation(
        &self,
        caller: Address,
        block: BlockId,
        target: Address,
    ) -> Result<Invocation, Refusal> {
        let p = self.programs.get(&caller).ok_or(Refusal::BodyMismatch)?;
        let f = p.original().function();
        let site = Site::Term(block);
        let (boundary, source) = if let Some(machine) = p.machine_body() {
            let call = machine.calls.get(&block).ok_or(Refusal::BodyMismatch)?;
            (
                call.bind(caller, f, block, target)
                    .map_err(|_| Refusal::UnresolvedTarget)?,
                call.source(),
            )
        } else {
            let Some(Term::Call {
                context,
                target: dest,
                continuation,
            }) = f.blocks.get(block.0 as usize).map(|b| &b.term)
            else {
                return Err(Refusal::BodyMismatch);
            };
            if matches!(context, Operand::Imm(v) if v.low_u64() != u64::from(target.context.0))
                || matches!(dest, Operand::Imm(v) if v.low_u64() != target.pc)
            {
                return Err(Refusal::UnresolvedTarget);
            }
            // Supplied IR has no resume PC. Its unambiguous coordinate is the
            // owning function and the continuation block, never a guest token.
            (
                CallBoundary {
                    target,
                    machine_target: target,
                    continuation: Continuation {
                        caller,
                        site,
                        resume: caller,
                        edge: continuation.block,
                    },
                    return_boundary: None,
                },
                caller,
            )
        };
        let key = SiteKey {
            caller: self.ids[&caller],
            site,
            source,
            machine_target: boundary.machine_target,
            linked_target: target,
            resume: boundary.continuation.resume,
        };
        Ok(Invocation::original(key, boundary, &self.observation))
    }

    pub fn replay(
        &self,
        witness: Witness,
        point: Option<ReplayPoint>,
        limits: ReplayLimits,
    ) -> Result<ReplayedRun, Refusal> {
        let run = self.execute(witness, point, limits, ReplyConsumption::Complete, u64::MAX)?;
        if run.observation.point != point {
            return Err(Refusal::UnsupportedObservation);
        }
        Ok(run.finish())
    }

    pub(crate) fn replay_blocks(&self, witness: Witness, point: Option<ReplayPoint>, blocks: u64) -> Result<ReplayedRun, Refusal> {
        let limits = ReplayLimits { steps: u64::MAX, ..Default::default() };
        let run = self.execute(witness, point, limits, ReplyConsumption::Complete, blocks)?;
        if run.observation.point != point { return Err(Refusal::OpenControl); }
        Ok(run.finish())
    }

    /// The proposed violation is not trusted. Check the concrete value both
    /// against the candidate model and against the actual equality assertion.
    pub fn refute(
        &self,
        witness: Witness,
        claim: &ReplayClaim,
        modeled: &Bits,
        limits: ReplayLimits,
    ) -> Answer<()> {
        let ReplayClaim::Equals {
            point,
            probe,
            expected,
        } = claim
        else {
            return Answer::Inconclusive(Refusal::UnsupportedObservation);
        };
        let first = match self.replay(witness, *point, limits) {
            Ok(run) => run,
            Err(e) => return Answer::Inconclusive(e),
        };
        if modeled.width() != expected.width()
            || modeled == expected
            || first.observation().value(*probe).as_ref() != Some(modeled)
        {
            return Answer::Inconclusive(Refusal::UnsupportedObservation);
        }
        Answer::Refuted(Box::new(ReplayedCounterexample {
            claim: claim.id(self.subject()),
            first,
            second: None,
            violation: Violation::Assertion,
        }))
    }

    // Bind every requested predicate by body AND arguments. ABI, mapping and
    // parameter guards are additional live premises, not wire predicates.
    fn check_requested_domain(&self) -> Result<(), Refusal> {
        let Some(requested) = &self.domain.requires else { return Ok(()) };
        let mut missing: Vec<_> = requested.conjuncts.iter().collect();
        if missing.is_empty() {
            return Err(Refusal::UnprovedGuard);
        }
        for premise in &self.premises.conjuncts {
            let Requirement::Predicate(pred) = premise else { continue };
            if pred.arguments().iter().any(|a| matches!(a, ValueSource::Parameter(_))) {
                continue;
            }
            let bound = interface::predicate_record(pred)?;
            missing.retain(|&req| req != &bound);
            if missing.is_empty() {
                return Ok(());
            }
        }
        Err(Refusal::UnprovedGuard)
    }

    fn execute(
        &self,
        mut witness: Witness,
        point: Option<ReplayPoint>,
        limits: ReplayLimits,
        replies: ReplyConsumption,
        mut blocks: u64,
    ) -> Result<PendingRun, Refusal> {
        if self.subject() != witness.subject {
            return Err(Refusal::BodyMismatch);
        }
        self.check_requested_domain()?;
        let root = &self.programs[&self.entry];
        let mut env = Environment::new(self, &mut witness.initial, &witness.replies)?;
        let token = Token::capture(
            root,
            root.boundary(),
            self.domain.target.map(Into::into),
            &mut env,
        )?;
        env.check_premises(&witness.initial)?;
        let executable = Interpreter::new(root.original().function())?;
        let mut machine = executable.start(&witness.initial.params)?;
        let mut stack = InvocationStack::new(self, limits.depth);
        let mut steps = limits.steps;
        let mut visits = 0;
        let mut reached = None;
        let mut results = Vec::new();
        let mut returned = Vec::new();
        let mut normal_target = None;
        let exit = loop {
            let owner = stack.owner;
            let site = machine.site().ok_or(Refusal::OpenControl)?;
            if matches!(site, Site::Term(_)) {
                blocks = blocks.checked_sub(1).ok_or(Refusal::Budget("replay blocks"))?;
            }
            let at_point = point
                .filter(|q| q.owner == owner && q.site == site)
                .filter(|q| {
                    let selected = visits == q.occurrence;
                    visits += 1;
                    selected
                });
            if at_point.is_some_and(|q| q.phase == Phase::Before) {
                reached = at_point;
                break None;
            }
            steps = steps
                .checked_sub(1)
                .ok_or(Refusal::Budget("replay steps"))?;
            env.site = site;
            env.trace.step(owner, site);
            let program = &self.programs[&owner];
            let transfer = match machine.step(&mut env) {
                Ok(Step::Advanced(_)) => {
                    if let Some(q) = at_point
                        && let Site::Inst(b, i) = site
                    {
                        for binding in
                            &program.original().function().blocks[b.0 as usize].insts[i].results
                        {
                            results.push(
                                machine
                                    .value(binding.id)
                                    .ok_or(Refusal::UnsupportedObservation)?
                                    .clone(),
                            );
                        }
                        reached = Some(q);
                        break None;
                    }
                    continue;
                }
                Ok(Step::Exit(exit)) => exit,
                Err(_) if env.fault.is_some() => break env.fault.take().map(Exit::Fault),
                Err(e) => return Err(Refusal::Invalid(e)),
            };
            if stack.advance(&mut machine, site, &transfer, &mut env)? { continue; }
            match transfer {
                Transfer::Call(_) => unreachable!("handled by invocation stack"),
                Transfer::Trap(reason @ TrapReason::Arch(_)) => break Some(Exit::Trap(reason)),
                Transfer::Trap(_) => return Err(Refusal::UnsupportedOperation),
                Transfer::Return(values) => {
                    if token.is_some() { return Err(Refusal::AbiMismatch); }
                    returned = values;
                    break Some(Exit::Returned);
                }
                Transfer::IndirectJump(target) => {
                    let Some(expected) = token.as_ref().filter(|_| !stack.nested()) else {
                        break Some(Exit::Indirect(target));
                    };
                    if expected.resume != target {
                        break Some(Exit::Indirect(target));
                    }
                    expected.validate(program, site, &machine, &mut env)?;
                    normal_target = Some(target);
                    break Some(Exit::Returned);
                }
            }
        };
        let invocation = env.path.last().map_or_else(
            || {
                invocation_key(
                    self.subject(),
                    Site::Term(BlockId(0)),
                    self.entry,
                    self.entry,
                )
            },
            |c| {
                invocation_key(
                    c.site.caller,
                    c.site.site,
                    c.site.linked_target,
                    c.site.resume,
                )
            },
        );
        if matches!(replies, ReplyConsumption::Complete) && env.cursor != witness.replies.len() {
            return Err(Refusal::Invalid("surplus replies".into()));
        }
        let consumed = env.cursor;
        let observation = env.observe(
            exit,
            normal_target,
            reached,
            returned,
            results,
            &witness.initial,
        )?;
        let trace = env.trace.finish(reached);
        Ok(PendingRun {
            identity: self.identity().clone(),
            witness,
            invocation,
            observation,
            trace,
            consumed,
        })
    }
}

/// Original machine values must already have the canonical register form.
/// GBA bounds are enforced by the host's physical mapping, not by the ABI.
pub(crate) fn check_machine_pointer(machine: MachineKind, address: u64) -> Result<(), Refusal> {
    if machine == MachineKind::GbaAapcs
        || machine.target().profile().pointer_layout().is_canonical_address(address)
    {
        Ok(())
    } else {
        Err(Refusal::AbiMismatch)
    }
}

/// The invocation stack is shared by full receipt replay and the check host.
/// The step that returned Call already captured the edge's parallel arguments.
pub(crate) trait BoundaryHost {
    fn register_value(&mut self, r: RegId, width: Width) -> Result<u64, Refusal>;
    fn internal_link(&self) -> bool { false }
    fn check_pointer(&self, a: u64) -> Result<(), Refusal>;
    fn stack_range(&self, sp: u64, len: u64) -> Result<(), Refusal>;
    fn slot(&mut self, sp: u64) -> Result<u64, Refusal>;
    fn path(&mut self) -> &mut Vec<CallOccurrence>;
}
impl BoundaryHost for Environment<'_> {
    fn register_value(&mut self, r: RegId, _: Width) -> Result<u64, Refusal> { Ok(self.reg(r)?.low_u64()) }
    fn check_pointer(&self, a: u64) -> Result<(), Refusal> { Environment::check_pointer(self, a) }
    fn stack_range(&self, sp: u64, len: u64) -> Result<(), Refusal> { Environment::stack_range(self, sp, len) }
    fn slot(&mut self, sp: u64) -> Result<u64, Refusal> { Environment::slot(self, sp) }
    fn path(&mut self) -> &mut Vec<CallOccurrence> { &mut self.path }
}
struct Suspended<'a> {
    owner: Address,
    machine: Machine<'a>,
    calls: BTreeMap<Site, u64>,
    child: Option<Token>,
}
pub(crate) struct InvocationStack<'a> {
    bodies: &'a OriginalBodies,
    depth: usize,
    frames: Vec<Suspended<'a>>,
    calls: BTreeMap<Site, u64>,
    pub(crate) owner: Address,
    executables: BTreeMap<Address, Interpreter<'a>>,
}
impl<'a> InvocationStack<'a> {
    pub(crate) fn new(bodies: &'a OriginalBodies, depth: usize) -> Self {
        Self { bodies, depth, frames: vec![], calls: BTreeMap::new(), owner: bodies.entry, executables: BTreeMap::new() }
    }
    pub(crate) fn nested(&self) -> bool { !self.frames.is_empty() }
    pub(crate) fn function(&self) -> &Function { self.bodies.programs[&self.owner].original().function() }
    pub(crate) fn advance(&mut self, machine: &mut Machine<'a>, site: Site, transfer: &Transfer, env: &mut impl BoundaryHost) -> Result<bool, Refusal> {
        if let Transfer::Call(target) = *transfer {
            if self.frames.len() >= self.depth { return Err(Refusal::Budget("call depth")); }
            let Site::Term(block) = site else { return Err(Refusal::OpenControl) };
            let invocation = self.bodies.invocation(self.owner, block, target)?;
            let child = self.bodies.programs.get(&target).ok_or(Refusal::UnresolvedTarget)?;
            let boundary = invocation.boundary();
            let child_token = Token::capture(child, boundary.return_boundary, Some(boundary.continuation.resume), env)?;
            let executable = match self.executables.entry(target) {
                std::collections::btree_map::Entry::Vacant(slot) => slot.insert(Interpreter::new(child.original().function())?),
                std::collections::btree_map::Entry::Occupied(slot) => slot.into_mut(),
            };
            let next = executable.start(&[])?;
            let occurrence = self.calls.entry(site).or_default();
            env.path().push(CallOccurrence { site: *invocation.site(), occurrence: *occurrence });
            *occurrence += 1;
            self.frames.push(Suspended { owner: self.owner, machine: std::mem::replace(machine, next),
                calls: std::mem::take(&mut self.calls), child: child_token });
            self.owner = target;
            return Ok(true);
        }
        let Some(frame) = self.frames.last() else { return Ok(false) };
        match (transfer, &frame.child) {
            (Transfer::Return(values), None) if values.is_empty() => (),
            (Transfer::Return(_), _) => return Err(Refusal::AbiMismatch),
            (Transfer::IndirectJump(target), Some(expected)) if *target == expected.resume => {
                expected.validate(&self.bodies.programs[&self.owner], site, machine, env)?;
            }
            _ => return Ok(false),
        }
        let frame = self.frames.pop().expect("suspended caller");
        self.owner = frame.owner;
        *machine = frame.machine;
        self.calls = frame.calls;
        env.path().pop();
        Ok(true)
    }
}

/// Model data is a candidate, not an observation. Select responses by
/// chronological ordinal only as the original machines request them.
impl RamAssignments {
    pub(crate) fn decode(
        s: &sat_smt::Terms, model: &sat_smt::Model,
        params: &[sat_smt::Term], bank: &transition::Bank, ram: sat_smt::Term,
        replies: &super::environment::Responses,
    ) -> Result<Self, String> {
        let value = |&t: &sat_smt::Term| crate::word::bits_of(&model.eval_bv(s, t).ok_or("missing RAM model value")?);
        let registers = |regs: &transition::Bank| regs.iter().map(|(&id, t)| Ok((id, value(t)?)))
            .collect::<Result<BTreeMap<_, _>, String>>();
        let sparse = |term| {
            let array = model.array(term);
            SparseRam {
                bytes: array.into_iter().flat_map(|a| &a.entries)
                    .map(|(k, v)| (k.low_u64(), v.low_u64() as u8)).collect(),
                default_byte: array.and_then(|m| m.default.as_ref()).map(|v| v.low_u64() as u8),
            }
        };
        let SparseRam { bytes: memory, default_byte } = sparse(ram);
        let initial = InitialState {
            params: params.iter().map(value).collect::<Result<_,_>>()?,
            registers: registers(bank)?, memory, default_byte,
        };
        let reads = replies.reads.iter().map(|(&key, t)| Ok((key,value(t)?))).collect::<Result<_,String>>()?;
        let replacements = replies.registers.iter().map(|(&i, regs)| Ok((i,registers(regs)?)))
            .collect::<Result<_,String>>()?;
        let external = replies.external.iter().map(|(&key, (regs, ram))| Ok((key, ExternalReply {
            registers: registers(regs)?, memory: ram.map(sparse),
        }))).collect::<Result<_, String>>()?;
        Ok(Self { initial, reads, replacements, external })
    }
}

/// Single original-machine driver for RAM hosts. Only this stack can resume a
/// caller. External transitions have no place in an executable witness.
pub(crate) fn ram_run<'a>(
    f: &'a Function, bodies: Option<&'a OriginalBodies>, inputs: &[Bits],
    env: &mut (impl ir_eval::MachineEnv + BoundaryHost), blocks: usize,
) -> Result<(Transfer, Site), Refusal> {
    let mut machine = Interpreter::new(f)?.start(inputs)?;
    let mut stack = bodies.map(|b|InvocationStack::new(b,wire::MAX_DEPTH));
    let mut left = blocks;
    loop {
        let site = machine.site().ok_or(Refusal::OpenControl)?;
        if matches!(site, Site::Term(_)) {
            left = left.checked_sub(1).ok_or(Refusal::Budget("RAM replay"))?;
        }
        let Step::Exit(exit) = machine.step(env)? else { continue };
        if let Some(stack) = &mut stack && stack.advance(&mut machine,site,&exit,env)? { continue; }
        if matches!(exit,Transfer::Call(_)) { return Err(Refusal::UnresolvedTarget); }
        return Ok((exit, site));
    }
}

struct Token {
    resume: Address,
    sp: u64,
    raw: u64,
    boundary: ReturnBoundary,
}
impl Token {
    fn capture(
        p: &Program,
        boundary: Option<ReturnBoundary>,
        resume: Option<Address>,
        env: &mut impl BoundaryHost,
    ) -> Result<Option<Self>, Refusal> {
        let Some(body) = p.machine_body() else {
            return if boundary.is_none() {
                Ok(None)
            } else {
                Err(Refusal::AbiMismatch)
            };
        };
        let boundary = boundary.ok_or(Refusal::AbiMismatch)?;
        let sp = env.register_value(body.sp,body.registers[&body.sp])?;
        // An original internal ARM link in path replay uses the universal word-alignment rule. No public-entry
        // stack theorem is consumed. Full receipt replay retains the ABI rule.
        let modulus = if env.internal_link() && matches!(boundary.rule(), TokenRule::Interwork { .. }) {
            4
        } else { u64::from(body.stack.modulus) };
        if sp % modulus != u64::from(body.stack.residue) {
            return Err(Refusal::AbiMismatch);
        }
        env.check_pointer(sp)?;
        let raw = match boundary.storage() {
            ReturnStorage::Stack { adjust, .. } => {
                let after = sp
                    .checked_add(u64::from(adjust))
                    .ok_or(Refusal::AbiMismatch)?;
                env.check_pointer(after)?;
                env.stack_range(sp, u64::from(adjust) + u64::from(body.home))?;
                env.slot(sp)?
            }
            ReturnStorage::Link { reg } => {
                env.register_value(reg,body.registers[&reg])?
            }
        };
        let decoded = boundary.capture(raw).and_then(|token| boundary.decode(token))
            .map_err(|_| Refusal::AbiMismatch)?.address();
        let resume = resume.unwrap_or(decoded);
        if decoded != resume {
            return Err(Refusal::AbiMismatch);
        }
        Ok(Some(Self {
            resume,
            sp,
            raw,
            boundary,
        }))
    }

    fn validate(
        &self,
        p: &Program,
        site: Site,
        machine: &Machine<'_>,
        env: &mut impl BoundaryHost,
    ) -> Result<(), Refusal> {
        let body = p.machine_body().ok_or(Refusal::AbiMismatch)?;
        let sp = env.register_value(body.sp,body.registers[&body.sp])?;
        let Site::Term(b) = site else {
            return Err(Refusal::OpenControl);
        };
        let original = p.original();
        let f = original.function();
        let Term::IndirectJump { context, target } = &f.blocks[b.0 as usize].term else {
            return Err(Refusal::OpenControl);
        };
        let def = |operand: &Operand| {
            let Operand::Value(id) = operand else {
                return None;
            };
            let DefSite::InstResult { block, inst } = original.value_def(*id)?.site else {
                return None;
            };
            Some(&f.blocks[block.0 as usize].insts[inst])
        };
        let valid = match self.boundary.storage() {
            ReturnStorage::Stack { adjust, .. } => {
                body.ordinary_ret(site)
                    && self.sp.checked_add(u64::from(adjust)) == Some(sp)
                    && env.slot(self.sp)? == self.raw
            }
            ReturnStorage::Link { reg } if matches!(self.boundary.rule(), TokenRule::Exact { .. }) => {
                sp == self.sp && def(target).is_some_and(|i| i.op == Op::ReadReg(reg, Width::B64))
            }
            ReturnStorage::Link { reg } => {
                sp == self.sp
                    && bind::return_token(context, target, reg, def).is_some_and(|op| {
                        match op {
                            Operand::Value(id) => {
                                machine.value(*id).is_some_and(|v| v.low_u64() == self.raw)
                            }
                            Operand::Imm(v) => v.low_u64() == self.raw,
                        }
                    })
            }
        };
        if !valid {
            return Err(Refusal::AbiMismatch);
        }
        Ok(())
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct ConcreteEvent {
    pub key: EventKey,
    pub request: crate::equiv::ObservationKind,
    pub payload: Option<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    pub memory: Arc<BTreeMap<u64, u8>>,
}
#[derive(Debug, Eq, PartialEq)]
pub struct ConcreteObservation {
    /// Site prefixes deliberately have no finite exit.
    pub exit: Option<Exit>,
    pub target: Option<Address>,
    pub point: Option<ReplayPoint>,
    pub results: Box<[Bits]>,
    pub registers: BTreeMap<RegId, Bits>,
    pub returned: Box<[Bits]>,
    pub memory: BTreeMap<u64, u8>,
    pub events: Box<[ConcreteEvent]>,
    pub stores: Box<[spec::Store]>,
}
impl ConcreteObservation {
    pub fn value(&self, probe: Probe) -> Option<Bits> {
        match probe {
            Probe::Reached => self.point.map(|_| Bits::from_u64(Width::B1, 1)),
            Probe::Register(r) => self.registers.get(&r).cloned(),
            Probe::Byte(a) => self
                .memory
                .get(&a)
                .map(|v| Bits::from_u64(Width::B8, u64::from(*v))),
            Probe::Result(i) => self.results.get(i as usize).cloned(),
            Probe::Returned(i) => self.returned.get(i as usize).cloned(),
        }
    }
}
#[derive(Debug)]
struct PendingRun {
    identity: LiveReplayIdentity,
    witness: Witness,
    invocation: Key<InvocationTag>,
    observation: ConcreteObservation,
    trace: Key<ProofTag>,
    consumed: usize,
}
impl PendingRun {
    // A shared suffix is checked against the partner before either run is
    // issued. Only the consumed prefix is independently replayable.
    fn finish(mut self) -> ReplayedRun {
        if self.consumed != self.witness.replies.len() {
            let mut replies = self.witness.replies.into_vec();
            replies.truncate(self.consumed);
            self.witness.replies = replies.into_boxed_slice();
        }
        ReplayedRun(self)
    }
}

#[derive(Debug)]
pub struct ReplayedRun(PendingRun);

impl ReplayedRun {
    pub fn identity(&self) -> &LiveReplayIdentity {
        &self.0.identity
    }
    pub fn witness(&self) -> &Witness {
        &self.0.witness
    }
    pub fn consumed_replies(&self) -> &[RecordedReply] {
        &self.0.witness.replies
    }
    pub fn invocation(&self) -> Key<InvocationTag> {
        self.0.invocation
    }
    pub fn observation(&self) -> &ConcreteObservation {
        &self.0.observation
    }
    pub fn trace(&self) -> Key<ProofTag> {
        self.0.trace
    }
}
#[derive(Debug, Eq, PartialEq)]
pub enum Violation {
    Assertion,
    Observations,
    ExecutionDependence,
    ValueDependence,
    Contract,
}
#[derive(Debug)]
pub struct ReplayedCounterexample {
    claim: Key<ClaimTag>,
    first: ReplayedRun,
    second: Option<ReplayedRun>,
    violation: Violation,
}
impl ReplayedCounterexample {
    pub fn claim(&self) -> Key<ClaimTag> {
        self.claim
    }
    pub fn runs(&self) -> (&ReplayedRun, Option<&ReplayedRun>) {
        (&self.first, self.second.as_ref())
    }
    pub fn violation(&self) -> &Violation {
        &self.violation
    }
}
