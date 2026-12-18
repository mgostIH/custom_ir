//! In-process execution over verified IR and explicitly captured memory.

use std::collections::BTreeMap;

use arch_common::{ComputedCall, DirectCall, Lifted};
use ir_core::{ast::{Access, BarrierReason, Bits, Endian, Function, Operand, RegId, Term, TrapReason, Width}, provenance::{Address, Provenance, Site}};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step};

use crate::{AccessKind, AddrSpan, Arch, CheckpointId, Coord, EventPayload, FaultKind, ImageContract, MemSpanQuery, MutableMachine, ObservableMachine, ObservedVptr, PartialState, Probe, ProbeId, ProbeMode, ProbeSpec, Projection, ReturnBoundary, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TransferKind, Trigger, X86_RFLAGS, state::{read_word, relative, word}};

/// One IR entry or lifted instruction bundle. Lift native instructions at their
/// runtime address, so architectural PC-relative computations need no rewriting.
#[derive(Clone, Copy)]
pub struct IrUnit<'a> {
    pub function: &'a Function,
    pub inputs: &'a [RegId],
    /// Original instruction coordinates in runtime address space.
    pub provenance: Option<&'a Provenance>,
    pub direct_call: Option<DirectCall>,
    pub computed_call: Option<ComputedCall>,
    pub explicit_jump: bool,
}

impl<'a> From<&'a Function> for IrUnit<'a> {
    fn from(function: &'a Function) -> Self {
        Self { function, inputs: &[], provenance: None, direct_call: None, computed_call: None, explicit_jump: true }
    }
}
impl<'a> From<&'a Lifted> for IrUnit<'a> {
    fn from(lift: &'a Lifted) -> Self {
        Self { function: &lift.function, inputs: &[], provenance: Some(&lift.provenance), direct_call: lift.direct_call, computed_call: lift.computed_call, explicit_jump: lift.explicit_jump }
    }
}

/// Look up execution units in canonical static coordinates. The returned IR
/// remains immutable for the machine's lifetime, including across restores.
pub trait IrProgram<'a> { fn load(&self, at: Coord) -> Option<IrUnit<'a>>; }

impl<'a, F: Fn(Coord) -> Option<IrUnit<'a>>> IrProgram<'a> for F {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self(at) }
}
impl<'a> IrProgram<'a> for &'a BTreeMap<Coord, Function> {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self.get(&at).map(IrUnit::from) }
}
impl<'a> IrProgram<'a> for &'a BTreeMap<Coord, Lifted> {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self.get(&at).map(IrUnit::from) }
}

#[derive(Clone)]
struct Frame<'a> {
    unit: IrUnit<'a>,
    machine: Machine<'a>,
    entry: Coord,
    owner: Coord,
    last_exec: Option<Coord>,
    read_return_slot: bool,
}

#[derive(Clone, Copy)]
enum Caller {
    Native { resume: Coord, owner: Coord },
    Ir,
}

#[derive(Clone, Copy)]
struct Goal {
    boundary: ReturnBoundary,
    target: Coord,
    depth: usize,
    stack: Option<(RegId, u64, u64)>,
}

#[derive(Clone)]
struct Execution<'a> {
    state: PartialState,
    frame: Option<Frame<'a>>,
    pending: Option<(IrUnit<'a>, Coord)>,
    callers: Vec<Caller>,
    continuations: Vec<Frame<'a>>,
    terminal: Option<StopReason>,
    goal: Option<Goal>,
}

pub struct IrEvalMachine<'a, P> {
    contract: ImageContract,
    program: P,
    state: Execution<'a>,
    probes: BTreeMap<ProbeId, Probe>,
    events: Vec<RuntimeEvent>,
    checkpoints: BTreeMap<u64, Execution<'a>>,
    next_probe: u64,
    next_checkpoint: u64,
    fuel: u64,
    validated: BTreeMap<Coord, Executable<'a>>,
}

impl<'a, P: IrProgram<'a>> IrEvalMachine<'a, P> {
    pub fn new(contract: ImageContract, program: P, mut initial: PartialState) -> Result<Self, RuntimeError> {
        contract.placement.validate()?;
        if contract.arch == Arch::X86_64 {
            if let Some(flags) = initial.regs.get(&X86_RFLAGS) {
                check_reg(&initial, contract.arch, X86_RFLAGS, flags)?;
                let flags = flags.low_u64();
                for &(reg, offset) in &FLAGS {
                    initial.regs.entry(reg).or_insert_with(|| Bits::from_u64(Width::B1, flags >> offset));
                }
            }
            if let Some(pc) = contract.placement.static_to_runtime(initial.coord.addr) {
                initial.regs.entry(arch_x86::RIP).or_insert_with(|| Bits::from_u64(Width::B64, pc));
            }
        }
        Ok(Self { contract, program, state: Execution { state: initial, frame: None, pending: None, callers: vec![], continuations: vec![], terminal: None, goal: None }, probes: BTreeMap::new(), events: vec![], checkpoints: BTreeMap::new(), next_probe: 1, next_checkpoint: 1, fuel: 1_000_000, validated: BTreeMap::new() })
    }

    /// Bound non-step-limited runs so a cyclic program cannot hang its caller.
    pub fn with_fuel(mut self, fuel: u64) -> Self { self.fuel = fuel; self }

    fn context(&mut self, until: RunUntil) -> Observation<'_> {
        Observation { contract: &self.contract, state: &mut self.state.state, probes: &self.probes, events: &mut self.events, requested: if let RunUntil::Trigger(id) = until { Some(id) } else { None }, hit: None }
    }

    fn frame(&mut self, entry: Coord, owner: Coord, unit: IrUnit<'a>) -> Result<Frame<'a>, RuntimeError> {
        let invalid = |e| RuntimeError::InvalidProgram(entry, e);
        let args: Vec<_> = unit.inputs.iter().map(|&reg| read_reg(&self.state.state, self.contract.arch, reg)).collect::<Result<_, _>>()?;
        let exec = match self.validated.entry(entry) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(slot) => slot.insert(Executable::new(unit.function).map_err(invalid)?),
        };
        let machine = exec.start(&args).map_err(invalid)?;
        Ok(Frame { unit, machine, entry, owner, last_exec: None, read_return_slot: false })
    }

    fn source(&self, frame: &Frame<'_>, site: Site) -> Coord {
        frame.unit.provenance.and_then(|map| map.get(&site)).and_then(|bundle| bundle.first()).and_then(|inst| {
            Some(Coord { context: inst.address.context.0, addr: self.contract.placement.runtime_to_static(inst.address.pc)? })
        }).unwrap_or(frame.entry)
    }

    fn destination(&self, address: Address) -> Coord {
        Coord { context: address.context.0, addr: self.contract.placement.runtime_to_static(address.pc).unwrap_or(address.pc) }
    }

    fn load(&self, at: Coord) -> Option<IrUnit<'a>> {
        let placement = &self.contract.placement;
        let runtime = placement.static_to_runtime(at.addr)?;
        if !placement.mapping_spans.is_empty() && !placement.contains_runtime_addr(runtime) { return None; }
        self.program.load(at)
    }

    fn goal(&self, boundary: ReturnBoundary) -> Result<Goal, RuntimeError> {
        let state = &self.state.state;
        let reg = |reg| word(reg, &read_reg(state, self.contract.arch, reg)?);
        let context = state.coord.context;
        let from_runtime = |addr| self.destination(Address { context: ir_core::ast::ContextId(context), pc: addr });
        let (target, stack) = match boundary {
            ReturnBoundary::Address(at) => (at, None),
            ReturnBoundary::LinkRegister { reg: lr } => {
                let mut value = reg(lr)?;
                let mut at = from_runtime(value);
                match self.contract.arch {
                    Arch::Gba => {
                        at.context = u32::from(value & 1 != 0);
                        value &= if at.context == 1 { !1 } else { !3 };
                        at.addr = from_runtime(value).addr;
                    }
                    Arch::MipsO32 => { at.addr = from_runtime(i64::from(value as i32) as u64).addr; }
                    Arch::X86_64 => {}
                }
                (at, None)
            }
            ReturnBoundary::StackSlot { sp, offset, width, endian } => {
                let entry_sp = reg(sp)?;
                let slot = relative(entry_sp, offset)?;
                let value = read_word(&state.mem, slot, width, endian)?;
                let end = slot.checked_add(u64::from(width.bits() / 8)).ok_or(RuntimeError::InvalidAddress(slot))?;
                (from_runtime(value), Some((sp, slot, end)))
            }
        };
        Ok(Goal { boundary, target, stack, depth: self.state.callers.len() })
    }

    fn goal_matches(&self, target: Coord, frame: &Frame<'_>) -> bool {
        self.state.goal.is_some_and(|goal| {
            if goal.depth != self.state.callers.len() || goal.target != target { return false; }
            match goal.boundary {
                ReturnBoundary::Address(_) => true,
                ReturnBoundary::StackSlot { .. } => goal.stack.is_some_and(|(sp, _, end)| {
                    frame.read_return_slot && read_reg(&self.state.state, self.contract.arch, sp).is_ok_and(|value| value.low_u64() >= end)
                }),
                ReturnBoundary::LinkRegister { .. } => self.goal(goal.boundary).is_ok_and(|current| current.target == target),
            }
        })
    }

    fn abstract_return(&mut self) -> Result<Option<StopReason>, RuntimeError> {
        let goal = self.state.goal.filter(|g| g.depth == self.state.callers.len());
        if let Some(goal) = goal {
            let actual = match goal.boundary {
                ReturnBoundary::StackSlot { width, endian, .. } => {
                    let (_, slot, _) = goal.stack.expect("resolved stack slot");
                    let value = match read_word(&self.state.state.mem, slot, width, endian) {
                        Ok(value) => value,
                        Err(error) => return Ok(Some(stop_for(error)?)),
                    };
                    self.destination(Address { context: ir_core::ast::ContextId(goal.target.context), pc: value })
                }
                ReturnBoundary::LinkRegister { .. } => match self.goal(goal.boundary) {
                    Ok(resolved) => resolved.target,
                    Err(error) => return Ok(Some(stop_for(error)?)),
                },
                ReturnBoundary::Address(at) => at,
            };
            if actual != goal.target { return Ok(Some(StopReason::Fault(FaultKind::ReturnAddressMismatch))); }
        }
        match self.state.callers.pop() {
            Some(Caller::Ir) => {
                let caller = self.state.continuations.pop().expect("suspended IR caller");
                self.state.state.coord = caller.machine.site().map_or(caller.entry, |site| self.source(&caller, site));
                self.state.frame = Some(caller);
            }
            Some(Caller::Native { resume, owner }) => {
                self.state.state.coord = resume;
                self.state.pending = self.load(resume).map(|unit| (unit, owner));
            }
            None => {}
        }
        if let Some(goal) = goal {
            self.state.state.coord = goal.target;
        }
        Ok(goal.map(|g| StopReason::Returned(g.target)))
    }

    fn stop(&mut self, reason: StopReason, steps: u64) -> Result<StopReport, RuntimeError> {
        let coord = self.state.state.coord;
        let epoch = self.state.state.epoch.advance()?;
        let probe_id = if let StopReason::ProbeHit(id) = reason { id } else { ProbeId(0) };
        self.events.push(RuntimeEvent { epoch, probe_id, payload: EventPayload::Stop { coord, reason } });
        Ok(StopReport { epoch, coord, reason, steps })
    }

    fn run_steps(&mut self, until: RunUntil, fuel: u64) -> Result<StopReport, RuntimeError> {
        let mut steps = 0;
        while steps < fuel {
            if let Some(reason) = self.state.terminal { return self.stop(reason, steps); }
            let at = self.state.state.coord;
            let mut frame = match self.state.frame.take() {
                Some(frame) => frame,
                None => {
                    let Some((unit, owner)) = self.state.pending.take().or_else(|| self.load(at).map(|unit| (unit, at))) else {
                        let reason = StopReason::ExternalBoundary(at);
                        self.state.terminal = Some(reason);
                        return self.stop(reason, steps);
                    };
                    match self.frame(at, owner, unit) {
                        Ok(frame) => frame,
                        Err(error @ (RuntimeError::MissingRegister(_) | RuntimeError::RegisterWidth { .. })) => {
                            let reason = stop_for(error)?;
                            self.state.terminal = Some(reason);
                            return self.stop(reason, steps);
                        }
                        Err(error) => return Err(error),
                    }
                }
            };
            let site = frame.machine.site().expect("running frame");
            let coord = self.source(&frame, site);
            self.state.state.coord = coord;
            if frame.last_exec != Some(coord) {
                frame.last_exec = Some(coord);
                frame.read_return_slot = false;
                let owner = frame.owner;
                let mut obs = self.context(until);
                if let Err(error) = obs.exec(coord, owner) {
                    let reason = stop_for(error)?;
                    self.state.terminal = Some(reason);
                    return self.stop(reason, steps);
                }
                if let Some(hit) = obs.hit {
                    self.state.frame = Some(frame);
                    return self.stop(StopReason::ProbeHit(hit), steps);
                }
            }
            self.state.state.epoch.advance()?;
            let return_slot = self.state.goal.and_then(|goal| goal.stack.map(|(_, start, end)| AddrSpan { start, len: end - start }));
            let (step, hit) = {
                let mut env = Env { observation: self.context(until), failure: None, return_slot, read_return_slot: false };
                let step = frame.machine.step(&mut env);
                frame.read_return_slot |= env.read_return_slot;
                let resolved = match (step, env.failure) {
                    (Ok(step), None) => Ok(step),
                    (Err(_), Some(error)) => Err(stop_for(error)?),
                    (Err(_), None) => Err(StopReason::Fault(FaultKind::UnmodeledOp)),
                    (Ok(_), Some(_)) => unreachable!("host errors stop the interpreter"),
                };
                (resolved, env.observation.hit)
            };
            steps += 1;
            let mut hit = hit;
            let mut terminal = None;
            let mut returned = None;
            match step {
                Err(reason) => terminal = Some(reason),
                Ok(Step::Advanced(_)) => {
                    if let Some(next) = frame.machine.site() { self.state.state.coord = self.source(&frame, next); }
                    self.state.frame = Some(frame);
                }
                Ok(Step::Exit(Exit::Trap(reason))) => {
                    let fault = match reason {
                        TrapReason::Unimplemented if self.contract.arch == Arch::X86_64 && is_syscall(&frame, site) => FaultKind::Syscall,
                        TrapReason::Unimplemented => FaultKind::UnmodeledOp,
                        TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::FpControlState | TrapReason::Arch(_) => FaultKind::Trap(reason),
                    };
                    terminal = Some(StopReason::Fault(fault));
                }
                Ok(Step::Exit(Exit::Return(_))) => {
                    let root = self.state.callers.is_empty();
                    match self.abstract_return()? {
                        Some(reason @ StopReason::Returned(_)) => returned = Some(reason),
                        Some(reason) => terminal = Some(reason),
                        None if root => terminal = Some(StopReason::Exited(0)),
                        None => {}
                    }
                }
                Ok(Step::Exit(Exit::Call(address) | Exit::IndirectJump(address))) => {
                    let block = match site { Site::Term(block) => block, Site::Inst(_, _) => unreachable!("only terminators transfer") };
                    let term = &frame.unit.function.blocks[block.0 as usize].term;
                    let dst = self.destination(address);
                    let is_runtime_coordinate = self.contract.placement.runtime_to_static(address.pc).is_some();
                    let direct = frame.unit.direct_call.filter(|call| call.block == block);
                    let computed = frame.unit.computed_call.filter(|call| call.block == block);
                    let (kind, resume, is_ir_call) = match term {
                        Term::Call { target, .. } => (Some(if matches!(target, Operand::Imm(_)) { TransferKind::DirectCall } else { TransferKind::IndirectCall }), None, true),
                        Term::IndirectJump { target, .. } => if let Some(call) = direct {
                            (Some(TransferKind::DirectCall), Some(self.destination(call.resume)), false)
                        } else if let Some(call) = computed {
                            (Some(TransferKind::IndirectCall), Some(self.destination(call.resume)), false)
                        } else {
                            let computed = frame.unit.provenance.is_none() || matches!(target, Operand::Value(_));
                            ((frame.unit.explicit_jump && computed).then_some(TransferKind::IndirectJump), None, false)
                        },
                        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => unreachable!("the evaluator reports its terminator"),
                    };
                    if let Some(kind) = kind {
                        let mut obs = self.context(until);
                        if let Err(error) = obs.transfer(coord, dst, kind, frame.owner) { terminal = Some(stop_for(error)?); }
                        hit = hit.or(obs.hit);
                    }
                    if terminal.is_none() {
                        let mut owner = frame.owner;
                        let is_call = is_ir_call || resume.is_some();
                        let matched = !is_call && self.goal_matches(dst, &frame);
                        if is_ir_call {
                            self.state.callers.push(Caller::Ir);
                            self.state.continuations.push(frame);
                            owner = dst;
                        } else if let Some(resume) = resume {
                            self.state.callers.push(Caller::Native { resume, owner });
                            owner = dst;
                        } else if let Some(&Caller::Native { resume, owner: saved }) = self.state.callers.last() && resume == dst {
                            self.state.callers.pop();
                            owner = saved;
                        }
                        self.state.state.coord = dst;
                        if matched {
                            self.state.goal = None;
                            returned = Some(StopReason::Returned(dst));
                        }
                        // Return-to-caller may intentionally name an address outside the
                        // replayed program. It is still an observed return, not a loaded call.
                        if let Some(unit) = is_runtime_coordinate.then(|| self.load(dst)).flatten() {
                            self.state.pending = Some((unit, owner));
                        } else if !matched {
                            terminal = Some(StopReason::ExternalBoundary(dst));
                        }
                    }
                }
            }
            if let Some(reason) = terminal {
                self.state.terminal = Some(reason);
                return self.stop(reason, steps);
            }
            if let Some(reason) = returned {
                self.state.goal = None;
                return self.stop(reason, steps);
            }
            if let Some(id) = hit { return self.stop(StopReason::ProbeHit(id), steps); }
        }
        self.stop(StopReason::StepLimit, steps)
    }
}

fn is_syscall(frame: &Frame<'_>, site: Site) -> bool {
    frame.unit.provenance.and_then(|p| p.get(&site)).and_then(|b| b.first()).is_some_and(|source| {
        source.bytes.strip_suffix(&[0x0f, 0x05]).is_some_and(|prefix| prefix.iter().all(|byte| matches!(byte, 0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf2 | 0xf3)))
    })
}

fn stop_for(error: RuntimeError) -> Result<StopReason, RuntimeError> {
    Ok(match error {
        RuntimeError::MissingMemorySpan(span) => StopReason::MissingMemorySpan(span),
        RuntimeError::MissingRegister(reg) => StopReason::Fault(FaultKind::MissingRegister(reg)),
        RuntimeError::RegisterWidth { reg, .. } => StopReason::Fault(FaultKind::RegisterWidth(reg)),
        RuntimeError::ReadOnlyMemory(span) => StopReason::Fault(FaultKind::ReadOnlyMemory(span)),
        RuntimeError::MisalignedMemory(span) => StopReason::Fault(FaultKind::MisalignedMemory(span)),
        RuntimeError::ExternalBoundary(at) => StopReason::ExternalBoundary(at),
        RuntimeError::InvalidAddress(_) | RuntimeError::InvalidSpan(_) => StopReason::Fault(FaultKind::InvalidAddress),
        error @ (RuntimeError::InvalidDigest | RuntimeError::ArchitectureMismatch { .. } | RuntimeError::DigestMismatch { .. }
            | RuntimeError::StaticPlacementMismatch { .. } | RuntimeError::RuntimePlacementMismatch { .. }
            | RuntimeError::UnknownRegister(_) | RuntimeError::UnknownProbe(_) | RuntimeError::UnknownCheckpoint(_)
            | RuntimeError::UnsupportedCapability(_) | RuntimeError::InvalidProbe | RuntimeError::EpochExhausted
            | RuntimeError::IdExhausted | RuntimeError::InvalidProgram(..) | RuntimeError::Trace(_) | RuntimeError::Protocol(_)
            | RuntimeError::Io(_) | RuntimeError::RemoteIo) => return Err(error),
    })
}

fn next_id(counter: &mut u64) -> Result<u64, RuntimeError> {
    let id = *counter;
    *counter = id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
    Ok(id)
}

impl<'a, P: IrProgram<'a>> ObservableMachine for IrEvalMachine<'a, P> {
    fn contract(&self) -> &ImageContract { &self.contract }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        self.state.state.epoch.advance()?;
        self.state.state.select_with(query, |reg| read_reg(&self.state.state, self.contract.arch, reg))
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate()?;
        let id = ProbeId(next_id(&mut self.next_probe)?);
        self.probes.insert(id, Probe::new(id, spec));
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        self.probes.remove(&id).map(|_| ()).ok_or(RuntimeError::UnknownProbe(id))
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        if let RunUntil::Trigger(id) = until && !self.probes.contains_key(&id) { return Err(RuntimeError::UnknownProbe(id)); }
        if let Some(reason) = self.state.terminal { return self.stop(reason, 0); }
        if let RunUntil::Return(boundary) = until {
            if !self.state.goal.is_some_and(|g| g.boundary == boundary) {
                match self.goal(boundary) {
                    Ok(goal) => self.state.goal = Some(goal),
                    Err(error) => return self.stop(stop_for(error)?, 0),
                }
            }
        } else {
            self.state.goal = None;
        }
        let fuel = match until { RunUntil::Steps(n) => n, RunUntil::Trigger(_) | RunUntil::Return(_) | RunUntil::Exit => self.fuel };
        self.run_steps(until, fuel)
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { Ok(std::mem::take(&mut self.events)) }
}

impl<'a, P: IrProgram<'a>> MutableMachine for IrEvalMachine<'a, P> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        let state = &mut self.state.state;
        for (&reg, value) in &delta.regs { check_reg(state, self.contract.arch, reg, value)?; }
        for (addr, bytes) in &delta.mem { state.mem.check_write(*addr, bytes.len() as u64)?; }
        state.epoch.advance()?;
        // Expand an aggregate flag edit before applying any explicit flag overrides.
        if self.contract.arch == Arch::X86_64 && let Some(flags) = delta.regs.get(&X86_RFLAGS) {
            write_reg(state, self.contract.arch, X86_RFLAGS, flags.clone());
        }
        for (&reg, value) in &delta.regs {
            if reg != X86_RFLAGS || self.contract.arch != Arch::X86_64 { write_reg(state, self.contract.arch, reg, value.clone()); }
        }
        for (addr, bytes) in &delta.mem { state.mem.write_prechecked(*addr, bytes); }
        if self.contract.arch == Arch::X86_64 && let Some(pc) = delta.regs.get(&arch_x86::RIP) {
            let addr = pc.low_u64();
            let context = state.coord.context;
            if self.contract.placement.static_to_runtime(state.coord.addr) != Some(addr) {
                let at = Coord { context, addr: self.contract.placement.runtime_to_static(addr).unwrap_or(addr) };
                state.coord = at;
                self.state.frame = None;
                self.state.pending = None;
                self.state.goal = None;
                self.state.terminal = self.contract.placement.runtime_to_static(addr).is_none().then_some(StopReason::ExternalBoundary(at));
            }
        }
        Ok(())
    }
}

impl<'a, P: IrProgram<'a>> ReversibleMachine for IrEvalMachine<'a, P> {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
        let id = next_id(&mut self.next_checkpoint)?;
        self.checkpoints.insert(id, self.state.clone());
        Ok(CheckpointId(id))
    }

    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        let saved = self.checkpoints.get(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))?;
        let epoch = self.state.state.epoch.advance()?;
        self.state.clone_from(saved);
        self.state.state.epoch = epoch;
        Ok(())
    }
}

const FLAGS: [(RegId, u32); 7] = [(arch_x86::CF, 0), (arch_x86::PF, 2), (arch_x86::AF, 4), (arch_x86::ZF, 6), (arch_x86::SF, 7), (arch_x86::DF, 10), (arch_x86::OF, 11)];

fn read_reg(state: &PartialState, arch: Arch, reg: RegId) -> Result<Bits, RuntimeError> {
    if arch == Arch::X86_64 && reg == X86_RFLAGS {
        let mut bits = state.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?.low_u64();
        for &(flag, offset) in &FLAGS {
            let value = state.regs.get(&flag).ok_or(RuntimeError::MissingRegister(flag))?.low_u64() & 1;
            bits = bits & !(1 << offset) | value << offset;
        }
        return Ok(Bits::from_u64(Width::B64, bits));
    }
    state.regs.get(&reg).cloned().ok_or(RuntimeError::MissingRegister(reg))
}

fn check_reg(state: &PartialState, arch: Arch, reg: RegId, value: &Bits) -> Result<(), RuntimeError> {
    let expected = if arch == Arch::X86_64 && reg == X86_RFLAGS { Some(Width::B64) } else {
        arch.lifter().register(reg).map(|desc| desc.width).or_else(|| state.regs.get(&reg).map(Bits::width))
    };
    if let Some(expected) = expected && expected != value.width() {
        return Err(RuntimeError::RegisterWidth { reg, expected, actual: value.width() });
    }
    Ok(())
}

fn write_reg(state: &mut PartialState, arch: Arch, reg: RegId, value: Bits) {
    if arch == Arch::X86_64 && reg == X86_RFLAGS {
        for &(flag, offset) in &FLAGS { state.regs.insert(flag, Bits::from_u64(Width::B1, value.low_u64() >> offset)); }
    }
    state.regs.insert(reg, value);
}

struct Observation<'a> {
    contract: &'a ImageContract,
    state: &'a mut PartialState,
    probes: &'a BTreeMap<ProbeId, Probe>,
    events: &'a mut Vec<RuntimeEvent>,
    requested: Option<ProbeId>,
    hit: Option<ProbeId>,
}

impl Observation<'_> {
    fn emit(&mut self, id: ProbeId, payload: EventPayload) -> Result<(), RuntimeError> {
        let epoch = self.state.epoch.advance()?;
        self.events.push(RuntimeEvent { epoch, probe_id: id, payload });
        Ok(())
    }

    fn mark(&mut self, probe: &Probe) {
        if (probe.mode == ProbeMode::Break || self.requested == Some(probe.id)) && self.hit.is_none() { self.hit = Some(probe.id); }
    }

    fn regs(&self, probe: &Probe) -> Result<BTreeMap<RegId, Bits>, RuntimeError> {
        let mut regs = BTreeMap::new();
        for projection in &probe.projections {
            if let Projection::Regs(ids) = projection {
                for &reg in ids {
                    if let std::collections::btree_map::Entry::Vacant(slot) = regs.entry(reg) {
                        slot.insert(read_reg(self.state, self.contract.arch, reg)?);
                    }
                }
            }
        }
        Ok(regs)
    }

    fn vptr(&self, probe: &Probe) -> Result<Option<(u64, ObservedVptr, Option<i64>)>, RuntimeError> {
        let Some((reg, offset, vptr_offset)) = probe.projections.iter().find_map(|p| match *p {
            Projection::ReceiverVptr { reg, offset, vptr_offset } => Some((reg, offset, vptr_offset)),
            Projection::Count | Projection::Regs(_) | Projection::TransferTarget | Projection::MemSlice { .. } | Projection::WriteDelta => None,
        }) else { return Ok(None); };
        let receiver = relative(word(reg, &read_reg(self.state, self.contract.arch, reg)?)?, offset)?;
        let cell = relative(receiver, vptr_offset.unwrap_or(0))?;
        let endian = match self.contract.arch { Arch::X86_64 | Arch::Gba => Endian::Little, Arch::MipsO32 => Endian::Big };
        let value = read_word(&self.state.mem, cell, self.contract.arch.pointer_width(), endian)?;
        let value = match self.contract.arch { Arch::MipsO32 => i64::from(value as i32) as u64, Arch::X86_64 | Arch::Gba => value };
        let placement = &self.contract.placement;
        let vptr = if placement.contains_runtime_addr(value) {
            ObservedVptr::Module(placement.runtime_to_static(value).ok_or(RuntimeError::InvalidAddress(value))?)
        } else { ObservedVptr::External(value) };
        Ok(Some((receiver, vptr, vptr_offset)))
    }

    fn slices(&mut self, probe: &Probe) -> Result<(), RuntimeError> {
        let mem_spans: Vec<_> = probe.projections.iter().filter_map(|p| match *p {
            Projection::MemSlice { base: reg, offset, len } => Some(MemSpanQuery::RegRelative { reg, offset, len }),
            Projection::Count | Projection::Regs(_) | Projection::TransferTarget | Projection::ReceiverVptr { .. } | Projection::WriteDelta => None,
        }).collect();
        if !mem_spans.is_empty() {
            let mut state = self.state.select_with(&StateQuery { regs: vec![], mem_spans }, |reg| read_reg(self.state, self.contract.arch, reg))?;
            state.epoch = self.state.epoch.advance()?;
            let id = format!("probe-{}-{}", probe.id.0, state.epoch.0);
            self.events.push(RuntimeEvent { epoch: state.epoch, probe_id: probe.id, payload: EventPayload::Snapshot { id, state, note: None } });
        }
        Ok(())
    }

    fn exec(&mut self, coord: Coord, owner: Coord) -> Result<(), RuntimeError> {
        for probe in self.probes.values().filter(|p| p.trigger == Trigger::Exec(coord)) {
            self.emit(probe.id, EventPayload::Hit { coord, regs: self.regs(probe)? })?;
            if let Some((receiver_addr, vptr, vptr_offset)) = self.vptr(probe)? {
                self.emit(probe.id, EventPayload::VptrSample { site: coord, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) })?;
            }
            self.slices(probe)?;
            self.mark(probe);
        }
        Ok(())
    }

    fn transfer(&mut self, src: Coord, dst: Coord, kind: TransferKind, owner: Coord) -> Result<(), RuntimeError> {
        for probe in self.probes.values().filter(|p| p.trigger == (Trigger::Transfer { at: src, kind }) || p.trigger == Trigger::CallBoundary(src) && kind != TransferKind::IndirectJump) {
            let vptr = self.vptr(probe)?;
            let regs = self.regs(probe)?;
            if probe.trigger == Trigger::CallBoundary(src) {
                let regs = regs.iter().map(|(&reg, value)| Ok((reg, word(reg, value)?))).collect::<Result<_, RuntimeError>>()?;
                self.emit(probe.id, EventPayload::CallSample { site: src, callee: dst, regs, return_reg: None, owner: Some(owner) })?;
                if probe.projections.contains(&Projection::TransferTarget) {
                    self.emit(probe.id, EventPayload::Transfer { src, dst, kind, vptr: vptr.map(|(_, vptr, _)| vptr), vptr_offset: vptr.and_then(|(_, _, off)| off), owner: Some(owner) })?;
                }
            } else {
                self.emit(probe.id, EventPayload::Transfer { src, dst, kind, vptr: vptr.map(|(_, vptr, _)| vptr), vptr_offset: vptr.and_then(|(_, _, off)| off), owner: Some(owner) })?;
                if !regs.is_empty() { self.emit(probe.id, EventPayload::Hit { coord: src, regs })?; }
            }
            if let Some((receiver_addr, vptr, vptr_offset)) = vptr {
                self.emit(probe.id, EventPayload::VptrSample { site: src, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) })?;
            }
            self.slices(probe)?;
            self.mark(probe);
        }
        Ok(())
    }

    fn access(&mut self, span: AddrSpan, kind: AccessKind, old: Option<&[u8]>, new: Option<&[u8]>) -> Result<(), RuntimeError> {
        let coord = self.state.coord;
        for probe in self.probes.values().filter(|p| watches(p, span, kind)) {
            let delta = probe.projections.contains(&Projection::WriteDelta);
            self.emit(probe.id, EventPayload::MemAccess { coord, addr: span.start, width: span.len as u32, kind, old_bytes: old.filter(|_| delta).map(<[u8]>::to_vec), new_bytes: new.filter(|_| delta).map(<[u8]>::to_vec) })?;
            let regs = self.regs(probe)?;
            if !regs.is_empty() { self.emit(probe.id, EventPayload::Hit { coord, regs })?; }
            self.slices(probe)?;
            self.mark(probe);
        }
        Ok(())
    }
}

fn watches(probe: &Probe, span: AddrSpan, kind: AccessKind) -> bool {
    matches!(probe.trigger, Trigger::MemAccess { span: watched, access } if access.matches(kind) && watched.overlaps(span))
}

struct Env<'a> {
    observation: Observation<'a>,
    failure: Option<RuntimeError>,
    return_slot: Option<AddrSpan>,
    read_return_slot: bool,
}

impl Env<'_> {
    fn operation(&mut self, event: Event<'_>) -> Result<Option<Bits>, RuntimeError> {
        let obs = &mut self.observation;
        match event {
            Event::ReadReg(reg, width) => {
                let bits = read_reg(obs.state, obs.contract.arch, reg)?;
                if bits.width() != width { return Err(RuntimeError::RegisterWidth { reg, expected: width, actual: bits.width() }); }
                return Ok(Some(bits));
            }
            Event::WriteReg(reg, bits) => {
                check_reg(obs.state, obs.contract.arch, reg, bits)?;
                write_reg(obs.state, obs.contract.arch, reg, bits.clone());
            }
            Event::ReadMem(addr, access) => {
                let span = access_span(addr, access)?;
                let bytes = obs.state.mem.read_cow(addr, span.len).map_err(RuntimeError::MissingMemorySpan)?;
                let value = match access.endian { Endian::Little => Bits::from_le_bytes(access.width, &bytes), Endian::Big => Bits::from_be_bytes(access.width, &bytes) };
                self.read_return_slot |= self.return_slot == Some(span);
                obs.access(span, AccessKind::Read, None, None)?;
                return Ok(Some(value));
            }
            Event::WriteMem(addr, access, value) => {
                let span = access_span(addr, access)?;
                let narrow;
                let wide;
                let len = span.len as usize;
                let bytes = if len <= 8 {
                    match access.endian {
                        Endian::Little => { narrow = value.low_u64().to_le_bytes(); &narrow[..len] }
                        Endian::Big => { narrow = value.low_u64().to_be_bytes(); &narrow[8 - len..] }
                    }
                } else {
                    let mut data = value.to_le_bytes();
                    if access.endian == Endian::Big { data.reverse(); }
                    wide = data;
                    wide.as_slice()
                };
                let old = if obs.probes.values().any(|probe| watches(probe, span, AccessKind::Write) && probe.projections.contains(&Projection::WriteDelta)) {
                    Some(obs.state.mem.write_exact(addr, bytes)?)
                } else {
                    obs.state.mem.write_without_delta(addr, bytes)?;
                    None
                };
                obs.access(span, AccessKind::Write, old.as_deref(), Some(bytes))?;
            }
            Event::Trap(_) | Event::Barrier(BarrierReason::Fence) => {}
            Event::ReadInput(_, _) | Event::DeviceRead(_, _) | Event::DeviceWrite(_, _) | Event::Barrier(BarrierReason::Arch(_)) => return Err(RuntimeError::ExternalBoundary(obs.state.coord)),
        }
        Ok(None)
    }
}

fn access_span(addr: u64, access: Access) -> Result<AddrSpan, RuntimeError> {
    let span = AddrSpan::new(addr, u64::from(access.width.bits().div_ceil(8)))?;
    if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) { return Err(RuntimeError::MisalignedMemory(span)); }
    Ok(span)
}

impl MachineEnv for Env<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match self.operation(event) {
            Ok(value) => Ok(value),
            Err(error) => { self.failure = Some(error); Err("runtime host operation stopped".into()) }
        }
    }
}

#[cfg(test)]
mod tests;
