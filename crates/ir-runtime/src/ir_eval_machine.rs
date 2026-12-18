//! In-process execution over verified IR and explicitly captured memory.

use std::{collections::{BTreeMap, BTreeSet}, io, time::Instant};

use arch_common::{ComputedCall, DirectCall, Lifted};
use ir_core::{ast::{Access, BarrierReason, Binary, Bits, BlockId, Edge, Endian, Function, Op, Operand, RegId, Term, TrapReason, ValueId, Width}, provenance::{Address, Provenance, Site}};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step};

use crate::{AccessKind, AddrSpan, Arch, Boundary, CheckpointId, Coord, EventPayload, FaultKind, ImageContract, MAX_QUEUED_EVENT_BYTES, MemSpanQuery, MutableMachine, ObservableMachine, ObservedVptr, PartialState, Probe, ProbeId, ProbeMode, ProbeSpec, Projection, ProjectionFailure, ReturnBoundary, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TargetAddr, TransferKind, Trigger, X86_RFLAGS, contract::X86_FLAGS, state::{read_word, relative, word}};

/// One IR entry or lifted instruction bundle. Lift native instructions at their
/// runtime address, so architectural PC-relative computations need no rewriting.
#[derive(Clone, Copy)]
pub struct IrUnit<'a> {
    pub function: &'a Function,
    pub inputs: &'a [RegId],
    /// Optional architectural bindings for non-architectural IR return values.
    pub outputs: &'a [RegId],
    /// Original instruction coordinates in runtime address space.
    pub provenance: Option<&'a Provenance>,
    pub direct_call: Option<DirectCall>,
    pub computed_call: Option<ComputedCall>,
    pub explicit_jump: bool,
    /// Native sequential exits; `None` for abstract IR units.
    pub native_fallthroughs: Option<&'a [Option<BlockId>; 2]>,
}

impl<'a> From<&'a Function> for IrUnit<'a> {
    fn from(function: &'a Function) -> Self {
        Self { function, inputs: &[], outputs: &[], provenance: None, direct_call: None, computed_call: None, explicit_jump: true, native_fallthroughs: None }
    }
}
impl<'a> From<&'a Lifted> for IrUnit<'a> {
    fn from(lift: &'a Lifted) -> Self {
        Self { function: &lift.function, inputs: &[], outputs: &[], provenance: Some(&lift.provenance), direct_call: lift.direct_call, computed_call: lift.computed_call, explicit_jump: lift.explicit_jump, native_fallthroughs: Some(&lift.fallthroughs) }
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
    instruction: Option<Coord>,
    instruction_sites: BTreeSet<Site>,
    slot_values: BTreeSet<ValueId>,
}

#[derive(Clone, Copy)]
enum Caller {
    Native { resume: Address, owner: Coord },
    Ir,
}

#[derive(Clone, Copy)]
struct Goal {
    boundary: ReturnBoundary,
    target: Address,
    depth: usize,
    stack: Option<(RegId, AddrSpan, Endian)>,
}

#[derive(Clone)]
struct Execution<'a> {
    state: PartialState,
    auxiliary_regs: BTreeMap<RegId, Bits>,
    frame: Option<Frame<'a>>,
    pending: Option<(IrUnit<'a>, Coord)>,
    external_cursor: Option<TargetAddr>,
    callers: Vec<Caller>,
    continuations: Vec<Frame<'a>>,
    terminal: Option<StopReason>,
    pending_probe: Option<ProbeId>,
    pending_return: Option<TargetAddr>,
    goal: Option<Goal>,
    returns: Vec<Bits>,
}

#[derive(Default)]
struct EventQueue {
    events: Vec<RuntimeEvent>,
    bytes: usize,
    full: bool,
}

impl EventQueue {
    fn push(&mut self, event: RuntimeEvent) {
        if self.full { return; }
        let bytes = self.bytes.saturating_add(event.retained_bytes());
        if bytes > MAX_QUEUED_EVENT_BYTES {
            self.full = true;
        } else {
            self.bytes = bytes;
            self.events.push(event);
        }
    }

    fn ready(&self) -> Result<(), RuntimeError> {
        if self.full { Err(RuntimeError::EventQueueFull) } else { Ok(()) }
    }
}

pub struct IrEvalMachine<'a, P> {
    contract: ImageContract,
    program: P,
    state: Execution<'a>,
    probes: BTreeMap<ProbeId, Probe>,
    events: EventQueue,
    checkpoints: BTreeMap<u64, Execution<'a>>,
    next_probe: u64,
    next_checkpoint: u64,
    fuel: u64,
    deadline: Option<Instant>,
    validated: BTreeMap<usize, Executable<'a>>,
}

impl<'a, P: IrProgram<'a>> IrEvalMachine<'a, P> {
    pub fn new(contract: ImageContract, program: P, mut initial: PartialState) -> Result<Self, RuntimeError> {
        contract.placement.validate()?;
        let arch = contract.arch;
        arch.validate_regs(&initial.regs)?;
        arch.validate_position(initial.coord, &initial.regs, Some(&contract.placement))?;
        if arch == Arch::X86_64 && let Some(flags) = initial.regs.get(&X86_RFLAGS) {
            let flags = flags.low_u64();
            for &(reg, offset) in &X86_FLAGS {
                initial.regs.entry(reg).or_insert_with(|| Bits::from_u64(Width::B1, flags >> offset));
            }
        }
        let pc = arch.pc_register();
        let addr = contract.placement.static_to_runtime(initial.coord.addr).ok_or(RuntimeError::InvalidAddress(initial.coord.addr))?;
        if arch == Arch::Gba && addr > u64::from(u32::MAX) { return Err(RuntimeError::InvalidAddress(addr)); }
        initial.regs.entry(pc).or_insert_with(|| Bits::from_u64(arch.register_pointer_bits(), addr));
        if arch == Arch::Gba {
            initial.regs.entry(arch_gba::T).or_insert_with(|| Bits::from_u64(Width::B1, initial.coord.context.into()));
        }
        Ok(Self { contract, program, state: Execution { state: initial, auxiliary_regs: BTreeMap::new(), frame: None, pending: None, external_cursor: None, callers: vec![], continuations: vec![], terminal: None, pending_probe: None, pending_return: None, goal: None, returns: vec![] }, probes: BTreeMap::new(), events: EventQueue::default(), checkpoints: BTreeMap::new(), next_probe: 1, next_checkpoint: 1, fuel: 1_000_000, deadline: None, validated: BTreeMap::new() })
    }

    /// Bound non-step-limited runs so a cyclic program cannot hang its caller.
    pub fn with_fuel(mut self, fuel: u64) -> Self { self.fuel = fuel; self }

    /// Share a caller's wall-clock deadline with native observation.
    pub fn with_deadline(mut self, deadline: Instant) -> Self { self.deadline = Some(deadline); self }

    /// Seed private instrumentation registers, disjoint from architectural
    /// registers. These survive checkpoints but never appear in guest snapshots.
    pub fn with_auxiliary_regs(mut self, regs: BTreeMap<RegId, Bits>) -> Result<Self, RuntimeError> {
        if let Some(&reg) = regs.keys().find(|&&reg| self.contract.arch.register_width(reg).is_some()) {
            return Err(RuntimeError::InvalidProgram(self.state.state.coord, format!("instrumentation shadows architectural register {}", reg.0)));
        }
        self.state.auxiliary_regs = regs;
        Ok(self)
    }

    /// Values of the most recently completed abstract IR return.
    pub fn return_values(&self) -> &[Bits] { &self.state.returns }

    fn context(&mut self, until: RunUntil) -> Observation<'_> {
        Observation { contract: &self.contract, state: &mut self.state.state, probes: &self.probes, events: &mut self.events, requested: if let RunUntil::Trigger(id) = until { Some(id) } else { None }, hit: None }
    }

    fn frame(&mut self, entry: Coord, owner: Coord, unit: IrUnit<'a>) -> Result<Frame<'a>, RuntimeError> {
        let invalid = |e| RuntimeError::InvalidProgram(entry, e);
        if !unit.outputs.is_empty() && (unit.outputs.len() != unit.function.returns.len()
            || unit.outputs.iter().zip(&unit.function.returns).any(|(&reg, &width)| self.contract.arch.register_width(reg) != Some(width))) {
            return Err(invalid("invalid architectural return bindings".into()));
        }
        let args: Vec<_> = unit.inputs.iter().map(|&reg| read_reg(&self.state.state, self.contract.arch, reg)).collect::<Result<_, _>>()?;
        let exec = match self.validated.entry(std::ptr::from_ref(unit.function).addr()) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(slot) => slot.insert(Executable::new(unit.function).map_err(invalid)?),
        };
        let machine = exec.start(&args).map_err(invalid)?;
        Ok(Frame { unit, machine, entry, owner, instruction: None, instruction_sites: BTreeSet::new(), slot_values: BTreeSet::new() })
    }

    fn source(&self, frame: &Frame<'_>, site: Site) -> Coord {
        frame.unit.provenance.and_then(|map| map.get(&site)).and_then(|bundle| bundle.first()).and_then(|inst| {
            let placement = &self.contract.placement;
            let addr = placement.runtime_to_static(inst.address.pc)?;
            placement.module_rva(addr).map(|_| Coord { context: inst.address.context.0, addr })
        }).unwrap_or(frame.entry)
    }

    fn destination(&self, address: Address) -> (TargetAddr, Option<IrUnit<'a>>) {
        let placement = &self.contract.placement;
        let addr = placement.runtime_to_static(address.pc).map(|addr| Coord { context: address.context.0, addr });
        let unit = addr.and_then(|at| self.load(at));
        let target = placement.target(address);
        if unit.is_some() && let Some(at) = addr { (TargetAddr::Module(at), unit) } else { (target, unit) }
    }

    fn load(&self, at: Coord) -> Option<IrUnit<'a>> {
        let placement = &self.contract.placement;
        let runtime = placement.static_to_runtime(at.addr)?;
        if !placement.mapping_spans.is_empty() && !placement.contains_runtime_addr(runtime) { return None; }
        self.program.load(at)
    }

    fn goal(&self, boundary: ReturnBoundary) -> Result<Goal, RuntimeError> {
        let state = &self.state.state;
        let (target, stack) = crate::machine::resolve_return(&self.contract, boundary, state.coord, &state.mem, |reg| {
            word(reg, &read_reg(state, self.contract.arch, reg)?)
        })?;
        Ok(Goal { boundary, target, stack, depth: self.state.callers.len() })
    }

    fn goal_matches(&self, target: Address, operand: &Operand, frame: &Frame<'_>, explicit: bool) -> bool {
        self.state.goal.is_some_and(|goal| {
            self.state.callers.len() == goal.depth && goal.target == target
                && (!matches!(goal.boundary, ReturnBoundary::LinkRegister { .. }) || explicit)
                && goal.stack.is_none_or(|(sp, slot, _)| {
                    matches!(operand, Operand::Value(id) if frame.slot_values.contains(id))
                        && read_reg(&self.state.state, self.contract.arch, sp)
                            .is_ok_and(|value| value.low_u64() >= slot.start + slot.len)
                })
        })
    }

    fn set_destination(&mut self, addr: Address, target: TargetAddr) {
        let arch = self.contract.arch;
        self.state.state.regs.insert(arch.pc_register(), Bits::from_u64(arch.register_pointer_bits(), addr.pc));
        if arch == Arch::Gba {
            self.state.state.regs.insert(arch_gba::T, Bits::from_u64(Width::B1, addr.context.0.into()));
        }
        self.state.external_cursor = match target {
            TargetAddr::Module(at) => { self.state.state.coord = at; None }
            TargetAddr::External { .. } => Some(target),
        };
    }

    fn abstract_return(&mut self, values: Vec<Bits>, outputs: &[RegId]) -> Option<StopReason> {
        let goal = self.state.goal.filter(|g| g.depth == self.state.callers.len());
        // A bare SSA return carries results, not an architectural transfer.
        if goal.is_some_and(|goal| !matches!(goal.boundary, ReturnBoundary::Address(_))) {
            return Some(StopReason::Fault(FaultKind::ReturnAddressMismatch));
        }
        for (&reg, value) in outputs.iter().zip(&values) {
            write_reg(&mut self.state.state, self.contract.arch, reg, value.clone());
        }
        self.state.returns = values;
        match self.state.callers.pop() {
            Some(Caller::Ir) => {
                let caller = self.state.continuations.pop().expect("suspended IR caller");
                self.state.state.coord = caller.machine.site().map_or(caller.entry, |site| self.source(&caller, site));
                self.state.frame = Some(caller);
            }
            Some(Caller::Native { resume, owner }) => {
                let (target, unit) = self.destination(resume);
                self.set_destination(resume, target);
                self.state.pending = unit.map(|unit| (unit, owner));
                if unit.is_none() { return Some(StopReason::ExternalBoundary(Boundary::UnmappedCode(target))); }
            }
            None => {}
        }
        if let Some(Goal { boundary: ReturnBoundary::Address(at), target, .. }) = goal {
            self.set_destination(target, at.into());
            return Some(StopReason::Returned(at.into()));
        }
        None
    }

    fn stop(&mut self, reason: StopReason, steps: u64) -> Result<StopReport, RuntimeError> {
        let coord = self.state.state.coord;
        let epoch = self.state.state.epoch.advance()?;
        let probe_id = if let StopReason::ProbeHit(id) = reason { id } else { ProbeId(0) };
        self.events.push(RuntimeEvent { epoch, probe_id, payload: EventPayload::Stop { coord, reason } });
        if let Err(error) = self.events.ready() {
            if let StopReason::ProbeHit(id) = reason { self.state.pending_probe = Some(id); }
            if let StopReason::Returned(target) = reason { self.state.pending_return = Some(target); }
            return Err(error);
        }
        Ok(StopReport { epoch, coord, reason, steps })
    }

    fn run_steps(&mut self, until: RunUntil, fuel: u64) -> Result<StopReport, RuntimeError> {
        let mut steps = 0;
        while steps < fuel {
            if self.deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return Err(RuntimeError::Io(io::Error::new(io::ErrorKind::TimedOut, "runtime replay deadline elapsed")));
            }
            if let Some(reason) = self.state.terminal { return self.stop(reason, steps); }
            let at = self.state.state.coord;
            let mut frame = match self.state.frame.take() {
                Some(frame) => frame,
                None => {
                    let Some((unit, owner)) = self.state.pending.take().or_else(|| self.load(at).map(|unit| (unit, at))) else {
                        let reason = StopReason::ExternalBoundary(Boundary::UnmappedCode(at.into()));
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
            let bundle = frame.unit.provenance.and_then(|map| map.get(&site));
            let placement = &self.contract.placement;
            let arch = self.contract.arch;
            let native = frame.unit.native_fallthroughs.is_some();
            if let Some(bundle) = bundle {
                for inst in bundle.iter() {
                    let span = AddrSpan::new(inst.address.pc, inst.bytes.len() as u64)?;
                    if let Some(missing) = placement.missing_mapping(span) {
                        let reason = StopReason::MissingMemorySpan(missing);
                        self.state.terminal = Some(reason);
                        return self.stop(reason, steps);
                    }
                }
            }
            let previous = frame.instruction.replace(coord);
            // The MIPS branch's final IR stages are attributed back to the
            // branch after its delay slot; they do not execute the branch again.
            let completing_branch = native && arch == Arch::MipsO32 && coord == frame.entry && previous.is_some();
            let changed = previous != Some(coord) && !completing_branch;
            let repeats = !native && bundle.is_some() && frame.instruction_sites.contains(&site);
            if changed || repeats {
                frame.instruction_sites.clear();
                self.state.state.coord = coord;
                self.state.state.epoch.advance()?;
                let mut obs = self.context(until);
                obs.exec(coord, frame.owner);
                let hit = obs.hit;
                if let Some(id) = hit {
                    self.state.frame = Some(frame);
                    return self.stop(StopReason::ProbeHit(id), steps);
                }
                if let Err(error) = self.events.ready() {
                    self.state.frame = Some(frame);
                    return Err(error);
                }
            }
            if !native && bundle.is_some() { frame.instruction_sites.insert(site); }
            self.state.state.coord = coord;
            self.state.state.epoch.advance()?;
            let return_slot = self.state.goal.and_then(|goal| goal.stack.map(|(_, span, endian)| (span, endian)));
            let (step, hit) = {
                let obs = Observation { contract: &self.contract, state: &mut self.state.state, probes: &self.probes,
                    events: &mut self.events, requested: if let RunUntil::Trigger(id) = until { Some(id) } else { None }, hit: None };
                let mut env = Env { observation: obs, auxiliary_regs: &mut self.state.auxiliary_regs,
                    failure: None, return_slot, read_return_slot: false, gba_mmio: arch == Arch::Gba };
                let function = frame.unit.function;
                let slots = &mut frame.slot_values;
                let mut edge = |edge: &Edge| {
                    if return_slot.is_some() && !slots.is_empty() && !edge.args.is_empty() {
                        // Edge arguments bind in parallel, including loop-carried tokens.
                        let params = &function.blocks[edge.block.0 as usize].params;
                        let carries: Vec<_> = edge.args.iter().map(|operand| matches!(operand, Operand::Value(id) if slots.contains(id))).collect();
                        for (param, carries) in params.iter().zip(carries) {
                            if carries { slots.insert(param.id); } else { slots.remove(&param.id); }
                        }
                    }
                };
                if let Site::Term(block) = site {
                    match &function.blocks[block.0 as usize].term {
                        Term::Jump(target) | Term::Call { continuation: target, .. } => edge(target),
                        Term::BranchIf { .. } | Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {}
                    }
                }
                let step = if native && env.gba_mmio {
                    let mut bus = arch_gba::bus::GbaBus { inner: env };
                    let step = frame.machine.step_with_branch(&mut bus, |decision| edge(decision.edge));
                    env = bus.inner;
                    step
                } else {
                    frame.machine.step_with_branch(&mut env, |decision| edge(decision.edge))
                };
                if step.is_ok() && let Site::Inst(block, ip) = site && return_slot.is_some() {
                    let inst = &frame.unit.function.blocks[block.0 as usize].insts[ip];
                    let from_slot = |op: &Operand| matches!(op, Operand::Value(id) if frame.slot_values.contains(id));
                    let derived = env.read_return_slot || match (&inst.op, inst.args.as_slice()) {
                        (Op::Binary(Binary::And), [operand, Operand::Imm(mask)]) | (Op::Binary(Binary::And), [Operand::Imm(mask), operand]) if arch == Arch::Gba => {
                            matches!(mask.low_u64(), 0xffff_fffe | 0xffff_fffc) && from_slot(operand)
                        }
                        (Op::ZExt(_) | Op::Trunc(_), [operand]) => from_slot(operand),
                        _ => false,
                    };
                    for result in &inst.results {
                        if derived { frame.slot_values.insert(result.id); } else { frame.slot_values.remove(&result.id); }
                    }
                }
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
                        TrapReason::Unimplemented if arch == Arch::X86_64 && is_syscall(&frame, site) => FaultKind::Syscall,
                        TrapReason::Arch(8) if arch == Arch::MipsO32 && is_mips_syscall(&frame, site) => FaultKind::Syscall,
                        TrapReason::Unimplemented => FaultKind::UnmodeledOp,
                        TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::FpControlState | TrapReason::Arch(_) => FaultKind::Trap(reason),
                    };
                    terminal = Some(StopReason::Fault(fault));
                }
                Ok(Step::Exit(Exit::Return(values))) => {
                    let root = self.state.callers.is_empty();
                    match self.abstract_return(values, frame.unit.outputs) {
                        Some(reason @ StopReason::Returned(_)) => returned = Some(reason),
                        Some(reason) => terminal = Some(reason),
                        None if root => terminal = Some(StopReason::Exited(0)),
                        None => {}
                    }
                }
                Ok(Step::Exit(Exit::Call(address) | Exit::IndirectJump(address))) => {
                    let block = match site { Site::Term(block) => block, Site::Inst(_, _) => unreachable!("only terminators transfer") };
                    let term = &frame.unit.function.blocks[block.0 as usize].term;
                    let (dst, unit) = self.destination(address);
                    let explicit_transfer = frame.unit.native_fallthroughs.is_none_or(|exits| !exits.contains(&Some(block)));
                    let direct = frame.unit.direct_call.filter(|call| call.block == block);
                    let computed = frame.unit.computed_call.filter(|call| call.block == block);
                    let (kind, resume, is_ir_call) = match term {
                        Term::Call { target, .. } => (Some(if matches!(target, Operand::Imm(_)) { TransferKind::DirectCall } else { TransferKind::IndirectCall }), None, true),
                        Term::IndirectJump { target, .. } => if let Some(call) = direct {
                            (Some(TransferKind::DirectCall), Some(call.resume), false)
                        } else if let Some(call) = computed {
                            (Some(TransferKind::IndirectCall), Some(call.resume), false)
                        } else {
                            let computed = !native || matches!(target, Operand::Value(_));
                            ((explicit_transfer && frame.unit.explicit_jump && computed).then_some(TransferKind::IndirectJump), None, false)
                        },
                        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => unreachable!("the evaluator reports its terminator"),
                    };
                    if let Some(kind) = kind {
                        let mut obs = self.context(until);
                        obs.transfer(coord, dst, kind, frame.owner);
                        hit = hit.or(obs.hit);
                    }
                    let is_call = is_ir_call || resume.is_some();
                    let matched = matches!(term, Term::IndirectJump { target, .. } if !is_call
                        && self.goal_matches(address, target, &frame, explicit_transfer));
                    let mut owner = frame.owner;
                    if is_ir_call {
                        self.state.callers.push(Caller::Ir);
                        self.state.continuations.push(frame);
                    } else if let Some(resume) = resume {
                        self.state.callers.push(Caller::Native { resume, owner });
                    } else if explicit_transfer && let Some(&Caller::Native { resume, owner: saved }) = self.state.callers.last() && resume == address {
                        self.state.callers.pop();
                        owner = saved;
                    }
                    if is_call && let TargetAddr::Module(at) = dst { owner = at; }
                    let reported = if matched && let Some(Goal { boundary: ReturnBoundary::Address(at), .. }) = self.state.goal {
                        TargetAddr::Module(at)
                    } else { dst };
                    self.set_destination(address, reported);
                    self.state.pending = unit.map(|unit| (unit, owner));
                    if matched { returned = Some(StopReason::Returned(reported)); }
                    if unit.is_none() {
                        // A native tail call leaves the current return token
                        // at SP; an unrelated external jump has no such proof.
                        let tail_call = arch == Arch::X86_64 && kind == Some(TransferKind::IndirectJump)
                            && matches!(dst, TargetAddr::External { .. })
                            && matches!(self.state.callers.last(), Some(Caller::Native { resume, .. })
                                if read_reg(&self.state.state, arch, arch_x86::RSP).ok()
                                    .and_then(|sp| read_word(&self.state.state.mem, sp.low_u64(), Width::B64, Endian::Little).ok())
                                    == Some(resume.pc));
                        let boundary = if is_call || tail_call { Boundary::ExternalCall(dst) }
                            else if matched || !explicit_transfer { Boundary::UnmappedCode(reported) }
                            else { Boundary::ExternalJump(dst) };
                        terminal = Some(StopReason::ExternalBoundary(boundary));
                    }
                }
            }
            self.state.terminal = terminal;
            if returned.is_some() { self.state.goal = None; }
            if let Some(id) = hit {
                if let Some(StopReason::Returned(target)) = returned { self.state.pending_return = Some(target); }
                return self.stop(StopReason::ProbeHit(id), steps);
            }
            if let Some(reason) = returned.or(terminal) { return self.stop(reason, steps); }
            self.events.ready()?;
        }
        self.stop(StopReason::StepLimit, steps)
    }
}

fn is_syscall(frame: &Frame<'_>, site: Site) -> bool {
    frame.unit.provenance.and_then(|p| p.get(&site)).and_then(|b| b.first()).is_some_and(|source| {
        source.bytes.strip_suffix(&[0x0f, 0x05]).is_some_and(|prefix| prefix.iter().all(|byte| matches!(byte, 0x26 | 0x2e | 0x36 | 0x3e | 0x40..=0x4f | 0x64..=0x67 | 0xf2 | 0xf3)))
    })
}

fn is_mips_syscall(frame: &Frame<'_>, site: Site) -> bool {
    frame.unit.provenance.and_then(|p| p.get(&site)).into_iter().flat_map(|bundle| bundle.iter()).any(|source| {
        <[u8; 4]>::try_from(source.bytes.as_ref()).is_ok_and(|bytes| u32::from_be_bytes(bytes) & 0xfc00_003f == 0x0c)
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
            | RuntimeError::Io(_) | RuntimeError::RemoteIo | RuntimeError::ContradictoryFlags(_) | RuntimeError::UnexportableEvent { .. }
            | RuntimeError::FrameTooLarge(_) | RuntimeError::StepBudgetExceeded { .. } | RuntimeError::InconsistentPosition(_)
            | RuntimeError::EventQueueFull | RuntimeError::DrainPageLimit) => return Err(error),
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
        self.state.state.select_with(query, |reg| {
            let arch = self.contract.arch;
            let state = &self.state.state;
            if reg == arch.pc_register() || arch == Arch::Gba && reg == arch_gba::T {
                // Capture coordinates describe the stopped instruction, not a
                // PC already written by one of its in-flight micro-operations.
                if let Some(target) = self.state.external_cursor {
                    return Err(RuntimeError::ExternalBoundary(Boundary::UnmappedCode(target)));
                }
                let value = if reg == arch.pc_register() {
                    self.contract.placement.static_to_runtime(state.coord.addr).ok_or(RuntimeError::InvalidAddress(state.coord.addr))?
                } else { u64::from(state.coord.context) };
                return Ok(Bits::from_u64(arch.register_width(reg).expect("architectural position register"), value));
            }
            read_reg(state, arch, reg)
        })
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate_for_arch(self.contract.arch)?;
        let id = ProbeId(next_id(&mut self.next_probe)?);
        self.probes.insert(id, Probe::new(id, spec));
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        self.probes.remove(&id).map(|_| ()).ok_or(RuntimeError::UnknownProbe(id))
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        self.events.ready()?;
        if let RunUntil::Trigger(id) = until && !self.probes.contains_key(&id) { return Err(RuntimeError::UnknownProbe(id)); }
        let pending = self.state.pending_probe.take().map(StopReason::ProbeHit)
            .or_else(|| self.state.pending_return.take().map(StopReason::Returned));
        if let Some(reason) = pending.or(self.state.terminal) { return self.stop(reason, 0); }
        if let RunUntil::Return(boundary) = until {
            if !self.state.goal.is_some_and(|g| g.boundary == boundary) {
                if let Some(frame) = &mut self.state.frame { frame.slot_values.clear(); }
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

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> { Ok(std::mem::take(&mut self.events).events) }
}

impl<'a, P: IrProgram<'a>> MutableMachine for IrEvalMachine<'a, P> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        let arch = self.contract.arch;
        arch.validate_regs(&delta.regs)?;
        let state = &mut self.state.state;
        for (addr, bytes) in &delta.mem { state.mem.check_write(*addr, bytes.len() as u64)?; }
        state.epoch.advance()?;
        for (&reg, value) in &delta.regs { write_reg(state, arch, reg, value.clone()); }
        for (addr, bytes) in &delta.mem { state.mem.write_prechecked(*addr, bytes); }
        let pc = arch.pc_register();
        let mode_edit = arch == Arch::Gba && delta.regs.contains_key(&arch_gba::T);
        if delta.regs.contains_key(&pc) || mode_edit {
            let context = if arch == Arch::Gba { state.regs[&arch_gba::T].low_u64() as u32 }
                else if let Some(TargetAddr::External { context, .. }) = self.state.external_cursor { context }
                else { state.coord.context };
            let addr = state.regs[&pc].low_u64();
            let address = Address { context: ir_core::ast::ContextId(context), pc: addr & if arch == Arch::Gba { if context == 1 { !1 } else { !3 } } else { u64::MAX } };
            let (target, unit) = self.destination(address);
            self.set_destination(address, target);
            self.state.frame = None;
            self.state.pending = if let TargetAddr::Module(at) = target { unit.map(|unit| (unit, at)) } else { None };
            self.state.goal = None;
            self.state.pending_probe = None;
            self.state.pending_return = None;
            self.state.terminal = unit.is_none().then_some(StopReason::ExternalBoundary(Boundary::UnmappedCode(target)));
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

    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.checkpoints.remove(&id.0).map(|_| ()).ok_or(RuntimeError::UnknownCheckpoint(id))
    }
}

fn read_reg(state: &PartialState, arch: Arch, reg: RegId) -> Result<Bits, RuntimeError> {
    if arch == Arch::X86_64 && reg == X86_RFLAGS {
        let mut bits = state.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?.low_u64();
        for &(flag, offset) in &X86_FLAGS {
            let value = state.regs.get(&flag).ok_or(RuntimeError::MissingRegister(flag))?.low_u64() & 1;
            bits = bits & !(1 << offset) | value << offset;
        }
        return Ok(Bits::from_u64(Width::B64, bits));
    }
    let value = state.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?;
    arch.validate_reg(reg, value)?;
    Ok(value.clone())
}

fn write_reg(state: &mut PartialState, arch: Arch, reg: RegId, value: Bits) {
    if arch == Arch::X86_64 && reg == X86_RFLAGS {
        for &(flag, offset) in &X86_FLAGS { state.regs.insert(flag, Bits::from_u64(Width::B1, value.low_u64() >> offset)); }
    }
    state.regs.insert(reg, value);
}

struct Observation<'a> {
    contract: &'a ImageContract,
    state: &'a mut PartialState,
    probes: &'a BTreeMap<ProbeId, Probe>,
    events: &'a mut EventQueue,
    requested: Option<ProbeId>,
    hit: Option<ProbeId>,
}

impl Observation<'_> {
    fn emit(&mut self, id: ProbeId, payload: EventPayload) {
        self.events.push(RuntimeEvent { epoch: self.state.epoch, probe_id: id, payload });
    }

    fn mark(&mut self, probe: &Probe) {
        if self.requested == Some(probe.id) || probe.mode == ProbeMode::Break && self.hit.is_none() { self.hit = Some(probe.id); }
    }

    fn capture<T>(&mut self, id: ProbeId, result: Result<T, RuntimeError>) -> Option<T> {
        let failure = match result {
            Ok(value) => return Some(value),
            Err(RuntimeError::MissingRegister(reg) | RuntimeError::RegisterWidth { reg, .. } | RuntimeError::UnknownRegister(reg)) => ProjectionFailure::MissingRegister(reg),
            Err(RuntimeError::MissingMemorySpan(span)) => ProjectionFailure::MissingMemorySpan(span),
            Err(RuntimeError::InvalidAddress(addr) | RuntimeError::InvalidSpan(AddrSpan { start: addr, .. })) => ProjectionFailure::InvalidAddress(addr),
            Err(RuntimeError::FrameTooLarge(_)) => ProjectionFailure::CaptureTooLarge,
            Err(error) => unreachable!("unexpected capture error: {error}"),
        };
        self.emit(id, EventPayload::ProjectionOmitted { coord: self.state.coord, failure });
        None
    }

    fn regs(&mut self, probe: &Probe) -> BTreeMap<RegId, Bits> {
        let mut regs = BTreeMap::new();
        for projection in &probe.projections {
            if let Projection::Regs(ids) = projection {
                for &reg in ids {
                    if let std::collections::btree_map::Entry::Vacant(slot) = regs.entry(reg)
                        && let Some(value) = self.capture(probe.id, read_reg(self.state, self.contract.arch, reg))
                    {
                        slot.insert(value);
                    }
                }
            }
        }
        regs
    }

    fn vptr(&self, probe: &Probe) -> Result<Option<(u64, ObservedVptr, Option<i64>)>, RuntimeError> {
        let Some((reg, offset, vptr_offset)) = probe.projections.iter().find_map(|p| match *p {
            Projection::ReceiverVptr { reg, offset, vptr_offset } => Some((reg, offset, vptr_offset)),
            Projection::Count | Projection::Regs(_) | Projection::TransferTarget | Projection::MemSlice { .. } | Projection::WriteDelta => None,
        }) else { return Ok(None); };
        let receiver = relative(word(reg, &read_reg(self.state, self.contract.arch, reg)?)?, offset)?;
        let cell = relative(receiver, vptr_offset.unwrap_or(0))?;
        let arch = self.contract.arch;
        let endian = if arch == Arch::MipsO32 { Endian::Big } else { Endian::Little };
        let width = Width::new(arch.stored_pointer_bytes() * 8).expect("supported pointer width");
        let value = read_word(&self.state.mem, cell, width, endian)?;
        let value = if arch == Arch::MipsO32 { i64::from(value as i32) as u64 } else { value };
        let placement = &self.contract.placement;
        let vptr = if placement.contains_runtime_addr(value) {
            ObservedVptr::Module(placement.runtime_to_static(value).ok_or(RuntimeError::InvalidAddress(value))?)
        } else { ObservedVptr::External(value) };
        Ok(Some((receiver, vptr, vptr_offset)))
    }

    fn slices(&mut self, probe: &Probe) {
        if self.events.full { return; }
        let mem_spans: Vec<_> = probe.projections.iter().filter_map(|p| match *p {
            Projection::MemSlice { base: reg, offset, len } => Some(MemSpanQuery::RegRelative { reg, offset, len }),
            Projection::Count | Projection::Regs(_) | Projection::TransferTarget | Projection::ReceiverVptr { .. } | Projection::WriteDelta => None,
        }).collect();
        if !mem_spans.is_empty() {
            let value = self.state.select_with(&StateQuery { regs: vec![], mem_spans }, |reg| read_reg(self.state, self.contract.arch, reg));
            if let Some(state) = self.capture(probe.id, value) {
                let id = format!("probe-{}-{}", probe.id.0, state.epoch.0);
                self.emit(probe.id, EventPayload::Snapshot { id, state, note: None });
            }
        }
    }

    fn exec(&mut self, coord: Coord, owner: Coord) {
        for probe in self.probes.values().filter(|p| p.trigger == Trigger::Exec(coord)) {
            if self.events.full { break; }
            let regs = self.regs(probe);
            self.emit(probe.id, EventPayload::Hit { coord, regs });
            if let Some((receiver_addr, vptr, vptr_offset)) = self.capture(probe.id, self.vptr(probe)).flatten() {
                self.emit(probe.id, EventPayload::VptrSample { site: coord, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) });
            }
            self.slices(probe);
            self.mark(probe);
        }
    }

    fn transfer(&mut self, src: Coord, dst: TargetAddr, kind: TransferKind, owner: Coord) {
        for probe in self.probes.values().filter(|p| p.trigger == (Trigger::Transfer { at: src, kind }) || p.trigger == Trigger::CallBoundary(src) && kind != TransferKind::IndirectJump) {
            if self.events.full { break; }
            let vptr = self.capture(probe.id, self.vptr(probe)).flatten();
            let regs = self.regs(probe);
            let call = probe.trigger == Trigger::CallBoundary(src);
            if !call || probe.projections.contains(&Projection::TransferTarget) || regs.is_empty() {
                self.emit(probe.id, EventPayload::Transfer { src, dst, kind, vptr: vptr.map(|(_, vptr, _)| vptr), vptr_offset: vptr.and_then(|(_, _, off)| off), owner: Some(owner) });
            }
            if !regs.is_empty() {
                let payload = if call {
                    EventPayload::CallSample { site: src, callee: dst, regs: regs.into_iter().map(|(reg, value)| (reg, value.low_u64())).collect(), return_reg: None, owner: Some(owner) }
                } else {
                    EventPayload::RegCapture { coord: src, regs }
                };
                self.emit(probe.id, payload);
            }
            if let Some((receiver_addr, vptr, vptr_offset)) = vptr {
                self.emit(probe.id, EventPayload::VptrSample { site: src, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) });
            }
            self.slices(probe);
            self.mark(probe);
        }
    }

    fn access(&mut self, span: AddrSpan, kind: AccessKind, old: Option<&[u8]>, new: Option<&[u8]>) {
        let coord = self.state.coord;
        for probe in self.probes.values().filter(|p| watches(p, span, kind)) {
            if self.events.full { break; }
            let delta = probe.projections.contains(&Projection::WriteDelta);
            self.emit(probe.id, EventPayload::MemAccess { coord, addr: span.start, width: span.len as u32, kind, old_bytes: old.filter(|_| delta).map(<[u8]>::to_vec), new_bytes: new.filter(|_| delta).map(<[u8]>::to_vec) });
            let regs = self.regs(probe);
            if !regs.is_empty() { self.emit(probe.id, EventPayload::RegCapture { coord, regs }); }
            self.slices(probe);
            self.mark(probe);
        }
    }
}

fn watches(probe: &Probe, span: AddrSpan, kind: AccessKind) -> bool {
    matches!(probe.trigger, Trigger::MemAccess { span: watched, access } if access.matches(kind) && watched.overlaps(span))
}

struct Env<'a> {
    observation: Observation<'a>,
    auxiliary_regs: &'a mut BTreeMap<RegId, Bits>,
    failure: Option<RuntimeError>,
    return_slot: Option<(AddrSpan, Endian)>,
    read_return_slot: bool,
    gba_mmio: bool,
}

impl Env<'_> {
    fn operation(&mut self, event: Event<'_>) -> Result<Option<Bits>, RuntimeError> {
        let obs = &mut self.observation;
        match event {
            Event::ReadReg(reg, width) => {
                let bits = match self.auxiliary_regs.get(&reg) {
                    Some(bits) => bits.clone(),
                    None => read_reg(obs.state, obs.contract.arch, reg)?,
                };
                if bits.width() != width { return Err(RuntimeError::RegisterWidth { reg, expected: width, actual: bits.width() }); }
                return Ok(Some(bits));
            }
            Event::WriteReg(reg, bits) => {
                if let Some(slot) = self.auxiliary_regs.get_mut(&reg) {
                    if slot.width() != bits.width() {
                        return Err(RuntimeError::RegisterWidth { reg, expected: slot.width(), actual: bits.width() });
                    }
                    *slot = bits.clone();
                } else {
                    obs.contract.arch.validate_reg(reg, bits)?;
                    write_reg(obs.state, obs.contract.arch, reg, bits.clone());
                }
            }
            Event::ReadMem(addr, access) => {
                let span = access_span(addr, access)?;
                check_gba_mmio(self.gba_mmio, span, obs.state.coord)?;
                let bytes = obs.state.mem.read_cow(addr, span.len).map_err(RuntimeError::MissingMemorySpan)?;
                let value = match access.endian { Endian::Little => Bits::from_le_bytes(access.width, &bytes), Endian::Big => Bits::from_be_bytes(access.width, &bytes) };
                self.read_return_slot |= self.return_slot == Some((span, access.endian)) && access.width.bits().is_multiple_of(8);
                obs.access(span, AccessKind::Read, None, None);
                return Ok(Some(value));
            }
            Event::WriteMem(addr, access, value) => {
                let span = access_span(addr, access)?;
                check_gba_mmio(self.gba_mmio, span, obs.state.coord)?;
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
                obs.access(span, AccessKind::Write, old.as_deref(), Some(bytes));
            }
            Event::Trap(_) | Event::Barrier(BarrierReason::Fence) => {}
            Event::ReadInput(_, _) | Event::DeviceRead(_, _) | Event::DeviceWrite(_, _) | Event::Barrier(BarrierReason::Arch(_)) => return Err(RuntimeError::ExternalBoundary(Boundary::HostOp(obs.state.coord))),
        }
        Ok(None)
    }
}

fn check_gba_mmio(enabled: bool, span: AddrSpan, coord: Coord) -> Result<(), RuntimeError> {
    const IO: AddrSpan = AddrSpan { start: 0x0400_0000, len: 0x0100_0000 };
    if enabled && span.overlaps(IO) { Err(RuntimeError::ExternalBoundary(Boundary::HostOp(coord))) } else { Ok(()) }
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
