//! In-process execution over verified IR and explicitly captured memory.

use std::{collections::{BTreeMap, BTreeSet}, io, time::Instant};

use arch_common::{Exits, InstructionPhases, LiftFacts, Lifted, Transfer, TrapClass};
use ir_core::{ast::{Access, BarrierReason, Binary, Bits, BlockId, Edge, Endian, Function, Op, Operand, RegId, Term, TrapReason, ValueId, Width}, provenance::{Address, Provenance, Site}};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, ObservationState, Step};
use ir_core::observation::{Addressing, IoPolicy, ObservationContract, ReplayLayout};

use arch_common::MachineTarget;
use arch_common::registers::x86::{FLAGS, RFLAGS};
use ir_protocol::{AccessKind, AddrSpan, Boundary, CheckpointBudget, CheckpointId, CheckpointStore, Coord, EventPayload, FaultKind, ImageContract, MAX_QUEUED_EVENT_BYTES, MemSpanQuery, MemoryOp, MutableMachine, ObservableMachine, ObservedVptr, PartialState, Probe, ProbeId, ProbeMode, ProbeSpec, Projection, ProjectionFailure, ReturnGoal, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TargetAddr, TransferKind, Trigger, WriteDelta, state::{read_word, relative, word}};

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
    pub control: UnitControl<'a>,
    pub observation: &'a ObservationContract,
}

#[derive(Clone, Copy)]
pub enum UnitControl<'a> {
    Standalone,
    Lifted { exits: &'a Exits, facts: &'a LiftFacts },
}

impl<'a> IrUnit<'a> {
    pub fn standalone(function: &'a Function, observation: &'a ObservationContract) -> Self {
        Self { function, inputs: &[], outputs: &[], provenance: None, control: UnitControl::Standalone, observation }
    }

    pub fn lifted(lift: &'a Lifted, observation: &'a ObservationContract) -> Self {
        Self {
            function: &lift.function, inputs: &[], outputs: &[], provenance: Some(&lift.provenance),
            control: UnitControl::Lifted { exits: &lift.exits, facts: &lift.facts }, observation,
        }
    }
}

/// Look up execution units in canonical static coordinates. The returned IR
/// remains immutable for the machine's lifetime, including across restores.
pub trait IrProgram<'a> { fn load(&self, at: Coord) -> Option<IrUnit<'a>>; }

impl<'a, F: Fn(Coord) -> Option<IrUnit<'a>>> IrProgram<'a> for F {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self(at) }
}
impl<'a> IrProgram<'a> for (&'a BTreeMap<Coord, Function>, &'a ObservationContract) {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self.0.get(&at).map(|unit| IrUnit::standalone(unit, self.1)) }
}
impl<'a> IrProgram<'a> for (&'a BTreeMap<Coord, Lifted>, &'a ObservationContract) {
    fn load(&self, at: Coord) -> Option<IrUnit<'a>> { self.0.get(&at).map(|unit| IrUnit::lifted(unit, self.1)) }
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

struct StepOutcome {
    step: Result<Step, StopReason>,
    hit: Option<ProbeId>,
}

impl Frame<'_> {
    fn heap_bytes(&self) -> usize {
        // Machine preallocates an SSA table for all bindings. Charge the
        // buckets, wide values, and the largest scratch group (results or edge args).
        let mut binding_count = 0usize;
        let mut wide_values = 0usize;
        let mut group_bytes = |bindings: &[ir_core::ast::Binding]| {
            binding_count = binding_count.saturating_add(bindings.len());
            let wide = bindings.iter().fold(0usize, |bytes, binding| bytes.saturating_add(wide_retained_bytes(binding.width)));
            wide_values = wide_values.saturating_add(wide);
            bindings.len().saturating_mul(size_of::<Bits>()).saturating_add(wide)
        };
        group_bytes(&self.unit.function.params);
        let mut scratch = 0;
        for block in &self.unit.function.blocks {
            scratch = scratch.max(group_bytes(&block.params));
            for inst in &block.insts {
                scratch = scratch.max(group_bytes(&inst.results));
            }
        }
        ssa_table_bytes(binding_count).saturating_add(wide_values).saturating_add(scratch)
            .saturating_add(tree_retained_bytes(self.instruction_sites.len()))
            .saturating_add(tree_retained_bytes(self.slot_values.len()))
    }

    fn starts_instruction(&self, coord: Coord, site: Site) -> bool {
        // A delayed branch's final IR stages are attributed back to the
        // branch after its slot. They do not execute the branch a second time.
        if matches!(self.unit.control, UnitControl::Lifted { facts, .. } if facts.instruction_phases == InstructionPhases::Delayed)
            && coord == self.entry && self.instruction.is_some()
        {
            return false;
        }
        self.instruction != Some(coord) || self.instruction_sites.contains(&site)
    }

    fn step(&mut self, site: Site, mut env: Env<'_>) -> Result<StepOutcome, RuntimeError> {
        let function = self.unit.function;
        let tracking = env.return_slot.is_some();
        let slots = &mut self.slot_values;
        let mut bind = |edge: &Edge| {
            if tracking && !slots.is_empty() && !edge.args.is_empty() {
                bind_slot_args(function, slots, edge);
            }
        };
        if let Site::Term(block) = site {
            match &function.blocks[block.0 as usize].term {
                Term::Jump(edge) | Term::Call { continuation: edge, .. } => bind(edge),
                Term::BranchIf { .. } | Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {}
            }
        }
        let step = if self.unit.observation.addressing() == Addressing::GbaPhysical {
            let mut bus = arch_gba::bus::GbaBus { inner: env };
            let step = self.machine.step_with_branch(&mut bus, |decision| bind(decision.edge));
            env = bus.inner;
            step
        } else {
            self.machine.step_with_branch(&mut env, |decision| bind(decision.edge))
        };
        if step.is_ok() && tracking && let Site::Inst(block, ip) = site {
            let inst = &function.blocks[block.0 as usize].insts[ip];
            track_slot_results(slots, inst, env.read_return_slot, env.observation.contract.target);
        }
        let result = match (step, env.failure) {
            (Ok(step), None) => Ok(step),
            (Err(_), Some(error)) => Err(stop_for(error)?),
            (Err(_), None) => Err(StopReason::Fault(FaultKind::UnmodeledOp)),
            (Ok(_), Some(_)) => unreachable!("host errors stop the interpreter"),
        };
        Ok(StepOutcome { step: result, hit: env.observation.hit })
    }

    fn transfer(&self, block: BlockId) -> (Option<TransferKind>, Option<CallerRef>) {
        match &self.unit.function.blocks[block.0 as usize].term {
            Term::Call { target, .. } => {
                let kind = match target {
                    Operand::Imm(_) => TransferKind::DirectCall,
                    Operand::Value(_) => TransferKind::IndirectCall,
                };
                (Some(kind), Some(CallerRef::Ir))
            }
            Term::IndirectJump { target, .. } => {
                let UnitControl::Lifted { exits, .. } = self.unit.control else {
                    return (Some(TransferKind::IndirectJump), None);
                };
                if exits.is_fallthrough(block) {
                    return (None, None);
                }
                let native = |resume| Some(CallerRef::Native { resume, owner: self.owner });
                match exits.transfer {
                    Transfer::DirectCall(call) if call.block == block =>
                        (Some(TransferKind::DirectCall), native(call.resume)),
                    Transfer::ComputedCall(call) if call.block == block =>
                        (Some(TransferKind::IndirectCall), native(call.resume)),
                    Transfer::Jump if matches!(target, Operand::Value(_)) =>
                        (Some(TransferKind::IndirectJump), None),
                    Transfer::Other | Transfer::Jump | Transfer::DirectCall(_) | Transfer::ComputedCall(_) =>
                        (None, None),
                }
            }
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) =>
                unreachable!("only a call or machine jump transfers between units"),
        }
    }
}

fn bind_slot_args(function: &Function, slots: &mut BTreeSet<ValueId>, edge: &Edge) {
    // Read every argument before rebinding any loop-carried parameters.
    let carries: Vec<_> = edge.args.iter().map(|operand| {
        matches!(operand, Operand::Value(id) if slots.contains(id))
    }).collect();
    for (param, carries) in function.blocks[edge.block.0 as usize].params.iter().zip(carries) {
        if carries {
            slots.insert(param.id);
        } else {
            slots.remove(&param.id);
        }
    }
}

fn track_slot_results(slots: &mut BTreeSet<ValueId>, inst: &ir_core::ast::Inst, loaded: bool, arch: MachineTarget) {
    let from_slot = |op: &Operand| matches!(op, Operand::Value(id) if slots.contains(id));
    let derived = loaded || match (&inst.op, inst.args.as_slice()) {
        (Op::Binary(Binary::And), [operand, Operand::Imm(mask)] | [Operand::Imm(mask), operand])
            if arch.profile().isa() == arch_common::Isa::Gba =>
        {
            matches!(mask.low_u64(), 0xffff_fffe | 0xffff_fffc) && from_slot(operand)
        }
        (Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_), [operand]) => from_slot(operand),
        _ => false,
    };
    for result in &inst.results {
        if derived {
            slots.insert(result.id);
        } else {
            slots.remove(&result.id);
        }
    }
}

#[derive(Clone, Copy)]
enum CallerRef {
    Native { resume: Address, owner: Coord },
    Ir,
}

#[derive(Clone)]
enum Caller<'a> {
    Native { resume: Address, owner: Coord },
    Ir(Box<Frame<'a>>),
}

#[derive(Clone, Copy)]
struct Goal {
    boundary: ReturnGoal,
    target: Address,
    depth: usize,
    stack: Option<(RegId, AddrSpan, Endian)>,
}

#[derive(Clone)]
struct Execution<'a> {
    state: PartialState,
    status: Status<'a>,
    frame: Option<Frame<'a>>,
    pending: Option<(IrUnit<'a>, Coord)>,
    callers: Vec<Caller<'a>>,
    terminal: Option<StopReason>,
    pending_probe: Option<ProbeId>,
    pending_return: Option<(ReturnGoal, TargetAddr)>,
    goal: Option<Goal>,
    returns: Vec<Bits>,
    /// Coalesced runtime byte spans written via `apply`, checked before loading or entering lifted units.
    modified_spans: Vec<AddrSpan>,
}

// Estimates for cloned state, excluding immutable IR and observer configuration.
impl Execution<'_> {
    fn retained_bytes(&self) -> usize {
        let segments = self.state.mem.segments();
        let tree = tree_retained_bytes(segments.len());
        let memory = segments.fold(tree, |size, (_, segment)| size.saturating_add(segment.bytes.len()));
        let mut bytes = size_of::<Self>()
            .saturating_add(memory)
            .saturating_add(regs_retained_bytes(&self.state.regs))
            .saturating_add(tree_retained_bytes(self.status.values.invalid_slots().len()))
            .saturating_add(self.state.chase_ends.len().saturating_mul(size_of::<ir_protocol::ChaseEnd>()))
            .saturating_add(self.callers.len().saturating_mul(size_of::<Caller<'_>>()))
            .saturating_add(self.frame.as_ref().map_or(0, Frame::heap_bytes));
        for caller in &self.callers {
            if let Caller::Ir(frame) = caller {
                bytes = bytes.saturating_add(size_of::<Frame<'_>>()).saturating_add(frame.heap_bytes());
            }
        }
        for value in &self.returns {
            bytes = bytes.saturating_add(size_of::<Bits>() + wide_retained_bytes(value.width()));
        }
        bytes = bytes.saturating_add(self.modified_spans.len().saturating_mul(size_of::<AddrSpan>()));
        bytes
    }
}

fn record_modified_span(spans: &mut Vec<AddrSpan>, added: AddrSpan) {
    if added.len == 0 {
        return;
    }
    let mut start = u128::from(added.start);
    let mut end = start + u128::from(added.len);
    spans.retain(|existing| {
        let es = u128::from(existing.start);
        let ee = es + u128::from(existing.len);
        if ee < start || end < es {
            true
        } else {
            start = start.min(es);
            end = end.max(ee);
            false
        }
    });
    let merged = AddrSpan { start: start as u64, len: (end - start) as u64 };
    let pos = spans.partition_point(|s| s.start < merged.start);
    spans.insert(pos, merged);
}

fn unit_overlaps_spans(unit: IrUnit<'_>, spans: &[AddrSpan]) -> Result<Option<AddrSpan>, RuntimeError> {
    if spans.is_empty() {
        return Ok(None);
    }
    if let Some(prov) = unit.provenance {
        for bundle in prov.values() {
            for inst in bundle.iter() {
                let code_span = AddrSpan::new(inst.address.pc, inst.bytes.len().max(1) as u64)?;
                if spans.iter().any(|s| code_span.overlaps(*s)) {
                    return Ok(Some(code_span));
                }
            }
        }
    }
    Ok(None)
}

fn ssa_table_bytes(bindings: usize) -> usize {
    if bindings == 0 { return 0; }
    // std HashMap allocates power-of-two bucket counts at a 7/8 load limit.
    // Charge a control byte per bucket and one aligned trailing group (up to 16 bytes).
    const CONTROL_GROUP: usize = 16;
    let Some(buckets) = bindings.saturating_add(bindings.div_ceil(7)).checked_next_power_of_two() else {
        return usize::MAX;
    };
    let buckets = buckets.max(4);
    let data = buckets.saturating_mul(size_of::<(ValueId, Bits)>());
    data.div_ceil(CONTROL_GROUP).saturating_mul(CONTROL_GROUP).saturating_add(buckets).saturating_add(CONTROL_GROUP)
}

fn tree_retained_bytes(rows: usize) -> usize {
    // Allow for sparse nodes, including the root and their inlined rows.
    if rows == 0 { 0 } else { rows.saturating_mul(128).saturating_add(512) }
}

fn regs_retained_bytes(regs: &BTreeMap<RegId, Bits>) -> usize {
    regs.values().fold(tree_retained_bytes(regs.len()), |size, value| size.saturating_add(wide_retained_bytes(value.width())))
}

fn wide_retained_bytes(width: Width) -> usize {
    let bits = width.bits();
    if bits > 64 { usize::from(bits.div_ceil(64)) * size_of::<u64>() } else { 0 }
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
            // Roll back only this occurrence. Older epochs remain drainable.
            while self.events.last().is_some_and(|last| last.epoch == event.epoch) {
                self.bytes -= self.events.pop().expect("same occurrence").retained_bytes();
            }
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

const DEFAULT_CHECKPOINT_BUDGET: CheckpointBudget = CheckpointBudget { max_checkpoints: 64, max_total_bytes: 256 * 1024 * 1024 };

/// Note: `IrProgram` units are immutable for the machine's lifetime. `apply`
/// rejects writes overlapping any active, caller, or pending frame's instruction
/// provenance spans, but cannot inspect unexecuted cached units inside `P`.
pub struct IrEvalMachine<'a, P> {
    contract: ImageContract,
    program: P,
    state: Execution<'a>,
    probes: BTreeMap<ProbeId, Probe>,
    events: EventQueue,
    checkpoints: CheckpointStore<Execution<'a>>,
    next_probe: u64,
    fuel: u64,
    deadline: Option<Instant>,
    validated: BTreeMap<(usize, usize), Executable<'a>>,
}

/// Modeled x86-64 status/direction flags (`CF|PF|AF|ZF|SF|DF|OF`).
const MODELED_X86_RFLAGS_MASK: u64 = 0x0cd5;
/// Supported CPL3 non-modeled x86-64 RFLAGS bits (`bit 1 = 1, IF = 1`).
/// Unmodeled user-writable or system bits (e.g., `TF`, `NT`, `AC`, `ID`, or `IF = 0`)
/// are rejected at replay initialization and mutation boundaries so lifted `PUSHFQ`/`POPFQ`
/// never silently drop or retain stale aggregate RFLAGS bits.
const SUPPORTED_X86_RFLAGS_FIXED: u64 = 0x0202;

fn validate_x86_rflags_profile(arch: MachineTarget, regs: &BTreeMap<RegId, Bits>) -> Result<(), RuntimeError> {
    if arch.profile().isa() == arch_common::Isa::X86_64
        && let Some(flags) = regs.get(&RFLAGS)
        && (flags.low_u64() & !MODELED_X86_RFLAGS_MASK) != SUPPORTED_X86_RFLAGS_FIXED
    {
        return Err(RuntimeError::Protocol(ir_protocol::ProtocolError::InvalidValue));
    }
    Ok(())
}

impl<'a, P: IrProgram<'a>> IrEvalMachine<'a, P> {
    pub fn new(contract: ImageContract, program: P, mut initial: PartialState) -> Result<Self, RuntimeError> {
        contract.placement.validate()?;
        let arch = contract.target;
        let entry = initial.module_coord()?;
        ir_protocol::contract::validate_regs(arch, &initial.regs)?;
        validate_x86_rflags_profile(arch, &initial.regs)?;
        ir_protocol::contract::validate_position(arch, entry, &initial.regs, Some(&contract.placement))?;
        if arch.profile().isa() == arch_common::Isa::X86_64 && let Some(flags) = initial.regs.get(&RFLAGS) {
            let flags = flags.low_u64();
            for &(reg, offset) in &FLAGS {
                initial.regs.entry(reg).or_insert_with(|| Bits::from_u64(Width::B1, flags >> offset));
            }
        }
        let pc = arch.bank().pc;
        let addr = contract.placement.static_to_runtime(entry.addr).ok_or(RuntimeError::InvalidAddress(entry.addr))?;
        if arch.profile().isa() == arch_common::Isa::Gba && addr > u64::from(u32::MAX) { return Err(RuntimeError::InvalidAddress(addr)); }
        initial.regs.entry(pc).or_insert_with(|| Bits::from_u64(arch.profile().register_pointer_width(), addr));
        if arch.profile().isa() == arch_common::Isa::Gba {
            initial.regs.entry(arch_common::registers::gba::T).or_insert_with(|| Bits::from_u64(Width::B1, entry.context.into()));
        }
        Ok(Self { contract, program, state: Execution { state: initial, status: Status::default(), frame: None, pending: None, callers: vec![], terminal: None, pending_probe: None, pending_return: None, goal: None, returns: vec![], modified_spans: vec![] }, probes: BTreeMap::new(), events: EventQueue::default(), checkpoints: CheckpointStore::new(DEFAULT_CHECKPOINT_BUDGET), next_probe: 1, fuel: 1_000_000, deadline: None, validated: BTreeMap::new() })
    }

    /// Set admission limits for new checkpoints without invalidating existing IDs.
    pub fn with_checkpoint_budget(mut self, budget: CheckpointBudget) -> Self {
        self.checkpoints.set_budget(budget);
        self
    }

    /// Bound non-step-limited runs so a cyclic program cannot hang its caller.
    pub fn with_fuel(mut self, fuel: u64) -> Self { self.fuel = fuel; self }

    /// Share a caller's wall-clock deadline with native observation.
    pub fn with_deadline(mut self, deadline: Instant) -> Self { self.deadline = Some(deadline); self }

    pub fn observations(&self) -> &ObservationState { &self.state.status.values }

    /// Values of the most recently completed abstract IR return.
    pub fn return_values(&self) -> &[Bits] { &self.state.returns }

    fn environment(&mut self, until: RunUntil, io: IoPolicy) -> Env<'_> {
        let observation = Observation {
            contract: &self.contract,
            state: &mut self.state.state,
            layout: self.state.status.layout,
            validity: &mut self.state.status.values,
            probes: &self.probes,
            events: &mut self.events,
            requested: if let RunUntil::Trigger(id) = until { Some(id) } else { None },
            hit: None,
        };
        Env {
            observation,
            failure: None,
            return_slot: self.state.goal.and_then(|goal| goal.stack.map(|(_, span, endian)| (span, endian))),
            read_return_slot: false,
            io,
        }
    }

    fn frame(&mut self, entry: Coord, owner: Coord, unit: IrUnit<'a>) -> Result<Frame<'a>, RuntimeError> {
        if let Some(code_span) = unit_overlaps_spans(unit, &self.state.modified_spans)? {
            return Err(RuntimeError::ReadOnlyMemory(code_span));
        }
        let invalid = |e| RuntimeError::InvalidProgram(entry, e);
        let bank = self.contract.target.bank();
        let physical = |reg, width| bank.register(reg).is_some_and(|desc| desc.width == width);
        if unit.inputs.len() != unit.function.params.len()
            || unit.inputs.iter().zip(&unit.function.params).any(|(&reg, param)| !physical(reg, param.width))
        {
            return Err(invalid("invalid architectural input bindings".into()));
        }
        if !unit.outputs.is_empty() && (unit.outputs.len() != unit.function.returns.len()
            || unit.outputs.iter().zip(&unit.function.returns).any(|(&reg, &width)| !physical(reg, width))) {
            return Err(invalid("invalid architectural return bindings".into()));
        }
        if unit.observation.reads() == ir_core::observation::ReadPolicy::Total {
            return Err(invalid("total-read observation contract cannot execute on a partial/fallible host".into()));
        }
        let layout = unit.observation.layout();
        if self.state.status.layout.is_some_and(|prior| Some(prior) != layout) {
            return Err(invalid("incompatible replay layouts across execution units".into()));
        }
        let exec = match self.validated.entry((std::ptr::from_ref(unit.function).addr(), std::ptr::from_ref(unit.observation).addr())) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                if layout.is_some_and(|l| l.status().iter().any(|b| !physical(b.carrier(), Width::B1))) {
                    return Err(invalid("invalid status carrier".into()));
                }
                for inst in unit.function.blocks.iter().flat_map(|b| &b.insts) {
                    if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op
                        && !physical(reg, width)
                    {
                        return Err(invalid(format!("invalid physical register {reg:?} at width {width}")));
                    }
                }
                slot.insert(Executable::bind(unit.function, layout).map_err(invalid)?)
            }
        };
        self.state.status.layout = layout;
        let args: Vec<_> = unit.inputs.iter().map(|&reg| self.state.status.read(&self.state.state, self.contract.target, reg)).collect::<Result<_, _>>()?;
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

    fn destination(&self, address: Address) -> Result<(TargetAddr, Option<IrUnit<'a>>), RuntimeError> {
        self.contract.target.pc(address.context, address.pc).map_err(|_| RuntimeError::InvalidAddress(address.pc))?;
        let placement = &self.contract.placement;
        let addr = placement.runtime_to_static(address.pc).map(|addr| Coord { context: address.context.0, addr });
        let unit = addr.and_then(|at| self.load(at));
        let target = placement.target(address);
        Ok(if unit.is_some() && let Some(at) = addr { (TargetAddr::Module(at), unit) } else { (target, unit) })
    }

    fn load(&self, at: Coord) -> Option<IrUnit<'a>> {
        let placement = &self.contract.placement;
        let runtime = placement.static_to_runtime(at.addr)?;
        if !placement.mapping_spans.is_empty() && !placement.contains_runtime_addr(runtime) { return None; }
        self.program.load(at)
    }

    fn goal(&self, boundary: ReturnGoal) -> Result<Goal, RuntimeError> {
        let state = &self.state.state;
        let (target, stack) = ir_protocol::machine::resolve_return(&self.contract, boundary, state.module_coord()?, &state.mem, |reg| {
            word(reg, &self.state.status.read(state, self.contract.target, reg)?)
        })?;
        Ok(Goal { boundary, target, stack, depth: self.state.callers.len() })
    }

    fn goal_matches(&self, target: Address, operand: &Operand, frame: &Frame<'_>, explicit: bool) -> bool {
        self.state.goal.is_some_and(|goal| {
            self.state.callers.len() == goal.depth && goal.target == target
                && (goal.stack.is_some() || matches!(goal.boundary, ReturnGoal::Address(_)) || explicit)
                && goal.stack.is_none_or(|(sp, slot, _)| {
                    matches!(operand, Operand::Value(id) if frame.slot_values.contains(id))
                        && self.state.status.read(&self.state.state, self.contract.target, sp)
                            .is_ok_and(|value| value.low_u64() >= slot.start + slot.len)
                })
        })
    }

    fn set_destination(&mut self, addr: Address, target: TargetAddr) {
        let arch = self.contract.target;
        self.state.state.regs.insert(arch.bank().pc, Bits::from_u64(arch.profile().register_pointer_width(), addr.pc));
        if arch.profile().isa() == arch_common::Isa::Gba {
            self.state.state.regs.insert(arch_common::registers::gba::T, Bits::from_u64(Width::B1, addr.context.0.into()));
        }
        self.state.state.location = target;
    }

    fn abstract_return(&mut self, values: Vec<Bits>, outputs: &[RegId]) -> Option<StopReason> {
        let goal = self.state.goal.filter(|g| g.depth == self.state.callers.len());
        // A bare SSA return carries results, not an architectural transfer.
        if goal.is_some_and(|goal| !matches!(goal.boundary, ReturnGoal::Address(_))) {
            return Some(StopReason::Fault(FaultKind::ReturnAddressMismatch));
        }
        for (&reg, value) in outputs.iter().zip(&values) {
            write_reg(&mut self.state.state, self.contract.target, reg, value.clone());
        }
        self.state.returns = values;
        match self.state.callers.pop() {
            Some(Caller::Ir(caller)) => {
                let at = caller.machine.site().map_or(caller.entry, |site| self.source(&caller, site));
                let mut resume = Address::from(at);
                resume.pc = self.contract.placement.static_to_runtime(at.addr).expect("loaded continuation");
                if self.contract.target.pc(resume.context, resume.pc).is_err() {
                    return Some(StopReason::Fault(FaultKind::InvalidAddress));
                }
                self.set_destination(resume, at.into());
                self.state.frame = Some(*caller);
            }
            Some(Caller::Native { resume, owner }) => {
                let Ok((target, unit)) = self.destination(resume) else {
                    return Some(StopReason::Fault(FaultKind::InvalidAddress));
                };
                self.set_destination(resume, target);
                self.state.pending = unit.map(|unit| (unit, owner));
                if unit.is_none() { return Some(StopReason::ExternalBoundary(Boundary::UnmappedCode(target))); }
            }
            None => {}
        }
        if let Some(Goal { boundary: ReturnGoal::Address(at), target, .. }) = goal {
            self.set_destination(target, at.into());
            return Some(StopReason::Returned(at.into()));
        }
        None
    }

    fn stop(&mut self, reason: StopReason, steps: u64, return_goal: Option<ReturnGoal>) -> Result<StopReport, RuntimeError> {
        let location = self.state.state.location;
        let epoch = self.state.state.epoch.advance()?;
        let probe_id = if let StopReason::ProbeHit(id) = reason { id } else { ProbeId(0) };
        self.events.push(RuntimeEvent { epoch, probe_id, payload: EventPayload::Stop { location, reason } });
        if let Err(error) = self.events.ready() {
            if let StopReason::ProbeHit(id) = reason { self.state.pending_probe = Some(id); }
            if let (StopReason::Returned(target), Some(goal)) = (reason, return_goal) {
                self.state.pending_return = Some((goal, target));
            }
            return Err(error);
        }
        Ok(StopReport { epoch, location, reason, steps, events_truncated: false })
    }

    fn take_frame(&mut self) -> Result<Frame<'a>, RuntimeError> {
        let at = self.state.state.module_coord()?;
        if let Some(frame) = self.state.frame.take() {
            return Ok(frame);
        }
        let (unit, owner) = self.state.pending.take()
            .or_else(|| self.load(at).map(|unit| (unit, at)))
            .ok_or(RuntimeError::ExternalBoundary(Boundary::UnmappedCode(at.into())))?;
        self.frame(at, owner, unit)
    }

    fn begin_instruction(&mut self, frame: &mut Frame<'_>, site: Site, coord: Coord, until: RunUntil)
        -> Result<Option<StopReason>, RuntimeError>
    {
        let bundle = frame.unit.provenance.and_then(|map| map.get(&site));
        if let Some(bundle) = bundle {
            for inst in bundle.iter() {
                let span = AddrSpan::new(inst.address.pc, inst.bytes.len() as u64)?;
                if let Some(missing) = self.contract.placement.missing_mapping(span) {
                    let reason = StopReason::MissingMemorySpan(missing);
                    self.state.terminal = Some(reason);
                    return Ok(Some(reason));
                }
            }
        }
        if frame.starts_instruction(coord, site) {
            self.state.state.location = coord.into();
            self.state.state.epoch.advance()?;
            let mut obs = self.environment(until, frame.unit.observation.io()).observation;
            obs.exec(coord, frame.owner);
            obs.events.ready()?;
            // Only commit the instruction start after the entire occurrence
            // was queued. Resuming a break must not fire the same probe twice.
            frame.instruction = Some(coord);
            frame.instruction_sites.clear();
            if let Some(id) = obs.hit {
                return Ok(Some(StopReason::ProbeHit(id)));
            }
        }
        frame.instruction = Some(coord);
        if matches!(frame.unit.control, UnitControl::Standalone) && bundle.is_some() {
            frame.instruction_sites.insert(site);
        }
        self.state.state.location = coord.into();
        self.state.state.epoch.advance()?;
        Ok(None)
    }

    fn follow_transfer(&mut self, frame: Frame<'a>, site: Site, coord: Coord, address: Address, until: RunUntil)
        -> (Option<ProbeId>, Option<TargetAddr>)
    {
        let Site::Term(block) = site else { unreachable!("only terminators transfer") };
        let destination = self.destination(address);
        // Keep the raw attempted transfer observable, but never execute it or
        // commit it as the machine's next position on a coordinate fault.
        let dst = destination.as_ref().map_or_else(|_| self.contract.placement.target(address), |d| d.0);
        let (kind, caller) = frame.transfer(block);
        let hit = kind.and_then(|kind| {
            let mut obs = self.environment(until, frame.unit.observation.io()).observation;
            obs.transfer(coord, dst, kind, frame.owner);
            obs.hit
        });
        let Ok((_, unit)) = destination else {
            self.state.terminal = Some(StopReason::Fault(FaultKind::InvalidAddress));
            return (hit, None);
        };
        let explicit = !matches!(frame.unit.control, UnitControl::Lifted { exits, .. } if exits.is_fallthrough(block));
        let term = &frame.unit.function.blocks[block.0 as usize].term;
        let matched = caller.is_none() && matches!(term, Term::IndirectJump { target, .. }
            if self.goal_matches(address, target, &frame, explicit));
        let mut owner = frame.owner;
        if let Some(caller) = caller {
            let entry = match caller {
                CallerRef::Ir => Caller::Ir(Box::new(frame)),
                CallerRef::Native { resume, owner } => Caller::Native { resume, owner },
            };
            self.state.callers.push(entry);
            if let TargetAddr::Module(at) = dst {
                owner = at;
            }
        } else if explicit && let Some(&Caller::Native { resume, owner: saved }) = self.state.callers.last()
            && resume == address
        {
            self.state.callers.pop();
            owner = saved;
        }
        let reported = if matched && let Some(Goal { boundary: ReturnGoal::Address(at), .. }) = self.state.goal {
            TargetAddr::Module(at)
        } else {
            dst
        };
        self.set_destination(address, reported);
        self.state.pending = unit.map(|unit| (unit, owner));
        if unit.is_none() {
            // An intact return token is not proof of a call.
            let boundary = if caller.is_some() {
                Boundary::ExternalCall(dst)
            } else if matched || !explicit {
                Boundary::UnmappedCode(reported)
            } else {
                Boundary::ExternalJump(dst)
            };
            self.state.terminal = Some(StopReason::ExternalBoundary(boundary));
        }
        (hit, matched.then_some(reported))
    }

    fn finish_step(&mut self, frame: Frame<'a>, site: Site, coord: Coord, until: RunUntil,
        outcome: StepOutcome) -> Option<(StopReason, Option<ReturnGoal>)>
    {
        let StepOutcome { step, mut hit } = outcome;
        let mut returned = None;
        match step {
            Err(reason) => self.state.terminal = Some(reason),
            Ok(Step::Advanced(_)) => {
                if let Some(next) = frame.machine.site() {
                    self.state.state.location = self.source(&frame, next).into();
                }
                self.state.frame = Some(frame);
            }
            Ok(Step::Exit(Exit::Trap(reason))) => {
                let class = match frame.unit.control {
                    UnitControl::Standalone => None,
                    UnitControl::Lifted { facts, .. } => facts.traps.get(&site),
                };
                let fault = match reason {
                    TrapReason::Unimplemented | TrapReason::Arch(_) if class == Some(&TrapClass::Syscall) => FaultKind::Syscall,
                    TrapReason::Unimplemented => FaultKind::UnmodeledOp,
                    TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::FpControlState
                        | TrapReason::Arch(_) => FaultKind::Trap(reason),
                };
                self.state.terminal = Some(StopReason::Fault(fault));
            }
            Ok(Step::Exit(Exit::Return(values))) => {
                let root = self.state.callers.is_empty();
                match self.abstract_return(values, frame.unit.outputs) {
                    Some(StopReason::Returned(target)) => returned = Some(target),
                    Some(reason) => self.state.terminal = Some(reason),
                    None if root => self.state.terminal = Some(StopReason::Exited(0)),
                    None => {}
                }
            }
            Ok(Step::Exit(Exit::Call(address) | Exit::IndirectJump(address))) => {
                let (transfer_hit, target) = self.follow_transfer(frame, site, coord, address, until);
                hit = hit.or(transfer_hit);
                returned = target;
            }
        }
        let returned_goal = returned.and_then(|_| self.state.goal.map(|g| g.boundary));
        if returned.is_some() {
            self.state.goal = None;
        }
        // A probe, return and terminal boundary can coincide, in that order.
        if let Some(id) = hit {
            self.state.pending_return = returned_goal.zip(returned);
            return Some((StopReason::ProbeHit(id), None));
        }
        returned.map(|t| (StopReason::Returned(t), returned_goal)).or_else(|| self.state.terminal.map(|r| (r, None)))
    }

    fn run_steps(&mut self, until: RunUntil, fuel: u64) -> Result<StopReport, RuntimeError> {
        for steps in 0..fuel {
            if self.deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                return Err(RuntimeError::Io(io::Error::new(io::ErrorKind::TimedOut, "runtime replay deadline elapsed")));
            }
            let mut frame = match self.take_frame() {
                Ok(frame) => frame,
                Err(error @ (RuntimeError::MissingRegister(_) | RuntimeError::RegisterWidth { .. }
                    | RuntimeError::ExternalBoundary(_))) =>
                {
                    let reason = stop_for(error)?;
                    self.state.terminal = Some(reason);
                    return self.stop(reason, steps, None);
                }
                Err(error) => return Err(error),
            };
            let site = frame.machine.site().expect("running frame");
            let coord = self.source(&frame, site);
            match self.begin_instruction(&mut frame, site, coord, until) {
                Ok(None) => {}
                Ok(Some(reason)) => {
                    if self.state.terminal.is_none() {
                        self.state.frame = Some(frame);
                    }
                    return self.stop(reason, steps, None);
                }
                Err(error) => {
                    self.state.frame = Some(frame);
                    return Err(error);
                }
            }
            let outcome = frame.step(site, self.environment(until, frame.unit.observation.io()))?;
            if let Some((reason, return_goal)) = self.finish_step(frame, site, coord, until, outcome) {
                return self.stop(reason, steps + 1, return_goal);
            }
            self.events.ready()?;
        }
        self.stop(StopReason::StepLimit, fuel, None)
    }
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
            | RuntimeError::EventQueueFull | RuntimeError::DrainPageLimit
            | RuntimeError::CheckpointBudgetExceeded { .. } | RuntimeError::NonMonotonicEventEpoch { .. }
            | RuntimeError::UnsupportedInputPort(_)) => return Err(error),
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
            let arch = self.contract.target;
            let state = &self.state.state;
            if reg == arch.bank().pc || arch.profile().isa() == arch_common::Isa::Gba && reg == arch_common::registers::gba::T {
                // Capture coordinates describe the stopped instruction, not a
                // PC already written by one of its in-flight micro-operations.
                let TargetAddr::Module(coord) = state.location else { return self.state.status.read(state, arch, reg); };
                let value = if reg == arch.bank().pc {
                    self.contract.placement.static_to_runtime(coord.addr).ok_or(RuntimeError::InvalidAddress(coord.addr))?
                } else { u64::from(coord.context) };
                return Ok(Bits::from_u64(arch.bank().width(reg).expect("architectural position register"), value));
            }
            self.state.status.read(state, arch, reg)
        })
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate_for_arch(self.contract.target)?;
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
        let mut pending_return_goal = None;
        let pending = self.state.pending_probe.take().map(StopReason::ProbeHit).or_else(|| {
            let saved = self.state.pending_return.take()?;
            if matches!(until, RunUntil::Return(boundary) if boundary == saved.0) {
                pending_return_goal = Some(saved.0);
                Some(StopReason::Returned(saved.1))
            } else {
                None
            }
        });
        if let Some(reason) = pending.or(self.state.terminal) { return self.stop(reason, 0, pending_return_goal); }
        if let RunUntil::Return(boundary) = until {
            if !self.state.goal.is_some_and(|g| g.boundary == boundary) {
                if let Some(frame) = &mut self.state.frame { frame.slot_values.clear(); }
                match self.goal(boundary) {
                    Ok(goal) => self.state.goal = Some(goal),
                    Err(error) => return self.stop(stop_for(error)?, 0, None),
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
        if let Some((&port, _)) = delta.inputs.iter().next() {
            return Err(RuntimeError::UnsupportedInputPort(port));
        }
        let arch = self.contract.target;
        ir_protocol::contract::validate_regs(arch, &delta.regs)?;
        validate_x86_rflags_profile(arch, &delta.regs)?;
        let state = &self.state.state;
        // Reject live memory writes that overlap any active lifted instruction or
        // redirected destination's provenance range so `IrEvalMachine` never executes stale IR.
        let mut new_spans = Vec::new();
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            new_spans.push(AddrSpan::new(*addr, bytes.len() as u64)?);
        }
        if !new_spans.is_empty() {
            let caller_units = self.state.callers.iter().filter_map(|caller| match caller {
                Caller::Ir(frame) => Some(frame.unit),
                Caller::Native { .. } => None,
            });
            let active_units = self.state.frame.iter().map(|f| f.unit)
                .chain(caller_units)
                .chain(self.state.pending.iter().map(|(u, _)| *u));
            for unit in active_units {
                if let Some(code_span) = unit_overlaps_spans(unit, &new_spans)? {
                    return Err(RuntimeError::ReadOnlyMemory(code_span));
                }
            }
        }
        let pc = arch.bank().pc;
        let gba = arch.profile().isa() == arch_common::Isa::Gba;
        let mode = arch_common::registers::gba::T;
        let redirect = if delta.regs.contains_key(&pc) || (gba && delta.regs.contains_key(&mode)) {
            let proposed = |r| delta.regs.get(&r).unwrap_or_else(|| &state.regs[&r]).low_u64();
            let context = if gba { proposed(mode) as u32 } else {
                match state.location { TargetAddr::Module(at) => at.context, TargetAddr::External { context, .. } => context }
            };
            let address = Address { context: ir_core::ast::ContextId(context), pc: proposed(pc) };
            Some((address, self.destination(address)?))
        } else { None };
        if let Some((_, (_, Some(unit)))) = redirect {
            let overlap = match unit_overlaps_spans(unit, &self.state.modified_spans)? {
                Some(span) => Some(span),
                None => unit_overlaps_spans(unit, &new_spans)?,
            };
            if let Some(code_span) = overlap {
                return Err(RuntimeError::ReadOnlyMemory(code_span));
            }
        }
        let state = &mut self.state.state;
        let mut epoch = state.epoch;
        epoch.advance()?;
        state.mem.write_batch(&delta.mem)?;
        state.epoch = epoch;
        for span in new_spans {
            record_modified_span(&mut self.state.modified_spans, span);
        }
        for (&reg, value) in &delta.regs { write_reg(state, arch, reg, value.clone()); }
        if let Some((address, (target, unit))) = redirect {
            self.set_destination(address, target);
            self.state.frame = None;
            self.state.callers.clear();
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
        self.checkpoints.insert_with(self.state.retained_bytes(), || self.state.clone())
    }

    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        let saved = self.checkpoints.get(id)?;
        let epoch = self.state.state.epoch.advance()?;
        self.state.clone_from(saved);
        self.state.state.epoch = epoch;
        Ok(())
    }

    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.checkpoints.remove(id).map(|_| ())
    }
}

#[derive(Clone, Default)]
struct Status<'a> {
    layout: Option<&'a ReplayLayout>,
    values: ObservationState,
}

impl Status<'_> {
    fn read(&self, state: &PartialState, arch: MachineTarget, reg: RegId) -> Result<Bits, RuntimeError> {
        read_reg(state, arch, reg, self.layout, &self.values)
    }
}

fn read_reg(state: &PartialState, arch: MachineTarget, reg: RegId, layout: Option<&ReplayLayout>, validity: &ObservationState) -> Result<Bits, RuntimeError> {
    if let Some(layout) = layout {
        let invalid = |carrier| layout.slot(carrier).is_some_and(|slot| !validity.valid(slot));
        if invalid(reg) || (reg == RFLAGS && arch.profile().isa() == arch_common::Isa::X86_64
            && FLAGS.iter().any(|&(flag, _)| invalid(flag))) {
            return Err(RuntimeError::MissingRegister(reg));
        }
    }
    if arch.profile().isa() == arch_common::Isa::X86_64 && reg == RFLAGS {
        let mut bits = state.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?.low_u64();
        for &(flag, offset) in &FLAGS {
            let value = state.regs.get(&flag).ok_or(RuntimeError::MissingRegister(flag))?.low_u64() & 1;
            bits = bits & !(1 << offset) | value << offset;
        }
        return Ok(Bits::from_u64(Width::B64, bits));
    }
    let value = state.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?;
    ir_protocol::contract::validate_reg(arch, reg, value)?;
    Ok(value.clone())
}

fn write_reg(state: &mut PartialState, arch: MachineTarget, reg: RegId, value: Bits) {
    if arch.profile().isa() == arch_common::Isa::X86_64 && reg == RFLAGS {
        for &(flag, offset) in &FLAGS { state.regs.insert(flag, Bits::from_u64(Width::B1, value.low_u64() >> offset)); }
    }
    state.regs.insert(reg, value);
}

struct Observation<'a> {
    contract: &'a ImageContract,
    state: &'a mut PartialState,
    layout: Option<&'a ReplayLayout>,
    validity: &'a mut ObservationState,
    probes: &'a BTreeMap<ProbeId, Probe>,
    events: &'a mut EventQueue,
    requested: Option<ProbeId>,
    hit: Option<ProbeId>,
}

impl Observation<'_> {
    fn read(&self, reg: RegId) -> Result<Bits, RuntimeError> {
        read_reg(self.state, self.contract.target, reg, self.layout, self.validity)
    }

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
        self.emit(id, EventPayload::ProjectionOmitted { location: self.state.location, failure });
        None
    }

    fn regs(&mut self, probe: &Probe) -> BTreeMap<RegId, Bits> {
        let mut regs = BTreeMap::new();
        for projection in &probe.projections {
            if let Projection::Regs(ids) = projection {
                for &reg in ids {
                    if let std::collections::btree_map::Entry::Vacant(slot) = regs.entry(reg)
                        && let Some(value) = self.capture(probe.id, self.read(reg))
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
        let receiver = relative(word(reg, &self.read(reg)?)?, offset)?;
        let cell = relative(receiver, vptr_offset.unwrap_or(0))?;
        let arch = self.contract.target;
        let endian = arch.profile().endian();
        let width = Width::new(arch.profile().stored_pointer_bytes() * 8).expect("supported pointer width");
        let value = read_word(&self.state.mem, cell, width, endian)?;
        let value = if arch.profile().isa() == arch_common::Isa::MipsO32 { i64::from(value as i32) as u64 } else { value };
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
            let value = self.state.select_with(&StateQuery { regs: vec![], mem_spans }, |reg| self.read(reg));
            if let Some(mut state) = self.capture(probe.id, value) {
                // Probe slices carry no StateQuery; avoid pinning an implicit PC root
                // against an in-flight PC write when serialized over IRPB.
                state.regs.clear();
                let id = format!("probe-{}-{}", probe.id.0, state.epoch.0);
                self.emit(probe.id, EventPayload::Snapshot { id, state, note: None });
            }
        }
    }

    fn exec(&mut self, coord: Coord, owner: Coord) {
        for probe in self.probes.values().filter(|p| p.trigger == Trigger::Exec(coord)) {
            self.mark(probe);
            if self.events.full {
                continue;
            }
            let regs = self.regs(probe);
            self.emit(probe.id, EventPayload::Hit { coord, regs });
            if let Some((receiver_addr, vptr, vptr_offset)) = self.capture(probe.id, self.vptr(probe)).flatten() {
                self.emit(probe.id, EventPayload::VptrSample { site: coord, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) });
            }
            self.slices(probe);
        }
    }

    fn transfer(&mut self, src: Coord, dst: TargetAddr, kind: TransferKind, owner: Coord) {
        for probe in self.probes.values().filter(|p| p.trigger == (Trigger::Transfer { at: src, kind }) || p.trigger == Trigger::CallBoundary(src) && kind != TransferKind::IndirectJump) {
            // A committed transfer cannot be replayed after draining the queue.
            self.mark(probe);
            if self.events.full {
                continue;
            }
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
                    EventPayload::RegCapture { location: src.into(), regs }
                };
                self.emit(probe.id, payload);
            }
            if let Some((receiver_addr, vptr, vptr_offset)) = vptr {
                self.emit(probe.id, EventPayload::VptrSample { site: src, receiver_addr, vptr, vptr_offset, vptr_at_load: false, owner: Some(owner) });
            }
            self.slices(probe);
        }
    }

    fn access(&mut self, span: AddrSpan, kind: MemoryOp, change: Option<(&[u8], &[u8])>) {
        let coord = self.state.module_coord().expect("executing a unit");
        for probe in self.probes.values().filter(|p| watches(p, span, kind)) {
            self.mark(probe);
            if self.events.full {
                continue;
            }
            let delta = change.filter(|_| probe.projections.contains(&Projection::WriteDelta))
                .map(|(old, new)| WriteDelta { old_bytes: old.to_vec(), new_bytes: new.to_vec() });
            self.emit(probe.id, EventPayload::MemAccess { coord, addr: span.start, width: span.len as u32, kind, delta });
            let regs = self.regs(probe);
            if !regs.is_empty() { self.emit(probe.id, EventPayload::RegCapture { location: coord.into(), regs }); }
            self.slices(probe);
        }
    }
}

fn watches(probe: &Probe, span: AddrSpan, kind: MemoryOp) -> bool {
    let kind = match kind { MemoryOp::Read => AccessKind::Read, MemoryOp::Write => AccessKind::Write };
    matches!(probe.trigger, Trigger::MemAccess { span: watched, access } if access.matches(kind) && watched.overlaps(span))
}

struct Env<'a> {
    observation: Observation<'a>,
    failure: Option<RuntimeError>,
    return_slot: Option<(AddrSpan, Endian)>,
    read_return_slot: bool,
    io: IoPolicy,
}

impl Env<'_> {
    fn operation(&mut self, event: Event<'_>) -> Result<Option<Bits>, RuntimeError> {
        let obs = &mut self.observation;
        match event {
            Event::ReadReg(reg, width) => {
                let bits = obs.read(reg)?;
                if bits.width() != width { return Err(RuntimeError::RegisterWidth { reg, expected: width, actual: bits.width() }); }
                return Ok(Some(bits));
            }
            Event::WriteReg(reg, bits) => {
                ir_protocol::contract::validate_reg(obs.contract.target, reg, bits)?;
                write_reg(obs.state, obs.contract.target, reg, bits.clone());
            }
            Event::ReadMem(addr, access) => {
                let span = access_span(addr, access)?;
                check_gba_mmio(self.io, span, obs.state.module_coord()?)?;
                let bytes = obs.state.mem.read_cow(addr, span.len).map_err(RuntimeError::MissingMemorySpan)?;
                let value = match access.endian { Endian::Little => Bits::from_le_bytes(access.width, &bytes), Endian::Big => Bits::from_be_bytes(access.width, &bytes) };
                self.read_return_slot |= self.return_slot == Some((span, access.endian)) && access.width.bits().is_multiple_of(8);
                obs.access(span, MemoryOp::Read, None);
                return Ok(Some(value));
            }
            Event::WriteMem(addr, access, value) => {
                let span = access_span(addr, access)?;
                check_gba_mmio(self.io, span, obs.state.module_coord()?)?;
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
                let old = if obs.probes.values().any(|probe| watches(probe, span, MemoryOp::Write) && probe.projections.contains(&Projection::WriteDelta)) {
                    Some(obs.state.mem.write_exact(addr, bytes)?)
                } else {
                    obs.state.mem.write_without_delta(addr, bytes)?;
                    None
                };
                obs.access(span, MemoryOp::Write, old.as_deref().map(|old| (old, bytes)));
            }
            Event::Trap(_) | Event::Barrier(BarrierReason::Fence) => {}
            Event::ReadInput(_, _) | Event::DeviceRead(_, _) | Event::DeviceWrite(_, _) | Event::Barrier(BarrierReason::Arch(_)) => return Err(RuntimeError::ExternalBoundary(Boundary::HostOp(obs.state.module_coord()?))),
        }
        Ok(None)
    }
}

fn check_gba_mmio(io: IoPolicy, span: AddrSpan, coord: Coord) -> Result<(), RuntimeError> {
    const IO: AddrSpan = AddrSpan { start: 0x0400_0000, len: 0x0100_0000 };
    if io == IoPolicy::ExternalBoundary && span.overlaps(IO) { Err(RuntimeError::ExternalBoundary(Boundary::HostOp(coord))) } else { Ok(()) }
}

fn access_span(addr: u64, access: Access) -> Result<AddrSpan, RuntimeError> {
    let span = AddrSpan::new(addr, u64::from(access.width.bits().div_ceil(8)))?;
    if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) { return Err(RuntimeError::MisalignedMemory(span)); }
    Ok(span)
}

impl MachineEnv for Env<'_> {
    fn observations(&mut self) -> Option<&mut ObservationState> { Some(self.observation.validity) }
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match self.operation(event) {
            Ok(value) => Ok(value),
            Err(error) => { self.failure = Some(error); Err("runtime host operation stopped".into()) }
        }
    }
}

#[cfg(test)]
mod tests;
