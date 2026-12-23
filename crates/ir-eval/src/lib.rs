//! Interpret verified IR one instruction or terminator at a time.
use ir_core::{
    ast::*,
    observation::{ReplayLayout, StatusSlot},
    provenance::{Address, Site},
    verified::{DefSite, VerifiedFunction, VerifyError},
};
use std::collections::{BTreeSet, HashMap, hash_map::Entry};
use std::fmt;
use std::ops::ControlFlow;

pub mod bytes;
pub mod memory;
pub mod pure;
#[cfg(test)]
mod resume_tests;
pub mod sandbox;
mod softfloat;
pub mod trace;

/// Logical replay state belongs to the execution, not a call frame or register bank.
/// Entry carriers are valid; an unbound carrier still fails its ordinary read.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ObservationState {
    invalid: BTreeSet<StatusSlot>,
}
impl ObservationState {
    pub fn valid(&self, slot: StatusSlot) -> bool { !self.invalid.contains(&slot) }
    pub fn invalid_slots(&self) -> impl ExactSizeIterator<Item = StatusSlot> + '_ { self.invalid.iter().copied() }
}

/// An architectural request. Live execution borrows write payloads; a trace owns them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event<'a> {
    ReadReg(RegId, Width),
    WriteReg(RegId, &'a Bits),
    ReadMem(u64, Access),
    WriteMem(u64, Access, &'a Bits),
    /// Read host-supplied bits from an input source, not a device.
    ReadInput(u32, Width),
    Trap(TrapReason),
    Barrier(BarrierReason),
    DeviceRead(u32, Width),
    DeviceWrite(u32, &'a Bits),
}

/// The host observes one callback per executed architectural operation, in IR order.
/// Return a value only for reads. Returning an error ends execution (no implicit retries).
/// An L1 host must respect the memory contract used to transform its function. Ordinary
/// memory never mutates architectural registers; a host that inspects them on a memory
/// fault requires `PreciseFaults`. Asynchronous/device state changes need an explicit
/// observation point, not a hidden side effect of a normal RAM access.
///
/// An input read supplies a bit pattern of the requested width or returns an error. It
/// never changes architectural registers and may inspect them only when reporting a
/// fault under `PreciseFaults`.
pub trait MachineEnv {
    /// A single bank shared by all frames and saved with a checkpoint.
    fn observations(&mut self) -> Option<&mut ObservationState> { None }

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String>;

    /// Interpret a CPU memory operand before the event loses its IR width.
    fn memory_address(&self, operand: &Bits) -> u64 { operand.low_u64() }

    /// Supply a placeholder for an abstract value whose uses cannot affect an
    /// already sliced observation. Ordinary execution cannot evaluate havoc.
    fn havoc(&mut self, _width: Width) -> Result<Bits, String> {
        Err("havoc has no execution: it stands for any value, and only analyses assume it".into())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Exit {
    Return(Vec<Bits>),
    IndirectJump(Address),
    /// A suspension: dispatch to the callee, then resume this machine at the continuation.
    Call(Address),
    Trap(TrapReason),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Step {
    Advanced(Site),
    Exit(Exit),
}

/// The concrete decision, reported before the selected edge assigns its block parameters.
#[derive(Clone, Copy, Debug)]
pub struct BranchDecision<'a> {
    pub site: Site,
    pub condition: &'a Operand,
    pub taken: bool,
    pub edge: &'a Edge,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum EvalError {
    Verify(VerifyError),
    BlockOutOfRange {
        block: BlockId,
        block_count: usize,
    },
    MissingBlockParam {
        block: BlockId,
        value: ValueId,
        expected: Width,
    },
    MissingLiveIn {
        block: BlockId,
        value: ValueId,
        expected: Width,
    },
    DuplicateBinding {
        block: BlockId,
        value: ValueId,
    },
    UnexpectedBinding {
        block: BlockId,
        value: ValueId,
    },
    BindingWidthMismatch {
        block: BlockId,
        value: ValueId,
        expected: Width,
        found: Width,
    },
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Verify(error) => fmt::Display::fmt(error, f),
            Self::BlockOutOfRange { block, block_count } => {
                write!(f, "resume block bb{} out of range ({block_count} blocks)", block.0)
            }
            Self::MissingBlockParam { block, value, expected } => {
                write!(f, "missing resume parameter %{}: {expected} for bb{}", value.0, block.0)
            }
            Self::MissingLiveIn { block, value, expected } => {
                write!(f, "missing resume live-in %{}: {expected} for bb{}", value.0, block.0)
            }
            Self::DuplicateBinding { block, value } => {
                write!(f, "duplicate resume binding %{} for bb{}", value.0, block.0)
            }
            Self::UnexpectedBinding { block, value } => {
                write!(f, "unexpected resume binding %{} for bb{}", value.0, block.0)
            }
            Self::BindingWidthMismatch { block, value, expected, found } => {
                write!(f, "resume binding %{} for bb{} has width {found}, expected {expected}", value.0, block.0)
            }
        }
    }
}

impl std::error::Error for EvalError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        if let Self::Verify(error) = self {
            Some(error)
        } else {
            None
        }
    }
}

/// Validate once, then start as many independent replays as needed.
#[derive(Debug)]
pub struct Executable<'f> {
    verified: VerifiedFunction<'f>,
}

/// Checked bindings for a particular executable and block entry.
#[derive(Debug)]
pub struct ResumeState<'e, 'f> {
    exec: &'e Executable<'f>,
    block: BlockId,
    values: HashMap<ValueId, Bits>,
}

impl<'f> Executable<'f> {
    pub fn compile(verified: VerifiedFunction<'f>) -> Self {
        Self { verified }
    }

    pub fn new(function: &'f Function) -> Result<Self, String> {
        Self::bind(function, None)
    }

    pub fn bind(function: &'f Function, layout: Option<&'f ReplayLayout>) -> Result<Self, String> {
        VerifiedFunction::bind(function, layout)
            .map(Self::compile)
            .map_err(|error| error.to_string())
    }

    pub fn verified(&self) -> &VerifiedFunction<'f> {
        &self.verified
    }

    pub fn block_live_ins(&self, block: BlockId) -> Option<Vec<ValueId>> {
        self.verified.block_live_ins(block)
    }

    pub fn start(&self, args: &[Bits]) -> Result<Machine<'f>, String> {
        let function = self.verified.function();
        if function.params.len() != args.len() {
            return Err("incorrect function argument count".into());
        }
        let mut values = HashMap::with_capacity(self.verified.binding_count());
        for (binding, val) in function.params.iter().zip(args) {
            if val.width() != binding.width {
                return Err("incorrect function argument width".into());
            }
            values.insert(binding.id, val.clone());
        }
        Ok(Machine {
            layout: self.verified.layout(),
            function,
            block: BlockId(0),
            ip: 0,
            values,
            scratch: Vec::new(),
            stopped: false,
        })
    }

    /// Check that the bindings are exactly the block's parameters and SSA live-ins.
    pub fn prepare_resume<'e>(
        &'e self,
        block: BlockId,
        bindings: &[(ValueId, Bits)],
    ) -> Result<ResumeState<'e, 'f>, EvalError> {
        let live_ins = self.block_live_ins(block).ok_or(EvalError::BlockOutOfRange {
            block,
            block_count: self.verified.block_count(),
        })?;
        let params = &self.verified.function().blocks[block.0 as usize].params;
        let mut values = HashMap::with_capacity(bindings.len().min(params.len() + live_ins.len()));
        for (value, bits) in bindings {
            let value = *value;
            let Entry::Vacant(slot) = values.entry(value) else {
                return Err(EvalError::DuplicateBinding { block, value });
            };
            let def = self.verified.value_def(value).filter(|def| {
                def.site == DefSite::BlockParam(block) || live_ins.binary_search(&value).is_ok()
            });
            let expected = def.ok_or(EvalError::UnexpectedBinding { block, value })?.width;
            let found = bits.width();
            if found != expected {
                return Err(EvalError::BindingWidthMismatch { block, value, expected, found });
            }
            slot.insert(bits.clone());
        }
        for param in params {
            if !values.contains_key(&param.id) {
                return Err(EvalError::MissingBlockParam {
                    block,
                    value: param.id,
                    expected: param.width,
                });
            }
        }
        for value in live_ins {
            if !values.contains_key(&value) {
                return Err(EvalError::MissingLiveIn {
                    block,
                    value,
                    expected: self.verified.value_def(value).expect("verified live-in").width,
                });
            }
        }
        Ok(ResumeState { exec: self, block, values })
    }

    /// Start executing from the first instruction (or terminator) of the checked block.
    pub fn resume_prepared(state: ResumeState<'_, 'f>) -> Machine<'f> {
        Machine {
            function: state.exec.verified.function(),
            layout: state.exec.verified.layout(),
            block: state.block,
            ip: 0,
            values: state.values,
            scratch: Vec::new(),
            stopped: false,
        }
    }
}

#[derive(Clone)]
pub struct Machine<'a> {
    layout: Option<&'a ReplayLayout>,
    function: &'a Function,
    block: BlockId,
    ip: usize,
    values: HashMap<ValueId, Bits>,
    // Reused for multi-result instructions and parallel edge assignment.
    scratch: Vec<Bits>,
    stopped: bool,
}
fn get<'a>(values: &'a HashMap<ValueId, Bits>, arg: &'a Operand) -> &'a Bits {
    match arg {
        Operand::Imm(v) => v,
        Operand::Value(id) => &values[id],
    }
}

impl Machine<'_> {
    /// Read a currently bound SSA value without advancing the machine.
    pub fn value(&self, id: ValueId) -> Option<&Bits> {
        self.values.get(&id)
    }

    pub fn site(&self) -> Option<Site> {
        (!self.stopped).then(|| {
            if self.ip < self.function.blocks[self.block.0 as usize].insts.len() {
                Site::Inst(self.block, self.ip)
            } else {
                Site::Term(self.block)
            }
        })
    }
    fn enter(&mut self, edge: &Edge) {
        let dest = &self.function.blocks[edge.block.0 as usize];
        self.scratch
            .extend(edge.args.iter().map(|v| get(&self.values, v).clone()));
        for (p, value) in dest.params.iter().zip(self.scratch.drain(..)) {
            self.values.insert(p.id, value);
        }
        self.block = edge.block;
        self.ip = 0;
    }
    pub fn step(&mut self, env: &mut impl MachineEnv) -> Result<Step, String> {
        self.step_with_branch(env, |_| {})
    }

    /// Like `step`, but expose the branch actually taken, even if both arms target
    /// the same block with different arguments. Non-branches do not call `observe`.
    pub fn step_with_branch(
        &mut self,
        env: &mut impl MachineEnv,
        observe: impl FnOnce(BranchDecision<'_>),
    ) -> Result<Step, String> {
        let site = self.site().ok_or("machine already stopped")?;
        let block = &self.function.blocks[self.block.0 as usize];
        // Fail closed on host or arithmetic errors. A callback may already have side effects.
        self.stopped = true;
        if let Some(inst) = block.insts.get(self.ip) {
            let read = |o| get(&self.values, o);
            let args: &[&Bits] = match inst.args.as_slice() {
                [] => &[],
                [a] => &[read(a)],
                [a, b] => &[read(a), read(b)],
                [a, b, c] => &[read(a), read(b), read(c)],
                [a, b, c, mode] => &[read(a), read(b), read(c), read(mode)],
                _ => return Err("unsupported instruction arity".into()),
            };
            let action = if let Op::Observe(observer) = inst.op {
                let layout = self.layout.expect("verified observer has a layout");
                observe_effect(observer, layout, args, env)?
            } else {
                dispatch(&inst.op, args, &mut self.scratch, env)?
            };
            match action {
                ControlFlow::Break(reason) => return Ok(Step::Exit(Exit::Trap(reason))),
                ControlFlow::Continue(Some(read)) => {
                    self.values.insert(inst.results[0].id, read);
                }
                ControlFlow::Continue(None) => {
                    debug_assert_eq!(inst.results.len(), self.scratch.len());
                    for (p, v) in inst.results.iter().zip(self.scratch.drain(..)) {
                        debug_assert_eq!(p.width, v.width());
                        self.values.insert(p.id, v);
                    }
                }
            }
            self.ip += 1;
        } else {
            let read = |o| get(&self.values, o);
            let addr = |c, p| Address {
                context: ContextId(read(c).low_u64() as u32),
                pc: read(p).low_u64(),
            };
            match &block.term {
                Term::Jump(e) => self.enter(e),
                Term::BranchIf { cond, yes, no } => {
                    let taken = read(cond).low_u64() != 0;
                    let edge = if taken { yes } else { no };
                    observe(BranchDecision {
                        site,
                        condition: cond,
                        taken,
                        edge,
                    });
                    self.enter(edge);
                }
                Term::Return(values) => {
                    return Ok(Step::Exit(Exit::Return(
                        values.iter().map(|v| read(v).clone()).collect(),
                    )));
                }
                Term::IndirectJump { context, target } => {
                    return Ok(Step::Exit(Exit::IndirectJump(addr(context, target))));
                }
                Term::Call {
                    context,
                    target,
                    continuation,
                } => {
                    let address = addr(context, target);
                    self.enter(continuation);
                    self.stopped = false;
                    return Ok(Step::Exit(Exit::Call(address)));
                }
                Term::TrapExit(reason) => return Ok(Step::Exit(Exit::Trap(*reason))),
            }
        }
        self.stopped = false;
        Ok(Step::Advanced(site))
    }
    /// Exhausting fuel leaves the current site resumable; a terminal exit does not.
    pub fn run(&mut self, env: &mut impl MachineEnv, fuel: usize) -> Result<Exit, String> {
        for _ in 0..fuel {
            if let Step::Exit(exit) = self.step(env)? {
                return Ok(exit);
            }
        }
        Err("execution fuel exhausted".into())
    }
}

/// Reference fallback for execution backends, shared with the interpreter. Supply a
/// verified operation and concrete operands of its declared widths. Results append in
/// SSA binding order; no host-float substitution is made, even for default `FpPolicy`.
/// A synchronous FP fault notifies the host once and breaks before binding any result.
/// An explicit `Op::Trap` event continues if accepted; the terminator determines its exit.
pub fn execute_op(
    op: &Op,
    args: &[&Bits],
    out: &mut Vec<Bits>,
    env: &mut impl MachineEnv,
) -> Result<ControlFlow<TrapReason>, String> {
    match dispatch(op, args, out, env)? {
        ControlFlow::Break(reason) => Ok(ControlFlow::Break(reason)),
        ControlFlow::Continue(read) => {
            if let Some(read) = read {
                out.push(read);
            }
            Ok(ControlFlow::Continue(()))
        }
    }
}

fn observe_effect(op: ObservationOp, layout: &ReplayLayout, args: &[&Bits], env: &mut impl MachineEnv)
    -> Result<ControlFlow<TrapReason, Option<Bits>>, String>
{
    // Opaque carriers exist only inside the sandbox. Its SSA token check
    // precedes every step, including this operand use. Bits here are concrete.
    if let ObservationOp::RequireConcrete(_) = op { return Ok(ControlFlow::Continue(None)); }
    let state = env.observations().ok_or("host has no replay observation state")?;
    match op {
        ObservationOp::RequireConcrete(_) => unreachable!(),
        ObservationOp::RequireValid(slot) => {
            if !state.valid(slot) { return Ok(ControlFlow::Break(TrapReason::Unimplemented)); }
        }
        ObservationOp::Invalidate(slot) => { state.invalid.insert(slot); }
        ObservationOp::WriteStatus(slot) => {
            let reg = layout.carrier(slot).expect("verified status slot");
            // A failed host write may have mutated the carrier. Never publish
            // validity until the write succeeds; no fuel boundary in between.
            state.invalid.insert(slot);
            if env.event(Event::WriteReg(reg, args[0]))?.is_some() {
                return Err("host supplied a result for a status write".into());
            }
            if args[1].low_u64() != 0 {
                env.observations().ok_or("lost replay observation state")?.invalid.remove(&slot);
            }
        }
    }
    Ok(ControlFlow::Continue(None))
}

// Return the owned host read directly so the interpreter can bind it without
// allocating a scratch vector on an event-only path. Pure ops append to `out`.
fn dispatch(
    op: &Op,
    args: &[&Bits],
    out: &mut Vec<Bits>,
    env: &mut impl MachineEnv,
) -> Result<ControlFlow<TrapReason, Option<Bits>>, String> {
    if matches!(op, Op::Observe(_)) { return Err("observer requires a bound replay layout".into()); }
    if let Some(event) = as_event(op, args, env) {
        let expected = match event {
            Event::ReadReg(_, w) | Event::ReadInput(_, w) | Event::DeviceRead(_, w) => Some(w),
            Event::ReadMem(_, a) => Some(a.width),
            Event::WriteReg(..)
            | Event::WriteMem(..)
            | Event::DeviceWrite(..)
            | Event::Trap(_)
            | Event::Barrier(_) => None,
        };
        match (expected, env.event(event)?) {
            (None, None) => {}
            (Some(w), Some(v)) if w == v.width() => return Ok(ControlFlow::Continue(Some(v))),
            _ => return Err("host supplied wrong result for architectural event".into()),
        }
    } else if let Op::Havoc(width) = *op {
        let value = env.havoc(width)?;
        if value.width() != width { return Err("host supplied wrong width for havoc".into()); }
        return Ok(ControlFlow::Continue(Some(value)));
    } else {
        match pure::eval_pure(op, args, out) {
            Ok(()) => {}
            Err(pure::PureError::Invalid(message)) => return Err(message),
            Err(pure::PureError::Trap(reason)) => {
                if env.event(Event::Trap(reason))?.is_some() {
                    return Err("trap handler returned an unexpected value".into());
                }
                return Ok(ControlFlow::Break(reason));
            }
        }
    }
    Ok(ControlFlow::Continue(None))
}

fn as_event<'a>(op: &Op, a: &[&'a Bits], env: &impl MachineEnv) -> Option<Event<'a>> {
    Some(match *op {
        Op::ReadReg(r, w) => Event::ReadReg(r, w),
        Op::WriteReg(r, _) => Event::WriteReg(r, a[0]),
        Op::ReadMem(m) => Event::ReadMem(env.memory_address(a[0]), m),
        Op::WriteMem(m) => Event::WriteMem(env.memory_address(a[0]), m, a[1]),
        Op::ReadInput(id, w) => Event::ReadInput(id, w),
        Op::Trap(n) => Event::Trap(n),
        Op::Barrier(n) => Event::Barrier(n),
        Op::DeviceRead(n, w) => Event::DeviceRead(n, w),
        Op::DeviceWrite(n, _) => Event::DeviceWrite(n, a[0]),
        Op::Havoc(_)
        | Op::Observe(_)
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
        | Op::Fp(_)
        | Op::ByteSelect => return None,
    })
}
