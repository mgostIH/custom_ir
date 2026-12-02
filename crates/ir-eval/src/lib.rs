//! Interpret verified IR one instruction or terminator at a time.
use ir_core::{
    ast::*,
    provenance::{Address, Site},
    verify::verify,
};
use std::collections::HashMap;

pub mod memory;
pub mod pure;
mod softfloat;

/// The host observes exactly one callback per executed architectural operation, in IR order.
/// Return a value only for reads. Returning an error ends execution (no implicit retries).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event<'a> {
    ReadReg(RegId, Width),
    WriteReg(RegId, &'a Bits),
    ReadMem(u64, Access),
    WriteMem(u64, Access, &'a Bits),
    Trap(TrapReason),
    Barrier(BarrierReason),
    DeviceRead(u32, Width),
    DeviceWrite(u32, &'a Bits),
}
/// An L1 host must respect the memory contract used to transform its function. Ordinary
/// memory never mutates architectural registers; a host that inspects them on a memory
/// fault requires `PreciseFaults`. Asynchronous/device state changes need an explicit
/// observation point, not a hidden side effect of a normal RAM access.
pub trait MachineEnv {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String>;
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

/// Validate once, then start as many independent replays as needed.
pub struct Executable<'a> {
    function: &'a Function,
    bindings: usize,
}
impl<'a> Executable<'a> {
    pub fn new(function: &'a Function) -> Result<Self, String> {
        verify(function)?;
        let bindings = function.params.len()
            + function
                .blocks
                .iter()
                .map(|b| b.params.len() + b.insts.iter().map(|i| i.results.len()).sum::<usize>())
                .sum::<usize>();
        Ok(Self { function, bindings })
    }
    pub fn start(&self, args: &[Bits]) -> Result<Machine<'a>, String> {
        if self.function.params.len() != args.len() {
            return Err("incorrect function argument count".into());
        }
        let mut values = HashMap::with_capacity(self.bindings);
        for (binding, val) in self.function.params.iter().zip(args) {
            if val.width() != binding.width {
                return Err("incorrect function argument width".into());
            }
            values.insert(binding.id, val.clone());
        }
        Ok(Machine {
            function: self.function,
            block: BlockId(0),
            ip: 0,
            values,
            scratch: Vec::new(),
            stopped: false,
        })
    }
}

pub struct Machine<'a> {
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
            if let Some(event) = as_event(&inst.op, args) {
                let result = env.event(event)?;
                match (inst.results.as_slice(), result) {
                    ([], None) => (),
                    ([p], Some(v)) if v.width() == p.width => {
                        self.values.insert(p.id, v);
                    }
                    _ => return Err("host supplied wrong result for architectural event".into()),
                }
            } else {
                match pure::eval_pure(&inst.op, args, &mut self.scratch) {
                    Ok(()) => (),
                    Err(pure::PureError::Invalid(message)) => return Err(message),
                    Err(pure::PureError::Trap(reason)) => {
                        // Synchronous fault: no SSA result exists and no subsequent instruction
                        // executes. A host may accept and dispatch this exit, or reject it.
                        if env.event(Event::Trap(reason))?.is_some() {
                            return Err("trap handler returned an unexpected value".into());
                        }
                        return Ok(Step::Exit(Exit::Trap(reason)));
                    }
                }
                debug_assert_eq!(inst.results.len(), self.scratch.len());
                for (p, v) in inst.results.iter().zip(self.scratch.drain(..)) {
                    debug_assert_eq!(p.width, v.width());
                    self.values.insert(p.id, v);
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
                    self.enter(if read(cond).low_u64() != 0 { yes } else { no })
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
fn as_event<'a>(op: &Op, a: &[&'a Bits]) -> Option<Event<'a>> {
    Some(match *op {
        Op::ReadReg(r, w) => Event::ReadReg(r, w),
        Op::WriteReg(r, _) => Event::WriteReg(r, a[0]),
        Op::ReadMem(m) => Event::ReadMem(a[0].low_u64(), m),
        Op::WriteMem(m) => Event::WriteMem(a[0].low_u64(), m, a[1]),
        Op::Trap(n) => Event::Trap(n),
        Op::Barrier(n) => Event::Barrier(n),
        Op::DeviceRead(n, w) => Event::DeviceRead(n, w),
        Op::DeviceWrite(n, _) => Event::DeviceWrite(n, a[0]),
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
        | Op::Fp(_)
        | Op::ByteSelect => return None,
    })
}
