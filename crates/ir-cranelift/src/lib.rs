//! Verified IR to native host code. Generated memory operations address only a
//! private, statically sized spill frame. Guest addresses are data passed to the
//! host through `ir_eval::execute_op`, never pointers into the host process.
mod code;
mod layout;
mod lower;
mod ops;
pub use code::compile_object;
use dynasmrt::mmap::ExecutableBuffer;
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Exit, MachineEnv, execute_op};
pub use layout::Layout;
use std::{
    cell::Cell,
    ops::ControlFlow,
    panic::{AssertUnwindSafe, catch_unwind},
};

/// Reserved native return codes; other values are the index of the exit block.
pub const FAILED: u32 = u32::MAX;
pub const FUEL: u32 = u32::MAX - 1;

pub struct Native<'f> {
    f: &'f Function,
    layout: Layout<'f>,
    code: ExecutableBuffer,
}
impl<'f> Native<'f> {
    pub fn compile(f: &'f Function) -> Result<Self, String> {
        let layout = Layout::new(f)?;
        let code = code::jit(f, &layout)?;
        Ok(Self { f, layout, code })
    }
    pub fn start(&self, args: &[Bits]) -> Result<Machine<'_, 'f>, String> {
        if self.f.params.len() != args.len() {
            return Err("incorrect function argument count".into());
        }
        let frame = vec![Cell::new(0); self.layout.words()];
        for (binding, value) in self.f.params.iter().zip(args) {
            if value.width() != binding.width {
                return Err("incorrect function argument width".into());
            }
            self.layout.store(&frame, binding.id, value);
        }
        Ok(Machine {
            native: self,
            frame,
            next: Some(BlockId(0)),
            scratch: Vec::new(),
        })
    }
}

pub struct Machine<'n, 'f> {
    native: &'n Native<'f>,
    frame: Vec<Cell<u64>>,
    next: Option<BlockId>,
    scratch: Vec<Bits>,
}
impl Machine<'_, '_> {
    /// Budget counts entered IR blocks, not micro-ops. A call suspends after
    /// capturing continuation parameters; the host can run the callee and then
    /// resume with another `run`. A fault or exhausted budget stops the machine.
    pub fn run(&mut self, host: &mut impl MachineEnv, block_budget: u64) -> Result<Exit, String> {
        let start = self.next.take().ok_or("native machine already stopped")?;
        self.frame[0].set(block_budget);
        let mut ctx = Callback {
            f: self.native.f,
            layout: &self.native.layout,
            frame: &self.frame,
            host,
            scratch: &mut self.scratch,
            outcome: None,
        };
        let code = invoke(&self.native.code, &mut ctx, start);
        if let Some(result) = ctx.outcome {
            return result;
        }
        if code == FUEL {
            return Err("native block budget exhausted".into());
        }
        let term = &self
            .native
            .f
            .blocks
            .get(code as usize)
            .ok_or("invalid native exit discriminator")?
            .term;
        let address = || Address {
            context: ContextId(self.frame[1].get() as u32),
            pc: self.frame[2].get(),
        };
        Ok(match term {
            Term::Return(args) => Exit::Return(
                args.iter()
                    .map(|arg| match arg {
                        Operand::Imm(bits) => bits.clone(),
                        Operand::Value(id) => self.native.layout.load(&self.frame, *id),
                    })
                    .collect(),
            ),
            Term::IndirectJump { .. } => Exit::IndirectJump(address()),
            Term::Call { continuation, .. } => {
                self.next = Some(continuation.block);
                Exit::Call(address())
            }
            Term::TrapExit(reason) => Exit::Trap(*reason),
            Term::BranchIf { .. } | Term::Jump(_) => {
                return Err("native exit at internal transfer".into());
            }
        })
    }
}

struct Callback<'a, H> {
    f: &'a Function,
    layout: &'a Layout<'a>,
    frame: &'a [Cell<u64>],
    host: &'a mut H,
    scratch: &'a mut Vec<Bits>,
    outcome: Option<Result<Exit, String>>,
}
impl<H: MachineEnv> Callback<'_, H> {
    fn execute(&mut self, block: u32, index: u32) -> Result<ControlFlow<TrapReason>, String> {
        let inst = &self.f.blocks[block as usize].insts[index as usize];
        // Borrow constants and immediates directly; only mutable frame slots
        // need decoding into an owned `Bits` for the duration of a callback.
        use std::borrow::Cow;
        let mut local: [Option<Cow<'_, Bits>>; 4] = [const { None }; 4];
        for (arg, cell) in inst.args.iter().zip(&mut local) {
            *cell = Some(match arg {
                Operand::Imm(v) => Cow::Borrowed(v),
                Operand::Value(id) => match self.layout.constant(*id) {
                    Some(v) => Cow::Borrowed(v),
                    None => Cow::Owned(self.layout.load(self.frame, *id)),
                },
            });
        }
        let arg = |i: usize| local[i].as_deref().expect("verified operation arity");
        let args: &[&Bits] = match inst.args.len() {
            0 => &[],
            1 => &[arg(0)],
            2 => &[arg(0), arg(1)],
            3 => &[arg(0), arg(1), arg(2)],
            4 => &[arg(0), arg(1), arg(2), arg(3)],
            _ => return Err("unsupported native callback arity".into()),
        };
        let flow = execute_op(&inst.op, args, self.scratch, self.host)?;
        if flow.is_continue() {
            if self.scratch.len() != inst.results.len() {
                return Err("native callback result count mismatch".into());
            }
            for (p, value) in inst.results.iter().zip(self.scratch.drain(..)) {
                self.layout.store(self.frame, p.id, &value);
            }
        }
        Ok(flow)
    }
}
extern "C" fn dispatch<H: MachineEnv>(ctx: &mut Callback<'_, H>, block: u32, index: u32) -> u32 {
    // Never unwind through a native frame without Rust unwind metadata.
    ctx.outcome = match catch_unwind(AssertUnwindSafe(|| ctx.execute(block, index))) {
        Ok(Ok(ControlFlow::Continue(()))) => return 0,
        Ok(Ok(ControlFlow::Break(reason))) => Some(Ok(Exit::Trap(reason))),
        Ok(Err(message)) => Some(Err(message)),
        Err(_) => Some(Err("host panicked during native callback".into())),
    };
    FAILED
}

#[allow(unsafe_code)]
fn invoke<H: MachineEnv>(
    code: &ExecutableBuffer,
    ctx: &mut Callback<'_, H>,
    start: BlockId,
) -> u32 {
    type Entry<H> = extern "C" fn(
        *const Cell<u64>,
        &mut Callback<'_, H>,
        extern "C" fn(&mut Callback<'_, H>, u32, u32) -> u32,
        u32,
    ) -> u32;
    dynasmrt::cache_control::prepare_for_execution(code);
    // SAFETY: private code is generated from verified IR by lower::lower with
    // exactly this target's C signature. The W^X buffer is immutable and alive
    // throughout the call. All loads/stores are statically checked frame offsets;
    // neither guest pointers nor indirect guest targets become native pointers.
    // The Cell arena permits these single-threaded writes alongside shared frame
    // references in the callback. Its base never moves while native code runs.
    // The callback pointer and context live for the call and are never retained.
    let entry: Entry<H> = unsafe { std::mem::transmute(code.as_ptr()) };
    entry(ctx.frame.as_ptr(), ctx, dispatch::<H>, start.0)
}
