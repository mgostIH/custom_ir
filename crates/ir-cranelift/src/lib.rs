//! Verified IR to native host code. Guest addresses are never used as host
//! pointers. Optional flat memory windows translate bounded guest offsets into
//! borrows of explicitly supplied buffers; all misses go through `execute_op`.
mod code;
mod layout;
mod lower;
mod memory;
mod ops;
pub use code::{compile_object, compile_object_with};
use dynasmrt::mmap::ExecutableBuffer;
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Exit, MachineEnv, execute_op};
pub use layout::Layout;
pub use memory::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, MAX_FAST_REGIONS};
use memory::{Descriptor, Windows};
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
    options: CompileOptions,
}
impl<'f> Native<'f> {
    pub fn compile(f: &'f Function) -> Result<Self, String> {
        Self::compile_with(f, CompileOptions::default())
    }

    pub fn compile_with(f: &'f Function, options: CompileOptions) -> Result<Self, String> {
        options.validate()?;
        let layout = Layout::new(f)?;
        let code = code::jit(f, &layout, options)?;
        Ok(Self {
            f,
            layout,
            code,
            options,
        })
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
            scratch: Vec::with_capacity(2),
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
    /// Blocks left from the most recent invocation; zero before the first run.
    pub fn remaining_fuel(&self) -> u64 {
        self.frame[0].get()
    }

    /// Opt in to the host's currently published flat byte ranges for this call
    /// only. Descriptor validation errors leave the machine runnable.
    pub fn run_fast<'run, 'mem: 'run>(
        &mut self,
        host: &'run mut impl FastMemoryEnv<'mem>,
        block_budget: u64,
    ) -> Result<Exit, String> {
        let windows = Windows::new(host.fast_regions(), self.native.options.fast_regions)?;
        self.run_with(host, block_budget, &windows)
    }

    /// Budget counts entered IR blocks, not micro-ops. A call suspends after
    /// capturing continuation parameters; the host can run the callee and then
    /// resume with another `run`. A fault or exhausted budget stops the machine.
    /// Always uses the host event path, including on a fast-window compilation.
    pub fn run(&mut self, host: &mut impl MachineEnv, block_budget: u64) -> Result<Exit, String> {
        self.run_with(host, block_budget, &Windows::EMPTY)
    }

    fn run_with(
        &mut self,
        host: &mut impl MachineEnv,
        block_budget: u64,
        windows: &Windows<'_>,
    ) -> Result<Exit, String> {
        let start = self.next.take().ok_or("native machine already stopped")?;
        self.frame[0].set(block_budget);
        let mut ctx = Callback {
            f: self.native.f,
            layout: &self.native.layout,
            frame: &self.frame,
            host,
            scratch: &mut self.scratch,
            outcome: None,
            caught_panic: None,
        };
        let code = invoke(self.native, &mut ctx, start, windows);
        if let Some(payload) = ctx.caught_panic.take() {
            // Dropped here, outside the `extern "C"` frame: a panicking payload
            // destructor unwinds through Rust frames only. Its own payload is
            // leaked rather than dropped to bound the recursion.
            if let Err(nested) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
                std::mem::forget(nested);
            }
        }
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
    /// Payload of a host panic caught inside `dispatch`; dropping it there could
    /// run a panicking destructor across the C ABI boundary and abort.
    caught_panic: Option<Box<dyn std::any::Any + Send>>,
}
impl<H: MachineEnv> Callback<'_, H> {
    fn execute_fp(&mut self, inst: &Inst) -> Result<ControlFlow<TrapReason>, String> {
        let mut raw: [Option<Bits>; 4] = [const { None }; 4];
        for (arg, slot) in inst.args.iter().zip(&mut raw) {
            *slot = Some(match arg {
                Operand::Imm(v) => Bits::from_u64(v.width(), v.low_u64()),
                Operand::Value(id) => match self.layout.constant(*id) {
                    Some(v) => Bits::from_u64(v.width(), v.low_u64()),
                    None => {
                        let width = self.layout.width(*id);
                        Bits::from_u64(width, self.frame[self.layout.slot(*id)].get())
                    }
                },
            });
        }
        let arg = |i: usize| raw[i].as_ref().expect("verified FP callback arity");
        let args: &[&Bits] = match inst.args.len() {
            2 => &[arg(0), arg(1)],
            3 => &[arg(0), arg(1), arg(2)],
            4 => &[arg(0), arg(1), arg(2), arg(3)],
            _ => return Err("unsupported FP callback arity".into()),
        };
        self.scratch.clear();
        let outcome = ir_eval::pure::eval_pure(&inst.op, args, self.scratch);
        match outcome {
            Ok(()) => {
                if self.scratch.len() != inst.results.len() {
                    self.scratch.clear();
                    return Err("native FP callback result count mismatch".into());
                }
                for (binding, value) in inst.results.iter().zip(self.scratch.drain(..)) {
                    self.frame[self.layout.slot(binding.id)].set(value.low_u64());
                }
                Ok(ControlFlow::Continue(()))
            }
            Err(ir_eval::pure::PureError::Trap(reason)) => {
                self.scratch.clear();
                if self.host.event(ir_eval::Event::Trap(reason))?.is_some() {
                    return Err("trap handler returned an unexpected value".into());
                }
                Ok(ControlFlow::Break(reason))
            }
            Err(ir_eval::pure::PureError::Invalid(message)) => {
                self.scratch.clear();
                Err(message)
            }
        }
    }

    fn execute(&mut self, block: u32, index: u32) -> Result<ControlFlow<TrapReason>, String> {
        let inst = &self.f.blocks[block as usize].insts[index as usize];
        if matches!(inst.op, Op::Fp(_))
            && inst.args.len() <= 4
            && inst.results.len() <= 2
            && inst.results.iter().all(|r| r.width.bits() <= 64)
            && inst.args.iter().all(|a| match a {
                Operand::Imm(v) => v.width().bits() <= 64,
                Operand::Value(id) => self.layout.width(*id).bits() <= 64,
            })
        {
            return self.execute_fp(inst);
        }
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
        Err(payload) => {
            ctx.caught_panic = Some(payload);
            Some(Err("host panicked during native callback".into()))
        }
    };
    FAILED
}

#[allow(unsafe_code)]
fn invoke<H: MachineEnv>(
    native: &Native<'_>,
    ctx: &mut Callback<'_, H>,
    start: BlockId,
    windows: &Windows<'_>,
) -> u32 {
    type Handler<H> = extern "C" fn(&mut Callback<'_, H>, u32, u32) -> u32;
    type Entry<H> = extern "C" fn(*const Cell<u64>, &mut Callback<'_, H>, Handler<H>, u32) -> u32;
    type WindowEntry<H> = extern "C" fn(
        *const Cell<u64>,
        &mut Callback<'_, H>,
        Handler<H>,
        u32,
        *const Descriptor,
    ) -> u32;
    let code = &native.code;
    dynasmrt::cache_control::prepare_for_execution(code);
    // SAFETY: private code is generated from verified IR by lower::lower with
    // exactly the C signature selected by the same immutable compile options.
    // Code, context, callback, frame and descriptor array live through this call.
    // The JIT writes only checked frame slots and in-bounds parts of writable
    // windows. Every enabled window borrows its complete slice for the call;
    // callbacks cannot resize its storage or reborrow it as `&mut [u8]`.
    // The frame and writable bytes permit shared single-threaded mutation via
    // Cell. Read-only pointers are never store targets. Guest control targets
    // are returned as data. Neither code nor callbacks retain these pointers.
    unsafe {
        if native.options.fast_regions == 0 {
            let entry: Entry<H> = std::mem::transmute(code.as_ptr());
            entry(ctx.frame.as_ptr(), ctx, dispatch::<H>, start.0)
        } else {
            let entry: WindowEntry<H> = std::mem::transmute(code.as_ptr());
            entry(
                ctx.frame.as_ptr(),
                ctx,
                dispatch::<H>,
                start.0,
                windows.as_ptr(),
            )
        }
    }
}
