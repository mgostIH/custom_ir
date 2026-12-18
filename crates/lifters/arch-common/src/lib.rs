//! A lifter consumes one architectural instruction or ordered instruction bundle.
use ir_core::{
    ast::{ContextId, Endian, Function, RegId, Width},
    provenance::{Address, Provenance},
};
mod fingerprint;
pub use fingerprint::image_sha1;

#[derive(Clone, Copy, Debug)]
pub struct Window<'a> {
    pub address: Address,
    pub bytes: &'a [u8],
}
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Lifted {
    pub function: Function,
    pub provenance: Provenance,
    /// The architecture's statically recognized taken call exit, if any.
    pub direct_call: Option<DirectCall>,
    /// Encoded machine target when a loader redirects this call through a thunk.
    pub original_call_target: Option<Address>,
    /// The architecture's recognized computed (register-target) call exit, if any.
    pub computed_call: Option<ComputedCall>,
    /// The window performs an explicit, non-linking control transfer.
    /// Either exit of a conditional jump can be a tail. A sequential
    /// instruction's implicit next PC and a call's resume cannot.
    pub explicit_jump: bool,
    /// Exit blocks that advance sequentially, including a failed predicate.
    /// A taken transfer can have the same destination but is not fallthrough.
    /// Kept inline (a guarded instruction can have two sequential exits).
    pub fallthroughs: [Option<ir_core::ast::BlockId>; 2],
    /// Number of original bytes consumed. Bytes beyond this belong to subsequent windows.
    pub len: usize,
}

impl Lifted {
    pub fn new(function: Function, provenance: Provenance, len: usize) -> Self {
        // Abstract IR has explicit jumps. Machine lifters distinguish those
        // from the implicit advancement they also encode as IndirectJump.
        Self { function, provenance, len, direct_call: None, original_call_target: None, computed_call: None, explicit_jump: true, fallthroughs: [None; 2] }
    }

    /// Remap the exits when a transformation moves original terminators.
    /// Keep this destructuring exhaustive: every new field needs a remapping decision.
    pub fn remap_blocks(&mut self, map: impl Fn(ir_core::ast::BlockId) -> ir_core::ast::BlockId) {
        let Self { function: _, provenance: _, direct_call, original_call_target: _, computed_call,
            explicit_jump: _, fallthroughs, len: _ } = self;
        if let Some(call) = direct_call { call.block = map(call.block); }
        if let Some(call) = computed_call { call.block = map(call.block); }
        for block in fallthroughs.iter_mut().flatten() { *block = map(*block); }
    }

    pub fn with_fallthroughs(mut self, fallthroughs: [Option<ir_core::ast::BlockId>; 2]) -> Self {
        self.fallthroughs = fallthroughs;
        self
    }

    pub fn with_explicit_jump(mut self, jump: bool) -> Self {
        self.explicit_jump = jump;
        self
    }

    pub fn with_direct_call(mut self, call: Option<DirectCall>) -> Self {
        self.direct_call = call;
        self
    }

    pub fn with_computed_call(mut self, call: Option<ComputedCall>) -> Self {
        self.computed_call = call;
        self
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegDesc {
    pub id: RegId,
    pub width: Width,
    pub name: &'static str,
}
/// Lifters are stateless decoders: index builds share one between threads.
pub trait Lifter: Sync {
    fn register(&self, id: RegId) -> Option<RegDesc>;
    fn lift(&self, window: Window<'_>) -> Result<Lifted, String>;
}

/// A direct machine call recognized by the architecture. This describes one taken exit, not
/// the predicate's not-taken path. It does not replace the original L0 terminator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DirectCall {
    pub block: ir_core::ast::BlockId,
    pub target: Address,
    pub resume: Address,
}

/// A computed machine call recognized by the architecture (for example MIPS `jalr`
/// linking `$ra`): the call transfers through `block`'s own `IndirectJump` operands,
/// which the lifter computed before any delay slot, and returns to `resume`. Like
/// [`DirectCall`] it describes one taken exit and does not replace the L0 terminator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComputedCall {
    pub block: ir_core::ast::BlockId,
    pub resume: Address,
}

/// Encoding of an ABI pointer in the bitvector width used by the lifter.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum PointerDisplacement {
    /// Add displacements modulo the full pointer width.
    #[default]
    Native,
    /// An ABI pointer is a sign-extended word. Word arithmetic first truncates to
    /// this width, adds modulo that width, and sign-extends the result.
    ///
    /// This describes valid ABI pointers, not arbitrary register contents. It does
    /// not rewrite pointer-width IR arithmetic (which can leave the canonical
    /// address range). An ABI object occupies a contiguous canonical byte range.
    SignExtended(Width),
}

impl PointerDisplacement {
    /// Width of the displacement ring for this pointer encoding.
    pub const fn word_width(self, pointer_width: Width) -> Width {
        match self {
            Self::Native => pointer_width,
            Self::SignExtended(width) => width,
        }
    }
}

/// Entry token and transfer encoding used by an ABI-conforming machine return.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ReturnAddress<'a> {
    #[default]
    None,
    /// Full pointer at entry SP; the return consumes it and advances SP by one word.
    Stack { context: ContextId, endian: Endian },
    /// A link register passed through unchanged as a target in the current mode.
    Link { reg: RegId, contexts: &'a [ContextId] },
    /// ARMv4T: bit zero selects the mode; align the target to 2 or 4 bytes accordingly.
    Interwork { reg: RegId },
}

/// Target-specific recognition of a PC-relative literal load. Used only to classify
/// immutable reads for display; not a promise that the addressed bytes are immutable.
pub type LiteralPoolAddress = fn(&ir_core::provenance::SourceInst, ir_core::ast::Access) -> Option<u64>;

/// Decodes a code-pointer value, as stored in memory or passed in a register, into
/// the entry a call through it reaches (a GBA Thumb pointer's low bit selects the
/// Thumb context), or `None` if no call through this ABI can use the value as is
/// (misaligned for every mode). Says nothing about whether code exists there.
pub type CodePointer = fn(u64) -> Option<Address>;

/// How the integer and FP/vector registers are assigned to scalar parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArgBankLayout {
    /// Each bank advances independently.
    Independent,
    /// Slot `i` uses either integer lane `i` or FP/vector lane `i`.
    PositionalPaired,
    /// Only leading FP arguments may use the FP bank, consuming their integer
    /// argument slots as well. Following a non-FP argument, FP values use the
    /// integer slots or the stack (MIPS O32 hard-float).
    LeadingFpPrefix,
}

/// Low bits of SP on entry to an ABI-conforming function, after any call push.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackCongruence {
    pub modulus: u16,
    pub residue: u16,
}

impl StackCongruence {
    pub fn aligned_at(self, offset: i64, bytes: u64) -> bool {
        self.modulus.is_power_of_two() && self.residue < self.modulus
            && bytes.is_power_of_two() && u64::from(self.modulus).is_multiple_of(bytes)
            && (offset as u64).wrapping_add(u64::from(self.residue)).is_multiple_of(bytes)
    }
}

/// Register-based ABI evidence for analyses. `stack_alignment` describes SP itself at entry.
#[derive(Clone, Copy, Debug)]
pub struct Abi<'a> {
    /// Attribution for observations made under this register convention.
    pub name: &'a str,
    pub stack_pointer: RegId,
    /// State of instruction fetch, not a data argument or return port.
    pub program_counter: Option<RegId>,
    pub stack_alignment: u16,
    /// Stronger entry congruence, if simple alignment does not capture it.
    pub entry_stack: Option<StackCongruence>,
    /// Volatile one-bit arithmetic flags (at most eight). Standard calls do
    /// not take these as arguments. This is not a definite overwrite proof:
    /// modeled reads and live continuation reads still observe the flags.
    pub open_call_flags: &'a [RegId],
    /// Bytes added to SP by an ABI-conforming return on a `Term::Call` continuation.
    /// The call instruction's explicit effects, such as pushing a return address, precede it.
    pub call_return_stack_adjust: u16,
    /// Bytes starting at caller SP reserved for the callee's register-argument
    /// home area, excluding any explicit return-address push.
    pub call_stack_home: u16,
    /// Width used by the lifter for pointer registers and machine addresses.
    pub pointer_width: Width,
    pub pointer_displacement: PointerDisplacement,
    pub return_address: ReturnAddress<'a>,
    pub literal_pool_address: Option<LiteralPoolAddress>,
    pub code_pointer: CodePointer,
    /// Integer/pointer parameter registers, in ABI order.
    pub args: &'a [RegId],
    /// Integer/pointer return registers, in ABI order.
    pub results: &'a [RegId],
    /// FP/vector parameter registers, in ABI order.
    pub fp_args: &'a [RegId],
    /// FP/vector return registers, in ABI order.
    pub fp_results: &'a [RegId],
    pub arg_banks: ArgBankLayout,
    pub callee_saved: &'a [RegId],
}

impl Abi<'_> {
    pub fn entry_stack_congruence(&self) -> StackCongruence {
        self.entry_stack.unwrap_or(StackCongruence { modulus: self.stack_alignment, residue: 0 })
    }

    /// Candidate parameter registers, not the arguments of any particular call.
    pub fn all_arg_registers(&self) -> impl Iterator<Item = RegId> + '_ {
        self.args.iter().chain(self.fp_args).copied()
    }

    pub fn all_result_registers(&self) -> impl Iterator<Item = RegId> + '_ {
        self.results.iter().chain(self.fp_results).copied()
    }

    pub fn is_arg_register(&self, reg: RegId) -> bool {
        self.args.contains(&reg) || self.is_fp_arg(reg)
    }

    pub fn is_result_register(&self, reg: RegId) -> bool {
        self.results.contains(&reg) || self.is_fp_result(reg)
    }

    pub fn is_fp_arg(&self, reg: RegId) -> bool {
        self.fp_args.contains(&reg)
    }

    pub fn is_fp_result(&self, reg: RegId) -> bool {
        self.fp_results.contains(&reg)
    }
}
