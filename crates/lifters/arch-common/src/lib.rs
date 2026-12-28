//! A lifter consumes one architectural instruction or ordered instruction bundle.
use ir_core::{
    ast::{Access, BlockId, ContextId, Endian, Function, Op, RegId, Term, TrapReason, Width},
    provenance::{Address, Provenance, Site},
};
pub mod abi;
pub mod annotation;
pub mod registers;
pub mod call;
pub mod sha256;
pub mod coord;
mod fingerprint;
pub mod target;

pub use annotation::{Annotations, MachineAnnotation};
pub use coord::{
    AddressSpace, ByteSpan, CodeAddress, CoordError, FileOffset, ImagePlacement, LinkVa, MappedAddress,
    RuntimeVa, Rva, StaticVa, VirtualAddress, static_to_file,
};
pub use fingerprint::{Sha1, hex_bytes, image_sha1};
pub use target::{
    AbiId, BinaryFormat, CodeSelectorError, DataAddressRule, DataSpanError, Isa, MachineTarget,
    PointerLayout, ProjectPolicy, TargetProfile,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum InteriorFacts {
    #[default]
    Unsupported,
    Ordinary { reads_incoming_link: bool, popped: Option<RegId> },
    DirectLink { resume: Address, overwrites_before_read: bool },
    RegisterExit { reg: RegId },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrapClass { Syscall, Architectural, Unmodeled }

/// In a delayed bundle the final transfer belongs to the branch, not a
/// second execution of it after the slot.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum InstructionPhases {
    #[default]
    Single,
    Delayed,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LiftFacts {
    pub interior: InteriorFacts,
    pub traps: std::collections::BTreeMap<Site, TrapClass>,
    pub instruction_phases: InstructionPhases,
}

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
    pub annotations: Annotations,
    pub exits: Exits,
    pub facts: LiftFacts,
    /// Number of original bytes consumed. Bytes beyond this belong to subsequent windows.
    pub len: usize,
}

impl Lifted {
    pub fn new(function: Function, provenance: Provenance, len: usize) -> Self {
        // Abstract IR has explicit jumps. Machine lifters distinguish those
        // from the implicit advancement they also encode as IndirectJump.
        Self { function, provenance, facts: LiftFacts::default(), annotations: Annotations::new(), len, exits: Exits::new(Transfer::Jump, [None; 2]) }
    }

    /// Classify both the trapping effect and its terminator. A decoder may
    /// refine an exact instruction's trap to a syscall; provenance alone cannot.
    pub fn with_traps(mut self, syscall: impl Fn(TrapReason) -> bool) -> Self {
        let classify = |reason| {
            if syscall(reason) { TrapClass::Syscall }
            else if reason == TrapReason::Unimplemented { TrapClass::Unmodeled }
            else { TrapClass::Architectural }
        };
        for (i, block) in self.function.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            if let Term::TrapExit(reason) = block.term {
                self.facts.traps.insert(Site::Term(id), classify(reason));
            }
            for (j, inst) in block.insts.iter().enumerate() {
                if let Op::Trap(reason) = inst.op {
                    self.facts.traps.insert(Site::Inst(id, j), classify(reason));
                }
            }
        }
        self
    }
    pub fn with_annotations(mut self, annotations: Annotations) -> Self {
        self.annotations = annotations;
        self
    }

    /// Capture architectural roles before discovery inserts continuations or guards.
    pub fn bind_origins(&mut self, window_address: Address) {
        use ir_core::provenance::{ExitRole, MachineOrigin, SiteOrigin};
        for (i, block) in self.function.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            let role = if self.exits.is_fallthrough(id) { ExitRole::Fallthrough }
                else if self.exits.call_site().is_some_and(|(at, _)| at == id) { ExitRole::Call }
                else if matches!(block.term, Term::IndirectJump { .. }) { ExitRole::Taken }
                else { ExitRole::Internal };
            for site in (0..block.insts.len()).map(|j| Site::Inst(id, j)).chain([Site::Term(id)]) {
                let phase = self.provenance.get(&site).and_then(|b| b.first())
                    .and_then(|i| i.address.pc.checked_sub(window_address.pc))
                    .and_then(|offset| u32::try_from(offset).ok()).unwrap_or_default();
                let origin = MachineOrigin { window_address, original_local_site: site, phase };
                match site {
                    Site::Inst(block, index) => self.provenance.set_inst_origin(block, index, SiteOrigin::Original(origin)),
                    Site::Term(block) => self.provenance.set_term_origin(block, SiteOrigin::Original(origin), Some(role)),
                }
            }
        }
    }

    pub fn with_exits(mut self, exits: Exits) -> Self {
        self.exits = exits;
        self
    }
}

/// A window has at most one taken call. Even a conditional jump's untaken
/// arm can be a tail candidate, but it is not a taken transfer at runtime.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    Jump,
    DirectCall(DirectCall),
    ComputedCall(ComputedCall),
    /// No tail-eligible jump or ABI call (includes returns and traps).
    Other,
}

/// Sequential exits are identified by block, never by destination: a taken
/// branch may target the next PC. A guarded instruction can have two.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Exits {
    pub transfer: Transfer,
    sequential: [Option<BlockId>; 2],
}

impl Exits {
    pub fn new(transfer: Transfer, sequential: [Option<BlockId>; 2]) -> Self {
        Self { transfer, sequential }
    }

    pub fn is_fallthrough(&self, block: BlockId) -> bool {
        self.sequential.contains(&Some(block))
    }

    pub fn is_jump(&self) -> bool {
        matches!(self.transfer, Transfer::Jump)
    }

    pub fn direct_call(&self) -> Option<DirectCall> {
        match self.transfer {
            Transfer::DirectCall(call) => Some(call),
            Transfer::Jump | Transfer::ComputedCall(_) | Transfer::Other => None,
        }
    }

    pub fn call_site(&self) -> Option<(BlockId, Address)> {
        match self.transfer {
            Transfer::DirectCall(call) => Some((call.block, call.resume)),
            Transfer::ComputedCall(call) => Some((call.block, call.resume)),
            Transfer::Jump | Transfer::Other => None,
        }
    }

    /// Remap original terminators, dropping exits eliminated by CFG cleanup.
    pub fn remap_blocks(&mut self, map: impl Fn(BlockId) -> Option<BlockId>) {
        let Self { transfer, sequential } = self;
        let call_block = match transfer {
            Transfer::DirectCall(call) => Some(&mut call.block),
            Transfer::ComputedCall(call) => Some(&mut call.block),
            Transfer::Jump | Transfer::Other => None,
        };
        if let Some(block) = call_block {
            if let Some(new) = map(*block) { *block = new; } else { *transfer = Transfer::Other; }
        }
        for block in sequential { *block = block.and_then(&map); }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegDesc {
    pub id: RegId,
    pub width: Width,
    pub name: &'static str,
}
/// Preconditions under which an x86 lift may omit architectural guards.
/// Even when the selected instructions need no guards, these belong to the
/// machine subject, not to the function's IR digest.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct X86LiftPolicy {
    pub canonical_memory: bool,
    pub canonical_control_targets: bool,
    pub default_mxcsr: bool,
}

/// Dynamic load alignment contract. Stores retain their architectural checks.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Loads {
    #[default]
    Architectural,
    Aligned,
}

impl From<bool> for Loads {
    fn from(assume_aligned: bool) -> Self {
        if assume_aligned { Self::Aligned } else { Self::Architectural }
    }
}

/// Lifters are stateless decoders: index builds share one between threads.
pub trait Lifter: Sync {
    fn x86_policy(&self) -> X86LiftPolicy { X86LiftPolicy::default() }
    /// Whether this view relies on extra execution premises, even when it
    /// checks them dynamically. Non-x86 specializations must override this.
    fn specialized(&self) -> bool { self.x86_policy() != X86LiftPolicy::default() }
    /// Whether a single instruction's bytes encode an ordinary near return
    /// (excluding `RET imm16`, even when the immediate is zero).
    fn is_ordinary_near_return(&self, _bytes: &[u8]) -> bool { false }
    fn register(&self, id: RegId) -> Option<RegDesc>;
    /// Optional human-readable disassembly of one instruction at `window`,
    /// returning `(byte_len, text)`.
    fn format_instruction(&self, _window: Window<'_>) -> Option<(usize, String)> { None }
    fn lift(&self, window: Window<'_>) -> Result<Lifted, String>;
}

/// A direct machine call recognized by the architecture. This describes one taken exit, not
/// the predicate's not-taken path. It does not replace the original L0 terminator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DirectCall {
    pub block: BlockId,
    pub target: Address,
    /// Encoded machine target if a loader redirected the call through a thunk.
    pub original_target: Option<Address>,
    pub resume: Address,
}

/// A computed machine call recognized by the architecture (for example MIPS `jalr`
/// linking `$ra`): the call transfers through `block`'s own `IndirectJump` operands,
/// which the lifter computed before any delay slot, and returns to `resume`. Like
/// [`DirectCall`] it describes one taken exit and does not replace the L0 terminator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComputedCall {
    pub block: BlockId,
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
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LiteralPoolKind {
    /// ARMv4T / GBA PC-relative 32-bit little-endian literal-pool load.
    GbaPcRelativeWord,
}

impl LiteralPoolKind {
    pub fn resolve(self, source: &ir_core::provenance::SourceInst, access: Access) -> Option<u64> {
        match self {
            Self::GbaPcRelativeWord => {
                if access.width != Width::B32 || access.endian != Endian::Little {
                    return None;
                }
                let pc = u32::try_from(source.address.pc).ok()?;
                let addr = match (source.address.context, &*source.bytes) {
                    (ContextId(1), &[lo, hi]) if pc & 1 == 0 && hi & 0xf8 == 0x48 =>
                        (pc.wrapping_add(4) & !3).wrapping_add(u32::from(lo) << 2),
                    (ContextId(0), &[a, b, c, d]) if pc & 3 == 0 => {
                        let ins = u32::from_le_bytes([a, b, c, d]);
                        // LDR Rd,[PC, +/-imm12]: immediate, pre-indexed word, no writeback.
                        if ins >> 28 == 15 || ins & 0x0f7f_0000 != 0x051f_0000 { return None; }
                        let base = pc.wrapping_add(8);
                        let offset = ins & 0xfff;
                        if ins & (1 << 23) == 0 { base.wrapping_sub(offset) } else { base.wrapping_add(offset) }
                    }
                    _ => return None,
                };
                Some(u64::from(addr))
            }
        }
    }
}

/// Decodes a code-pointer value, as stored in memory or passed in a register, into
/// the entry a call through it reaches (a GBA Thumb pointer's low bit selects the
/// Thumb context), or `None` if no call through this ABI can use the value as is
/// (misaligned for every mode). Says nothing about whether code exists there.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CodePointerKind {
    None,
    /// Any canonical 64-bit x86-64 long-mode address (byte-aligned, context 0).
    X86Long,
    /// ARMv4T / GBA interworking pointer: bit 0 selects Thumb (halfword-aligned, context 1),
    /// else word-aligned ARM (context 0). Values above u32::MAX are rejected.
    GbaInterwork,
    /// MIPS O32 word-aligned 32-bit pointer, sign-extended into 64-bit registers (context 0).
    MipsO32,
}

impl CodePointerKind {
    pub fn decode(self, value: u64) -> Option<Address> {
        self.target_profile()?.decode_code_pointer(value).ok().map(|(context, pc)| Address { context, pc })
    }
}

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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
    pub literal_pool_address: Option<LiteralPoolKind>,
    pub code_pointer: CodePointerKind,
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

    /// Companion upper-half physical storage for a wide vector ABI lane
    /// (on x86-64: `ymmNh` paired with `xmmN`), without adding extra positional
    /// argument slots or marking Win64 high halves nonvolatile.
    pub fn vector_high_companion(&self, reg: RegId) -> Option<RegId> {
        (self.code_pointer == CodePointerKind::X86Long)
            .then(|| registers::x86::ymm_high(reg))
            .flatten()
    }

    pub fn is_arg_companion(&self, reg: RegId) -> bool {
        self.fp_args.iter().any(|&r| self.vector_high_companion(r) == Some(reg))
    }

    pub fn is_result_companion(&self, reg: RegId) -> bool {
        self.fp_results.iter().any(|&r| self.vector_high_companion(r) == Some(reg))
    }

    /// Candidate parameter registers plus upper-half vector companion cells
    /// (positional integer/FP registers first, then companion high halves).
    pub fn all_arg_registers_with_companions(&self) -> impl Iterator<Item = RegId> + '_ {
        self.args
            .iter()
            .copied()
            .chain(self.fp_args.iter().copied())
            .chain(self.fp_args.iter().filter_map(|&r| self.vector_high_companion(r)))
    }

    /// Result registers plus upper-half vector companion cells
    /// (ordered `[results..., fp_results..., companions...]` to match call-site rendering).
    pub fn all_result_registers_with_companions(&self) -> impl Iterator<Item = RegId> + '_ {
        self.results
            .iter()
            .copied()
            .chain(self.fp_results.iter().copied())
            .chain(self.fp_results.iter().filter_map(|&r| self.vector_high_companion(r)))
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
