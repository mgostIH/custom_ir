//! A 48-bit canonical x86-64 user-mode profile with selected legacy SSE and
//! VEX-encoded AVX, AVX2 and FMA3 instructions. Memory translation belongs to
//! the host. A decoded but unsupported encoding traps before architectural writes.
use arch_common::{ComputedCall, DirectCall, Exits, Lifted, Lifter, RegDesc, Transfer, Window};
use build::Builder;
use iced_x86::{Code, Decoder, DecoderOptions, EncodingKind, Formatter, Instruction, IntelFormatter, Mnemonic as M, OpKind};
use ir_core::{ast::*, provenance::*};
mod bmi;
mod build;
mod caps;
pub mod feature;
mod float;
mod integer;
mod packed;
mod leaf;
mod scalar;
mod shift;
mod simd;
mod stack;
mod strings;
mod vector;
mod vex;

pub use leaf::{LeafExit, win64_leaf};

/// Check a single provenance instruction, independently of any ABI return proof.
pub fn is_return_encoding(bytes: &[u8]) -> bool {
    let inst = Decoder::new(64, bytes, DecoderOptions::NONE).decode();
    inst.len() == bytes.len() && matches!(inst.code(), Code::Retnq | Code::Retnq_imm16)
}

fn is_ordinary_near_ret_encoding(bytes: &[u8]) -> bool {
    bytes.last() == Some(&0xc3)
        && is_return_encoding(bytes)
        && !(bytes.len() >= 3 && bytes[bytes.len() - 3] == 0xc2)
}

/// Consecutive long-mode instruction starts from a trusted function entry.
/// Stop on invalid encodings; do not resynchronize at a guessed destination.
pub fn instruction_starts(bytes: &[u8], entry: u64) -> impl Iterator<Item = u64> + '_ {
    Decoder::with_ip(64, bytes, entry, DecoderOptions::NONE).into_iter()
        .map_while(|inst| (!inst.is_invalid()).then(|| inst.ip()))
}

/// Lossless x86-64 lifter. Use this to retain the original L0 and byte provenance.
pub struct X86;

/// Lift a separate analysis view under the precondition that every dynamic data
/// access, including implicit stack accesses, has a wholly canonical byte range
/// in this 48-bit profile.
///
/// Only data canonicality guards are omitted. Statically known noncanonical
/// ranges, indirect control target checks, and non-address traps are retained.
/// Memory events still go through the host: this does not assume mapping,
/// permissions or alignment, or promise fault equivalence for arbitrary hosts or
/// executions outside the precondition.
///
/// Keep the original lift and byte provenance from [`X86`] as L0; lift the same
/// source windows with this lifter to obtain the specialized analysis view.
pub fn assume_canonical_memory() -> AnalysisView {
    AnalysisView { canonical_memory: true, ..AnalysisView::LOSSLESS }
}

/// Like [`assume_canonical_memory`], additionally assuming every dynamic near
/// control target (indirect `CALL`, indirect `JMP`, or `RET`) is canonical.
///
/// Canonical memory addresses do not imply canonical pointer values read from
/// those addresses. Opt in only when the stronger precondition holds.
/// Statically known noncanonical control targets are still checked.
pub fn assume_canonical_memory_and_control_targets() -> AnalysisView {
    AnalysisView { canonical_control_targets: true, ..assume_canonical_memory() }
}

/// An x86-64 analysis lift specialized under explicit execution preconditions.
/// Retain the separate [`X86`] lift for lossless L0.
#[derive(Clone, Copy)]
pub struct AnalysisView {
    canonical_memory: bool,
    canonical_control_targets: bool,
    default_mxcsr: bool,
}

impl AnalysisView {
    pub const LOSSLESS: Self = Self {
        canonical_memory: false,
        canonical_control_targets: false,
        default_mxcsr: false,
    };

    /// Additionally assume that, at every modeled SSE floating-point instruction,
    /// MXCSR has all exception masks set, DAZ and FTZ off, and reserved bits
    /// clear. In bit terms, `MXCSR & !0x603f == 0x1f80`.
    ///
    /// This does not assume reset values for the rounding control (RC) or the
    /// sticky exception flags; both are still read from MXCSR as needed.
    /// The precondition applies at each instruction, not only at function
    /// entry. In particular, the SysV ABI alone does not require these values.
    #[must_use]
    pub fn and_default_mxcsr(mut self) -> Self {
        self.default_mxcsr = true;
        self
    }
}

use arch_common::registers::x86::*;
/// User-mode general-protection exception (#GP).
pub const GP: TrapReason = TrapReason::Arch(2);
/// Stack-segment exception (#SS).
pub const SS: TrapReason = TrapReason::Arch(3);
/// Breakpoint exception (#BP).
pub const BP: TrapReason = TrapReason::Arch(4);
/// Invalid-opcode exception (#UD).
pub const UD: TrapReason = TrapReason::Arch(5);
/// Divide error (#DE), including quotient overflow.
pub const DE: TrapReason = TrapReason::Arch(6);

/// One ordered `ReadInput` supplies architecturally undefined status bits in
/// their RFLAGS positions. A host may reject the request instead of choosing.
pub const UNDEFINED_FLAGS: u32 = 0;

/// Ordered input for an architecturally undefined integer result.
pub const UNDEFINED_RESULT: u32 = 1;

/// Decode one instruction under the same long-mode fetch checks as the lifter.
pub fn decode_instruction(w: Window<'_>) -> Result<Instruction, String> {
    if w.address.context != LONG || !canonical(w.address.pc) {
        return Err("invalid long-mode instruction address".into());
    }
    let mut decoder = Decoder::with_ip(64, w.bytes, w.address.pc, DecoderOptions::NONE);
    let inst = decoder.decode();
    if inst.is_invalid() {
        return Err(format!(
            "invalid or truncated x86 instruction at {:#x}: {:?}",
            w.address.pc,
            decoder.last_error()
        ));
    }
    if !canonical(w.address.pc.wrapping_add(inst.len() as u64 - 1)) {
        return Err("instruction fetch crosses canonical address boundary".into());
    }
    Ok(inst)
}

fn format_instruction_x86(w: Window<'_>) -> Option<(usize, String)> {
    let inst = decode_instruction(w).ok()?;
    let mut formatter = IntelFormatter::new();
    let mut text = String::new();
    formatter.format(&inst, &mut text);
    Some((inst.len(), text))
}

impl Lifter for X86 {
    fn is_ordinary_near_return(&self, bytes: &[u8]) -> bool {
        is_ordinary_near_ret_encoding(bytes)
    }
    fn register(&self, id: RegId) -> Option<RegDesc> {
        BANK.register(id)
    }
    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        format_instruction_x86(w)
    }
    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        AnalysisView::LOSSLESS.lift(w)
    }
}

impl Lifter for AnalysisView {
    fn x86_policy(&self) -> arch_common::X86LiftPolicy {
        arch_common::X86LiftPolicy {
            canonical_memory: self.canonical_memory,
            canonical_control_targets: self.canonical_control_targets,
            default_mxcsr: self.default_mxcsr,
        }
    }

    fn is_ordinary_near_return(&self, bytes: &[u8]) -> bool {
        is_ordinary_near_ret_encoding(bytes)
    }

    fn register(&self, id: RegId) -> Option<RegDesc> {
        X86.register(id)
    }

    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        format_instruction_x86(w)
    }

    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        self.lift_with(w, emit_instruction)
    }
}

fn emit_instruction(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    if i.encoding() == EncodingKind::Legacy {
        if i.has_lock_prefix()
            && !(i.op0_kind() == OpKind::Memory
                && matches!(
                    i.mnemonic(),
                    M::Add | M::Adc | M::And | M::Or | M::Xor | M::Sub
                        | M::Sbb | M::Inc | M::Dec | M::Neg | M::Not | M::Bts
                        | M::Btr | M::Btc | M::Xadd | M::Xchg | M::Cmpxchg
                        | M::Cmpxchg16b
                ))
        {
            return Ok(false);
        }
        Ok(scalar::lift(b, i)?
            || integer::lift(b, i)?
            || stack::lift(b, i)?
            || strings::lift(b, i)?
            || simd::lift(b, i)?)
    } else {
        Ok(i.encoding() == EncodingKind::VEX
            && !i.has_lock_prefix()
            && (bmi::lift(b, i)? || vex::lift(b, i)?))
    }
}

impl AnalysisView {
    // Emit guards and effects into the same SSA namespace, then attach exits and
    // provenance once. A rejected instruction discards the entire partial build.
    fn lift_with(
        self,
        w: Window<'_>,
        emit: impl FnOnce(&mut Builder, &Instruction) -> Result<bool, String>,
    ) -> Result<Lifted, String> {
        let i = decode_instruction(w)?;
        let len = i.len();
        let mut b = Builder::new(i.next_ip(), self);
        let supported = emit(&mut b, &i) == Ok(true);
        // A successful call has one final taken exit after all memory and
        // canonical-address guards. Never attach metadata to a rejected encoding.
        let block = b.current_block();
        let resume = Address { context: LONG, pc: i.next_ip() };
        let transfer = if !supported {
            Transfer::Other
        } else if i.code() == Code::Call_rel32_64 && canonical(i.near_branch_target()) {
            Transfer::DirectCall(DirectCall {
                block,
                target: Address { context: LONG, pc: i.near_branch_target() },
                original_target: None,
                resume,
            })
        } else if i.code() == Code::Call_rm64 {
            Transfer::ComputedCall(ComputedCall { block, resume })
        } else if matches!(i.code(), Code::Jmp_rel8_64 | Code::Jmp_rel32_64 | Code::Jmp_rm64)
            || i.is_jcc_short_or_near()
        {
            Transfer::Jump
        } else {
            Transfer::Other
        };
        let (blocks, fallthrough) = if supported {
            b.finish()
        } else {
            (vec![Builder::trap(TrapReason::Unimplemented)], None)
        };
        let function = Function {
            name: format!("x86_{:016x}", w.address.pc),
            params: vec![],
            returns: vec![],
            blocks,
        };
        let bundle: Bundle = vec![SourceInst {
            address: w.address,
            bytes: w.bytes[..len].into(),
        }]
        .into();
        let mut provenance = Provenance::new();
        for (n, bb) in function.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for j in 0..bb.insts.len() {
                provenance.insert(Site::Inst(id, j), bundle.clone());
            }
            provenance.insert(Site::Term(id), bundle.clone());
        }
        Ok(Lifted::new(function, provenance, len)
            .with_exits(Exits::new(transfer, [fallthrough, None]))
            .with_traps(|reason| i.code() == Code::Syscall && reason == TrapReason::Unimplemented))
    }
}
