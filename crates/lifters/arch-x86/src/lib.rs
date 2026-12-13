//! A 48-bit canonical x86-64 user-mode profile with legacy SSE. Exceptions during
//! memory translation remain host events. Unsupported encodings trap before architectural writes.
use arch_common::{Lifted, Lifter, RegDesc, Window};
use build::Builder;
use iced_x86::{Code, Decoder, DecoderOptions, EncodingKind, Mnemonic as M, OpKind};
use ir_core::{ast::*, provenance::*};
mod build;
mod float;
mod integer;
mod packed;
mod leaf;
mod scalar;
mod shift;
mod simd;
mod stack;
mod strings;

pub use leaf::{LeafExit, win64_leaf};

/// Consecutive long-mode instruction starts from a trusted function entry.
/// Stop on invalid encodings; do not resynchronize at a guessed destination.
pub fn instruction_starts(bytes: &[u8], entry: u64) -> impl Iterator<Item = u64> + '_ {
    Decoder::with_ip(64, bytes, entry, DecoderOptions::NONE).into_iter()
        .map_while(|inst| (!inst.is_invalid()).then(|| inst.ip()))
}

/// Check a tail transfer against one jump, not the implicit fallthrough
/// of an unrelated instruction. Either arm of a conditional may be linked.
/// For register/memory jumps the destination comes from the supplied L1.
pub fn matches_tail_jump(source: &SourceInst, target: Address) -> bool {
    if target.context != LONG || !canonical(target.pc) { return false; }
    let inst = Decoder::with_ip(64, &source.bytes, source.address.pc, DecoderOptions::NONE).decode();
    inst.len() == source.bytes.len() && (
        matches!(inst.code(), Code::Jmp_rel8_64 | Code::Jmp_rel32_64) && target.pc == inst.near_branch_target()
        || inst.is_jcc_short_or_near() && (target.pc == inst.near_branch_target() || target.pc == inst.next_ip())
        || inst.code() == Code::Jmp_rm64
    )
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
    const LOSSLESS: Self = Self {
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

/// Contexts are local to the selected architecture and address space.
pub const LONG: ContextId = ContextId(0);
pub const RIP: RegId = RegId(16);
pub const CF: RegId = RegId(17);
pub const PF: RegId = RegId(18);
pub const AF: RegId = RegId(19);
pub const ZF: RegId = RegId(20);
pub const SF: RegId = RegId(21);
pub const OF: RegId = RegId(22);
pub const MXCSR: RegId = RegId(23);
/// RFLAGS direction flag, used by string instructions.
pub const DF: RegId = RegId(24);
/// Linear-address base of the FS segment.
pub const FS_BASE: RegId = RegId(25);
/// Linear-address base of the GS segment.
pub const GS_BASE: RegId = RegId(26);
/// User-mode general-protection exception (#GP).
pub const GP: TrapReason = TrapReason::Arch(2);
pub const RSP: RegId = RegId(4);
pub const fn canonical(address: u64) -> bool {
    ((address << 16) as i64 >> 16) as u64 == address
}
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

/// SysV AMD64 integer and SSE register lanes, without source-level classification
/// of aggregate arguments.
/// Includes Linux/SysV user-mode thread-pointer preservation (`FS_BASE`)
/// across ABI-conforming calls. `GS_BASE` is not reserved by the psABI and is
/// application-controlled in Linux user mode (`WRGSBASE`, `arch_prctl`), so a
/// call may change it.
pub const SYSV: arch_common::Abi<'static> = arch_common::Abi {
    name: "sysv",
    stack_pointer: RSP,
    program_counter: Some(RIP),
    stack_alignment: 8,
    call_return_stack_adjust: 8,
    call_stack_home: 0,
    pointer_width: Width::B64,
    pointer_displacement: arch_common::PointerDisplacement::Native,
    return_address: arch_common::ReturnAddress::Stack { context: LONG, endian: Endian::Little },
    literal_pool_address: None,
    code_pointer: long_mode_code_pointer,
    args: &[RegId(7), RegId(6), RegId(2), RegId(1), RegId(8), RegId(9)],
    results: &[RegId(0), RegId(2)],
    fp_args: &[RegId(32), RegId(33), RegId(34), RegId(35), RegId(36), RegId(37), RegId(38), RegId(39)],
    fp_results: &[RegId(32), RegId(33)],
    arg_banks: arch_common::ArgBankLayout::Independent,
    callee_saved: &[
        RegId(3),
        RegId(4),
        RegId(5),
        RegId(12),
        RegId(13),
        RegId(14),
        RegId(15),
        FS_BASE,
    ],
};

/// Windows x64 positional integer and SSE register lanes. In the legacy SSE profile the nonvolatile
/// vector registers are the 128-bit XMM6–XMM15. `GS_BASE` preserves the
/// Windows user-mode thread pointer across ABI-conforming calls.
pub const WIN64: arch_common::Abi<'static> = arch_common::Abi {
    name: "win64",
    call_stack_home: 32,
    args: &[RegId(1), RegId(2), RegId(8), RegId(9)],
    results: &[RegId(0)],
    fp_args: &[RegId(32), RegId(33), RegId(34), RegId(35)],
    fp_results: &[RegId(32)],
    arg_banks: arch_common::ArgBankLayout::PositionalPaired,
    callee_saved: &[
        RegId(3),
        RSP,
        RegId(5),
        RegId(6),
        RegId(7),
        RegId(12),
        RegId(13),
        RegId(14),
        RegId(15),
        RegId(38),
        RegId(39),
        RegId(40),
        RegId(41),
        RegId(42),
        RegId(43),
        RegId(44),
        RegId(45),
        RegId(46),
        RegId(47),
        GS_BASE,
    ],
    ..SYSV
};

/// A long-mode code pointer: any canonical 64-bit address (instructions are byte-aligned).
fn long_mode_code_pointer(value: u64) -> Option<ir_core::provenance::Address> {
    canonical(value).then_some(ir_core::provenance::Address { context: LONG, pc: value })
}
/// Full long-mode physical register bank used by receipt body models.
pub fn registers() -> impl Iterator<Item = (RegId, Width)> {
    (0..=47).map(RegId).filter_map(|reg| Some((reg, X86.register(reg)?.width)))
}

impl Lifter for X86 {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        const NAMES: [&str; 24] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15", "rip", "cf", "pf", "af", "zf", "sf", "of", "mxcsr",
        ];
        const XMM: [&str; 16] = [
            "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
            "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ];
        let (width, name) = match id.0 {
            0..=16 => (Width::B64, NAMES[id.0 as usize]),
            17..=22 => (Width::B1, NAMES[id.0 as usize]),
            23 => (Width::B32, "mxcsr"),
            24 => (Width::B1, "df"),
            25 => (Width::B64, "fs_base"),
            26 => (Width::B64, "gs_base"),
            32..=47 => (Width::new(128)?, XMM[id.0 as usize - 32]),
            _ => return None,
        };
        Some(RegDesc { id, width, name })
    }

    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        AnalysisView::LOSSLESS.lift(w)
    }
}

impl Lifter for AnalysisView {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        X86.register(id)
    }

    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        if w.address.context != LONG || !canonical(w.address.pc) {
            return Err("invalid long-mode instruction address".into());
        }
        let mut decoder = Decoder::with_ip(64, w.bytes, w.address.pc, DecoderOptions::NONE);
        let i = decoder.decode();
        if i.is_invalid() {
            return Err(format!(
                "invalid or truncated x86 instruction at {:#x}: {:?}",
                w.address.pc,
                decoder.last_error()
            ));
        }
        let len = i.len();
        if !canonical(w.address.pc.wrapping_add(len as u64 - 1)) {
            return Err("instruction fetch crosses canonical address boundary".into());
        }
        let mut b = Builder::new(i.next_ip(), *self);
        let supported =
            i.encoding() == EncodingKind::Legacy
                && (!i.has_lock_prefix()
                    || (i.op0_kind() == OpKind::Memory
                        && matches!(
                            i.mnemonic(),
                            M::Add | M::Adc | M::And | M::Or | M::Xor | M::Sub
                                | M::Sbb | M::Inc | M::Dec | M::Neg | M::Not | M::Bts
                                | M::Btr | M::Btc | M::Xadd | M::Xchg | M::Cmpxchg
                        )))
                && (|| -> Result<bool, String> {
                    Ok(scalar::lift(&mut b, &i)?
                        || integer::lift(&mut b, &i)?
                        || stack::lift(&mut b, &i)?
                        || strings::lift(&mut b, &i)?
                        || simd::lift(&mut b, &i)?)
                })() == Ok(true);
        // A successful call has one final taken exit after all memory and
        // canonical-address guards. Never attach metadata to a rejected encoding.
        let direct_call = (supported
            && i.code() == Code::Call_rel32_64
            && canonical(i.near_branch_target()))
        .then(|| arch_common::DirectCall {
            block: b.current_block(),
            target: Address {
                context: LONG,
                pc: i.near_branch_target(),
            },
            resume: Address {
                context: LONG,
                pc: i.next_ip(),
            },
        });
        let computed_call = (supported && i.code() == Code::Call_rm64)
            .then(|| arch_common::ComputedCall {
                block: b.current_block(),
                resume: Address {
                    context: LONG,
                    pc: i.next_ip(),
                },
            });
        let function = Function {
            name: format!("x86_{:016x}", w.address.pc),
            params: vec![],
            returns: vec![],
            blocks: if supported {
                b.finish()
            } else {
                vec![Builder::trap(TrapReason::Unimplemented)]
            },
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
            .with_direct_call(direct_call)
            .with_computed_call(computed_call))
    }
}
