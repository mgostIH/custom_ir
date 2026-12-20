//! Machine calling conventions. Structural descriptions need not denote a machine.
use crate::{Abi, registers::{gba, mips, x86}};
use ir_core::ast::{Endian, RegId, Width};

/// SysV AMD64 integer and SSE register lanes, without source-level classification
/// of aggregate arguments.
/// Includes Linux/SysV user-mode thread-pointer preservation (`x86::FS_BASE`)
/// across ABI-conforming calls. `x86::GS_BASE` is not reserved by the psABI and is
/// application-controlled in Linux user mode (`WRGSBASE`, `arch_prctl`), so a
/// call may change it.
pub const SYSV: crate::Abi<'static> = crate::Abi {
    name: "sysv",
    stack_pointer: x86::RSP,
    program_counter: Some(x86::RIP),
    stack_alignment: 8,
    // SysV and Win64 align the stack before CALL pushes the return word.
    entry_stack: Some(crate::StackCongruence { modulus: 16, residue: 8 }),
    open_call_flags: &[x86::CF, x86::ZF, x86::SF, x86::OF, x86::PF, x86::AF],
    call_return_stack_adjust: 8,
    call_stack_home: 0,
    pointer_width: Width::B64,
    pointer_displacement: crate::PointerDisplacement::Native,
    return_address: crate::ReturnAddress::Stack { context: x86::LONG, endian: Endian::Little },
    literal_pool_address: None,
    code_pointer: crate::CodePointerKind::X86Long,
    args: &[RegId(7), RegId(6), RegId(2), RegId(1), RegId(8), RegId(9)],
    results: &[RegId(0), RegId(2)],
    fp_args: &[RegId(32), RegId(33), RegId(34), RegId(35), RegId(36), RegId(37), RegId(38), RegId(39)],
    fp_results: &[RegId(32), RegId(33)],
    arg_banks: crate::ArgBankLayout::Independent,
    callee_saved: &[
        RegId(3),
        RegId(4),
        RegId(5),
        RegId(12),
        RegId(13),
        RegId(14),
        RegId(15),
        x86::FS_BASE,
    ],
};

/// Windows x64 positional integer and SSE register lanes. In the legacy SSE profile the nonvolatile
/// vector registers are the 128-bit XMM6–XMM15. `x86::GS_BASE` preserves the
/// Windows user-mode thread pointer across ABI-conforming calls.
pub const WIN64: crate::Abi<'static> = crate::Abi {
    name: "win64",
    call_stack_home: 32,
    args: &[RegId(1), RegId(2), RegId(8), RegId(9)],
    results: &[RegId(0)],
    fp_args: &[RegId(32), RegId(33), RegId(34), RegId(35)],
    fp_results: &[RegId(32)],
    arg_banks: crate::ArgBankLayout::PositionalPaired,
    callee_saved: &[
        RegId(3),
        x86::RSP,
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
        x86::GS_BASE,
    ],
    ..SYSV
};

pub const AAPCS: crate::Abi<'static> = crate::Abi {
    name: "aapcs",
    stack_pointer: gba::SP,
    program_counter: Some(gba::PC),
    stack_alignment: 8,
    entry_stack: None,
    open_call_flags: &[gba::C, gba::Z, gba::N, gba::V],
    call_return_stack_adjust: 0,
    call_stack_home: 0,
    pointer_width: Width::B32,
    pointer_displacement: crate::PointerDisplacement::Native,
    return_address: crate::ReturnAddress::Interwork { reg: gba::LR },
    literal_pool_address: Some(crate::LiteralPoolKind::GbaPcRelativeWord),
    code_pointer: crate::CodePointerKind::GbaInterwork,
    args: &[RegId(0), RegId(1), RegId(2), RegId(3)],
    results: &[RegId(0), RegId(1)],
    fp_args: &[],
    fp_results: &[],
    arg_banks: crate::ArgBankLayout::Independent,
    callee_saved: &[
        RegId(4),
        RegId(5),
        RegId(6),
        RegId(7),
        RegId(8),
        RegId(9),
        RegId(10),
        RegId(11),
        gba::SP,
    ],
};

/// O32 argument registers and stack layout, viewed through the CPU's 64-bit registers.
/// Pointers in this ABI are sign-extended words, not arbitrary 64-bit mips::C pointers. `$gp`
/// is caller-saved under O32 PIC. `$ra` is written by link instructions, before the slot.
/// An O32 `sw`/`lw` spill round trip preserves the low word of a GPR and
/// sign-extends it; it does not preserve arbitrary 64-bit entry data.
pub const O32: Abi<'static> = Abi {
    name: "o32",
    stack_pointer: RegId(29),
    program_counter: Some(mips::PC),
    stack_alignment: 8,
    entry_stack: None,
    open_call_flags: &[],
    call_return_stack_adjust: 0,
    pointer_width: Width::B64,
    pointer_displacement: crate::PointerDisplacement::SignExtended(Width::B32),
    call_stack_home: 16,
    return_address: crate::ReturnAddress::Link { reg: RegId(31), contexts: &[mips::MIPS, mips::MIPS_FR1] },
    literal_pool_address: None,
    code_pointer: crate::CodePointerKind::MipsO32,
    args: &[RegId(4), RegId(5), RegId(6), RegId(7)],
    results: &[RegId(2), RegId(3)],
    // In FR=0 each even cell holds both halves of a double; the odd names
    // alias the upper halves rather than adding separate O32 lanes.
    fp_args: &[RegId(mips::FPR0.0 + 12), RegId(mips::FPR0.0 + 14)],
    fp_results: &[mips::FPR0, RegId(mips::FPR0.0 + 2)],
    arg_banks: crate::ArgBankLayout::LeadingFpPrefix,
    callee_saved: &[
        RegId(16),
        RegId(17),
        RegId(18),
        RegId(19),
        RegId(20),
        RegId(21),
        RegId(22),
        RegId(23),
        RegId(29),
        RegId(30),
    ],
};
