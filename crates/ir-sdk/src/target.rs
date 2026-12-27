//! Zero-sized target markers and architecture-scoped register types.
//!
//! [`Target`] is sealed to the four concrete formats supported by `custom_ir`
//! ([`Elf64`], [`Pe64`], [`Gba`], [`N64`]). Shared x86-64 operations bound on
//! [`X86Target`] rather than inventing singleton capability traits.

pub use arch_common::target::{ExecutionPc, MachineTarget};
use ir_core::ast::{RegId, Width};

mod sealed {
    pub trait Target {}
    pub trait Register {}
}

/// Architecture-scoped register identifier tied to a [`Target`] family.
pub trait Register: sealed::Register + Copy + Eq + std::fmt::Debug {
    /// Raw register identifier within the target's register bank.
    fn id(self) -> RegId;
    /// Architectural bit width when known in the target's register bank.
    fn width(self) -> Option<Width>;
}

/// Sealed target marker binding a concrete loader format, ABI, and register type.
pub trait Target: sealed::Target + Copy + Eq + std::fmt::Debug + 'static {
    /// Register identifier type accepted by operations on this target.
    type Reg: Register;
    /// Underlying `arch_common` machine target identity.
    const MACHINE: MachineTarget;
}

/// Shared marker trait for x86-64 executable targets ([`Elf64`] and [`Pe64`]).
pub trait X86Target: Target<Reg = X86Reg> {}

/// Register identifier for x86-64 targets ([`Elf64`], [`Pe64`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct X86Reg(RegId);

impl X86Reg {
    pub const RAX: Self = Self::new(RegId(0));
    pub const RCX: Self = Self::new(RegId(1));
    pub const RDX: Self = Self::new(RegId(2));
    pub const RBX: Self = Self::new(RegId(3));
    pub const RSP: Self = Self::new(arch_common::registers::x86::RSP);
    pub const RBP: Self = Self::new(RegId(5));
    pub const RSI: Self = Self::new(RegId(6));
    pub const RDI: Self = Self::new(RegId(7));
    pub const R8: Self = Self::new(RegId(8));
    pub const R9: Self = Self::new(RegId(9));
    pub const R10: Self = Self::new(RegId(10));
    pub const R11: Self = Self::new(RegId(11));
    pub const R12: Self = Self::new(RegId(12));
    pub const R13: Self = Self::new(RegId(13));
    pub const R14: Self = Self::new(RegId(14));
    pub const R15: Self = Self::new(RegId(15));
    pub const RIP: Self = Self::new(arch_common::registers::x86::RIP);
    pub const CF: Self = Self::new(arch_common::registers::x86::CF);
    pub const PF: Self = Self::new(arch_common::registers::x86::PF);
    pub const AF: Self = Self::new(arch_common::registers::x86::AF);
    pub const ZF: Self = Self::new(arch_common::registers::x86::ZF);
    pub const SF: Self = Self::new(arch_common::registers::x86::SF);
    pub const OF: Self = Self::new(arch_common::registers::x86::OF);
    pub const MXCSR: Self = Self::new(arch_common::registers::x86::MXCSR);
    pub const DF: Self = Self::new(arch_common::registers::x86::DF);
    pub const FS_BASE: Self = Self::new(arch_common::registers::x86::FS_BASE);
    pub const GS_BASE: Self = Self::new(arch_common::registers::x86::GS_BASE);
    /// Aggregate status word view (distinct from individual flag cells `CF..OF`, `DF` in lifted IR).
    pub const RFLAGS: Self = Self::new(arch_common::registers::x86::RFLAGS);
    pub const XMM0: Self = Self::new(RegId(32));
    pub const XMM1: Self = Self::new(RegId(33));
    pub const XMM2: Self = Self::new(RegId(34));
    pub const XMM3: Self = Self::new(RegId(35));
    pub const XMM4: Self = Self::new(RegId(36));
    pub const XMM5: Self = Self::new(RegId(37));
    pub const XMM6: Self = Self::new(RegId(38));
    pub const XMM7: Self = Self::new(RegId(39));
    pub const XMM8: Self = Self::new(RegId(40));
    pub const XMM9: Self = Self::new(RegId(41));
    pub const XMM10: Self = Self::new(RegId(42));
    pub const XMM11: Self = Self::new(RegId(43));
    pub const XMM12: Self = Self::new(RegId(44));
    pub const XMM13: Self = Self::new(RegId(45));
    pub const XMM14: Self = Self::new(RegId(46));
    pub const XMM15: Self = Self::new(RegId(47));
    pub const YMM0H: Self = Self::new(RegId(48));
    pub const YMM1H: Self = Self::new(RegId(49));
    pub const YMM2H: Self = Self::new(RegId(50));
    pub const YMM3H: Self = Self::new(RegId(51));
    pub const YMM4H: Self = Self::new(RegId(52));
    pub const YMM5H: Self = Self::new(RegId(53));
    pub const YMM6H: Self = Self::new(RegId(54));
    pub const YMM7H: Self = Self::new(RegId(55));
    pub const YMM8H: Self = Self::new(RegId(56));
    pub const YMM9H: Self = Self::new(RegId(57));
    pub const YMM10H: Self = Self::new(RegId(58));
    pub const YMM11H: Self = Self::new(RegId(59));
    pub const YMM12H: Self = Self::new(RegId(60));
    pub const YMM13H: Self = Self::new(RegId(61));
    pub const YMM14H: Self = Self::new(RegId(62));
    pub const YMM15H: Self = Self::new(RegId(63));

    /// Validate `id` against the x86-64 register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::x86::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::x86` constant.
    pub(crate) const fn new(id: RegId) -> Self {
        Self(id)
    }
}

impl sealed::Register for X86Reg {}

impl Register for X86Reg {
    fn id(self) -> RegId { self.0 }
    fn width(self) -> Option<Width> { arch_common::registers::x86::BANK.width(self.0) }
}

/// Register identifier for Game Boy Advance ARM/Thumb targets ([`Gba`]).
///
/// The GBA register bank exposes individual flag cells ([`Self::N`], [`Self::Z`],
/// [`Self::C`], [`Self::V`], [`Self::T`]) rather than a packed `CPSR`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct GbaReg(RegId);

impl GbaReg {
    pub const R0: Self = Self::new(RegId(0));
    pub const R1: Self = Self::new(RegId(1));
    pub const R2: Self = Self::new(RegId(2));
    pub const R3: Self = Self::new(RegId(3));
    pub const R4: Self = Self::new(RegId(4));
    pub const R5: Self = Self::new(RegId(5));
    pub const R6: Self = Self::new(RegId(6));
    pub const R7: Self = Self::new(RegId(7));
    pub const R8: Self = Self::new(RegId(8));
    pub const R9: Self = Self::new(RegId(9));
    pub const R10: Self = Self::new(RegId(10));
    pub const R11: Self = Self::new(RegId(11));
    pub const R12: Self = Self::new(RegId(12));
    pub const SP: Self = Self::new(arch_common::registers::gba::SP);
    pub const LR: Self = Self::new(arch_common::registers::gba::LR);
    pub const PC: Self = Self::new(arch_common::registers::gba::PC);
    pub const N: Self = Self::new(arch_common::registers::gba::N);
    pub const Z: Self = Self::new(arch_common::registers::gba::Z);
    pub const C: Self = Self::new(arch_common::registers::gba::C);
    pub const V: Self = Self::new(arch_common::registers::gba::V);
    pub const T: Self = Self::new(arch_common::registers::gba::T);

    /// Validate `id` against the GBA register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::gba::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::gba` constant.
    pub(crate) const fn new(id: RegId) -> Self {
        Self(id)
    }
}

impl sealed::Register for GbaReg {}

impl Register for GbaReg {
    fn id(self) -> RegId { self.0 }
    fn width(self) -> Option<Width> { arch_common::registers::gba::BANK.width(self.0) }
}

/// Register identifier for Nintendo 64 MIPS O32 targets ([`N64`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MipsReg(RegId);

impl MipsReg {
    pub const ZERO: Self = Self::new(RegId(0));
    pub const AT: Self = Self::new(RegId(1));
    pub const V0: Self = Self::new(RegId(2));
    pub const V1: Self = Self::new(RegId(3));
    pub const A0: Self = Self::new(RegId(4));
    pub const A1: Self = Self::new(RegId(5));
    pub const A2: Self = Self::new(RegId(6));
    pub const A3: Self = Self::new(RegId(7));
    pub const T0: Self = Self::new(RegId(8));
    pub const T1: Self = Self::new(RegId(9));
    pub const T2: Self = Self::new(RegId(10));
    pub const T3: Self = Self::new(RegId(11));
    pub const T4: Self = Self::new(RegId(12));
    pub const T5: Self = Self::new(RegId(13));
    pub const T6: Self = Self::new(RegId(14));
    pub const T7: Self = Self::new(RegId(15));
    pub const S0: Self = Self::new(RegId(16));
    pub const S1: Self = Self::new(RegId(17));
    pub const S2: Self = Self::new(RegId(18));
    pub const S3: Self = Self::new(RegId(19));
    pub const S4: Self = Self::new(RegId(20));
    pub const S5: Self = Self::new(RegId(21));
    pub const S6: Self = Self::new(RegId(22));
    pub const S7: Self = Self::new(RegId(23));
    pub const T8: Self = Self::new(RegId(24));
    pub const T9: Self = Self::new(RegId(25));
    pub const K0: Self = Self::new(RegId(26));
    pub const K1: Self = Self::new(RegId(27));
    pub const GP: Self = Self::new(RegId(28));
    pub const SP: Self = Self::new(RegId(29));
    pub const FP: Self = Self::new(RegId(30));
    pub const RA: Self = Self::new(RegId(31));
    pub const HI: Self = Self::new(arch_common::registers::mips::HI);
    pub const LO: Self = Self::new(arch_common::registers::mips::LO);
    pub const PC: Self = Self::new(arch_common::registers::mips::PC);
    pub const F0: Self = Self::new(RegId(35));
    pub const F1: Self = Self::new(RegId(36));
    pub const F2: Self = Self::new(RegId(37));
    pub const F3: Self = Self::new(RegId(38));
    pub const F4: Self = Self::new(RegId(39));
    pub const F5: Self = Self::new(RegId(40));
    pub const F6: Self = Self::new(RegId(41));
    pub const F7: Self = Self::new(RegId(42));
    pub const F8: Self = Self::new(RegId(43));
    pub const F9: Self = Self::new(RegId(44));
    pub const F10: Self = Self::new(RegId(45));
    pub const F11: Self = Self::new(RegId(46));
    pub const F12: Self = Self::new(RegId(47));
    pub const F13: Self = Self::new(RegId(48));
    pub const F14: Self = Self::new(RegId(49));
    pub const F15: Self = Self::new(RegId(50));
    pub const F16: Self = Self::new(RegId(51));
    pub const F17: Self = Self::new(RegId(52));
    pub const F18: Self = Self::new(RegId(53));
    pub const F19: Self = Self::new(RegId(54));
    pub const F20: Self = Self::new(RegId(55));
    pub const F21: Self = Self::new(RegId(56));
    pub const F22: Self = Self::new(RegId(57));
    pub const F23: Self = Self::new(RegId(58));
    pub const F24: Self = Self::new(RegId(59));
    pub const F25: Self = Self::new(RegId(60));
    pub const F26: Self = Self::new(RegId(61));
    pub const F27: Self = Self::new(RegId(62));
    pub const F28: Self = Self::new(RegId(63));
    pub const F29: Self = Self::new(RegId(64));
    pub const F30: Self = Self::new(RegId(65));
    pub const F31: Self = Self::new(RegId(66));
    pub const FCSR: Self = Self::new(arch_common::registers::mips::FCSR);

    /// Validate `id` against the VR4300 register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::mips::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::mips` constant.
    pub(crate) const fn new(id: RegId) -> Self {
        Self(id)
    }
}

impl sealed::Register for MipsReg {}

impl Register for MipsReg {
    fn id(self) -> RegId { self.0 }
    fn width(self) -> Option<Width> { arch_common::registers::mips::BANK.width(self.0) }
}

/// x86-64 SysV ELF executable target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Elf64;

/// x86-64 Win64 PE32+ executable target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Pe64;

/// Game Boy Advance ROM target (ARM/Thumb AAPCS).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Gba;

/// Nintendo 64 ROM target (big-endian VR4300 O32).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct N64;

impl sealed::Target for Elf64 {}
impl sealed::Target for Pe64 {}
impl sealed::Target for Gba {}
impl sealed::Target for N64 {}

impl Target for Elf64 {
    type Reg = X86Reg;
    const MACHINE: MachineTarget = MachineTarget::X86_SYSV;
}

impl Target for Pe64 {
    type Reg = X86Reg;
    const MACHINE: MachineTarget = MachineTarget::X86_WIN64;
}

impl Target for Gba {
    type Reg = GbaReg;
    const MACHINE: MachineTarget = MachineTarget::GBA;
}

impl Target for N64 {
    type Reg = MipsReg;
    const MACHINE: MachineTarget = MachineTarget::MIPS_O32;
}

impl X86Target for Elf64 {}
impl X86Target for Pe64 {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn named_register_constants_round_trip_with_known_widths() {
        let x86_all = [
            (X86Reg::RAX, "rax"),
            (X86Reg::RCX, "rcx"),
            (X86Reg::RDX, "rdx"),
            (X86Reg::RBX, "rbx"),
            (X86Reg::RSP, "rsp"),
            (X86Reg::RBP, "rbp"),
            (X86Reg::RSI, "rsi"),
            (X86Reg::RDI, "rdi"),
            (X86Reg::R8, "r8"),
            (X86Reg::R9, "r9"),
            (X86Reg::R10, "r10"),
            (X86Reg::R11, "r11"),
            (X86Reg::R12, "r12"),
            (X86Reg::R13, "r13"),
            (X86Reg::R14, "r14"),
            (X86Reg::R15, "r15"),
            (X86Reg::RIP, "rip"),
            (X86Reg::CF, "cf"),
            (X86Reg::PF, "pf"),
            (X86Reg::AF, "af"),
            (X86Reg::ZF, "zf"),
            (X86Reg::SF, "sf"),
            (X86Reg::OF, "of"),
            (X86Reg::MXCSR, "mxcsr"),
            (X86Reg::DF, "df"),
            (X86Reg::FS_BASE, "fs_base"),
            (X86Reg::GS_BASE, "gs_base"),
            (X86Reg::RFLAGS, "rflags"),
            (X86Reg::XMM0, "xmm0"),
            (X86Reg::XMM1, "xmm1"),
            (X86Reg::XMM2, "xmm2"),
            (X86Reg::XMM3, "xmm3"),
            (X86Reg::XMM4, "xmm4"),
            (X86Reg::XMM5, "xmm5"),
            (X86Reg::XMM6, "xmm6"),
            (X86Reg::XMM7, "xmm7"),
            (X86Reg::XMM8, "xmm8"),
            (X86Reg::XMM9, "xmm9"),
            (X86Reg::XMM10, "xmm10"),
            (X86Reg::XMM11, "xmm11"),
            (X86Reg::XMM12, "xmm12"),
            (X86Reg::XMM13, "xmm13"),
            (X86Reg::XMM14, "xmm14"),
            (X86Reg::XMM15, "xmm15"),
            (X86Reg::YMM0H, "ymm0h"),
            (X86Reg::YMM1H, "ymm1h"),
            (X86Reg::YMM2H, "ymm2h"),
            (X86Reg::YMM3H, "ymm3h"),
            (X86Reg::YMM4H, "ymm4h"),
            (X86Reg::YMM5H, "ymm5h"),
            (X86Reg::YMM6H, "ymm6h"),
            (X86Reg::YMM7H, "ymm7h"),
            (X86Reg::YMM8H, "ymm8h"),
            (X86Reg::YMM9H, "ymm9h"),
            (X86Reg::YMM10H, "ymm10h"),
            (X86Reg::YMM11H, "ymm11h"),
            (X86Reg::YMM12H, "ymm12h"),
            (X86Reg::YMM13H, "ymm13h"),
            (X86Reg::YMM14H, "ymm14h"),
            (X86Reg::YMM15H, "ymm15h"),
        ];
        for (reg, expected_name) in x86_all {
            assert_eq!(X86Reg::from_id(reg.id()), Some(reg));
            assert!(reg.width().is_some(), "missing width for {expected_name}");
            assert_eq!(
                arch_common::registers::x86::BANK.name(reg.id()),
                Some(expected_name)
            );
        }

        let gba_all = [
            (GbaReg::R0, "r0"),
            (GbaReg::R1, "r1"),
            (GbaReg::R2, "r2"),
            (GbaReg::R3, "r3"),
            (GbaReg::R4, "r4"),
            (GbaReg::R5, "r5"),
            (GbaReg::R6, "r6"),
            (GbaReg::R7, "r7"),
            (GbaReg::R8, "r8"),
            (GbaReg::R9, "r9"),
            (GbaReg::R10, "r10"),
            (GbaReg::R11, "r11"),
            (GbaReg::R12, "r12"),
            (GbaReg::SP, "sp"),
            (GbaReg::LR, "lr"),
            (GbaReg::PC, "pc"),
            (GbaReg::N, "n"),
            (GbaReg::Z, "z"),
            (GbaReg::C, "c"),
            (GbaReg::V, "v"),
            (GbaReg::T, "t"),
        ];
        for (reg, expected_name) in gba_all {
            assert_eq!(GbaReg::from_id(reg.id()), Some(reg));
            assert!(reg.width().is_some(), "missing width for {expected_name}");
            assert_eq!(
                arch_common::registers::gba::BANK.name(reg.id()),
                Some(expected_name)
            );
        }

        let mips_all = [
            (MipsReg::ZERO, "$zero"),
            (MipsReg::AT, "$at"),
            (MipsReg::V0, "$v0"),
            (MipsReg::V1, "$v1"),
            (MipsReg::A0, "$a0"),
            (MipsReg::A1, "$a1"),
            (MipsReg::A2, "$a2"),
            (MipsReg::A3, "$a3"),
            (MipsReg::T0, "$t0"),
            (MipsReg::T1, "$t1"),
            (MipsReg::T2, "$t2"),
            (MipsReg::T3, "$t3"),
            (MipsReg::T4, "$t4"),
            (MipsReg::T5, "$t5"),
            (MipsReg::T6, "$t6"),
            (MipsReg::T7, "$t7"),
            (MipsReg::S0, "$s0"),
            (MipsReg::S1, "$s1"),
            (MipsReg::S2, "$s2"),
            (MipsReg::S3, "$s3"),
            (MipsReg::S4, "$s4"),
            (MipsReg::S5, "$s5"),
            (MipsReg::S6, "$s6"),
            (MipsReg::S7, "$s7"),
            (MipsReg::T8, "$t8"),
            (MipsReg::T9, "$t9"),
            (MipsReg::K0, "$k0"),
            (MipsReg::K1, "$k1"),
            (MipsReg::GP, "$gp"),
            (MipsReg::SP, "$sp"),
            (MipsReg::FP, "$fp"),
            (MipsReg::RA, "$ra"),
            (MipsReg::HI, "$hi"),
            (MipsReg::LO, "$lo"),
            (MipsReg::PC, "$pc"),
            (MipsReg::F0, "$f0"),
            (MipsReg::F1, "$f1"),
            (MipsReg::F2, "$f2"),
            (MipsReg::F3, "$f3"),
            (MipsReg::F4, "$f4"),
            (MipsReg::F5, "$f5"),
            (MipsReg::F6, "$f6"),
            (MipsReg::F7, "$f7"),
            (MipsReg::F8, "$f8"),
            (MipsReg::F9, "$f9"),
            (MipsReg::F10, "$f10"),
            (MipsReg::F11, "$f11"),
            (MipsReg::F12, "$f12"),
            (MipsReg::F13, "$f13"),
            (MipsReg::F14, "$f14"),
            (MipsReg::F15, "$f15"),
            (MipsReg::F16, "$f16"),
            (MipsReg::F17, "$f17"),
            (MipsReg::F18, "$f18"),
            (MipsReg::F19, "$f19"),
            (MipsReg::F20, "$f20"),
            (MipsReg::F21, "$f21"),
            (MipsReg::F22, "$f22"),
            (MipsReg::F23, "$f23"),
            (MipsReg::F24, "$f24"),
            (MipsReg::F25, "$f25"),
            (MipsReg::F26, "$f26"),
            (MipsReg::F27, "$f27"),
            (MipsReg::F28, "$f28"),
            (MipsReg::F29, "$f29"),
            (MipsReg::F30, "$f30"),
            (MipsReg::F31, "$f31"),
            (MipsReg::FCSR, "$fcsr"),
        ];
        for (reg, expected_name) in mips_all {
            assert_eq!(MipsReg::from_id(reg.id()), Some(reg));
            assert!(reg.width().is_some(), "missing width for {expected_name}");
            assert_eq!(
                arch_common::registers::mips::BANK.name(reg.id()),
                Some(expected_name)
            );
        }
    }
}
