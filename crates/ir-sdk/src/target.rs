//! Zero-sized target markers and architecture-scoped register types.
//!
//! [`Target`] is sealed to the four concrete formats supported by `custom_ir`
//! ([`Elf64`], [`Pe64`], [`Gba`], [`N64`]). Shared x86-64 operations bound on
//! [`X86Target`] rather than inventing singleton capability traits.

use arch_common::target::MachineTarget;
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
    /// Validate `id` against the x86-64 register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::x86::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::x86` constant.
    #[allow(dead_code)]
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
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct GbaReg(RegId);

impl GbaReg {
    /// Validate `id` against the GBA register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::gba::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::gba` constant.
    #[allow(dead_code)]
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
    /// Validate `id` against the VR4300 register bank.
    pub fn from_id(id: RegId) -> Option<Self> {
        arch_common::registers::mips::BANK.width(id).map(|_| Self(id))
    }

    /// Construct from a known `arch_common::registers::mips` constant.
    #[allow(dead_code)]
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
