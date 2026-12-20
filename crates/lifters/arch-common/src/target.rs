//! Closed target identities and project admission policy.

use std::{fmt, str::FromStr};

use ir_core::ast::{ContextId, Endian, Width};

use ir_core::provenance::Address;
use crate::{Abi, abi, coord::CoordError, registers};

macro_rules! identity {
    ($name:ident, $error:literal, $($variant:ident => $text:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub enum $name { $($variant),+ }

        impl $name {
            pub const fn as_str(self) -> &'static str {
                match self { $(Self::$variant => $text),+ }
            }
        }

        impl FromStr for $name {
            type Err = &'static str;

            fn from_str(text: &str) -> Result<Self, Self::Err> {
                match text { $($text => Ok(Self::$variant),)+ _ => Err($error) }
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(self.as_str()) }
        }
    };
}

identity!(Isa, "unsupported ISA", X86_64 => "x86", Gba => "gba", MipsO32 => "mips");
identity!(BinaryFormat, "unsupported binary format",
    Elf => "elf", Pe => "pe", N64 => "n64", GbaRom => "gba-rom", Raw => "raw",
);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetProfile {
    isa: Isa,
    format: BinaryFormat,
    endian: Endian,
    register_pointer_width: Width,
    stored_pointer_bytes: u16,
}

impl TargetProfile {
    pub const fn x86_64_elf() -> Self { Self::new(Isa::X86_64, BinaryFormat::Elf) }
    pub const fn x86_64_pe() -> Self { Self::new(Isa::X86_64, BinaryFormat::Pe) }
    pub const fn gba_rom() -> Self { Self::new(Isa::Gba, BinaryFormat::GbaRom) }
    pub const fn mips_o32_n64() -> Self { Self::new(Isa::MipsO32, BinaryFormat::N64) }

    pub const fn for_format(isa: Isa, format: BinaryFormat) -> Option<Self> {
        match (isa, format) {
            (Isa::X86_64, BinaryFormat::Elf | BinaryFormat::Pe)
            | (Isa::Gba, BinaryFormat::GbaRom)
            | (Isa::MipsO32, BinaryFormat::N64)
            | (_, BinaryFormat::Raw) => Some(Self::new(isa, format)),
            _ => None,
        }
    }

    const fn new(isa: Isa, format: BinaryFormat) -> Self {
        let (endian, register_pointer_width, stored_pointer_bytes) = match isa {
            Isa::X86_64 => (Endian::Little, Width::B64, 8),
            Isa::Gba => (Endian::Little, Width::B32, 4),
            Isa::MipsO32 => (Endian::Big, Width::B64, 4),
        };
        Self { isa, format, endian, register_pointer_width, stored_pointer_bytes }
    }

    pub const fn isa(&self) -> Isa { self.isa }
    pub const fn format(&self) -> BinaryFormat { self.format }
    pub const fn endian(&self) -> Endian { self.endian }
    pub const fn register_pointer_width(&self) -> Width { self.register_pointer_width }
    pub const fn stored_pointer_bytes(&self) -> u16 { self.stored_pointer_bytes }

    /// Validate an already-selected execution PC, not an ABI pointer or return token.
    /// The VR4300 lifter preserves every word-aligned 64-bit PC in FR0 and FR1.
    pub fn canonicalize_pc(&self, context: ContextId, raw: u64) -> Result<(ContextId, u64), CoordError> {
        let isa = self.isa;
        let alignment = match (isa, context.0) {
            (Isa::X86_64, 0) => 1,
            (Isa::Gba, 0) | (Isa::MipsO32, 0 | 1) => 4,
            (Isa::Gba, 1) => 2,
            _ => return Err(CoordError::InvalidContext { isa, context }),
        };
        let canonical = match isa {
            Isa::X86_64 => registers::x86::canonical(raw),
            Isa::Gba => u32::try_from(raw).is_ok(),
            Isa::MipsO32 => true,
        };
        if !canonical { return Err(CoordError::NonCanonicalAddress { isa, pc: raw }); }
        if !raw.is_multiple_of(alignment) {
            return Err(CoordError::MisalignedPc { isa, context, pc: raw });
        }
        Ok((context, raw))
    }

    /// Decode a pointer according to the lifter ABI. Unlike a GBA `BX LR`
    /// return token, an ARM code pointer with bit 1 set is rejected, not masked.
    /// MIPS O32 pointers use 32-bit sign extension and the default FR0 context.
    pub fn decode_code_pointer(&self, raw: u64) -> Result<(ContextId, u64), CoordError> {
        match self.isa {
            Isa::Gba => self.canonicalize_pc(ContextId((raw & 1) as u32), raw & !1),
            Isa::X86_64 => self.canonicalize_pc(ContextId(0), raw),
            Isa::MipsO32 => {
                let pc = i64::from(raw as u32 as i32) as u64;
                if raw > u64::from(u32::MAX) && raw != pc {
                    return Err(CoordError::NonCanonicalAddress { isa: self.isa, pc: raw });
                }
                let (context, _) = self.canonicalize_pc(ContextId(0), raw)?;
                Ok((context, pc))
            }
        }
    }
}

identity!(AbiId, "unsupported ABI", SysV => "sysv", Win64 => "win64", Aapcs => "aapcs", O32 => "o32");

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetError {
    IncompatibleAbi { profile: TargetProfile, abi: AbiId },
    InvalidPc(CoordError),
    InvalidContinuation,
}

impl fmt::Display for TargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IncompatibleAbi { profile, abi } => write!(f, "incompatible ABI {abi} for {}/{}", profile.isa(), profile.format()),
            Self::InvalidPc(e) => e.fmt(f),
            Self::InvalidContinuation => f.write_str("invalid machine continuation"),
        }
    }
}
impl std::error::Error for TargetError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionPc(Address);
impl ExecutionPc {
    pub const fn address(self) -> Address { self.0 }
}

/// Stored words and return tokens are different coordinate spaces.
/// ```compile_fail
/// use arch_common::target::*;
/// fn confuse(p: StoredCodePointer) -> ReturnToken { p }
/// ```
/// ```
/// use arch_common::target::*;
/// fn decode(t: MachineTarget, p: StoredCodePointer) -> ExecutionPc {
///     t.decode_pointer(p).expect("valid pointer")
/// }
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StoredCodePointer(u64);
impl StoredCodePointer {
    pub const fn raw(self) -> u64 { self.0 }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReturnToken(pub(crate) u64);
impl ReturnToken {
    pub const fn raw(self) -> u64 { self.0 }
}

/// Only compatible image and ABI pairs can be bound.
/// ```compile_fail
/// use arch_common::target::*;
/// fn forge(t: MachineTarget) -> MachineTarget {
///     MachineTarget { abi: AbiId::Win64, ..t }
/// }
/// ```
/// ```
/// use arch_common::target::*;
/// let t = MachineTarget::bind(TargetProfile::x86_64_pe(), AbiId::Win64).expect("PE");
/// assert_eq!(t.abi().name, "win64");
/// ```
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MachineTarget {
    profile: TargetProfile,
    abi: AbiId,
}

impl MachineTarget {
    pub const X86_SYSV: Self = Self { profile: TargetProfile::x86_64_elf(), abi: AbiId::SysV };
    pub const X86_WIN64: Self = Self { profile: TargetProfile::x86_64_pe(), abi: AbiId::Win64 };
    pub const GBA: Self = Self { profile: TargetProfile::gba_rom(), abi: AbiId::Aapcs };
    pub const MIPS_O32: Self = Self { profile: TargetProfile::mips_o32_n64(), abi: AbiId::O32 };

    pub fn bind(profile: TargetProfile, abi: AbiId) -> Result<Self, TargetError> {
        let concrete = match abi {
            AbiId::SysV => Self::X86_SYSV,
            AbiId::Win64 => Self::X86_WIN64,
            AbiId::Aapcs => Self::GBA,
            AbiId::O32 => Self::MIPS_O32,
        };
        if profile == concrete.profile || (profile.format == BinaryFormat::Raw && profile.isa == concrete.profile.isa) {
            Ok(Self { profile, abi })
        } else {
            Err(TargetError::IncompatibleAbi { profile, abi })
        }
    }

    pub const fn profile(self) -> TargetProfile { self.profile }
    pub const fn identity(self) -> (&'static str, &'static str) {
        (self.profile.isa.as_str(), self.abi.as_str())
    }
    pub const fn abi_id(self) -> AbiId { self.abi }
    pub const fn abi(self) -> &'static Abi<'static> {
        match self.abi {
            AbiId::SysV => &abi::SYSV,
            AbiId::Win64 => &abi::WIN64,
            AbiId::Aapcs => &abi::AAPCS,
            AbiId::O32 => &abi::O32,
        }
    }
    pub const fn bank(self) -> &'static registers::RegisterBank {
        match self.profile.isa {
            Isa::X86_64 => &registers::x86::BANK,
            Isa::Gba => &registers::gba::BANK,
            Isa::MipsO32 => &registers::mips::BANK,
        }
    }
    pub fn pc(self, context: ContextId, raw: u64) -> Result<ExecutionPc, CoordError> {
        let (context, pc) = self.profile.canonicalize_pc(context, raw)?;
        Ok(ExecutionPc(Address { context, pc }))
    }
    pub fn stored_pointer(self, raw: u64) -> Result<StoredCodePointer, CoordError> {
        self.profile.decode_code_pointer(raw)?;
        Ok(StoredCodePointer(raw))
    }
    pub fn decode_pointer(self, pointer: StoredCodePointer) -> Result<ExecutionPc, CoordError> {
        let (context, pc) = self.profile.decode_code_pointer(pointer.raw())?;
        Ok(ExecutionPc(Address { context, pc }))
    }
}

impl Isa {
    /// x86 declarations contain absolute import PCs tied to the loader placement.
    pub const fn requires_load_base_for_declared_contracts(self) -> bool {
        matches!(self, Self::X86_64)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProjectPolicy {
    pub architecture: Isa,
    pub allow_declared_contracts: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CodeAddress, StaticVa};


    #[test]
    fn complete_binding_matrix() {
        use AbiId::*;
        use BinaryFormat::*;
        use Isa::*;
        let legal = [(X86_64, Elf, SysV), (X86_64, Pe, Win64), (Gba, GbaRom, Aapcs),
            (MipsO32, N64, O32), (X86_64, Raw, SysV), (X86_64, Raw, Win64),
            (Gba, Raw, Aapcs), (MipsO32, Raw, O32)];
        for isa in [X86_64, Gba, MipsO32] {
            for format in [Elf, Pe, GbaRom, N64, Raw] {
                let profile = TargetProfile::for_format(isa, format);
                assert_eq!(profile.is_some(), legal.iter().any(|&(i, f, _)| (i, f) == (isa, format)));
                for abi in [SysV, Win64, Aapcs, O32] {
                    let target = profile.and_then(|p| MachineTarget::bind(p, abi).ok());
                    assert_eq!(target.is_some(), legal.contains(&(isa, format, abi)), "{isa}/{format}/{abi}");
                    if let Some(t) = target {
                        assert_eq!(t.identity(), (isa.as_str(), abi.as_str()));
                        assert_eq!(t.profile().format(), format);
                        assert_eq!(t.bank().width(t.abi().stack_pointer), Some(t.profile().register_pointer_width()));
                        assert_eq!(t.abi().program_counter, Some(t.bank().pc));
                        let boundary = t.return_boundary(t.pc(ContextId(0), 0).expect("entry")).expect("boundary");
                        assert_eq!(boundary.target(), t);
                    }
                }
            }
        }
    }

    #[test]
    fn pointer_and_return_spaces() {
        let (zero, one) = (ContextId(0), ContextId(1));
        let mips = MachineTarget::MIPS_O32;
        let extended = 0xffff_ffff_8000_0000;
        for raw in [0x8000_0000, extended] {
            let pointer = mips.stored_pointer(raw).expect("O32 word");
            assert_eq!(mips.decode_pointer(pointer), mips.pc(zero, extended));
        }
        assert!(mips.stored_pointer(0x1_8000_0000).is_err());
        for context in [zero, one] {
            let b = mips.return_boundary(mips.pc(context, 0).expect("FR")).expect("link");
            for raw in [0x8000_0000, extended, 0x1_8000_0000] {
                let pc = mips.pc(context, raw).expect("aligned");
                let token = b.capture(raw).expect("link");
                assert_eq!(b.decode(token), Ok(pc));
                assert_eq!(b.encode_resume(pc), Ok(token));
                assert!(b.capture(raw + 2).is_err());
                assert!(b.encode_resume(mips.pc(ContextId(context.0 ^ 1), raw).expect("other FR")).is_err());
            }
        }
        let gba = MachineTarget::GBA;
        let arm = gba.pc(zero, 0x0800_0000).expect("ARM");
        let thumb = gba.pc(one, 0x0800_0002).expect("Thumb");
        let bx = gba.return_boundary(thumb).expect("BX");
        assert!(gba.stored_pointer(0x0800_0002).is_err());
        assert_eq!(gba.decode_pointer(gba.stored_pointer(0x0800_0003).expect("Thumb pointer")), Ok(thumb));
        assert!(bx.capture(0x1_0800_0003).is_err());
        for (raw, pc) in [(0x0800_0002, arm), (0x0800_0003, thumb)] {
            assert_eq!(bx.decode(bx.capture(raw).expect("BX token")), Ok(pc));
            assert_eq!(bx.decode(bx.encode_resume(pc).expect("resume")), Ok(pc));
        }
        for t in [MachineTarget::X86_SYSV, MachineTarget::X86_WIN64] {
            let b = t.return_boundary(t.pc(zero, 0).expect("long")).expect("RET");
            for raw in [0x8000_0000_0000, 0xffff_7fff_ffff_ffff] {
                assert!(t.pc(zero, raw).is_err());
                assert!(t.stored_pointer(raw).is_err());
                assert!(b.capture(raw).is_err());
            }
            for raw in [0x7fff_ffff_ffff, 0xffff_8000_0000_0000] {
                let pc = t.pc(zero, raw).expect("canonical");
                assert_eq!(b.decode(b.encode_resume(pc).expect("resume")), Ok(pc));
            }
        }
    }
    #[test]
    fn target_identity_round_trips() {
        for (isa, text) in [(Isa::X86_64, "x86"), (Isa::Gba, "gba"), (Isa::MipsO32, "mips")] {
            assert_eq!(isa.to_string(), text);
            assert_eq!(text.parse(), Ok(isa));
        }
        for (format, text) in [
            (BinaryFormat::Elf, "elf"), (BinaryFormat::Pe, "pe"), (BinaryFormat::N64, "n64"),
            (BinaryFormat::GbaRom, "gba-rom"), (BinaryFormat::Raw, "raw"),
        ] {
            assert_eq!(format.to_string(), text);
            assert_eq!(text.parse(), Ok(format));
        }
        assert!("armv8".parse::<Isa>().is_err());
        assert!("coff".parse::<BinaryFormat>().is_err());

        for (profile, isa, format, endian, width, bytes) in [
            (TargetProfile::x86_64_elf(), Isa::X86_64, BinaryFormat::Elf, Endian::Little, Width::B64, 8),
            (TargetProfile::x86_64_pe(), Isa::X86_64, BinaryFormat::Pe, Endian::Little, Width::B64, 8),
            (TargetProfile::gba_rom(), Isa::Gba, BinaryFormat::GbaRom, Endian::Little, Width::B32, 4),
            (TargetProfile::mips_o32_n64(), Isa::MipsO32, BinaryFormat::N64, Endian::Big, Width::B64, 4),
        ] {
            assert_eq!(TargetProfile::for_format(isa, format), Some(profile));
            assert_eq!((profile.isa(), profile.format(), profile.endian(), profile.register_pointer_width(), profile.stored_pointer_bytes()),
                (isa, format, endian, width, bytes));
        }
        assert_eq!(TargetProfile::for_format(Isa::Gba, BinaryFormat::Elf), None);
        assert_eq!(TargetProfile::for_format(Isa::MipsO32, BinaryFormat::Raw).map(|p| p.endian()), Some(Endian::Big));
    }

    #[test]
    fn gba_pc_contexts_and_interworking() {
        let gba = TargetProfile::gba_rom();
        let (arm, thumb) = (ContextId(0), ContextId(1));
        let even = StaticVa(0x0800_0002);
        let tagged = StaticVa(even.0 | 1);
        assert_eq!(CodeAddress::canonical(gba, StaticVa(0x0800_0000), arm).expect("ARM").context(), arm);
        assert_eq!(CodeAddress::canonical(gba, even, thumb).expect("Thumb").addr(), even);
        assert_eq!(CodeAddress::canonical_from_pointer(gba, tagged), CodeAddress::canonical(gba, even, thumb));
        assert!(matches!(CodeAddress::canonical(gba, even, arm), Err(CoordError::MisalignedPc { .. })));
        assert!(matches!(CodeAddress::canonical(gba, tagged, thumb), Err(CoordError::MisalignedPc { .. })));
        assert!(matches!(CodeAddress::canonical(gba, even, ContextId(2)), Err(CoordError::InvalidContext { .. })));
        assert!(matches!(gba.decode_code_pointer(even.0), Err(CoordError::MisalignedPc { .. })));
        assert!(matches!(gba.decode_code_pointer(0x1_0000_0001), Err(CoordError::NonCanonicalAddress { .. })));
    }

    #[test]
    fn mips_preserves_execution_pcs_but_decodes_o32_pointer_words() {
        let mips = TargetProfile::mips_o32_n64();
        let (fr0, fr1) = (ContextId(0), ContextId(1));
        let word = 0x8000_0000;
        let extended = 0xffff_ffff_8000_0000;
        let wide = 0xffff_ffff_0000_0000;
        for context in [fr0, fr1] {
            for pc in [word, extended, wide] {
                let code = CodeAddress::canonical(mips, StaticVa(pc), context).expect("execution PC");
                assert_eq!(code.to_address(), ir_core::provenance::Address { context, pc });
            }
        }
        assert_eq!(mips.decode_code_pointer(word), Ok((fr0, extended)));
        assert_eq!(mips.decode_code_pointer(extended), Ok((fr0, extended)));
        assert!(matches!(mips.canonicalize_pc(ContextId(2), word), Err(CoordError::InvalidContext { .. })));
        assert!(matches!(mips.canonicalize_pc(fr1, wide + 2), Err(CoordError::MisalignedPc { .. })));
        assert!(matches!(mips.decode_code_pointer(word + 2), Err(CoordError::MisalignedPc { .. })));
        assert!(matches!(mips.decode_code_pointer(wide), Err(CoordError::NonCanonicalAddress { .. })));
    }

    #[test]
    fn x86_pc_preserves_byte_alignment_and_requires_48_bit_canonical_form() {
        for profile in [TargetProfile::x86_64_elf(), TargetProfile::x86_64_pe()] {
            for pc in [0x7fff_ffff_ffff, 0xffff_8000_0000_0001] {
                let addr = CodeAddress::canonical(profile, StaticVa(pc), ContextId(0)).expect("x86 PC");
                assert_eq!((addr.context(), addr.addr()), (ContextId(0), StaticVa(pc)));
                assert_eq!(profile.decode_code_pointer(pc), Ok((ContextId(0), pc)));
            }
            assert!(matches!(profile.canonicalize_pc(ContextId(1), 0x1000), Err(CoordError::InvalidContext { .. })));
            for pc in [0x0000_8000_0000_0000, 0xffff_7fff_ffff_ffff] {
                assert!(matches!(profile.decode_code_pointer(pc), Err(CoordError::NonCanonicalAddress { .. })));
            }
        }
    }
}
