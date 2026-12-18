//! Closed target identities and project admission policy.

use std::{fmt, str::FromStr};

use ir_core::ast::{ContextId, Endian, Width};

use crate::coord::CoordError;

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
            Isa::X86_64 => ((raw << 16) as i64 >> 16) as u64 == raw,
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArchitecturePolicy {
    X86_64,
    Gba,
    MipsO32,
}

impl From<Isa> for ArchitecturePolicy {
    fn from(isa: Isa) -> Self {
        match isa {
            Isa::X86_64 => Self::X86_64,
            Isa::Gba => Self::Gba,
            Isa::MipsO32 => Self::MipsO32,
        }
    }
}

impl ArchitecturePolicy {
    /// x86 declarations contain absolute import PCs tied to the loader placement.
    pub const fn requires_load_base_for_declared_contracts(self) -> bool {
        matches!(self, Self::X86_64)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProjectPolicy {
    pub architecture: ArchitecturePolicy,
    pub allow_declared_contracts: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CodeAddress, StaticVa};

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
