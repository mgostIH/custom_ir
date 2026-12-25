//! Target-owned pointer layout and coordinate resolution rules derived from [`TargetProfile`].

use ir_core::ast::{ContextId, Endian};

use crate::{
    Abi, CodePointerKind,
    coord::CoordError,
    registers,
    target::{AbiId, BinaryFormat, Isa, MachineTarget, TargetProfile},
};

/// Data-address canonicality rule for a target's pointer domain.
///
/// Selected strictly from [`Isa`], never from register width alone.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum DataAddressRule {
    /// 48-bit sign-extended canonical addresses (x86-64 long mode).
    Canonical48,
    /// Unsigned 32-bit addresses (`0..=u32::MAX`).
    Flat32,
    /// 32-bit words sign-extended into 64-bit registers (MIPS O32).
    SignExtended32In64,
}

/// Non-serialized storage, register-width, endianness, and data-address rules
/// derived from a [`TargetProfile`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PointerLayout {
    pub storage_bytes: u8,
    pub register_bits: u16,
    pub endian: Endian,
    pub data_address_rule: DataAddressRule,
}

impl PointerLayout {
    pub const fn storage_bits(self) -> u16 {
        self.storage_bytes as u16 * 8
    }

    pub const fn is_big_endian(self) -> bool {
        matches!(self.endian, Endian::Big)
    }

    pub const fn word_format(self) -> (u16, bool) {
        (self.storage_bits(), self.is_big_endian())
    }

    pub const fn widths(self) -> (u16, u16) {
        (self.storage_bits(), self.register_bits)
    }

    pub const fn is_sign_extended_word(self) -> bool {
        matches!(self.data_address_rule, DataAddressRule::SignExtended32In64)
    }

    /// Normalize a raw data address into this layout's canonical domain.
    pub fn normalize_data(self, raw: u64) -> Option<u64> {
        match self.data_address_rule {
            DataAddressRule::SignExtended32In64 => {
                let extended = raw as i32 as i64 as u64;
                (raw <= u64::from(u32::MAX) || raw == extended).then_some(extended)
            }
            DataAddressRule::Flat32 => u32::try_from(raw).ok().map(u64::from),
            DataAddressRule::Canonical48 => registers::x86::canonical(raw).then_some(raw),
        }
    }

    /// Whether `raw` is already in this layout's canonical address representation
    /// (without expanding a short 32-bit literal).
    pub fn is_canonical_address(self, raw: u64) -> bool {
        self.normalize_data(raw) == Some(raw)
    }

    /// Whether `raw` is a short literal in the sign-extended gap whose value
    /// could also be a literal native arithmetic result.
    pub const fn is_ambiguous_sign_extended_literal(self, raw: u64) -> bool {
        match self.data_address_rule {
            DataAddressRule::SignExtended32In64 => {
                let half = 1u64 << 31;
                raw >= half && raw < half.wrapping_neg()
            }
            DataAddressRule::Canonical48 | DataAddressRule::Flat32 => false,
        }
    }
}

/// Failure when validating a contiguous guest data span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DataSpanError {
    NonCanonical(CoordError),
    Overflow,
    CrossesGap,
}

/// Failure when resolving an analyst-supplied code pointer or site selector.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CodeSelectorError {
    Coord(CoordError),
    ConflictingContext,
}

impl TargetProfile {
    pub const fn pointer_layout(&self) -> PointerLayout {
        let data_address_rule = match self.isa {
            Isa::X86_64 => DataAddressRule::Canonical48,
            Isa::Gba => DataAddressRule::Flat32,
            Isa::MipsO32 => DataAddressRule::SignExtended32In64,
        };
        PointerLayout {
            storage_bytes: self.stored_pointer_bytes as u8,
            register_bits: self.register_pointer_width.bits(),
            endian: self.endian,
            data_address_rule,
        }
    }

    pub const fn code_pointer_kind(&self) -> CodePointerKind {
        match self.isa {
            Isa::X86_64 => CodePointerKind::X86Long,
            Isa::Gba => CodePointerKind::GbaInterwork,
            Isa::MipsO32 => CodePointerKind::MipsO32,
        }
    }

    /// Validate and normalize a guest data address under this target's pointer domain.
    pub fn canonicalize_data(&self, raw: u64) -> Result<u64, CoordError> {
        self.pointer_layout()
            .normalize_data(raw)
            .ok_or(CoordError::NonCanonicalAddress { isa: self.isa, pc: raw })
    }

    /// Validate that `[raw, raw + bytes)` stays within one contiguous canonical half
    /// of this target's data-address domain.
    pub fn canonicalize_data_span(&self, raw: u64, bytes: u64) -> Result<u64, DataSpanError> {
        let layout = self.pointer_layout();
        let start = self.canonicalize_data(raw).map_err(DataSpanError::NonCanonical)?;
        let last = start
            .checked_add(bytes.saturating_sub(1))
            .ok_or(DataSpanError::Overflow)?;
        if matches!(layout.data_address_rule, DataAddressRule::Flat32) && u32::try_from(last).is_err() {
            return Err(DataSpanError::NonCanonical(CoordError::NonCanonicalAddress {
                isa: self.isa,
                pc: last,
            }));
        }
        // The canonical halves of both sign-extended and x86-64 address
        // spaces differ in bit 63. Checking the endpoints alone is not enough.
        if start >> 63 != last >> 63 || layout.normalize_data(last) != Some(last) {
            return Err(DataSpanError::CrossesGap);
        }
        Ok(start)
    }

    /// Resolve an analyst-supplied code pointer within this target's ABI code-pointer
    /// domain (preserving GBA's explicit-context ARM/Thumb PC validation while keeping
    /// MIPS O32 constrained to 32-bit sign-extended FR0 pointers). For unrestricted
    /// execution PCs (including 64-bit MIPS FR0/FR1), use [`TargetProfile::canonicalize_pc`].
    pub fn resolve_code_pointer(
        &self,
        raw: u64,
        context: Option<ContextId>,
    ) -> Result<(ContextId, u64), CodeSelectorError> {
        match self.isa {
            Isa::Gba => {
                if let Some(ctx) = context {
                    if raw & 1 != 0 {
                        return Err(CodeSelectorError::ConflictingContext);
                    }
                    self.canonicalize_pc(ctx, raw).map_err(CodeSelectorError::Coord)
                } else {
                    self.decode_code_pointer(raw).map_err(CodeSelectorError::Coord)
                }
            }
            Isa::X86_64 | Isa::MipsO32 => {
                let (decoded_ctx, pc) = self.decode_code_pointer(raw).map_err(CodeSelectorError::Coord)?;
                if let Some(ctx) = context
                    && ctx != decoded_ctx
                {
                    return Err(CodeSelectorError::Coord(CoordError::InvalidContext {
                        isa: self.isa,
                        context: ctx,
                    }));
                }
                Ok((decoded_ctx, pc))
            }
        }
    }

    /// Resolve a provenance or symbol site selector. Returns `(context, pc, qualified)`,
    /// leaving an untagged even address unqualified so either matching mode can apply.
    pub fn resolve_site(
        &self,
        raw: u64,
        context: Option<ContextId>,
    ) -> Result<(ContextId, u64, bool), CodeSelectorError> {
        let gba = matches!(self.isa, Isa::Gba);
        let qualified = context.is_some() || (gba && raw & 1 != 0);
        let effective_context = if !qualified && gba && raw & 2 != 0 {
            Some(registers::gba::THUMB)
        } else {
            context
        };
        let (ctx, pc) = self.resolve_code_pointer(raw, effective_context)?;
        Ok((ctx, pc, qualified))
    }
}

impl CodePointerKind {
    /// Target profile owning the decoding rules for this code-pointer kind.
    pub const fn target_profile(self) -> Option<TargetProfile> {
        match self {
            Self::None => None,
            Self::X86Long => TargetProfile::for_format(Isa::X86_64, BinaryFormat::Raw),
            Self::GbaInterwork => Some(TargetProfile::gba_rom()),
            Self::MipsO32 => Some(TargetProfile::mips_o32_n64()),
        }
    }
}

impl MachineTarget {
    pub const fn from_abi_id(abi: AbiId) -> Self {
        match abi {
            AbiId::SysV => Self::X86_SYSV,
            AbiId::Win64 => Self::X86_WIN64,
            AbiId::Aapcs => Self::GBA,
            AbiId::O32 => Self::MIPS_O32,
        }
    }

    /// Select the concrete target for an exact `(isa, abi)` identity pair.
    pub fn from_identity(isa: &str, abi: &str) -> Option<Self> {
        let isa: Isa = isa.parse().ok()?;
        let abi: AbiId = abi.parse().ok()?;
        let target = Self::from_abi_id(abi);
        (target.profile().isa() == isa).then_some(target)
    }

    /// Match an [`Abi`] descriptor strictly against the target's canonical ABI contract.
    pub fn for_abi(abi: &Abi<'_>) -> Option<Self> {
        let id: AbiId = abi.name.parse().ok()?;
        let target = Self::from_abi_id(id);
        (target.abi() == abi).then_some(target)
    }

    /// Match an [`Abi`] descriptor for coordinate resolution only, returning the
    /// [`TargetProfile`] without restoring any relaxed `entry_stack` congruence.
    /// Accepts `entry_stack: None` (used for ELF process entries) while still
    /// requiring every other ABI field to match the canonical target contract.
    pub fn coordinate_profile_for_abi(abi: &Abi<'_>) -> Option<TargetProfile> {
        let id: AbiId = abi.name.parse().ok()?;
        let target = Self::from_abi_id(id);
        let expected = target.abi();
        let entry_ok = abi.entry_stack.is_none() || abi.entry_stack == expected.entry_stack;
        let normalized = Abi { entry_stack: expected.entry_stack, ..*abi };
        (entry_ok && &normalized == expected).then_some(target.profile())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi;

    #[test]
    fn pointer_layout_matches_profile_and_rejects_width_or_name_spoofing() {
        let cases = [
            (
                TargetProfile::x86_64_elf(),
                PointerLayout { storage_bytes: 8, register_bits: 64, endian: Endian::Little, data_address_rule: DataAddressRule::Canonical48 },
                CodePointerKind::X86Long,
                (8, 64),
            ),
            (
                TargetProfile::x86_64_pe(),
                PointerLayout { storage_bytes: 8, register_bits: 64, endian: Endian::Little, data_address_rule: DataAddressRule::Canonical48 },
                CodePointerKind::X86Long,
                (8, 64),
            ),
            (
                TargetProfile::gba_rom(),
                PointerLayout { storage_bytes: 4, register_bits: 32, endian: Endian::Little, data_address_rule: DataAddressRule::Flat32 },
                CodePointerKind::GbaInterwork,
                (4, 32),
            ),
            (
                TargetProfile::mips_o32_n64(),
                PointerLayout { storage_bytes: 4, register_bits: 64, endian: Endian::Big, data_address_rule: DataAddressRule::SignExtended32In64 },
                CodePointerKind::MipsO32,
                (4, 64),
            ),
        ];
        for (profile, expected, kind, (bytes, bits)) in cases {
            assert_eq!(profile.pointer_layout(), expected);
            assert_eq!(profile.code_pointer_kind(), kind);
            assert_eq!(kind.target_profile().map(|p| p.pointer_layout()), Some(expected));
            assert_eq!((expected.storage_bytes, expected.register_bits), (bytes, bits));
        }

        assert_eq!(MachineTarget::from_identity("x86", "sysv"), Some(MachineTarget::X86_SYSV));
        assert_eq!(MachineTarget::from_identity("x86", "win64"), Some(MachineTarget::X86_WIN64));
        assert_eq!(MachineTarget::from_identity("gba", "aapcs"), Some(MachineTarget::GBA));
        assert_eq!(MachineTarget::from_identity("mips", "o32"), Some(MachineTarget::MIPS_O32));
        assert_eq!(MachineTarget::from_identity("x86", "o32"), None);
        assert_eq!(MachineTarget::from_identity("arm", "aapcs"), None);
        assert_eq!(MachineTarget::from_identity("unknown", "sysv"), None);

        let spoofed_name = Abi { code_pointer: CodePointerKind::None, ..abi::AAPCS };
        assert_eq!(MachineTarget::for_abi(&spoofed_name), None);
        let spoofed_width = Abi { pointer_width: ir_core::ast::Width::B64, ..abi::AAPCS };
        assert_eq!(MachineTarget::for_abi(&spoofed_width), None);
        let unknown_name = Abi { name: "custom", ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&unknown_name), None);
        let mismatched_kind = Abi { code_pointer: CodePointerKind::GbaInterwork, ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&mismatched_kind), None);
        let mismatched_disp = Abi {
            pointer_displacement: crate::PointerDisplacement::SignExtended(ir_core::ast::Width::B32),
            ..abi::SYSV
        };
        assert_eq!(MachineTarget::for_abi(&mismatched_disp), None);
        let mismatched_ret = Abi { return_address: crate::ReturnAddress::None, ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&mismatched_ret), None);
        let mismatched_sp = Abi { stack_pointer: ir_core::ast::RegId(0), ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&mismatched_sp), None);
        let spoofed_win64 = Abi { name: "win64", ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&spoofed_win64), None);
        let spoofed_adjust = Abi { call_return_stack_adjust: 16, ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&spoofed_adjust), None);
        let spoofed_o32 = Abi { literal_pool_address: Some(crate::LiteralPoolKind::GbaPcRelativeWord), ..abi::O32 };
        assert_eq!(MachineTarget::for_abi(&spoofed_o32), None);
        let elf_entry_sysv = Abi { entry_stack: None, ..abi::SYSV };
        assert_eq!(MachineTarget::for_abi(&elf_entry_sysv), None);
        assert_eq!(MachineTarget::coordinate_profile_for_abi(&elf_entry_sysv), Some(TargetProfile::x86_64_elf()));
        let spoofed_entry_stack = Abi { entry_stack: Some(crate::StackCongruence { modulus: 8, residue: 0 }), ..abi::SYSV };
        assert_eq!(MachineTarget::coordinate_profile_for_abi(&spoofed_entry_stack), None);
        assert_eq!(MachineTarget::coordinate_profile_for_abi(&spoofed_win64), None);
    }

    #[test]
    fn data_span_and_site_resolution_keep_coordinate_spaces_distinct() {
        let mips = TargetProfile::mips_o32_n64();
        assert_eq!(mips.canonicalize_data(0x8000_4200), Ok(0xffff_ffff_8000_4200));
        assert_eq!(mips.canonicalize_data(0xffff_ffff_8000_4200), Ok(0xffff_ffff_8000_4200));
        assert!(mips.canonicalize_data(0x1_0000_0000).is_err());
        assert!(mips.pointer_layout().is_ambiguous_sign_extended_literal(0x8000_4200));
        assert!(!mips.pointer_layout().is_ambiguous_sign_extended_literal(0xffff_ffff_8000_4200));
        assert_eq!(mips.canonicalize_data_span(0x7fff_ffff, 2), Err(DataSpanError::CrossesGap));
        assert_eq!(mips.canonicalize_data_span(0x7fff_ffff, 0x8000_0002), Err(DataSpanError::CrossesGap));
        assert_eq!(mips.canonicalize_data_span(0x8000_0000, 0x8000_0000), Ok(0xffff_ffff_8000_0000));
        assert_eq!(mips.canonicalize_data_span(0x8000_0000, 0), Ok(0xffff_ffff_8000_0000));
        assert!(matches!(mips.canonicalize_data_span(0x1_0000_0000, 0), Err(DataSpanError::NonCanonical(_))));
        assert_eq!(mips.canonicalize_data_span(0xffff_ffff, 2), Err(DataSpanError::Overflow));
        assert_eq!(mips.canonicalize_data_span(0, 0xffff_ffff_8000_0001), Err(DataSpanError::CrossesGap));
        assert_eq!(mips.resolve_code_pointer(0x8000_4200, Some(ContextId(0))), Ok((ContextId(0), 0xffff_ffff_8000_4200)));
        assert!(matches!(mips.resolve_code_pointer(0x8000_4200, Some(ContextId(1))), Err(CodeSelectorError::Coord(CoordError::InvalidContext { .. }))));
        assert!(mips.resolve_code_pointer(0x1_8000_0000, Some(ContextId(0))).is_err());
        assert!(mips.canonicalize_pc(ContextId(1), 0x1_8000_0000).is_ok());

        let gba = TargetProfile::gba_rom();
        assert_eq!(gba.canonicalize_data_span(u32::MAX.into(), 1), Ok(u32::MAX.into()));
        assert_eq!(
            gba.canonicalize_data_span(u32::MAX.into(), 2),
            Err(DataSpanError::NonCanonical(CoordError::NonCanonicalAddress {
                isa: Isa::Gba,
                pc: u64::from(u32::MAX) + 1,
            })),
        );
        assert_eq!(gba.resolve_code_pointer(0x0800_0003, None), Ok((ContextId(1), 0x0800_0002)));
        assert_eq!(gba.resolve_code_pointer(0x0800_0003, Some(ContextId(0))), Err(CodeSelectorError::ConflictingContext));
        assert_eq!(gba.resolve_code_pointer(0x0800_0003, Some(ContextId(1))), Err(CodeSelectorError::ConflictingContext));
        assert_eq!(gba.resolve_site(0x0800_0003, Some(ContextId(1))), Err(CodeSelectorError::ConflictingContext));
        assert!(matches!(gba.resolve_code_pointer(0x0800_0002, None), Err(CodeSelectorError::Coord(CoordError::MisalignedPc { .. }))));
        assert!(matches!(gba.resolve_code_pointer(0x0800_0002, Some(ContextId(0))), Err(CodeSelectorError::Coord(CoordError::MisalignedPc { .. }))));
        assert_eq!(gba.resolve_code_pointer(0x0800_0002, Some(ContextId(1))), Ok((ContextId(1), 0x0800_0002)));
        assert!(matches!(gba.resolve_code_pointer(0x1_0000_0002, Some(ContextId(1))), Err(CodeSelectorError::Coord(CoordError::NonCanonicalAddress { .. }))));
        assert_eq!(gba.resolve_site(0x0800_0002, None), Ok((ContextId(1), 0x0800_0002, false)));
        assert_eq!(gba.resolve_site(0x0800_0000, None), Ok((ContextId(0), 0x0800_0000, false)));
        assert_eq!(gba.resolve_site(0x0800_0003, None), Ok((ContextId(1), 0x0800_0002, true)));

        for x86 in [TargetProfile::x86_64_elf(), TargetProfile::x86_64_pe()] {
            assert_eq!(x86.canonicalize_data_span(0x0000_7fff_ffff_ffff, 2), Err(DataSpanError::CrossesGap));
            assert_eq!(x86.canonicalize_data_span(0, 0xffff_8000_0000_0001), Err(DataSpanError::CrossesGap));
            assert_eq!(x86.canonicalize_data_span(u64::MAX, 2), Err(DataSpanError::Overflow));
            assert_eq!(x86.canonicalize_data(0xffff_8000_0000_0000), Ok(0xffff_8000_0000_0000));
            assert!(x86.canonicalize_data(0x0000_8000_0000_0000).is_err());
            assert!(matches!(x86.resolve_code_pointer(0x1000, Some(ContextId(1))), Err(CodeSelectorError::Coord(CoordError::InvalidContext { .. }))));
            assert!(matches!(x86.resolve_site(0x1000, Some(ContextId(1))), Err(CodeSelectorError::Coord(CoordError::InvalidContext { .. }))));
        }
    }
}
