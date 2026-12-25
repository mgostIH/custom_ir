//! Shared checked byte geometry for ELF64 and PE32+ executable layouts.
//!
//! Geometry describes mapped virtual ranges, file-backed prefixes, zero-fill
//! suffixes, and raw permission bits only. Agreement on geometry never grants
//! permission to fold, patch, execute, or trust bytes as proof evidence.
use std::{collections::BTreeMap, fmt};

use arch_common::{
    ByteSpan, FileOffset, StaticVa, TargetProfile, static_to_file, target::DataSpanError,
};

/// Architectural page size used for ELF64 load-bias alignment and RELRO rounding.
pub const PAGE_SIZE: u64 = 4096;
/// Maximum single-segment and aggregate mapped image size admitted in bytes (1 GiB).
pub const MAX_IMAGE_BYTES: u64 = 1 << 30;
/// Maximum number of `PT_LOAD` segments admitted in one ELF64 image.
pub const MAX_LOAD_SEGMENTS: usize = 4096;

/// Errors reported when validating canonical spans or segment/section geometry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeometryError {
    Overflow,
    NonCanonical,
    CrossesCanonicalGap,
    EmptySegment,
    BackedExceedsVirtual,
    FileRangeOverflow,
}

impl fmt::Display for GeometryError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => out.write_str("address or extent overflow"),
            Self::NonCanonical => out.write_str("address outside canonical address space"),
            Self::CrossesCanonicalGap => out.write_str("span crosses canonical address gap"),
            Self::EmptySegment => out.write_str("empty segment or section"),
            Self::BackedExceedsVirtual => out.write_str("file-backed size exceeds virtual size"),
            Self::FileRangeOverflow => out.write_str("file offset and size overflow"),
        }
    }
}

impl std::error::Error for GeometryError {}

/// Raw segment or section permission bits independent of loader overlays.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Permissions {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

impl Permissions {
    pub const ELF_PF_X: u32 = 1;
    pub const ELF_PF_W: u32 = 2;
    pub const ELF_PF_R: u32 = 4;

    pub const PE_EXECUTE: u32 = 0x2000_0000;
    pub const PE_READ: u32 = 0x4000_0000;
    pub const PE_WRITE: u32 = 0x8000_0000;

    pub const fn from_elf(flags: u32) -> Self {
        Self {
            read: flags & Self::ELF_PF_R != 0,
            write: flags & Self::ELF_PF_W != 0,
            execute: flags & Self::ELF_PF_X != 0,
        }
    }

    pub const fn from_pe(flags: u32) -> Self {
        Self {
            read: flags & Self::PE_READ != 0,
            write: flags & Self::PE_WRITE != 0,
            execute: flags & Self::PE_EXECUTE != 0,
        }
    }

    pub const fn is_immutable_executable(self) -> bool {
        self.execute && !self.write
    }

    pub const fn is_writable_data(self) -> bool {
        self.write && !self.execute
    }
}

/// Checked byte geometry and backing for one nonempty mapped segment or section.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SegmentGeometry {
    virtual_span: ByteSpan<StaticVa>,
    file_offset: FileOffset,
    backed_len: u64,
    perms: Permissions,
}

impl SegmentGeometry {
    /// Validate and construct placed segment/section geometry at `base + offset`.
    pub fn place(
        profile: TargetProfile,
        base: u64,
        offset: u64,
        memsz: u64,
        file_offset: FileOffset,
        backed_len: u64,
        perms: Permissions,
    ) -> Result<Self, GeometryError> {
        if backed_len > memsz {
            return Err(GeometryError::BackedExceedsVirtual);
        }
        if file_offset.get().checked_add(backed_len).is_none() {
            return Err(GeometryError::FileRangeOverflow);
        }
        let virtual_span = place_nonempty_span(profile, base, offset, memsz)?;
        Ok(Self {
            virtual_span,
            file_offset,
            backed_len,
            perms,
        })
    }

    pub const fn virtual_span(&self) -> ByteSpan<StaticVa> {
        self.virtual_span
    }

    pub const fn vaddr(&self) -> StaticVa {
        self.virtual_span.start()
    }

    pub const fn memsz(&self) -> u64 {
        self.virtual_span.len()
    }

    pub fn end_raw(&self) -> u64 {
        self.virtual_span.end_raw()
    }

    pub const fn file_offset(&self) -> FileOffset {
        self.file_offset
    }

    pub const fn backed_len(&self) -> u64 {
        self.backed_len
    }

    pub const fn perms(&self) -> Permissions {
        self.perms
    }

    pub fn is_fully_backed(&self) -> bool {
        self.backed_len == self.virtual_span.len()
    }

    pub fn is_bss_only(&self) -> bool {
        self.backed_len == 0
    }

    pub const fn is_immutable_executable(&self) -> bool {
        self.perms.is_immutable_executable()
    }

    pub const fn is_writable_data(&self) -> bool {
        self.perms.is_writable_data()
    }

    /// File-backed virtual prefix, or `None` for pure zero-fill (BSS) segments.
    pub fn backed_span(&self) -> Option<ByteSpan<StaticVa>> {
        (self.backed_len != 0).then(|| {
            ByteSpan::new(self.virtual_span.start(), self.backed_len)
                .expect("backed_len <= memsz within validated canonical span")
        })
    }

    /// Zero-fill virtual suffix following file-backed bytes, if any.
    pub fn zero_fill_span(&self) -> Option<ByteSpan<StaticVa>> {
        let tail = self.virtual_span.len() - self.backed_len;
        (tail != 0).then(|| {
            ByteSpan::new(
                StaticVa(self.virtual_span.start().get() + self.backed_len),
                tail,
            )
            .expect("zero-fill suffix within validated canonical span")
        })
    }

    /// Translate a static virtual address inside the file-backed prefix.
    /// Rejects addresses before start, in zero fill, or at the exclusive end.
    pub fn file_offset_of(&self, addr: StaticVa) -> Option<FileOffset> {
        static_to_file(self.backed_span()?, self.file_offset, addr)
    }

    /// File-backed executable prefix and base file offset, or `None` if not executable or BSS-only.
    pub fn executable_backing_span(&self) -> Option<(ByteSpan<StaticVa>, FileOffset)> {
        if !self.perms.execute {
            return None;
        }
        Some((self.backed_span()?, self.file_offset))
    }

    /// Return the file offset of `[start, start + len)` when it is nonempty and
    /// lies strictly within this segment's file-backed prefix.
    pub fn contains_backed_slice(&self, start: StaticVa, len: u64) -> Option<FileOffset> {
        if len == 0 {
            return None;
        }
        let backed = self.backed_span()?;
        let delta = start.get().checked_sub(backed.start().get())?;
        let end = delta.checked_add(len)?;
        if end > backed.len() {
            return None;
        }
        self.file_offset.get().checked_add(delta).map(FileOffset)
    }

    pub fn overlaps(&self, other: &Self) -> bool {
        self.virtual_span.overlaps(other.virtual_span)
    }

    /// Re-place the same relative segment geometry at `new_base`.
    pub fn rebase(
        &self,
        profile: TargetProfile,
        old_base: u64,
        new_base: u64,
    ) -> Result<Self, GeometryError> {
        let offset = self
            .virtual_span
            .start()
            .get()
            .checked_sub(old_base)
            .ok_or(GeometryError::Overflow)?;
        Self::place(
            profile,
            new_base,
            offset,
            self.memsz(),
            self.file_offset,
            self.backed_len,
            self.perms,
        )
    }
}

pub fn u16_at(data: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(*data[at..].first_chunk().expect("validated header field"))
}

pub fn u32_at(data: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(*data[at..].first_chunk().expect("validated header field"))
}

pub fn u64_at(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(*data[at..].first_chunk().expect("validated header field"))
}

/// Enforce both a representable exclusive end in `u64` and single-half
/// canonicality under `profile`'s coordinate semantics.
pub fn canonical_span_for(profile: TargetProfile, start: u64, size: u64) -> bool {
    start.checked_add(size).is_some() && profile.canonicalize_data_span(start, size) == Ok(start)
}

/// x86-64 canonical half-open span check with representable exclusive end.
pub fn canonical_span(start: u64, size: u64) -> bool {
    canonical_span_for(TargetProfile::x86_64_elf(), start, size)
}

/// Add `base + offset` and verify representable exclusive end and single-half
/// canonicality for `[start, start + len)`.
pub fn place_canonical_span(
    profile: TargetProfile,
    base: u64,
    offset: u64,
    len: u64,
) -> Result<u64, GeometryError> {
    let start = base.checked_add(offset).ok_or(GeometryError::Overflow)?;
    start.checked_add(len).ok_or(GeometryError::Overflow)?;
    match profile.canonicalize_data_span(start, len) {
        Ok(normalized) if normalized == start => Ok(start),
        Ok(_) | Err(DataSpanError::NonCanonical(_)) => Err(GeometryError::NonCanonical),
        Err(DataSpanError::Overflow) => Err(GeometryError::Overflow),
        Err(DataSpanError::CrossesGap) => Err(GeometryError::CrossesCanonicalGap),
    }
}

/// Place a nonempty span as a checked `ByteSpan<StaticVa>`.
pub fn place_nonempty_span(
    profile: TargetProfile,
    base: u64,
    offset: u64,
    len: u64,
) -> Result<ByteSpan<StaticVa>, GeometryError> {
    if len == 0 {
        return Err(GeometryError::EmptySegment);
    }
    let start = place_canonical_span(profile, base, offset, len)?;
    ByteSpan::new(StaticVa(start), len).map_err(|_| GeometryError::Overflow)
}

/// Validate that `address` is aligned to `align` and `[address, address + image_size)`
/// stays in one canonical half with a representable exclusive end.
pub fn validate_base_for(
    profile: TargetProfile,
    address: u64,
    align: u64,
    image_size: u64,
    label: &str,
) -> Result<(), String> {
    if align == 0
        || !address.is_multiple_of(align)
        || !canonical_span_for(profile, address, image_size)
    {
        return Err(format!(
            "{label} at base {address:#x} is unaligned or outside the canonical address space"
        ));
    }
    Ok(())
}

/// Validate that an x86-64 load bias is page-aligned (`0x1000`) and canonical.
pub fn validate_page_base(address: u64, label: &str) -> Result<(), String> {
    if !address.is_multiple_of(PAGE_SIZE) || !canonical_span(address, 0) {
        return Err(format!(
            "{label} {address:#x} is not a canonical page address"
        ));
    }
    Ok(())
}

/// Insert a half-open slot into `slots`, rejecting any overlap.
pub fn insert_slot<T: Copy + Ord + fmt::LowerHex>(
    slots: &mut BTreeMap<T, T>,
    start: T,
    end: T,
    what: &str,
) -> Result<(), String> {
    if slots
        .range(..end)
        .next_back()
        .is_some_and(|(_, &prev_end)| prev_end > start)
    {
        return Err(format!("overlapping {what} at RVA {start:#x}"));
    }
    slots.insert(start, end);
    Ok(())
}

/// Truncate a declared `PT_GNU_RELRO` end down to its last full page boundary,
/// matching the range protected by the Linux loader for static read-only views.
pub fn relro_full_page_end(declared: ByteSpan<StaticVa>) -> Option<ByteSpan<StaticVa>> {
    let start = declared.start().get();
    let end = declared.end_raw() & !(PAGE_SIZE - 1);
    (start < end)
        .then(|| ByteSpan::new(StaticVa(start), end - start).expect("shrunk canonical RELRO span"))
}

/// Round a declared `PT_GNU_RELRO` range inward to full pages covered by `mprotect`.
pub fn relro_full_pages(declared: ByteSpan<StaticVa>) -> Option<ByteSpan<StaticVa>> {
    let page_start = declared.start().get() & !(PAGE_SIZE - 1);
    let page_end = declared.end_raw() & !(PAGE_SIZE - 1);
    (page_start < page_end).then(|| {
        ByteSpan::new(StaticVa(page_start), page_end - page_start)
            .expect("page-aligned canonical RELRO span")
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_spans_require_representable_end_and_single_half() {
        let elf = TargetProfile::x86_64_elf();
        let pe = TargetProfile::x86_64_pe();
        for profile in [elf, pe] {
            assert!(canonical_span_for(profile, 0x0000_7fff_ffff_f000, 0x1000));
            assert!(!canonical_span_for(profile, 0x0000_7fff_ffff_f000, 0x1001));
            assert!(!canonical_span_for(
                profile,
                0x0000_7fff_ffff_f000,
                0xffff_0000_0000_2000
            ));
            assert!(!canonical_span_for(profile, 0x0000_8000_0000_0000, 0));
            assert!(canonical_span_for(profile, 0xffff_8000_0000_0000, 0x1000));
            // Exclusive end must be representable in u64 even when the last byte is canonical.
            assert!(!canonical_span_for(profile, 0xffff_ffff_ffff_fff0, 0x10));
            assert!(canonical_span_for(profile, 0xffff_ffff_ffff_ffef, 0x10));
            assert_eq!(
                place_canonical_span(profile, 0x0000_7fff_ffff_f000, 0, 0xffff_0000_0000_2000),
                Err(GeometryError::CrossesCanonicalGap)
            );
            assert_eq!(
                place_canonical_span(profile, 0xffff_ffff_ffff_fff0, 0, 0x10),
                Err(GeometryError::Overflow)
            );
        }
        assert!(validate_page_base(0x5555_5555_4000, "base").is_ok());
        assert!(validate_page_base(0, "base").is_ok());
        assert!(validate_page_base(0x5555_5555_4001, "base").is_err());
        assert!(validate_page_base(0x0000_8000_0000_0000, "base").is_err());
    }

    #[test]
    fn segment_geometry_translates_backed_prefix_only() {
        let seg = SegmentGeometry::place(
            TargetProfile::x86_64_elf(),
            0x5555_5555_4000,
            0x1000,
            0x200,
            FileOffset(0x300),
            0x80,
            Permissions::from_elf(Permissions::ELF_PF_R | Permissions::ELF_PF_X),
        )
        .expect("valid exec segment");
        assert!(seg.is_immutable_executable());
        assert!(!seg.is_writable_data());
        assert!(!seg.is_fully_backed());
        assert!(!seg.is_bss_only());
        assert_eq!(seg.file_offset_of(StaticVa(0x5555_5555_4fff)), None);
        assert_eq!(
            seg.file_offset_of(StaticVa(0x5555_5555_5000)),
            Some(FileOffset(0x300))
        );
        assert_eq!(
            seg.file_offset_of(StaticVa(0x5555_5555_507f)),
            Some(FileOffset(0x37f))
        );
        assert_eq!(seg.file_offset_of(StaticVa(0x5555_5555_5080)), None);
        assert_eq!(
            seg.zero_fill_span().map(|s| (s.start().get(), s.len())),
            Some((0x5555_5555_5080, 0x180))
        );
        assert_eq!(
            seg.contains_backed_slice(StaticVa(0x5555_5555_5000), 0x80),
            Some(FileOffset(0x300))
        );
        assert_eq!(
            seg.contains_backed_slice(StaticVa(0x5555_5555_5000), 0x81),
            None
        );
        assert_eq!(
            seg.contains_backed_slice(StaticVa(0x5555_5555_5000), 0),
            None
        );
        assert!(seg.executable_backing_span().is_some());

        let bss = SegmentGeometry::place(
            TargetProfile::x86_64_elf(),
            0,
            0x402000,
            0x100,
            FileOffset(0x200),
            0,
            Permissions::from_elf(Permissions::ELF_PF_R | Permissions::ELF_PF_X),
        )
        .expect("valid BSS segment");
        assert!(bss.is_bss_only());
        assert_eq!(bss.backed_span(), None);
        assert_eq!(bss.file_offset_of(StaticVa(0x402000)), None);
        assert_eq!(bss.executable_backing_span(), None);
        assert_eq!(bss.contains_backed_slice(StaticVa(0x402000), 1), None);

        assert_eq!(
            SegmentGeometry::place(
                TargetProfile::x86_64_elf(),
                0,
                0x402000,
                0,
                FileOffset(0),
                1,
                Permissions::from_elf(Permissions::ELF_PF_R),
            ),
            Err(GeometryError::BackedExceedsVirtual)
        );
        assert_eq!(
            SegmentGeometry::place(
                TargetProfile::x86_64_elf(),
                0,
                0x402000,
                0,
                FileOffset(0),
                0,
                Permissions::from_elf(Permissions::ELF_PF_R),
            ),
            Err(GeometryError::EmptySegment)
        );
        assert_eq!(
            SegmentGeometry::place(
                TargetProfile::x86_64_elf(),
                0,
                0x402000,
                0x10,
                FileOffset(u64::MAX),
                1,
                Permissions::from_elf(Permissions::ELF_PF_R),
            ),
            Err(GeometryError::FileRangeOverflow)
        );
    }

    #[test]
    fn relro_rounding_distinguishes_declared_end_and_page_bounds() {
        let subpage = ByteSpan::new(StaticVa(0x5555_5555_4300), 0x800).expect("subpage relro");
        assert_eq!(relro_full_page_end(subpage), None);
        assert_eq!(relro_full_pages(subpage), None);

        let spans_page =
            ByteSpan::new(StaticVa(0x5555_5555_4300), 0xe00).expect("cross-page relro");
        assert_eq!(
            relro_full_page_end(spans_page).map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_4300, 0x5555_5555_5000))
        );
        assert_eq!(
            relro_full_pages(spans_page).map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_4000, 0x5555_5555_5000))
        );

        let at_zero = ByteSpan::new(StaticVa(0), 0x1000).expect("page at zero");
        assert_eq!(
            relro_full_page_end(at_zero).map(|s| (s.start().get(), s.end_raw())),
            Some((0, 0x1000))
        );
        assert_eq!(
            relro_full_pages(at_zero).map(|s| (s.start().get(), s.end_raw())),
            Some((0, 0x1000))
        );

        let exact_unaligned_start =
            ByteSpan::new(StaticVa(0x5555_5555_4200), 0xe00).expect("aligned end");
        assert_eq!(
            relro_full_page_end(exact_unaligned_start).map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_4200, 0x5555_5555_5000))
        );
        assert_eq!(
            relro_full_pages(exact_unaligned_start).map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_4000, 0x5555_5555_5000))
        );

        let high_subpage = ByteSpan::new(StaticVa(u64::MAX - 0xfff), 0xfff).expect("high subpage");
        assert_eq!(relro_full_page_end(high_subpage), None);
        assert_eq!(relro_full_pages(high_subpage), None);

        let high_full = ByteSpan::new(StaticVa(u64::MAX - 0x1fff), 0x1000).expect("high full page");
        assert_eq!(
            relro_full_page_end(high_full).map(|s| (s.start().get(), s.end_raw())),
            Some((0xffff_ffff_ffff_e000, 0xffff_ffff_ffff_f000))
        );
        assert_eq!(
            relro_full_pages(high_full).map(|s| (s.start().get(), s.end_raw())),
            Some((0xffff_ffff_ffff_e000, 0xffff_ffff_ffff_f000))
        );
    }

    #[test]
    fn segment_geometry_rebase_checks_bounds_and_canonical_half() {
        let profile = TargetProfile::x86_64_pe();
        let seg = SegmentGeometry::place(
            profile,
            0x1_4000_0000,
            0x1000,
            0x2000,
            FileOffset(0x400),
            0x800,
            Permissions::from_pe(Permissions::PE_READ | Permissions::PE_EXECUTE),
        )
        .expect("preferred PE section");

        let rebased = seg
            .rebase(profile, 0x1_4000_0000, 0x1_4002_0000)
            .expect("valid rebase");
        assert_eq!(rebased.vaddr().get(), 0x1_4002_1000);
        assert_eq!(rebased.memsz(), 0x2000);
        assert_eq!(rebased.file_offset(), FileOffset(0x400));
        assert_eq!(rebased.backed_len(), 0x800);
        assert_eq!(rebased.perms(), seg.perms());

        assert_eq!(
            seg.rebase(profile, 0x1_4000_0001, 0x1_4002_0000),
            Ok(SegmentGeometry::place(
                profile,
                0x1_4002_0000,
                0x0fff,
                0x2000,
                FileOffset(0x400),
                0x800,
                seg.perms(),
            )
            .expect("shifted offset"))
        );
        assert_eq!(
            seg.rebase(profile, 0x1_4000_2000, 0x1_4002_0000),
            Err(GeometryError::Overflow)
        );
        assert_eq!(
            seg.rebase(profile, 0x1_4000_0000, 0x0000_7fff_ffff_e000),
            Err(GeometryError::CrossesCanonicalGap)
        );
        assert_eq!(
            seg.rebase(profile, 0x1_4000_0000, 0xffff_ffff_ffff_e000),
            Err(GeometryError::Overflow)
        );
    }
}
