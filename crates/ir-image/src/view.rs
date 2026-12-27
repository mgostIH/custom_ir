//! Separate immutable projections of the same checked mapping. No synthetic
//! import binding may enter a numeric view, even on a read-only page.
use super::{AdmittedImage, ImageBytes, FOLDABLE_START, ROM, Lifted};

pub struct Span<'a> {
    pub name: &'a str,
    pub start: u64,
    pub end: u64,
    /// From the requested address, within this section (or load span).
    pub bytes: &'a [u8],
}

/// Traversal scope for [`AdmittedImage::mapped_spans`].
/// Never admits synthetic `StaticDispatchView` loader bindings.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpanScope {
    /// Concrete runtime-immutable bytes only (empty for mutable N64 boot RAM).
    ConcreteReadonly,
    /// Initial mapped bytes including mutable sections and N64 boot payload,
    /// explicitly marked `initial_only` when not proven runtime-immutable.
    InitialMapped,
}

/// Borrowed mapped byte interval from an [`AdmittedImage`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImageSpan<'a> {
    pub start: u64,
    pub end: u64,
    pub name: &'a str,
    pub bytes: &'a [u8],
    pub immutable: bool,
    pub initial_only: bool,
    pub executable: bool,
    pub excluded_note: Option<&'static str>,
}

/// Dispatch admits loader-bound symbols; evaluation and numeric proofs
/// require actual immutable bytes, never synthetic addresses.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum ReadonlyPurpose { StaticDispatch, EvalNumeric }

#[derive(Clone, Copy)]
pub enum LoadedExecutable<'a> {
    Elf(&'a crate::elf::Executable),
    Pe(&'a crate::pe::Executable),
}

impl<'a> LoadedExecutable<'a> {
    fn readonly(self, purpose: ReadonlyPurpose) -> Vec<(u64, &'a [u8])> {
        match self {
            Self::Elf(image) => image.readonly(purpose),
            Self::Pe(image) => image.readonly(purpose),
        }
    }

    pub fn static_dispatch(self) -> StaticDispatchView<'a> {
        StaticDispatchView(self.readonly(ReadonlyPurpose::StaticDispatch))
    }

    pub fn numeric(self) -> NumericView<'a> {
        NumericView(self.readonly(ReadonlyPurpose::EvalNumeric))
    }

    pub fn split_readonly(self) -> bool {
        match self {
            Self::Elf(image) => image.split_readonly(),
            Self::Pe(image) => !image.import_table().is_empty(),
        }
    }

    pub fn numeric_subset(self, project: Option<&ir_analysis::project::Project>) -> Option<Vec<(u64, &'a [u8])>> {
        self.split_readonly().then(|| {
            let spans = self.numeric().into_spans();
            if let Some(p) = project.filter(|p| !p.manifest.memory.is_empty()) { p.readonly(&spans) } else { spans }
        })
    }

    pub fn admits_numeric(self, code: &[ir_analysis::project::CodeRange], concrete: &[(u64, &[u8])]) -> bool {
        // Project intersections may narrow a view, never reinstate synthetic
        // bytes by presenting a dispatch projection as concrete evidence.
        if !concrete.iter().all(|&(at, bytes)| match self {
            Self::Elf(image) => image.immutable_bytes(at, bytes.len()),
            Self::Pe(image) => image.immutable_bytes(at, bytes.len()),
        }) { return false; }
        match self {
            Self::Elf(image) => image.admits_numeric(code, concrete),
            Self::Pe(image) => !concrete.is_empty() && !code.iter().any(|r|
                image.overlaps_import_slot(r.start, (r.end - r.start) as usize)),
        }
    }
}

pub(super) enum ReadView {
    Executable(ReadonlyPurpose),
    MatchedCartridge(Vec<(u64, usize)>),
    FoldableRom,
    MutableBoot,
}

impl ReadView {
    fn spans<'a>(&self, bytes: &'a ImageBytes) -> Vec<(u64, &'a [u8])> {
        match (self, bytes) {
            (Self::Executable(purpose), ImageBytes::Elf(elf)) => elf.readonly(*purpose),
            (Self::Executable(purpose), ImageBytes::Pe(pe)) => pe.readonly(*purpose),
            (Self::MatchedCartridge(ranges), ImageBytes::Gba { rom, .. }) => ranges.iter().map(|&(start, len)| {
                let offset = (start - ROM) as usize;
                (start, &rom[offset..offset + len])
            }).collect(),
            (Self::FoldableRom, ImageBytes::Gba { rom, .. }) => foldable_rom(rom).into_iter().collect(),
            (Self::MutableBoot, ImageBytes::N64(_)) => Vec::new(),
            _ => unreachable!("admission binds both views to their format"),
        }
    }
}

pub fn foldable_rom(rom: &[u8]) -> Option<(u64, &[u8])> {
    rom.get((FOLDABLE_START - ROM) as usize..).filter(|bytes| !bytes.is_empty()).map(|bytes| (FOLDABLE_START, bytes))
}

/// Static analysis may follow synthetic import addresses through these bytes.
pub struct StaticDispatchView<'a>(Vec<(u64, &'a [u8])>);
impl<'a> StaticDispatchView<'a> {
    pub fn spans(&self) -> &[(u64, &'a [u8])] { &self.0 }
    pub fn into_spans(self) -> Vec<(u64, &'a [u8])> { self.0 }
}

/// Runtime-immutable concrete values, excluding loader inventions.
pub struct NumericView<'a>(Vec<(u64, &'a [u8])>);
impl<'a> NumericView<'a> {
    pub fn spans(&self) -> &[(u64, &'a [u8])] { &self.0 }
    pub fn into_spans(self) -> Vec<(u64, &'a [u8])> { self.0 }
}

/// Reject the first byte before lifting, and every consumed byte afterwards.
pub fn guard_instruction(
    overlaps: impl Fn(usize) -> bool,
    decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    reject: impl FnOnce(Option<&Lifted>) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    if overlaps(1) {
        return reject(None);
    }
    let unit = decode()?;
    if let Some(unit) = &unit
        && overlaps(unit.len)
    {
        return reject(Some(unit));
    }
    Ok(unit)
}

pub(super) fn reject_unverified(_: Option<&Lifted>) -> Result<Option<Lifted>, String> {
    Err("instruction overlaps unverified loader bytes".into())
}

/// N64 boot ranges verified against the admitted payload's digest.
pub struct VerifiedBootRanges {
    image: [u8; 20],
    ranges: Box<[(u64, u64)]>,
}
impl VerifiedBootRanges {
    pub fn ranges(&self) -> &[(u64, u64)] { &self.ranges }
    fn contains(&self, address: u64, bytes: usize) -> bool {
        self.ranges.get(self.ranges.partition_point(|&(_, end)| end <= address))
            .is_some_and(|&(start, end)| start <= address && address.checked_add(bytes as u64).is_some_and(|past| past <= end))
    }
}

impl AdmittedImage {
    pub fn verify_boot_ranges(
        &self,
        ranges: &[(u64, u64)],
        expected_digest: [u8; 32],
    ) -> Result<Option<VerifiedBootRanges>, &'static str> {
        let ImageBytes::N64(image) = &self.bytes else { return Ok(None) };
        let payload = image.kernel_range();
        let mut spans = Vec::with_capacity(ranges.len());
        for &(start, end) in ranges {
            if !payload.contains(&start) || start >= end { return Err("unmapped or empty boot contract"); }
            if spans.last().is_some_and(|&(base, bytes): &(u64, &[u8])| start < base + bytes.len() as u64) {
                return Err("unsorted or overlapping boot contract");
            }
            let slice = image.payload_slice(start..end).ok_or("boot range exceeds payload")?;
            spans.push((start, slice));
        }
        if arch_common::sha256::readonly_spans(spans) != Some(expected_digest) {
            return Err("boot contract bytes disagree with expected digest");
        }
        Ok(Some(VerifiedBootRanges { image: image.sha1, ranges: ranges.into() }))
    }

    pub fn static_dispatch(&self) -> StaticDispatchView<'_> { StaticDispatchView(self.static_dispatch.spans(&self.bytes)) }
    pub fn numeric(&self) -> NumericView<'_> { NumericView(self.numeric.spans(&self.bytes)) }

    pub fn overlaps_unverified_bytes(&self, pc: u64, len: usize) -> bool {
        match &self.bytes {
            ImageBytes::Elf(image) => image.overlaps_unverified_bytes(pc, len),
            ImageBytes::Pe(image) => image.overlaps_import_slot(pc, len),
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
        }
    }

    /// Return the prefix length starting at `address` free of synthetic/unverified loader holes.
    /// Returns `None` if `address` itself lies inside an unverified loader slot.
    pub fn concrete_prefix(&self, address: u64, len: usize) -> Option<usize> {
        match &self.bytes {
            ImageBytes::Elf(image) => image.concrete_prefix(address, len),
            ImageBytes::Pe(image) => image.concrete_prefix(address, len),
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => Some(len),
        }
    }

    pub fn immutable_bytes(&self, address: u64, len: usize) -> bool {
        match &self.bytes {
            ImageBytes::Pe(image) => image.immutable_bytes(address, len),
            ImageBytes::Elf(image) => image.immutable_bytes(address, len),
            ImageBytes::Gba { rom, .. } => address >= FOLDABLE_START && address.checked_add(len as u64)
                .is_some_and(|past| past <= ROM + rom.len() as u64),
            ImageBytes::N64(_) => false,
        }
    }

    pub fn mapped_spans(&self, scope: SpanScope) -> Vec<ImageSpan<'_>> {
        match &self.bytes {
            ImageBytes::Pe(image) => image.image_spans(scope),
            ImageBytes::Elf(image) => image.image_spans(scope),
            ImageBytes::Gba { rom, .. } => match scope {
                SpanScope::ConcreteReadonly => foldable_rom(rom).into_iter().map(|(start, bytes)| ImageSpan {
                    start,
                    end: start + bytes.len() as u64,
                    name: "cartridge ROM",
                    bytes,
                    immutable: true,
                    initial_only: false,
                    executable: true,
                    excluded_note: None,
                }).collect(),
                SpanScope::InitialMapped => {
                    let mut spans = Vec::new();
                    let header_end = (rom.len() as u64).min(FOLDABLE_START - ROM) as usize;
                    if header_end > 0 {
                        spans.push(ImageSpan {
                            start: ROM,
                            end: ROM + header_end as u64,
                            name: "cartridge header",
                            bytes: &rom[..header_end],
                            immutable: false,
                            initial_only: true,
                            executable: false,
                            excluded_note: None,
                        });
                    }
                    if let Some((start, bytes)) = foldable_rom(rom) {
                        spans.push(ImageSpan {
                            start,
                            end: start + bytes.len() as u64,
                            name: "cartridge ROM",
                            bytes,
                            immutable: true,
                            initial_only: false,
                            executable: true,
                            excluded_note: None,
                        });
                    }
                    spans
                }
            },
            ImageBytes::N64(image) => match scope {
                SpanScope::ConcreteReadonly => Vec::new(),
                SpanScope::InitialMapped => {
                    let range = image.kernel_range();
                    vec![ImageSpan {
                        start: range.start,
                        end: range.end,
                        name: "boot payload (initial-only)",
                        bytes: image.payload(),
                        immutable: false,
                        initial_only: true,
                        executable: true,
                        excluded_note: Some("N64 boot RAM is mutable; initial bytes only"),
                    }]
                }
            },
        }
    }

    pub fn locate(&self, address: u64) -> Option<(u64, Span<'_>)> {
        let span = match &self.bytes {
            ImageBytes::Pe(image) => image.byte_span(address)?,
            ImageBytes::Elf(image) => image.byte_span(address)?,
            ImageBytes::Gba { rom: bytes, .. } => {
                let start = gba_image::ROM;
                let end = start + bytes.len() as u64;
                let offset = usize::try_from(address.checked_sub(start)?).ok()?;
                Span { name: "cartridge ROM", start, end, bytes: bytes.get(offset..).filter(|bytes| !bytes.is_empty())? }
            }
            ImageBytes::N64(image) => {
                let range = image.kernel_range();
                Span { name: "boot payload", start: range.start, end: range.end,
                    bytes: image.payload_slice(address..range.end)? }
            }
        };
        Some((address, span))
    }

    pub fn read_readonly_word(&self, address: u64, bytes: usize, big_endian: bool, boot: Option<&VerifiedBootRanges>) -> Option<u64> {
        if !matches!(bytes, 4 | 8) { return None; }
        let (placed, span) = self.locate(address)?;
        let immutable = match &self.bytes {
            ImageBytes::Pe(image) => image.immutable_bytes(placed, bytes),
            ImageBytes::Elf(image) => image.immutable_bytes(placed, bytes),
            ImageBytes::Gba { .. } => placed >= gba_image::FOLDABLE_START,
            ImageBytes::N64(image) => boot.is_some_and(|verified|
                verified.image == image.sha1 && verified.contains(placed, bytes)),
        };
        if !immutable { return None; }
        let raw = span.bytes.get(..bytes)?;
        Some(match (bytes, big_endian) {
            (4, false) => u64::from(u32::from_le_bytes(raw.try_into().ok()?)),
            (4, true) => u64::from(u32::from_be_bytes(raw.try_into().ok()?)),
            (8, false) => u64::from_le_bytes(raw.try_into().ok()?),
            (8, true) => u64::from_be_bytes(raw.try_into().ok()?),
            _ => unreachable!(),
        })
    }

    /// Whether `address` lies inside a verified runtime-writable RAM region.
    pub fn writable_ram_region(&self, address: u64) -> Option<&'static str> {
        match &self.bytes {
            ImageBytes::Pe(image) => image.writable_ram_region(address),
            ImageBytes::Elf(image) => image.writable_ram_region(address),
            ImageBytes::Gba { .. } => match address {
                0x0200_0000..0x0204_0000 => Some("ewram"),
                0x0300_0000..0x0300_8000 => Some("iwram"),
                _ => None,
            },
            ImageBytes::N64(_) => {
                let rdram = (0xffff_ffff_8000_0000..0xffff_ffff_8080_0000).contains(&address)
                    || (0xffff_ffff_a000_0000..0xffff_ffff_a080_0000).contains(&address);
                rdram.then_some("rdram")
            }
        }
    }

    /// Decode and validate a raw table entry word into an ISA `(context, pc)` target
    /// using the consuming transfer's ISA context and instruction mode (e.g. on ARMv4T
    /// GBA, `LDR pc` does not interwork while `BX` interworks on bit 0).
    pub fn decode_code_target(
        &self, raw: u64, ptr_bits: u16, site: Option<ir_analysis::Pc>, function_ctx: u32,
    ) -> Option<ir_core::provenance::Address> {
        use ir_core::{ast::ContextId, provenance::Address};
        match &self.bytes {
            ImageBytes::Gba { .. } => {
                if ptr_bits != 32 || raw > u64::from(u32::MAX) { return None; }
                let ctx = site.map_or(function_ctx, |s| s.0);
                let interworks = match site {
                    Some(s) if s.0 == arch_common::registers::gba::ARM.0 => self.locate(s.1)
                        .and_then(|(_, span)| span.bytes.get(..4))
                        .and_then(|b| b.try_into().ok().map(u32::from_le_bytes))
                        .is_some_and(|w| (w & 0x0fff_fff0) == 0x012f_ff10),
                    Some(s) if s.0 == arch_common::registers::gba::THUMB.0 => self.locate(s.1)
                        .and_then(|(_, span)| span.bytes.get(..2))
                        .and_then(|b| b.try_into().ok().map(u16::from_le_bytes))
                        .is_some_and(|hw| (hw & 0xff87) == 0x4700),
                    _ => false,
                };
                if interworks {
                    if raw & 1 != 0 {
                        Some(Address { context: arch_common::registers::gba::THUMB, pc: raw & !1 })
                    } else {
                        Some(Address { context: arch_common::registers::gba::ARM, pc: raw & !3 })
                    }
                } else if ctx == arch_common::registers::gba::THUMB.0 {
                    Some(Address { context: arch_common::registers::gba::THUMB, pc: raw & !1 })
                } else {
                    Some(Address { context: arch_common::registers::gba::ARM, pc: raw & !3 })
                }
            }
            ImageBytes::N64(_) => {
                let addr = match ptr_bits {
                    32 if raw <= u64::from(u32::MAX) => i64::from(raw as u32 as i32) as u64,
                    64 => {
                        let lo = i64::from(raw as u32 as i32) as u64;
                        if raw != lo { return None; }
                        raw
                    }
                    _ => return None,
                };
                (addr & 3 == 0).then_some(Address { context: ContextId(0), pc: addr })
            }
            ImageBytes::Pe(_) | ImageBytes::Elf(_) => {
                if ptr_bits != 64 { return None; }
                let hi = (raw as i64) >> 47;
                (hi == 0 || hi == -1).then_some(Address { context: ContextId(0), pc: raw })
            }
        }
    }

}
