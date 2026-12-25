//! Shared file/VA geometry. Relocations, imports and loader-owned holes are
//! separate from this preferred-base, pre-binding section inventory.
use std::collections::BTreeMap;

use arch_common::{ByteSpan, FileOffset, StaticVa, TargetProfile};

pub use crate::geometry::{canonical_span, insert_slot, u16_at, u32_at, u64_at};
use crate::geometry::{MAX_IMAGE_BYTES, Permissions, SegmentGeometry, validate_base_for};

pub const PAGE: u32 = 4096;
const MAX_IMAGE: u32 = MAX_IMAGE_BYTES as u32;
pub const EXECUTE: u32 = Permissions::PE_EXECUTE;
pub const WRITE: u32 = Permissions::PE_WRITE;

pub struct Layout<'a> {
    pub preferred: u64,
    pub base: u64,
    pub image_size: u32,
    pub flags: u16,
    pub opt: &'a [u8],
    pub directories: &'a [u8],
    pub raw: BTreeMap<u32,u32>,
    pub sections: Vec<Section<'a>>,
}

impl Layout<'_> {
    pub fn image_span(&self) -> ByteSpan<StaticVa> {
        ByteSpan::new(StaticVa(self.base), u64::from(self.image_size))
            .expect("validated PE image span")
    }
}

pub struct Section<'a> {
    pub name: [u8; 8],
    pub start: u32,
    pub offset: u32,
    pub size: u32,
    pub flags: u32,
    pub geometry: SegmentGeometry,
    pub data: &'a [u8],
}

pub fn validate_base(address: u64, align: u64, image_size: u32) -> Result<(), String> {
    validate_base_for(TargetProfile::x86_64_pe(), address, align, u64::from(image_size), "PE image")
}

fn describe_non_pe_magic(bytes: &[u8]) -> Option<String> {
    if bytes.len() >= 4 {
        if &bytes[..4] == b"\x7fELF" {
            return Some("input looks like an ELF executable, not a PE32+ executable; use --elf or `custom-ir elf`".into());
        }
        if &bytes[..4] == b"\x00asm" {
            return Some("unsupported WebAssembly (WASM) module; only x86-64 PE32+, x86-64 ELF64, GBA ROM, and N64 ROM are supported".into());
        }
        if matches!(
            &bytes[..4],
            [0xfe, 0xed, 0xfa, 0xce]
                | [0xce, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xcf]
                | [0xcf, 0xfa, 0xed, 0xfe]
                | [0xca, 0xfe, 0xba, 0xbe]
                | [0xbe, 0xba, 0xfe, 0xca]
        ) {
            return Some("unsupported Mach-O executable; only x86-64 PE32+, x86-64 ELF64, GBA ROM, and N64 ROM are supported".into());
        }
        if matches!(
            &bytes[..4],
            [0x80, 0x37, 0x12, 0x40] | [0x37, 0x80, 0x40, 0x12] | [0x40, 0x12, 0x37, 0x80]
        ) {
            return Some("input looks like an N64 ROM, not a PE32+ executable; use `custom-ir n64`".into());
        }
    }
    None
}

fn pe_machine_name(machine: u16) -> &'static str {
    match machine {
        0x014c => "IMAGE_FILE_MACHINE_I386 (x86 32-bit)",
        0x01c0 | 0x01c4 => "IMAGE_FILE_MACHINE_ARM (ARM 32-bit)",
        0xaa64 => "IMAGE_FILE_MACHINE_ARM64",
        0x0200 => "IMAGE_FILE_MACHINE_IA64",
        0x5064 => "IMAGE_FILE_MACHINE_RISCV64",
        _ => "unknown",
    }
}

pub fn layout(bytes: &[u8], base: Option<u64>) -> Result<Layout<'_>, String> {
    if let Some(hint) = describe_non_pe_magic(bytes) {
        return Err(hint);
    }
    if bytes.len() < 64 || &bytes[..2] != b"MZ" {
        return Err("not a PE executable (missing DOS header)".into());
    }
    let nt = u32_at(bytes, 60) as usize;
    let coff = bytes.get(nt..nt + 24).filter(|coff| nt >= 64 && &coff[..4] == b"PE\0\0")
        .ok_or("not a PE executable (missing PE signature or COFF header)")?;
    let machine = u16_at(coff, 4);
    if machine != 0x8664 {
        return Err(format!(
            "unsupported PE machine {} (Machine={machine:#06x}); only x86-64 PE32+ (0x8664) is supported",
            pe_machine_name(machine)
        ));
    }
    let flags = u16_at(coff, 22);
    if flags & 2 == 0 { return Err("PE image is not an executable or DLL".into()); }
    let optional_end = nt + 24 + usize::from(u16_at(coff, 20));
    let opt = bytes.get(nt + 24..optional_end).filter(|opt| opt.len() >= 112)
        .ok_or("truncated PE32+ optional header")?;
    let opt_magic = u16_at(opt, 0);
    if opt_magic != 0x20b {
        if opt_magic == 0x10b {
            return Err("unsupported 32-bit PE32 executable (optional-header magic 0x010b); only 64-bit PE32+ (0x020b) is supported".into());
        }
        return Err(format!("not a PE32+ executable (optional-header magic {opt_magic:#06x} != 0x020b)"));
    }
    let preferred = u64_at(opt, 24);
    let image_size = u32_at(opt, 56);
    let headers = u32_at(opt, 60);
    let section_align = u32_at(opt, 32);
    let file_align = u32_at(opt, 36);
    if !section_align.is_power_of_two() || section_align < PAGE || !file_align.is_power_of_two()
        || !(512..=65536).contains(&file_align) || file_align > section_align {
        return Err("unsupported or malformed PE section/file alignment (sub-page sections not modeled)".into());
    }
    if image_size == 0 || image_size > MAX_IMAGE || !image_size.is_multiple_of(section_align) {
        return Err("invalid or oversized PE SizeOfImage".into());
    }
    validate_base(preferred, 0x10000, image_size)?;
    if let Some(base) = base { validate_base(base, u64::from(PAGE), image_size)?; }
    let effective_base = base.unwrap_or(preferred);
    let profile = TargetProfile::x86_64_pe();
    let section_count = usize::from(u16_at(coff, 6));
    let section_end = optional_end + section_count * 40;
    if !(1..=96).contains(&section_count) || headers > image_size || headers as usize > bytes.len()
        || (headers as usize) < section_end || !headers.is_multiple_of(file_align) {
        return Err("invalid PE headers or section table bounds".into());
    }
    let directory_count = u32_at(opt, 108) as usize;
    if directory_count > 16 || directory_count > (opt.len() - 112) / 8 {
        return Err("invalid PE data-directory count".into());
    }
    let mut raw = BTreeMap::from([(0, headers)]);
    let mut virtual_spans = BTreeMap::from([(0, headers)]);
    let header_geometry = SegmentGeometry::place(
        profile,
        effective_base,
        0,
        u64::from(headers),
        FileOffset(0),
        u64::from(headers),
        Permissions::from_pe(0),
    )
    .map_err(|e| format!("invalid PE headers geometry: {e}"))?;
    let mut sections = vec![Section {
        name: *b"headers\0",
        start: 0,
        offset: 0,
        size: headers,
        flags: 0,
        geometry: header_geometry,
        data: &bytes[..headers as usize],
    }];
    for record in bytes[optional_end..section_end].as_chunks::<40>().0 {
        let size = u32_at(record, 8);
        let start = u32_at(record, 12);
        let raw_size = u32_at(record, 16);
        let offset = u32_at(record, 20);
        let flags = u32_at(record, 36);
        let data = if raw_size == 0 { &[][..] } else {
            let end = offset.checked_add(raw_size).ok_or("PE section raw size overflow")?;
            if !offset.is_multiple_of(file_align) || !raw_size.is_multiple_of(file_align) {
                return Err("unaligned PE section raw data".into());
            }
            insert_slot(&mut raw, offset, end, "PE section raw data")?;
            bytes.get(offset as usize..end as usize).ok_or("PE section raw data exceeds the file")?
        };
        if size == 0 && raw_size == 0 { continue; }
        let end = start.checked_add(size).filter(|&end| end <= image_size).ok_or("PE section exceeds SizeOfImage")?;
        if size == 0 || !start.is_multiple_of(section_align)
            || raw_size > size.next_multiple_of(file_align) {
            return Err(format!("malformed PE section at RVA {start:#x}"));
        }
        insert_slot(&mut virtual_spans, start, end, "PE virtual sections")?;
        let backed = size.min(raw_size);
        let geometry = SegmentGeometry::place(
            profile,
            effective_base,
            u64::from(start),
            u64::from(size),
            FileOffset(u64::from(offset)),
            u64::from(backed),
            Permissions::from_pe(flags),
        )
        .map_err(|e| format!("malformed PE section at RVA {start:#x}: {e}"))?;
        let name = *record.first_chunk::<8>().expect("section name");
        sections.push(Section { name, start, offset, size, flags, geometry, data: &data[..backed as usize] });
    }
    sections.sort_unstable_by_key(|section| section.start);
    Ok(Layout {
        preferred,
        base: effective_base,
        image_size,
        flags,
        opt,
        directories: &opt[112..112 + 8 * directory_count],
        raw,
        sections,
    })
}
