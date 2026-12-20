//! Shared file/VA geometry. Relocations, imports and loader-owned holes are
//! separate from this preferred-base, pre-binding section inventory.
use std::collections::BTreeMap;

pub const PAGE: u32 = 4096;
const MAX_IMAGE: u32 = 1 << 30;
pub const EXECUTE: u32 = 0x2000_0000;
pub const WRITE: u32 = 0x8000_0000;

pub struct Layout<'a> {
    pub preferred: u64,
    pub image_size: u32,
    pub flags: u16,
    pub opt: &'a [u8],
    pub directories: &'a [u8],
    pub raw: BTreeMap<u32,u32>,
    pub sections: Vec<Section<'a>>,
}

pub struct Section<'a> {
    pub name: [u8; 8],
    pub start: u32,
    pub offset: u32,
    pub size: u32,
    pub flags: u32,
    pub data: &'a [u8],
}

pub fn u16_at(data: &[u8], at: usize) -> u16 {
    u16::from_le_bytes(*data[at..].first_chunk().expect("validated PE field"))
}

pub fn u32_at(data: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(*data[at..].first_chunk().expect("validated PE field"))
}

pub fn u64_at(data: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(*data[at..].first_chunk().expect("validated PE field"))
}

pub fn canonical_span(start: u64, size: u64) -> bool {
    let Some(end) = start.checked_add(size) else { return false };
    arch_common::registers::x86::canonical(start) && (size == 0 || (arch_common::registers::x86::canonical(end - 1) && start >> 47 == (end - 1) >> 47))
}
pub fn insert_slot<T: Copy + Ord + std::fmt::LowerHex>(slots: &mut BTreeMap<T, T>, start: T, end: T, what: &str) -> Result<(), String> {
    if slots.range(..end).next_back().is_some_and(|(_, &prev_end)| prev_end > start) {
        return Err(format!("overlapping {what} at RVA {start:#x}"));
    }
    slots.insert(start, end);
    Ok(())
}

pub fn validate_base(address: u64, align: u64, image_size: u32) -> Result<(), String> {
    if !address.is_multiple_of(align) || !canonical_span(address, u64::from(image_size)) {
        return Err(format!("PE image at base {address:#x} is unaligned or outside the canonical address space"));
    }
    Ok(())
}

pub fn layout(bytes: &[u8], base: Option<u64>) -> Result<Layout<'_>, String> {
    if bytes.len() < 64 || &bytes[..2] != b"MZ" {
        return Err("not a PE executable (missing DOS header)".into());
    }
    let nt = u32_at(bytes, 60) as usize;
    let coff = bytes.get(nt..nt + 24).filter(|coff| nt >= 64 && &coff[..4] == b"PE\0\0")
        .ok_or("not a PE executable (missing PE signature or COFF header)")?;
    if u16_at(coff, 4) != 0x8664 { return Err("not an x86-64 PE executable (Machine != 0x8664)".into()); }
    let flags = u16_at(coff, 22);
    if flags & 2 == 0 { return Err("PE image is not an executable or DLL".into()); }
    let optional_end = nt + 24 + usize::from(u16_at(coff, 20));
    let opt = bytes.get(nt + 24..optional_end).filter(|opt| opt.len() >= 112)
        .ok_or("truncated PE32+ optional header")?;
    if u16_at(opt, 0) != 0x20b { return Err("not a PE32+ executable (optional-header magic != 0x20b)".into()); }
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
    let mut sections = vec![Section { name: *b"headers\0", start: 0, offset: 0, size: headers, flags: 0, data: &bytes[..headers as usize] }];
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
        let name = *record.first_chunk::<8>().expect("section name");
        sections.push(Section { name, start, offset, size, flags, data: &data[..backed as usize] });
    }
    sections.sort_unstable_by_key(|section| section.start);
    Ok(Layout { preferred, image_size, flags, opt, directories: &opt[112..112+8*directory_count], raw, sections })
}
