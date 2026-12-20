//! Minimal zero-dependency ELF64 little-endian x86-64 `PT_LOAD` geometry.
//!
//! Mirrors `ir_analysis::pe` so `ir-sat` can authenticate immutable ELF64
//! images and derive writable/executable segment spans without depending on
//! external parser crates.
use crate::pe::{canonical_span, u16_at, u32_at, u64_at};

const MAX_IMAGE: u64 = 1 << 30;
pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_X86_64: u16 = 62;

pub struct Layout<'a> {
    pub kind: u16,
    pub base: u64,
    pub image_start: u64,
    pub image_end: u64,
    pub relro: Option<(u64, u64)>,
    pub has_dynamic: bool,
    pub loads: Vec<Segment<'a>>,
}

pub struct Segment<'a> {
    pub vaddr: u64,
    pub offset: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub flags: u32,
    pub data: &'a [u8],
}

/// Parse and validate `PT_LOAD` segments of an x86-64 little-endian ELF64
/// executable or PIE. `base` is the load bias (`0` for `ET_EXEC`, non-zero
/// canonical load bias for `ET_DYN`).
pub fn layout<'a>(bytes: &'a [u8], base: u64) -> Result<Layout<'a>, String> {
    let ehdr = bytes
        .get(..64)
        .filter(|h| &h[..4] == b"\x7fELF")
        .ok_or("not an ELF executable (missing magic or truncated header)")?;
    if ehdr[4] != 2 || ehdr[5] != 1 {
        return Err("not a 64-bit little-endian ELF executable".into());
    }
    let kind = u16_at(ehdr, 16);
    if !matches!(kind, ET_EXEC | ET_DYN) {
        return Err("ELF image is not ET_EXEC or ET_DYN".into());
    }
    if kind == ET_EXEC && base != 0 {
        return Err("ET_EXEC image must use load bias 0".into());
    }
    if u16_at(ehdr, 18) != EM_X86_64 {
        return Err("not an x86-64 ELF executable (e_machine != EM_X86_64)".into());
    }
    let phoff = usize::try_from(u64_at(ehdr, 32)).map_err(|_| "ELF phoff overflow")?;
    let phentsize = usize::from(u16_at(ehdr, 54));
    let phnum = usize::from(u16_at(ehdr, 56));
    if phentsize < 56 || phnum == 0 {
        return Err("invalid ELF64 program header table".into());
    }
    let ph_len = phentsize
        .checked_mul(phnum)
        .ok_or("ELF program header table overflow")?;
    let table = bytes
        .get(phoff..phoff.checked_add(ph_len).ok_or("ELF program header end overflow")?)
        .ok_or("truncated ELF64 program header table")?;

    let mut loads = Vec::new();
    let mut relro = None;
    let mut has_dynamic = false;
    let mut image_start = u64::MAX;
    let mut image_end = 0u64;
    for chunk in table.chunks_exact(phentsize) {
        let p_type = u32_at(chunk, 0);
        let p_flags = u32_at(chunk, 4);
        let p_offset = u64_at(chunk, 8);
        let p_vaddr = u64_at(chunk, 16);
        let p_filesz = u64_at(chunk, 32);
        let p_memsz = u64_at(chunk, 40);
        if p_type == PT_DYNAMIC {
            has_dynamic = true;
            continue;
        }
        if p_type == PT_GNU_RELRO {
            let va = base.checked_add(p_vaddr).ok_or("RELRO address overflow")?;
            let end = va.checked_add(p_memsz).ok_or("RELRO end overflow")?;
            relro = Some((va, end));
            continue;
        }
        if p_type != PT_LOAD {
            continue;
        }
        if p_filesz > p_memsz || p_memsz > MAX_IMAGE {
            return Err("invalid ELF64 PT_LOAD segment size".into());
        }
        let va = base.checked_add(p_vaddr).ok_or("PT_LOAD address overflow")?;
        if !canonical_span(va, p_memsz) {
            return Err("PT_LOAD segment outside canonical address space".into());
        }
        let end = va.checked_add(p_memsz).ok_or("PT_LOAD end overflow")?;
        let off = usize::try_from(p_offset).map_err(|_| "PT_LOAD file offset overflow")?;
        let fsz = usize::try_from(p_filesz).map_err(|_| "PT_LOAD file size overflow")?;
        let data = bytes
            .get(off..off.checked_add(fsz).ok_or("PT_LOAD file range overflow")?)
            .ok_or("truncated ELF64 PT_LOAD segment data")?;
        if p_memsz > 0 {
            image_start = image_start.min(va);
            image_end = image_end.max(end);
        }
        loads.push(Segment {
            vaddr: va,
            offset: p_offset,
            filesz: p_filesz,
            memsz: p_memsz,
            flags: p_flags,
            data,
        });
    }
    if loads.is_empty() || image_start >= image_end {
        return Err("ELF64 image has no non-empty PT_LOAD segments".into());
    }
    loads.sort_by_key(|s| (s.vaddr, s.memsz));
    for pair in loads.windows(2) {
        let end = pair[0].vaddr.saturating_add(pair[0].memsz);
        if end > pair[1].vaddr {
            return Err("overlapping ELF64 PT_LOAD segments".into());
        }
    }
    Ok(Layout {
        kind,
        base,
        image_start,
        image_end,
        relro,
        has_dynamic,
        loads,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_elf64(kind: u16, machine: u16, segs: &[(u32, u32, u64, u64, u64, u64)]) -> Vec<u8> {
        let mut buf = vec![0u8; 64 + segs.len() * 56 + 0x200];
        buf[..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[16..18].copy_from_slice(&kind.to_le_bytes());
        buf[18..20].copy_from_slice(&machine.to_le_bytes());
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&(segs.len() as u16).to_le_bytes());
        for (i, &(ty, flags, off, vaddr, filesz, memsz)) in segs.iter().enumerate() {
            let p = 64 + i * 56;
            buf[p..p + 4].copy_from_slice(&ty.to_le_bytes());
            buf[p + 4..p + 8].copy_from_slice(&flags.to_le_bytes());
            buf[p + 8..p + 16].copy_from_slice(&off.to_le_bytes());
            buf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
            buf[p + 32..p + 40].copy_from_slice(&filesz.to_le_bytes());
            buf[p + 40..p + 48].copy_from_slice(&memsz.to_le_bytes());
        }
        buf
    }

    #[test]
    fn elf64_layout_validates_headers_and_overlap() {
        let good = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_X | 4, 0x100, 0x401000, 0x40, 0x40),
                (PT_LOAD, PF_W | 4, 0x180, 0x402000, 0x20, 0x20),
            ],
        );
        let parsed = layout(&good, 0).expect("valid ET_EXEC");
        assert_eq!(parsed.image_start, 0x401000);
        assert_eq!(parsed.image_end, 0x402020);
        assert_eq!(parsed.loads.len(), 2);
        // Non-zero base on ET_EXEC must fail.
        assert!(layout(&good, 0x5555_0000_0000).is_err());
        // Wrong architecture must fail.
        let arm = synthetic_elf64(ET_EXEC, 183, &[(PT_LOAD, PF_X, 0x100, 0x401000, 0x10, 0x10)]);
        assert!(layout(&arm, 0).is_err());
        // Overlapping PT_LOAD must fail.
        let overlap = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_X, 0x100, 0x401000, 0x40, 0x40),
                (PT_LOAD, PF_W, 0x140, 0x401020, 0x20, 0x20),
            ],
        );
        assert!(layout(&overlap, 0).is_err());
    }
}
