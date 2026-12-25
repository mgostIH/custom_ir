//! Minimal zero-dependency ELF64 little-endian x86-64 `PT_LOAD` geometry.
//!
//! Shared by `ir-image` and `ir-sat` so checked segment bounds, canonicality,
//! `PN_XNUM`, `PT_GNU_RELRO`, and `PT_DYNAMIC` rules have one authority.
use arch_common::{ByteSpan, FileOffset, StaticVa, TargetProfile};

use crate::geometry::{
    MAX_IMAGE_BYTES, MAX_LOAD_SEGMENTS, Permissions, SegmentGeometry, place_nonempty_span,
    relro_full_page_end, u16_at, u32_at, u64_at, validate_page_base,
};

pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PF_X: u32 = Permissions::ELF_PF_X;
pub const PF_W: u32 = Permissions::ELF_PF_W;
pub const PF_R: u32 = Permissions::ELF_PF_R;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_X86_64: u16 = 62;
pub const PN_XNUM: u16 = 0xffff;
const SHN_UNDEF: u16 = 0;
const SHN_LORESERVE: u16 = 0xff00;
const SHN_XINDEX: u16 = 0xffff;
const SHT_NOBITS: u32 = 8;
const ELFCLASS32: u8 = 1;
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ELFDATA2MSB: u8 = 2;
const EV_CURRENT: u8 = 1;

pub struct Layout<'a> {
    pub kind: u16,
    pub base: u64,
    pub image_start: u64,
    pub image_end: u64,
    /// Unrounded `PT_GNU_RELRO` virtual range, used for strict overlap refusal.
    pub declared_relro: Option<ByteSpan<StaticVa>>,
    /// `PT_GNU_RELRO` truncated to its last full page boundary, matching the Linux loader.
    pub relro: Option<ByteSpan<StaticVa>>,
    /// Non-empty `PT_DYNAMIC` virtual range, when present.
    pub dynamic: Option<ByteSpan<StaticVa>>,
    /// True whenever any `PT_DYNAMIC` header is present (including zero-`p_memsz`).
    pub has_dynamic: bool,
    pub loads: Vec<Segment<'a>>,
}

pub struct Segment<'a> {
    pub geometry: SegmentGeometry,
    pub vaddr: u64,
    pub offset: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub flags: u32,
    pub data: &'a [u8],
}

/// Emit targeted diagnostics for non-ELF64 inputs (PE, WASM, Mach-O, N64, ELF32, MSB).
pub fn describe_non_elf64_magic(bytes: &[u8]) -> Option<String> {
    if bytes.len() >= 2 && &bytes[..2] == b"MZ" {
        return Some("input looks like a Windows PE (MZ) executable, not an ELF64 executable; use --pe or `custom-ir pe`".into());
    }
    if bytes.len() >= 4 {
        if &bytes[..4] == b"\x00asm" {
            return Some("unsupported WebAssembly (WASM) module; only x86-64 ELF64, x86-64 PE32+, GBA ROM, and N64 ROM are supported".into());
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
            return Some("unsupported Mach-O executable; only x86-64 ELF64, x86-64 PE32+, GBA ROM, and N64 ROM are supported".into());
        }
        if matches!(
            &bytes[..4],
            [0x80, 0x37, 0x12, 0x40] | [0x37, 0x80, 0x40, 0x12] | [0x40, 0x12, 0x37, 0x80]
        ) {
            return Some(
                "input looks like an N64 ROM, not an ELF64 executable; use `custom-ir n64`".into(),
            );
        }
    }
    if bytes.len() >= 6 && &bytes[..4] == b"\x7fELF" {
        let class = bytes[4];
        let data = bytes[5];
        if class == ELFCLASS32 {
            return Some("unsupported 32-bit ELF32 executable; only 64-bit little-endian x86-64 ELF64 is supported (for GBA ELF+ROM use --real DIR)".into());
        }
        if data == ELFDATA2MSB {
            return Some("unsupported big-endian ELF executable; only little-endian x86-64 ELF64 is supported".into());
        }
    }
    None
}

/// Human-readable name for known unsupported ELF `e_machine` codes.
pub fn elf_machine_name(machine: u16) -> &'static str {
    match machine {
        3 => "EM_386 (x86 32-bit)",
        40 => "EM_ARM (ARM 32-bit)",
        183 => "EM_AARCH64 (ARM64)",
        8 => "EM_MIPS",
        243 => "EM_RISCV",
        20 => "EM_PPC",
        21 => "EM_PPC64",
        _ => "unknown",
    }
}

/// Parse and validate `PT_LOAD`, `PT_GNU_RELRO`, and `PT_DYNAMIC` geometry of
/// an x86-64 little-endian ELF64 executable or PIE. `base` is the load bias
/// (`0` for `ET_EXEC`, page-aligned canonical load bias for `ET_DYN`).
pub fn layout<'a>(bytes: &'a [u8], base: u64) -> Result<Layout<'a>, String> {
    if let Some(hint) = describe_non_elf64_magic(bytes) {
        return Err(hint);
    }
    let ehdr = bytes
        .get(..64)
        .filter(|h| &h[..4] == b"\x7fELF")
        .ok_or("not a little-endian ELF64 executable (missing magic or truncated header)")?;
    if ehdr[4] != ELFCLASS64 || ehdr[5] != ELFDATA2LSB || ehdr[6] != EV_CURRENT {
        return Err("not a 64-bit little-endian ELF executable".into());
    }
    let machine = u16_at(ehdr, 18);
    if machine != EM_X86_64 {
        return Err(format!(
            "unsupported ELF machine {} (e_machine={machine:#x}); only x86-64 (EM_X86_64) ELF64 is supported",
            elf_machine_name(machine)
        ));
    }
    let kind = u16_at(ehdr, 16);
    match kind {
        ET_EXEC => {
            if base != 0 {
                return Err("ET_EXEC image must use load bias 0".into());
            }
        }
        ET_DYN => {
            validate_page_base(base, "load base")?;
        }
        _ => return Err("not an executable ELF file (ET_EXEC or ET_DYN)".into()),
    }
    let phoff_raw = u64_at(ehdr, 32);
    let phentsize = usize::from(u16_at(ehdr, 54));
    let raw_phnum = u16_at(ehdr, 56);
    let phnum = if raw_phnum < PN_XNUM {
        usize::from(raw_phnum)
    } else {
        let shoff = usize::try_from(u64_at(ehdr, 40)).map_err(|_| "ELF shoff overflow")?;
        let shentsize = usize::from(u16_at(ehdr, 58));
        if shoff == 0 {
            return Err("missing ELF64 section headers for PN_XNUM program header count".into());
        }
        if shentsize != 64 {
            return Err("invalid ELF64 section header entry size for PN_XNUM".into());
        }
        let sh0_end = shoff
            .checked_add(64)
            .ok_or("ELF64 section header 0 end overflow")?;
        let sh0 = bytes
            .get(shoff..sh0_end)
            .ok_or("truncated ELF64 section header 0 for PN_XNUM")?;
        let raw_shnum = u16_at(ehdr, 60);
        let shnum = if raw_shnum > 0 {
            u32::from(raw_shnum)
        } else {
            u32::try_from(u64_at(sh0, 32))
                .map_err(|_| "invalid ELF64 extended e_shnum for PN_XNUM")?
        };
        if shnum > 0 {
            let sh_len = usize::try_from(shnum)
                .ok()
                .and_then(|n| n.checked_mul(64))
                .ok_or("ELF64 section header table overflow for PN_XNUM")?;
            let sh_end = shoff
                .checked_add(sh_len)
                .ok_or("ELF64 section header table end overflow for PN_XNUM")?;
            if sh_end > bytes.len() {
                return Err("truncated ELF64 section header table for PN_XNUM".into());
            }
            let raw_shstrndx = u16_at(ehdr, 62);
            let shstrndx = if raw_shstrndx == SHN_XINDEX {
                u32_at(sh0, 40)
            } else if raw_shstrndx == SHN_UNDEF {
                return Err("missing ELF64 e_shstrndx for PN_XNUM".into());
            } else if raw_shstrndx >= SHN_LORESERVE {
                return Err("invalid ELF64 e_shstrndx for PN_XNUM".into());
            } else {
                u32::from(raw_shstrndx)
            };
            if shstrndx >= shnum {
                return Err("invalid ELF64 e_shstrndx for PN_XNUM".into());
            }
            let shstr_off = usize::try_from(shstrndx)
                .ok()
                .and_then(|idx| idx.checked_mul(64))
                .and_then(|rel| shoff.checked_add(rel))
                .ok_or("ELF64 e_shstrndx offset overflow for PN_XNUM")?;
            let shstr_hdr = bytes
                .get(
                    shstr_off
                        ..shstr_off
                            .checked_add(64)
                            .ok_or("ELF64 shstrtab header overflow")?,
                )
                .ok_or("truncated ELF64 shstrtab header for PN_XNUM")?;
            let shstr_type = u32_at(shstr_hdr, 4);
            let shstr_size = u64_at(shstr_hdr, 32);
            if shstr_type != SHT_NOBITS && shstr_size > 0 {
                let data_off = usize::try_from(u64_at(shstr_hdr, 24))
                    .map_err(|_| "ELF64 shstrtab offset overflow for PN_XNUM")?;
                let data_len = usize::try_from(shstr_size)
                    .map_err(|_| "ELF64 shstrtab size overflow for PN_XNUM")?;
                let data_end = data_off
                    .checked_add(data_len)
                    .ok_or("ELF64 shstrtab end overflow for PN_XNUM")?;
                if data_end > bytes.len() {
                    return Err("truncated ELF64 shstrtab for PN_XNUM".into());
                }
            }
        }
        usize::try_from(u32_at(sh0, 44))
            .map_err(|_| "ELF64 PN_XNUM program header count overflow")?
    };
    if phoff_raw == 0 || phnum == 0 {
        return Err("invalid ELF64 program header table".into());
    }
    if phentsize != 56 {
        return Err("invalid ELF64 program header entry size".into());
    }
    let phoff = usize::try_from(phoff_raw).map_err(|_| "ELF phoff overflow")?;
    let ph_len = phentsize
        .checked_mul(phnum)
        .ok_or("ELF program header table overflow")?;
    let table = bytes
        .get(
            phoff
                ..phoff
                    .checked_add(ph_len)
                    .ok_or("ELF program header end overflow")?,
        )
        .ok_or("truncated ELF64 program header table")?;

    let profile = TargetProfile::x86_64_elf();
    let mut loads = Vec::new();
    let mut load_count = 0usize;
    let mut total_memsz = 0u64;
    let mut declared_relro = None;
    let mut dynamic = None;
    let mut has_dynamic = false;
    for chunk in table.chunks_exact(phentsize) {
        let p_type = u32_at(chunk, 0);
        let p_flags = u32_at(chunk, 4);
        let p_offset = u64_at(chunk, 8);
        let p_vaddr = u64_at(chunk, 16);
        let p_filesz = u64_at(chunk, 32);
        let p_memsz = u64_at(chunk, 40);
        if p_type == PT_DYNAMIC {
            has_dynamic = true;
            if p_memsz != 0 {
                let span = place_nonempty_span(profile, base, p_vaddr, p_memsz)
                    .map_err(|e| format!("PT_DYNAMIC segment at {p_vaddr:#x}: {e}"))?;
                if dynamic.is_some() {
                    return Err("duplicate or ambiguous PT_DYNAMIC segment".into());
                }
                dynamic = Some(span);
            }
            continue;
        }
        if p_type == PT_GNU_RELRO {
            if p_memsz == 0 {
                continue;
            }
            let span = place_nonempty_span(profile, base, p_vaddr, p_memsz)
                .map_err(|e| format!("PT_GNU_RELRO segment at {p_vaddr:#x}: {e}"))?;
            if declared_relro.is_some() {
                return Err("duplicate or ambiguous PT_GNU_RELRO segment".into());
            }
            declared_relro = Some(span);
            continue;
        }
        if p_type != PT_LOAD {
            continue;
        }
        if p_filesz > p_memsz {
            return Err(format!(
                "invalid ELF64 PT_LOAD segment size at {p_vaddr:#x}"
            ));
        }
        if load_count >= MAX_LOAD_SEGMENTS {
            return Err(format!(
                "ELF has more than {MAX_LOAD_SEGMENTS} loadable segments"
            ));
        }
        load_count += 1;
        if p_memsz == 0 {
            continue;
        }
        if p_memsz > MAX_IMAGE_BYTES {
            return Err(format!(
                "loadable segment at {p_vaddr:#x} is malformed or too large"
            ));
        }
        total_memsz = total_memsz
            .checked_add(p_memsz)
            .filter(|&sum| sum <= MAX_IMAGE_BYTES)
            .ok_or_else(|| {
                format!("aggregate loadable segment memory exceeds {MAX_IMAGE_BYTES} bytes")
            })?;
        let geometry = SegmentGeometry::place(
            profile,
            base,
            p_vaddr,
            p_memsz,
            FileOffset(p_offset),
            p_filesz,
            Permissions::from_elf(p_flags),
        )
        .map_err(|e| format!("segment at {p_vaddr:#x} does not fit the canonical address space at base {base:#x}: {e}"))?;
        let data = if p_filesz == 0 {
            &[][..]
        } else {
            let off = usize::try_from(p_offset).map_err(|_| "PT_LOAD file offset overflow")?;
            let fsz = usize::try_from(p_filesz).map_err(|_| "PT_LOAD file size overflow")?;
            bytes
                .get(off..off.checked_add(fsz).ok_or("PT_LOAD file range overflow")?)
                .ok_or_else(|| format!("segment at {p_vaddr:#x} is outside the file"))?
        };
        loads.push(Segment {
            vaddr: geometry.vaddr().get(),
            offset: p_offset,
            filesz: p_filesz,
            memsz: p_memsz,
            flags: p_flags,
            geometry,
            data,
        });
    }
    if loads.is_empty() {
        return Err("ELF64 image has no non-empty PT_LOAD segments".into());
    }
    loads.sort_by_key(|s| (s.vaddr, s.memsz));
    if loads
        .windows(2)
        .any(|pair| pair[0].geometry.overlaps(&pair[1].geometry))
    {
        return Err("loadable segments overlap".into());
    }
    let image_start = loads[0].geometry.vaddr().get();
    let image_end = loads[loads.len() - 1].geometry.end_raw();
    debug_assert!(image_start < image_end);
    let relro = declared_relro.and_then(relro_full_page_end);
    Ok(Layout {
        kind,
        base,
        image_start,
        image_end,
        declared_relro,
        relro,
        dynamic,
        has_dynamic,
        loads,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_elf64(
        kind: u16,
        machine: u16,
        segs: &[(u32, u32, u64, u64, u64, u64)],
    ) -> Vec<u8> {
        let mut buf = vec![0u8; 64 + segs.len() * 56 + 0x200];
        buf[..4].copy_from_slice(b"\x7fELF");
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&kind.to_le_bytes());
        buf[18..20].copy_from_slice(&machine.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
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
                (PT_LOAD, PF_X | PF_R, 0x100, 0x401000, 0x40, 0x40),
                (PT_LOAD, PF_W | PF_R, 0x180, 0x402000, 0x20, 0x20),
            ],
        );
        let parsed = layout(&good, 0).expect("valid ET_EXEC");
        assert_eq!(parsed.image_start, 0x401000);
        assert_eq!(parsed.image_end, 0x402020);
        assert_eq!(parsed.loads.len(), 2);
        // Non-zero base on ET_EXEC must fail.
        assert!(layout(&good, 0x5555_0000_0000).is_err());
        // Wrong architecture must fail with machine name hint.
        let arm = synthetic_elf64(
            ET_EXEC,
            183,
            &[(PT_LOAD, PF_X, 0x100, 0x401000, 0x10, 0x10)],
        );
        let err = layout(&arm, 0).err().expect("ARM64 must fail");
        assert!(err.contains("EM_AARCH64"), "{err}");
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

    #[test]
    fn elf64_layout_enforces_parity_gaps() {
        // Non-ELF64 format hints match ir-image.
        assert!(
            layout(b"MZ\0\0", 0)
                .err()
                .expect("MZ")
                .contains("Windows PE")
        );
        assert!(
            layout(b"\x00asm\x01\0\0\0", 0)
                .err()
                .expect("WASM")
                .contains("WASM")
        );
        assert!(
            layout(b"\xcf\xfa\xed\xfe\0\0\0\0", 0)
                .err()
                .expect("Mach-O")
                .contains("Mach-O")
        );
        assert!(
            layout(&[0x80, 0x37, 0x12, 0x40], 0)
                .err()
                .expect("N64")
                .contains("N64")
        );
        assert!(
            layout(b"\x7fELF\x01\x01\x01\0", 0)
                .err()
                .expect("ELF32")
                .contains("ELF32")
        );
        assert!(
            layout(b"\x7fELF\x02\x02\x01\0", 0)
                .err()
                .expect("MSB")
                .contains("big-endian")
        );

        // Unaligned or non-canonical PIE base rejected.
        let pie = synthetic_elf64(
            ET_DYN,
            EM_X86_64,
            &[(PT_LOAD, PF_R | PF_X, 0x100, 0x1000, 0x20, 0x20)],
        );
        assert!(layout(&pie, 0x5555_5555_4001).is_err());
        assert!(layout(&pie, 0x0000_8000_0000_0000).is_err());
        assert!(layout(&pie, 0x5555_5555_4000).is_ok());

        // Zero-memsz with nonzero filesz rejected even alongside a valid PT_LOAD; empty load table rejected.
        let bad_zero = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R | PF_X, 0x100, 0x402000, 0x10, 0x10),
                (PT_LOAD, PF_R, 0x100, 0x401000, 1, 0),
            ],
        );
        assert!(
            layout(&bad_zero, 0)
                .err()
                .expect("zero memsz nonzero filesz")
                .contains("size")
        );
        let empty_loads = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R, 0x100, 0x401000, 0, 0)],
        );
        assert!(layout(&empty_loads, 0).is_err());

        // Pure BSS segment maps cleanly without file backing, even with p_offset past EOF.
        let bss = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R | PF_X, 0x10_0000, 0x401000, 0, 0x100)],
        );
        let parsed = layout(&bss, 0).expect("pure BSS load with p_offset past EOF");
        assert!(parsed.loads[0].geometry.is_bss_only());
        assert_eq!(parsed.loads[0].geometry.executable_backing_span(), None);
        assert_eq!(
            parsed.loads[0].geometry.file_offset_of(StaticVa(0x401000)),
            None
        );

        // Canonical-hole crossing and unrepresentable exclusive end rejected.
        let hole = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R, 0x100, 0x0000_7fff_ffff_fff0, 0x20, 0x20)],
        );
        assert!(layout(&hole, 0).is_err());
        let wrap = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R, 0x100, 0xffff_ffff_ffff_fff0, 0x10, 0x10)],
        );
        assert!(layout(&wrap, 0).is_err());

        // Aggregate memsz > 1 GiB rejected.
        let oversized = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R, 0x100, 0x4000_0000, 0, 0x2000_0001),
                (PT_LOAD, PF_W, 0x100, 0x8000_0000, 0, 0x2000_0000),
            ],
        );
        assert!(layout(&oversized, 0).is_err());

        // > 4096 PT_LOAD segments rejected.
        let many_segs: Vec<_> = (0..=MAX_LOAD_SEGMENTS)
            .map(|i| (PT_LOAD, PF_R, 0, 0x40_0000 + (i as u64) * 0x1000, 0, 0x10))
            .collect();
        let too_many = synthetic_elf64(ET_EXEC, EM_X86_64, &many_segs);
        assert!(
            layout(&too_many, 0)
                .err()
                .expect("too many")
                .contains("4096")
        );

        // 4096 empty PT_LOADs + 1 non-empty PT_LOAD also hits MAX_LOAD_SEGMENTS.
        let mut empty_plus_one: Vec<_> = (0..MAX_LOAD_SEGMENTS)
            .map(|i| (PT_LOAD, PF_R, 0, 0x40_0000 + (i as u64) * 0x1000, 0, 0))
            .collect();
        empty_plus_one.push((PT_LOAD, PF_R, 0, 0x200_0000, 0, 0x10));
        assert!(
            layout(&synthetic_elf64(ET_EXEC, EM_X86_64, &empty_plus_one), 0)
                .err()
                .expect("4096 empty + 1 non-empty")
                .contains("4096")
        );

        // One zero-memsz PT_DYNAMIC followed by one non-empty PT_DYNAMIC succeeds
        // with has_dynamic = true and dynamic = Some(non-empty span).
        let dyn_zero_and_real = synthetic_elf64(
            ET_DYN,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x100, 0x100),
                (PT_DYNAMIC, PF_R | PF_W, 0, 0x0000_8000_0000_0000, 0, 0),
                (PT_DYNAMIC, PF_R | PF_W, 0x100, 0x1010, 0x40, 0x40),
            ],
        );
        let dyn_parsed = layout(&dyn_zero_and_real, 0x5555_5555_4000).expect("zero + real dynamic");
        assert!(dyn_parsed.has_dynamic);
        assert_eq!(
            dyn_parsed.dynamic.map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_5010, 0x5555_5555_5050))
        );

        // RELRO: zero-memsz ignored, subpage keeps declared_relro while relro is None,
        // duplicate non-empty RELRO rejected, canonical-hole RELRO/DYNAMIC rejected.
        let relro_zero_and_sub = synthetic_elf64(
            ET_DYN,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x100, 0x100),
                (PT_GNU_RELRO, PF_R, 0x100, 0x0000_8000_0000_0000, 0, 0),
                (PT_GNU_RELRO, PF_R, 0x100, 0x1020, 0x80, 0x80),
            ],
        );
        let parsed = layout(&relro_zero_and_sub, 0x5555_5555_4000).expect("subpage relro");
        assert_eq!(
            parsed
                .declared_relro
                .map(|s| (s.start().get(), s.end_raw())),
            Some((0x5555_5555_5020, 0x5555_5555_50a0))
        );
        assert_eq!(parsed.relro, None);

        let dup_relro = synthetic_elf64(
            ET_DYN,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x100, 0x100),
                (PT_GNU_RELRO, PF_R, 0x100, 0x1000, 0x40, 0x40),
                (PT_GNU_RELRO, PF_R, 0x140, 0x1040, 0x40, 0x40),
            ],
        );
        assert!(
            layout(&dup_relro, 0)
                .err()
                .expect("dup relro")
                .contains("duplicate")
        );

        let bad_relro = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R, 0x100, 0x401000, 0x20, 0x20),
                (
                    PT_GNU_RELRO,
                    PF_R,
                    0,
                    0x0000_7fff_ffff_f000,
                    0,
                    0xffff_0000_0000_2000,
                ),
            ],
        );
        assert!(
            layout(&bad_relro, 0)
                .err()
                .expect("bad relro")
                .contains("gap")
        );

        let bad_dyn = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[
                (PT_LOAD, PF_R, 0x100, 0x401000, 0x20, 0x20),
                (
                    PT_DYNAMIC,
                    PF_R | PF_W,
                    0,
                    0x0000_7fff_ffff_f000,
                    0,
                    0xffff_0000_0000_2000,
                ),
            ],
        );
        assert!(
            layout(&bad_dyn, 0)
                .err()
                .expect("bad dynamic")
                .contains("gap")
        );

        // PN_XNUM decodes sh_info from section header 0; missing section headers,
        // truncated carrier tables, invalid e_shstrndx/SHN_XINDEX, and truncated
        // .shstrtab all fail.
        let mut xnum = synthetic_elf64(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R, 0x100, 0x401000, 0x20, 0x20)],
        );
        xnum[56..58].copy_from_slice(&PN_XNUM.to_le_bytes());
        assert!(
            layout(&xnum, 0)
                .err()
                .expect("missing sh0")
                .contains("PN_XNUM")
        );
        let shoff = xnum.len();
        xnum.resize(shoff + 136, 0);
        xnum[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        xnum[58..60].copy_from_slice(&64u16.to_le_bytes());
        xnum[60..62].copy_from_slice(&2u16.to_le_bytes()); // sh0 + .shstrtab
        xnum[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx = 1
        xnum[shoff + 44..shoff + 48].copy_from_slice(&1u32.to_le_bytes()); // sh0.sh_info = 1 phdr
        let sh1 = shoff + 64;
        xnum[sh1 + 4..sh1 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        xnum[sh1 + 24..sh1 + 32].copy_from_slice(&((shoff + 128) as u64).to_le_bytes());
        xnum[sh1 + 32..sh1 + 40].copy_from_slice(&1u64.to_le_bytes());
        assert_eq!(layout(&xnum, 0).expect("PN_XNUM resolved").loads.len(), 1);

        let mut trunc_shnum = xnum.clone();
        trunc_shnum.truncate(shoff + 64);
        assert!(
            layout(&trunc_shnum, 0)
                .err()
                .expect("truncated e_shnum carrier table")
                .contains("truncated")
        );

        let mut trunc_ext_shnum = xnum.clone();
        trunc_ext_shnum[60..62].copy_from_slice(&0u16.to_le_bytes());
        trunc_ext_shnum[shoff + 32..shoff + 40].copy_from_slice(&2u64.to_le_bytes());
        assert_eq!(
            layout(&trunc_ext_shnum, 0)
                .expect("conforming extended sh_size PN_XNUM")
                .loads
                .len(),
            1
        );
        trunc_ext_shnum.truncate(shoff + 64);
        assert!(
            layout(&trunc_ext_shnum, 0)
                .err()
                .expect("truncated extended sh_size carrier table")
                .contains("truncated")
        );

        let mut zero_shstr = xnum.clone();
        zero_shstr.truncate(shoff + 64);
        zero_shstr[60..62].copy_from_slice(&1u16.to_le_bytes());
        zero_shstr[62..64].copy_from_slice(&0u16.to_le_bytes());
        assert!(
            layout(&zero_shstr, 0)
                .err()
                .expect("missing e_shstrndx")
                .contains("e_shstrndx")
        );

        let mut oob_shstr = xnum.clone();
        oob_shstr[62..64].copy_from_slice(&2u16.to_le_bytes());
        assert!(
            layout(&oob_shstr, 0)
                .err()
                .expect("e_shstrndx >= shnum")
                .contains("e_shstrndx")
        );

        let mut xindex_oob = xnum.clone();
        xindex_oob[62..64].copy_from_slice(&SHN_XINDEX.to_le_bytes());
        xindex_oob[shoff + 40..shoff + 44].copy_from_slice(&2u32.to_le_bytes());
        assert!(
            layout(&xindex_oob, 0)
                .err()
                .expect("SHN_XINDEX out of range")
                .contains("e_shstrndx")
        );

        let mut trunc_shstrtab = xnum.clone();
        trunc_shstrtab[sh1 + 32..sh1 + 40].copy_from_slice(&64u64.to_le_bytes());
        assert!(
            layout(&trunc_shstrtab, 0)
                .err()
                .expect("truncated shstrtab")
                .contains("shstrtab")
        );
    }
}
