//! Authenticate static callback-registration slots against original loader bytes.
//! Synthetic bindings alone never certify an instruction or an immutable slot.
use crate::{AdmittedImage, ImageBytes, LoadedExecutable};
use arch_common::registers::x86::LONG;
use ir_analysis::{elf as elf_layout, geometry::Permissions, pe as pe_layout};
use ir_core::provenance::Address;
use object::elf;
use std::collections::BTreeMap;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const SHN_UNDEF: u16 = 0;

/// Raw ELF/PE metadata certificates read directly from the SHA-1-verified input bytes.
enum RawImageAuth {
    Elf {
        exec_segments: Vec<(u64, u64)>,
        pltgot_header: Option<(u64, u64)>,
        pltgot_overflow: bool,
        reloc_syms: BTreeMap<u64, bool>,
    },
    Pe {
        base: u64,
        sections: Vec<PeRawSection>,
    },
    None,
}

struct PeRawSection {
    start: u32,
    virtual_end: u32,
    backed_end: u32,
    flags: u32,
}

impl RawImageAuth {
    fn from_elf(raw: &[u8], load_base: u64) -> Result<Self, String> {
        let layout = elf_layout::layout(raw, load_base)?;
        let exec_segments: Vec<(u64, u64)> = layout
            .loads
            .iter()
            .filter(|seg| {
                seg.flags & elf_layout::PF_X != 0
                    && seg.flags & elf_layout::PF_W == 0
                    && seg.filesz > 0
            })
            .filter_map(|seg| Some((seg.vaddr, seg.vaddr.checked_add(seg.filesz)?)))
            .collect();
        let read_seg = |addr: u64, len: u64| -> Option<&[u8]> {
            let end = addr.checked_add(len)?;
            for seg in &layout.loads {
                let seg_end = seg.vaddr.checked_add(seg.filesz)?;
                if seg.vaddr <= addr && end <= seg_end {
                    let start = usize::try_from(addr - seg.vaddr).ok()?;
                    let size = usize::try_from(len).ok()?;
                    return seg.data.get(start..start.checked_add(size)?);
                }
            }
            None
        };
        let mut pltgot_header = None;
        let mut pltgot_overflow = false;
        let mut reloc_syms: BTreeMap<u64, bool> = BTreeMap::new();
        if let Some(dyn_span) = layout.dynamic
            && let Some(dyn_bytes) = read_seg(dyn_span.start().get(), dyn_span.len())
        {
            let mut tags = BTreeMap::new();
            for entry in dyn_bytes.as_chunks::<16>().0 {
                let tag =
                    elf::DynamicTag(i64::from_le_bytes(entry[0..8].try_into().expect("8 bytes")));
                if tag == elf::DT_NULL {
                    break;
                }
                let val = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                // The loader may continue without a certificate when PLTGOT
                // repeats, but neither resolver header is safe to authenticate.
                if tags.insert(tag, val).is_some()
                    && (tag == elf::DT_PLTGOT || crate::elf::RELOCATION_TAGS.contains(&tag))
                {
                    return Ok(Self::None);
                }
            }
            let Ok(tables) = crate::elf::DynamicTables::parse(load_base, &tags) else {
                return Ok(Self::None);
            };
            if let Some(&raw_pltgot) = tags.get(&elf::DT_PLTGOT) {
                match load_base
                    .checked_add(raw_pltgot)
                    .and_then(|start| Some((start, start.checked_add(24)?)))
                {
                    Some(span) => pltgot_header = Some(span),
                    None => pltgot_overflow = true,
                }
            }
            if let Some(symtab) = tables.symtab {
                let mut writes = Vec::new();
                let read_table =
                    |span: &std::ops::Range<u64>| read_seg(span.start, span.end - span.start);
                for span in tables.rela.into_iter().flatten() {
                    let Some(entries) = read_table(&span) else {
                        return Ok(Self::None);
                    };
                    for entry in entries.as_chunks::<24>().0 {
                        let r_offset = u64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                        let r_info = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                        let kind = object::elf::RelocationType(r_info as u32);
                        let sym_idx = r_info >> 32;
                        let sym = sym_idx
                            .checked_mul(24)
                            .and_then(|off| symtab.checked_add(off))
                            .and_then(|at| read_seg(at, 24));
                        if kind == object::elf::R_X86_64_COPY && sym_idx != 0 && sym.is_none() {
                            return Ok(Self::None);
                        }
                        let extent = crate::elf::relocation_extent(
                            kind,
                            sym.filter(|_| sym_idx != 0).map(|s| {
                                u64::from_le_bytes(s[16..24].try_into().expect("8 bytes"))
                            }),
                        );
                        let Some(slot) = load_base.checked_add(r_offset) else {
                            return Ok(Self::None);
                        };
                        if extent == 0 {
                            continue;
                        }
                        let Some(end) = slot.checked_add(extent) else {
                            return Ok(Self::None);
                        };
                        if tables.relr.as_ref().is_some_and(|table| {
                            !table.is_empty() && slot < table.end && table.start < end
                        }) {
                            return Ok(Self::None);
                        }
                        writes.push((slot, end));
                        if !matches!(kind.0, R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT) {
                            continue;
                        }
                        let valid_sym = sym_idx != 0
                            && sym.is_some_and(|sym| {
                                let st_info = sym[4];
                                let st_shndx =
                                    u16::from_le_bytes(sym[6..8].try_into().expect("2 bytes"));
                                st_info >> 4 == STB_GLOBAL
                                    && st_info & 0x0f == STT_FUNC
                                    && st_shndx == SHN_UNDEF
                            });
                        reloc_syms.insert(slot, valid_sym);
                    }
                }
                if let Some(table) = tables.relr {
                    let Some(relr) = read_table(&table) else {
                        return Ok(Self::None);
                    };
                    let words = relr
                        .as_chunks::<8>()
                        .0
                        .iter()
                        .copied()
                        .map(u64::from_le_bytes);
                    if crate::elf::packed_slots(load_base, &table, words, |span| {
                        writes.push((span.start, span.end));
                        Ok(())
                    })
                    .is_err()
                    {
                        return Ok(Self::None);
                    }
                }
                if !reloc_syms.is_empty() {
                    crate::elf::visit_overlaps(&mut writes, |slot| {
                        reloc_syms.remove(&slot);
                    });
                }
            }
        }
        Ok(Self::Elf {
            exec_segments,
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
        })
    }

    fn from_pe(raw: &[u8], base: u64) -> Result<Self, String> {
        let layout = pe_layout::layout(raw, Some(base))?;
        let sections = layout
            .sections
            .into_iter()
            .filter(|s| s.start != 0)
            .filter_map(|s| {
                let virtual_end = s.start.checked_add(s.size)?;
                let backed_len = u32::try_from(s.data.len()).ok()?;
                let backed_end = s.start.checked_add(backed_len)?;
                Some(PeRawSection {
                    start: s.start,
                    virtual_end,
                    backed_end,
                    flags: s.flags,
                })
            })
            .collect();
        Ok(Self::Pe { base, sections })
    }

    fn is_immutable_exec(&self, addr: u64, len: u64) -> bool {
        if len == 0 {
            return false;
        }
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        match self {
            Self::Elf { exec_segments, .. } => exec_segments
                .iter()
                .any(|&(lo, hi)| lo <= addr && end <= hi),
            Self::Pe { base, sections } => {
                let (Ok(rva), Ok(rva_end)) = (
                    addr.checked_sub(*base)
                        .ok_or(())
                        .and_then(|v| u32::try_from(v).map_err(|_| ())),
                    end.checked_sub(*base)
                        .ok_or(())
                        .and_then(|v| u32::try_from(v).map_err(|_| ())),
                ) else {
                    return false;
                };
                sections.iter().any(|s| {
                    s.start <= rva
                        && rva_end <= s.virtual_end
                        && rva_end <= s.backed_end
                        && s.flags & pe_layout::EXECUTE != 0
                        && s.flags & pe_layout::WRITE == 0
                })
            }
            Self::None => false,
        }
    }

    fn elf_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Elf {
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
            ..
        } = self
        else {
            return false;
        };
        if *pltgot_overflow {
            return false;
        }
        if let Some((lo, hi)) = *pltgot_header
            && slot < hi
            && lo < slot_end
        {
            return false;
        }
        reloc_syms.get(&slot).copied() == Some(true)
    }

    fn pe_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Pe { base, sections } = self else {
            return false;
        };
        let (Ok(rva), Ok(rva_end)) = (
            slot.checked_sub(*base)
                .ok_or(())
                .and_then(|v| u32::try_from(v).map_err(|_| ())),
            slot_end
                .checked_sub(*base)
                .ok_or(())
                .and_then(|v| u32::try_from(v).map_err(|_| ())),
        ) else {
            return false;
        };
        sections.iter().any(|s| {
            s.start <= rva
                && rva_end <= s.virtual_end
                && rva_end <= s.backed_end
                && s.flags & Permissions::PE_READ != 0
                && s.flags & pe_layout::WRITE == 0
                && s.flags & pe_layout::EXECUTE == 0
        })
    }
}

/// A loader binding backed by a unique ELF relocation or an eager PE name import.
#[derive(Clone, Copy)]
pub struct ImportSlot<'a> {
    pub address: u64,
    pub synthetic: Address,
    pub library: Option<&'a str>,
    pub name: &'a str,
}

/// Which instruction encodings can provide slot evidence at this site.
#[derive(Clone, Copy)]
pub enum TransferKind {
    Thunk,
    CallOrTail,
}

/// Raw certificates are inseparable from the load whose digest was checked.
pub struct AuthenticatedExecutable<'a> {
    executable: LoadedExecutable<'a>,
    metadata: RawImageAuth,
}

impl<'a> AuthenticatedExecutable<'a> {
    pub fn new(image: &'a AdmittedImage, raw: &[u8]) -> Result<Self, String> {
        if image.is_patched() || crate::hex_digest(arch_common::image_sha1(raw)) != image.digest() {
            return Err(
                "image bytes changed during build; refusing import-callback discovery".into(),
            );
        }
        let (executable, metadata) = match image.bytes() {
            ImageBytes::Elf(elf) => (
                LoadedExecutable::Elf(elf),
                RawImageAuth::from_elf(raw, elf.base)?,
            ),
            ImageBytes::Pe(pe) => (
                LoadedExecutable::Pe(pe),
                RawImageAuth::from_pe(raw, pe.base())?,
            ),
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                return Err("callback registration requires ELF64 or PE32+".into());
            }
        };
        Ok(Self {
            executable,
            metadata,
        })
    }

    pub fn visit_imports(&self, mut visit: impl FnMut(ImportSlot<'a>)) {
        match self.executable {
            LoadedExecutable::Elf(elf) => {
                for (&slot, &synthetic) in &elf.import_words {
                    if synthetic.context == LONG
                        && elf_slot_is_bound_relro(elf, slot)
                        && self.metadata.elf_slot_certified(slot)
                        && let Some(name) = elf.imports.get(&synthetic.pc)
                    {
                        visit(ImportSlot {
                            address: slot,
                            synthetic,
                            library: None,
                            name,
                        });
                    }
                }
            }
            LoadedExecutable::Pe(pe) => {
                for import in pe.import_table() {
                    if let crate::pe::ImportName::Name(name) = &import.name
                        && pe.eager_binding(import.slot) == Some(import.address)
                        && pe_slot_is_readonly(pe, import.slot)
                        && self.metadata.pe_slot_certified(import.slot)
                    {
                        visit(ImportSlot {
                            address: import.slot,
                            synthetic: Address {
                                context: LONG,
                                pc: import.address,
                            },
                            library: Some(&import.dll),
                            name,
                        });
                    }
                }
            }
        }
    }

    /// The entire instruction must be file-backed and outside loader inventions.
    pub fn admits_instruction(&self, at: Address, len: u64) -> bool {
        at.context == LONG
            && self.metadata.is_immutable_exec(at.pc, len)
            && !elf_span_unverified(self.executable, at.pc, len)
    }

    /// Return the slot address and consumed instruction length, never an inferred target.
    pub fn rip_slot(&self, at: Address, kind: TransferKind) -> Option<(u64, u64)> {
        let (bytes, end) = code_bytes_at(self.executable, at.pc)?;
        let (slot, len) =
            decode_rip_relative_slot(bytes, at.pc, end, matches!(kind, TransferKind::CallOrTail))?;
        self.admits_instruction(at, len).then_some((slot, len))
    }
}

fn elf_slot_is_bound_relro(elf: &crate::elf::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    let Some((relro_lo, relro_hi)) = elf.eval_relro else {
        return false;
    };
    relro_lo <= slot
        && slot_end <= relro_hi
        && elf.writable_ram_region(slot).is_none()
        && elf.writable_ram_region(slot_end - 1).is_none()
}

fn pe_slot_is_readonly(pe: &crate::pe::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    pe.writable_ram_region(slot).is_none()
        && pe.writable_ram_region(slot_end - 1).is_none()
        && pe
            .code_bytes(
                Address {
                    context: LONG,
                    pc: slot,
                },
                8,
            )
            .is_none()
}

fn code_bytes_at<'a>(executable: LoadedExecutable<'a>, pc: u64) -> Option<(&'a [u8], u64)> {
    match executable {
        LoadedExecutable::Elf(elf) => {
            let end = elf.code_end(pc)?;
            let len = usize::try_from(end.checked_sub(pc)?).ok()?.min(16);
            let bytes = elf.bytes(pc)?.get(..len)?;
            Some((bytes, end))
        }
        LoadedExecutable::Pe(pe) => {
            let end = pe.code_end(pc)?;
            let len = end.checked_sub(pc)?.min(16);
            let bytes = pe.code_bytes(Address { context: LONG, pc }, len)?;
            Some((bytes, end))
        }
    }
}

/// Decode an exact x86-64 RIP-relative indirect jump thunk or call/tail-jump slot.
/// Returns `(slot_va, instruction_len)`.
fn decode_rip_relative_slot(
    bytes: &[u8],
    pc: u64,
    end: u64,
    allow_call: bool,
) -> Option<(u64, u64)> {
    let mut rest = bytes;
    let mut consumed = 0u64;
    if let Some(after) = rest.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        rest = after;
        consumed += 4;
    }
    if let Some(after) = rest.strip_prefix(&[0xf2]) {
        rest = after;
        consumed += 1;
    }
    if allow_call && let Some(after) = rest.strip_prefix(&[0x48]) {
        rest = after;
        consumed += 1;
    }
    let &[0xff, modrm, d0, d1, d2, d3, ..] = rest else {
        return None;
    };
    let valid_modrm = modrm == 0x25 || (allow_call && modrm == 0x15);
    if !valid_modrm {
        return None;
    }
    consumed += 6;
    let next = pc.checked_add(consumed)?;
    if next > end {
        return None;
    }
    let disp = i32::from_le_bytes([d0, d1, d2, d3]);
    Some((next.wrapping_add_signed(i64::from(disp)), consumed))
}

fn elf_span_unverified(executable: LoadedExecutable<'_>, addr: u64, len: u64) -> bool {
    match executable {
        LoadedExecutable::Elf(elf) => match usize::try_from(len) {
            Ok(n) => elf.overlaps_unverified_bytes(addr, n),
            Err(_) => true,
        },
        LoadedExecutable::Pe(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // One GLOB_DAT and one JUMP_SLOT, both otherwise certifiable. Also
    // include an independent packed write so all three formats coexist.
    fn with_tables(extra: &[(elf::DynamicTag, u64)], offset: u64) -> Vec<u8> {
        let mut table = vec![
            (elf::DT_SYMTAB, 0x400),
            (elf::DT_STRTAB, 0x480),
            (elf::DT_STRSZ, 3),
            (elf::DT_RELA, 0x600),
            (elf::DT_RELASZ, 24),
            (elf::DT_JMPREL, 0x640),
            (elf::DT_PLTRELSZ, 24),
            (elf::DT_RELR, 0x200),
            (elf::DT_RELRSZ, 8),
        ];
        for &(tag, value) in extra {
            if let Some(entry) = table.iter_mut().find(|(t, _)| *t == tag) {
                entry.1 = value;
            } else {
                table.push((tag, value));
            }
        }
        let mut words = crate::elf::tests::tags(&table);
        words.extend([
            (0x418, 1 | (0x12 << 32)),
            (0x480, 0x6600),
            (0x600, 0x320),
            (0x608, (1 << 32) | u64::from(elf::R_X86_64_GLOB_DAT.0)),
            (0x640, 0x340),
            (0x648, (1 << 32) | u64::from(elf::R_X86_64_JUMP_SLOT.0)),
            (0x200, 0x360),
            (0x500, offset),
            (0x508, u64::from(elf::R_X86_64_RELATIVE.0)),
        ]);
        crate::elf::tests::relro_elf(true, &words)
    }

    #[test]
    fn implicit_addend_tables_never_grant_a_raw_certificate() -> Result<(), String> {
        let base = 0x400000;
        let clean = with_tables(&[], 0x328);
        let image = crate::elf::Executable::load(&clean, Some(base))?;
        let auth = RawImageAuth::from_elf(&clean, base)?;
        for slot in [base + 0x320, base + 0x340] {
            assert!(image.import_words.contains_key(&slot));
            assert!(auth.elf_slot_certified(slot));
        }
        let rel = [(elf::DT_REL, 0x500), (elf::DT_RELSZ, 16)];
        // A complete, disjoint REL table is still unsupported for ELF64.
        // Include partial overlaps on both sides, a packed slot, and wrap.
        for offset in [
            0x328,
            0x31f,
            0x320,
            0x347,
            0x360,
            u64::MAX - base - 4,
            u64::MAX,
        ] {
            let raw = with_tables(&rel, offset);
            let error = crate::elf::Executable::load(&raw, Some(base))
                .err()
                .expect("unsupported REL");
            assert!(error.contains("REL relocation tables"), "{error}");
            assert!(matches!(
                RawImageAuth::from_elf(&raw, base)?,
                RawImageAuth::None
            ));
        }
        for extra in [
            &rel[..1],
            &rel[1..],
            &[(elf::DT_RELENT, 16)],
            &[(elf::DT_REL, u64::MAX), (elf::DT_RELSZ, 16)],
            &[(elf::DT_REL, 0x500), (elf::DT_RELSZ, u64::MAX)],
            &[(elf::DT_PLTREL, elf::DT_REL.0 as u64)],
        ] {
            let raw = with_tables(extra, 0x328);
            assert!(crate::elf::Executable::load(&raw, Some(base)).is_err());
            assert!(matches!(
                RawImageAuth::from_elf(&raw, base)?,
                RawImageAuth::None
            ));
        }
        Ok(())
    }

    #[test]
    fn dynamic_coordinates_cannot_wrap_to_another_mapped_address() -> Result<(), String> {
        let base = 0x400000;
        for tag in [
            elf::DT_RELA,
            elf::DT_JMPREL,
            elf::DT_RELR,
            elf::DT_SYMTAB,
            elf::DT_STRTAB,
        ] {
            let raw = with_tables(&[(tag, u64::MAX - base + 1)], 0x328);
            let err = crate::elf::Executable::load(&raw, Some(base))
                .err()
                .expect("table address");
            assert!(err.contains("address overflows"), "{tag:?}: {err}");
            assert!(matches!(
                RawImageAuth::from_elf(&raw, base)?,
                RawImageAuth::None
            ));
        }
        for tag in [elf::DT_RELA, elf::DT_JMPREL, elf::DT_RELR, elf::DT_STRTAB] {
            let raw = with_tables(&[(tag, u64::MAX - base - 1)], 0x328);
            let err = crate::elf::Executable::load(&raw, Some(base))
                .err()
                .expect("table extent");
            assert!(err.contains("extent overflows"), "{tag:?}: {err}");
            assert!(matches!(
                RawImageAuth::from_elf(&raw, base)?,
                RawImageAuth::None
            ));
        }
        Ok(())
    }

    #[test]
    fn original_elf_certificates_require_an_exclusive_nonwrapping_write() -> Result<(), String> {
        let base = 0x400000;
        // RELA GLOB_DAT and JMPREL JUMP_SLOT. A second write need not start
        // at either slot to invalidate it, nor carry another imported symbol.
        let check = |offset, kind: elf::RelocationType, packed| -> Result<(bool, bool), String> {
            let tags = [
                (elf::DT_SYMTAB, 0x400),
                (elf::DT_RELA, 0x600),
                (elf::DT_RELASZ, 48),
                (elf::DT_JMPREL, 0x640),
                (elf::DT_PLTRELSZ, 24),
                (elf::DT_RELR, 0x200),
                (elf::DT_RELRSZ, 16),
            ];
            let mut words = vec![
                (0x418, 0x12 << 32),
                (0x428, 32),
                (0x600, 0x320),
                (0x608, (1 << 32) | u64::from(R_X86_64_GLOB_DAT)),
                (0x618, offset),
                (
                    0x620,
                    u64::from(kind.0)
                        | if kind == elf::R_X86_64_COPY {
                            1 << 32
                        } else {
                            0
                        },
                ),
                (0x640, 0x340),
                (0x648, (1 << 32) | u64::from(R_X86_64_JUMP_SLOT)),
                (0x200, 0x300),
                (0x208, packed),
            ];
            words.extend(crate::elf::tests::tags(&tags));
            let raw = crate::elf::tests::relro_elf(true, &words);
            let auth = RawImageAuth::from_elf(&raw, base)?;
            Ok((
                auth.elf_slot_certified(base + 0x320),
                auth.elf_slot_certified(base + 0x340),
            ))
        };
        assert_eq!(check(0x328, elf::R_X86_64_RELATIVE, 1)?, (true, true));
        assert_eq!(check(0x327, elf::R_X86_64_RELATIVE, 1)?, (false, true));
        assert_eq!(check(0x334, elf::R_X86_64_TLSDESC, 1)?, (true, false));
        assert_eq!(check(0x308, elf::R_X86_64_COPY, 1)?, (false, true));
        assert_eq!(
            check(0x328, elf::R_X86_64_RELATIVE, 1 | (1 << 8))?,
            (true, false)
        );
        assert_eq!(check(u64::MAX, elf::R_X86_64_RELATIVE, 1)?, (false, false));
        Ok(())
    }
}
