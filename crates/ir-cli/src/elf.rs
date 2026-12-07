//! A Linux x86-64 ELF64 executable as one guest address space.
//!
//! Loadable segments sit at their link addresses, a position-independent
//! executable's at an explicit base. Dynamic relocations are applied as a
//! loader would: a relative one adds the base, a symbol one writes the
//! symbol's address. A symbol the executable does not define (an import) is
//! bound to an address of its own above the image, so a call through its
//! slot is a call to that one external address. Executable segments are
//! decodable; read-only segments and the RELRO span are immutable once
//! relocated, except bytes whose relocation has no single value: a weak
//! import (it may be null), an IFUNC, thread-local or copy relocation. A
//! lazily bound slot is taken as already bound to its symbol, and as
//! immutable from then on. Function symbols, the entry point, init/fini
//! arrays and the unwind table's function starts name or seed roots, and a
//! procedure linkage stub is named after the symbol of the slot it jumps
//! through; nothing here scans for code outside those stub sections.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_x86::LONG;
use ir_core::provenance::Address;
use object::{
    LittleEndian, Object, ObjectSection, ObjectSymbol, ObjectSymbolTable, RelocationFlags, RelocationTarget, SymbolKind,
    elf,
    read::elf::{ElfFile64, FileHeader, ProgramHeader, SectionHeader},
};

/// Where a Linux loader without address randomization places a
/// position-independent executable.
pub const DEFAULT_PIE_BASE: u64 = 0x5555_5555_4000;
/// Bytes between the addresses two imports are bound to.
const IMPORT_STRIDE: u64 = 16;
/// Largest loadable segment admitted, in bytes.
const MAX_SEGMENT: u64 = 1 << 30;

/// One loaded executable.
pub struct Executable {
    /// SHA-1 of the file, lowercase hex.
    pub digest: String,
    /// Where the segments sit: zero for a fixed-address executable.
    pub base: u64,
    pub pie: bool,
    pub entry: Address,
    /// Loaded segments: file bytes, then zeros to the memory size.
    memory: Vec<(u64, Vec<u8>)>,
    /// Decodable spans `[start, end)` and their file offsets: the
    /// file-backed part of each executable segment.
    code: Vec<(u64, u64, u64)>,
    /// Bytes that do not change once the executable is loaded.
    readonly: Vec<(u64, u64)>,
    /// Defined function symbols: name and size (zero when unsized).
    pub functions: BTreeMap<Address, (String, u64)>,
    /// Function starts and lengths from the unwind table.
    pub unwind: BTreeMap<u64, u64>,
    /// Code addresses held by init and fini arrays.
    pub constructors: BTreeSet<u64>,
    /// Imports by the address each is bound to.
    pub imports: BTreeMap<u64, String>,
    /// Defined data symbols as labels.
    pub objects: Vec<ir_index::ObjectName>,
    /// Relocations applied, and those whose bytes stay mutable.
    pub relocated: usize,
    pub unresolved: usize,
}

struct Relocation {
    slot: u64,
    kind: elf::RelocationType,
    symbol: Option<(String, bool, bool, u64)>,
    addend: i64,
}

impl Executable {
    /// Load `bytes`; `base` places a position-independent executable.
    pub fn load(bytes: &[u8], base: Option<u64>) -> Result<Self, String> {
        let file = ElfFile64::<LittleEndian>::parse(bytes).map_err(|e| format!("not a little-endian ELF64 executable: {e}"))?;
        let endian = file.endian();
        let header = file.elf_header();
        if header.e_machine(endian) != elf::EM_X86_64 {
            return Err("not an x86-64 ELF executable".into());
        }
        let pie = match header.e_type(endian) {
            elf::ET_EXEC => false,
            elf::ET_DYN => true,
            _ => return Err("not an executable ELF file (ET_EXEC or ET_DYN)".into()),
        };
        let base = match (pie, base) {
            (false, Some(_)) => return Err("--base places a position-independent executable; this one has fixed addresses".into()),
            (false, None) => 0,
            (true, base) => base.unwrap_or(DEFAULT_PIE_BASE),
        };
        if !base.is_multiple_of(0x1000) || !arch_x86::canonical(base) {
            return Err(format!("load base {base:#x} is not a canonical page address"));
        }
        let place = |vaddr: u64, len: u64| -> Result<u64, String> {
            let start = base.checked_add(vaddr).filter(|&a| arch_x86::canonical(a));
            match start.and_then(|s| s.checked_add(len).map(|end| (s, end))) {
                Some((start, end)) if end == start || arch_x86::canonical(end - 1) => Ok(start),
                _ => Err(format!("segment at {vaddr:#x} does not fit the canonical address space at base {base:#x}")),
            }
        };
        let mut memory = Vec::new();
        let mut code = Vec::new();
        let mut readonly = Vec::new();
        let mut relro = None;
        let mut unwind_header = None;
        for ph in file.elf_program_headers() {
            let (vaddr, memsz, filesz) = (ph.p_vaddr(endian), ph.p_memsz(endian), ph.p_filesz(endian));
            match ph.p_type(endian) {
                elf::PT_LOAD if memsz != 0 => {
                    if memsz > MAX_SEGMENT || filesz > memsz {
                        return Err(format!("loadable segment at {vaddr:#x} is malformed or too large"));
                    }
                    let start = place(vaddr, memsz)?;
                    let mut data = ph.data(endian, bytes).map_err(|_| format!("segment at {vaddr:#x} is outside the file"))?.to_vec();
                    data.resize(memsz as usize, 0);
                    let flags = ph.p_flags(endian);
                    if flags.0 & elf::PF_X.0 != 0 && filesz != 0 {
                        code.push((start, start + filesz, ph.p_offset(endian)));
                    }
                    if flags.0 & elf::PF_R.0 != 0 && flags.0 & elf::PF_W.0 == 0 {
                        readonly.push((start, start + memsz));
                    }
                    memory.push((start, data));
                }
                elf::PT_GNU_RELRO if memsz != 0 => relro = Some((place(vaddr, memsz)?, memsz)),
                elf::PT_GNU_EH_FRAME if memsz != 0 => unwind_header = Some(place(vaddr, memsz)?),
                _ => {}
            }
        }
        memory.sort_unstable_by_key(|(start, _)| *start);
        if memory.windows(2).any(|pair| pair[0].0 + pair[0].1.len() as u64 > pair[1].0) {
            return Err("loadable segments overlap".into());
        }
        let end = memory.last().map_or(base, |(start, data)| start + data.len() as u64);
        let mut image = Self {
            digest: crate::inspect::target::hex_digest(image_sha1(bytes)),
            base, pie, entry: Address { context: LONG, pc: base.wrapping_add(header.e_entry(endian)) },
            memory, code, readonly: Vec::new(), functions: BTreeMap::new(), unwind: BTreeMap::new(),
            constructors: BTreeSet::new(), imports: BTreeMap::new(), objects: Vec::new(), relocated: 0, unresolved: 0,
        };
        let (holes, slots) = image.relocate(&file, end)?;
        if let Some((start, len)) = relro {
            readonly.push((start, start + len));
        }
        readonly.extend(slots.iter().filter(|(_, (_, lazy))| *lazy).map(|(&slot, _)| (slot, slot + 8)));
        image.readonly = immutable(readonly, &holes);
        image.symbols(&file)?;
        image.linkage_stubs(&file, &slots);
        if let Some(at) = unwind_header {
            image.unwind = image.unwind_table(at);
        }
        for section in file.sections() {
            let kind = section.elf_section_header().sh_type(endian);
            if kind != elf::SHT_INIT_ARRAY && kind != elf::SHT_FINI_ARRAY { continue; }
            let (at, size) = (base.wrapping_add(section.address()), section.size());
            for slot in (0..size / 8).map(|n| at + 8 * n) {
                if let Some(target) = image.word(slot) && image.code_end(target).is_some() {
                    image.constructors.insert(target);
                }
            }
        }
        Ok(image)
    }

    /// Apply the dynamic relocations; return the slots left without a value,
    /// and each slot bound to a symbol: its name, and whether it is bound lazily.
    #[allow(clippy::type_complexity)]
    fn relocate(&mut self, file: &ElfFile64<'_, LittleEndian>, end: u64)
        -> Result<(Vec<(u64, u64)>, BTreeMap<u64, (String, bool)>), String>
    {
        let symbols = file.dynamic_symbol_table();
        let mut relocations = Vec::new();
        for (offset, relocation) in file.dynamic_relocations().into_iter().flatten() {
            let RelocationFlags::Elf { r_type } = relocation.flags() else { continue };
            let symbol = match relocation.target() {
                RelocationTarget::Symbol(index) => {
                    let symbol = symbols.as_ref().and_then(|table| table.symbol_by_index(index).ok())
                        .ok_or_else(|| format!("relocation at {offset:#x} names a missing dynamic symbol"))?;
                    let name = symbol.name().map_err(|e| format!("dynamic symbol name: {e}"))?.to_owned();
                    Some((name, symbol.is_undefined(), symbol.is_weak(), symbol.address()))
                }
                RelocationTarget::Section(_) | RelocationTarget::Absolute | _ => None,
            };
            relocations.push(Relocation { slot: self.base.wrapping_add(offset), kind: r_type, symbol, addend: relocation.addend() });
        }
        // Strong imports, each at an address of its own above the image, by name.
        let names: BTreeSet<&str> = relocations.iter().filter_map(|r| match &r.symbol {
            Some((name, true, false, _)) if !name.is_empty() => Some(name.as_str()),
            _ => None,
        }).collect();
        let first = end.checked_add(1 << 20).map(|a| a & !((1 << 20) - 1)).ok_or("no room above the image for imports")?;
        let bound: BTreeMap<String, u64> = names.into_iter().zip(0..).map(|(name, n)| (name.to_owned(), first + n * IMPORT_STRIDE)).collect();
        if bound.values().next_back().is_some_and(|&last| !arch_x86::canonical(last + IMPORT_STRIDE)) {
            return Err("imports do not fit the canonical address space".into());
        }
        let mut holes = Vec::new();
        let mut slots = BTreeMap::new();
        let base = self.base;
        for r in &relocations {
            let address = |r: &Relocation| match &r.symbol {
                Some((name, true, false, _)) => bound.get(name).copied(),
                Some((_, false, _, value)) => Some(base.wrapping_add(*value)),
                Some((_, true, true, _)) | None => None,
            };
            let value = match r.kind {
                elf::R_X86_64_RELATIVE => Some(base.wrapping_add_signed(r.addend)),
                elf::R_X86_64_GLOB_DAT | elf::R_X86_64_JUMP_SLOT => address(r),
                elf::R_X86_64_64 => address(r).map(|a| a.wrapping_add_signed(r.addend)),
                elf::R_X86_64_NONE => continue,
                _ => None,
            };
            if let (Some(_), Some((name, ..)), elf::R_X86_64_GLOB_DAT | elf::R_X86_64_JUMP_SLOT) = (value, &r.symbol, r.kind) {
                slots.insert(r.slot, (name.clone(), r.kind == elf::R_X86_64_JUMP_SLOT));
            }
            match value {
                Some(value) if self.write(r.slot, value) => self.relocated += 1,
                Some(_) => return Err(format!("relocation slot {:#x} is outside the loaded image", r.slot)),
                None => {
                    holes.push((r.slot, r.slot.saturating_add(8)));
                    self.unresolved += 1;
                }
            }
        }
        self.imports = bound.into_iter().map(|(name, at)| (at, name)).collect();
        Ok((holes, slots))
    }

    /// Name each procedure linkage stub `NAME@plt`: a `jmp` through the
    /// RIP-relative slot of symbol NAME, with its `bnd` prefix and a leading
    /// `endbr64`, in a section the linker made for such stubs.
    fn linkage_stubs(&mut self, file: &ElfFile64<'_, LittleEndian>, slots: &BTreeMap<u64, (String, bool)>) {
        const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];
        for section in file.sections() {
            if !matches!(section.name(), Ok(".plt" | ".plt.sec" | ".plt.got")) { continue; }
            let start = self.base.wrapping_add(section.address());
            let Ok(bytes) = section.data() else { continue };
            for (at, window) in bytes.windows(6).enumerate() {
                let [0xff, 0x25, d0, d1, d2, d3] = *window else { continue };
                let end = start + at as u64 + 6;
                let Some((name, _)) = slots.get(&end.wrapping_add_signed(i64::from(i32::from_le_bytes([d0, d1, d2, d3])))) else { continue };
                let mut first = at - usize::from(at > 0 && bytes[at - 1] == 0xf2);
                if first >= 4 && bytes[first - 4..first] == ENDBR64 { first -= 4; }
                let stub = start + first as u64;
                if self.code_end(stub).is_some() {
                    self.functions.entry(Address { context: LONG, pc: stub }).or_insert_with(|| (format!("{name}@plt"), end - stub));
                }
            }
        }
    }

    fn write(&mut self, slot: u64, value: u64) -> bool {
        let Some((start, data)) = self.memory.iter_mut().rev().find(|(start, _)| *start <= slot) else { return false };
        let Some(bytes) = usize::try_from(slot - *start).ok().and_then(|at| data.get_mut(at..at.checked_add(8)?)) else { return false };
        bytes.copy_from_slice(&value.to_le_bytes());
        true
    }

    /// The bytes loaded at `at` to the end of their segment.
    fn bytes(&self, at: u64) -> Option<&[u8]> {
        let (start, data) = self.memory.iter().rev().find(|(start, _)| *start <= at)?;
        data.get(usize::try_from(at - start).ok()?..).filter(|rest| !rest.is_empty())
    }

    fn word(&self, at: u64) -> Option<u64> {
        Some(u64::from_le_bytes(self.bytes(at)?.get(..8)?.try_into().ok()?))
    }

    fn symbols(&mut self, file: &ElfFile64<'_, LittleEndian>) -> Result<(), String> {
        let mut objects = BTreeMap::new();
        for symbol in file.symbols().chain(file.dynamic_symbols()) {
            if symbol.is_undefined() || symbol.section_index().is_none() { continue; }
            let name = symbol.name().map_err(|e| format!("symbol name: {e}"))?;
            if name.is_empty() { continue; }
            let at = self.base.wrapping_add(symbol.address());
            match symbol.kind() {
                SymbolKind::Text if self.code_end(at).is_some() => {
                    self.functions.entry(Address { context: LONG, pc: at }).or_insert_with(|| (name.to_owned(), symbol.size()));
                }
                SymbolKind::Data if symbol.size() != 0 => {
                    objects.entry((at, symbol.size())).or_insert_with(|| name.to_owned());
                }
                SymbolKind::Unknown | SymbolKind::Text | SymbolKind::Data | SymbolKind::Section | SymbolKind::File
                    | SymbolKind::Label | SymbolKind::Tls | _ => {}
            }
        }
        self.objects = objects.into_iter().map(|((base, size), name)| ir_index::ObjectName { base, size, name })
            .chain(self.imports.iter().map(|(&base, name)| ir_index::ObjectName { base, size: 0, name: name.clone() }))
            .collect();
        Ok(())
    }

    /// End of the decodable span holding `at`.
    pub fn code_end(&self, at: u64) -> Option<u64> {
        self.code.iter().find(|&&(start, end, _)| (start..end).contains(&at)).map(|&(_, end, _)| end)
    }

    /// Lift the instruction at `at`, no further than `limit` (exclusive) when given.
    pub fn decode(&self, at: Address, limit: Option<u64>, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        if at.context != LONG { return Ok(None); }
        let Some(end) = self.code_end(at.pc) else { return Ok(None) };
        let end = limit.map_or(end, |limit| limit.min(end));
        let Some(bytes) = self.bytes(at.pc).and_then(|rest| rest.get(..usize::try_from(end.checked_sub(at.pc)?).ok()?)) else {
            return Ok(None);
        };
        if bytes.is_empty() { return Ok(None); }
        lifter.lift(Window { address: at, bytes }).map(Some)
    }

    /// The immutable spans with their loaded bytes.
    pub fn readonly(&self) -> Vec<(u64, &[u8])> {
        self.readonly.iter().filter_map(|&(start, end)| {
            let bytes = self.bytes(start)?;
            Some((start, bytes.get(..usize::try_from(end - start).ok()?)?))
        }).collect()
    }

    /// File offset and length of each decodable span.
    pub fn mappings(&self) -> Vec<ir_report::dossier::ImageMapping> {
        self.code.iter().map(|&(start, end, file_offset)| ir_report::dossier::ImageMapping {
            guest: Address { context: LONG, pc: start }, file_offset, len: end - start,
        }).collect()
    }

    /// The extent a symbol or the unwind table gives the function at `entry`.
    pub fn extent(&self, entry: Address) -> Option<u64> {
        self.functions.get(&entry).map(|&(_, size)| size).filter(|&size| size != 0)
            .or_else(|| self.unwind.get(&entry.pc).copied().filter(|&length| length != 0))
    }

    /// The executable's own contract, as an index header records it.
    pub fn origin(&self) -> String {
        let placement = if self.pie {
            format!("position-independent, loaded at base {:#x}", self.base)
        } else {
            "fixed addresses".into()
        };
        let imports = match (self.imports.keys().next(), self.imports.keys().next_back()) {
            (Some(first), Some(last)) => format!("; {} strong imports each bound to its own address in [{first:#x}, {:#x}]", self.imports.len(), last + IMPORT_STRIDE - 1),
            _ => String::new(),
        };
        format!("Linux x86-64 ELF64 executable, {placement}: executable PT_LOAD bytes decodable; read-only PT_LOAD and \
            PT_GNU_RELRO bytes immutable after {} dynamic relocations (relative ones, and symbol ones whose symbol is defined \
            or a strong import){imports}; {} relocations without one value (weak import, IFUNC, TLS, copy) leave their bytes \
            mutable; lazily bound slots are taken as bound and immutable; roots from function symbols, linkage stubs named \
            after their slot's symbol, the entry point, init/fini arrays and unwind-table function starts; assumes 48-bit \
            canonical dynamic data spans and near control targets",
            self.relocated, self.unresolved)
    }

    /// Function starts and lengths from the binary search table of the
    /// unwind header at `at`. An entry whose description cannot be read
    /// still gives its start, with no length.
    fn unwind_table(&self, at: u64) -> BTreeMap<u64, u64> {
        let mut table = BTreeMap::new();
        let Some(header) = self.bytes(at) else { return table };
        let (Some(&1), Some(&pointer), Some(&count), Some(&entries)) = (header.first(), header.get(1), header.get(2), header.get(3)) else {
            return table;
        };
        let mut reader = Encoded { data: header, origin: at, data_base: at, pos: 4 };
        let (Some(_), Some(count)) = (reader.read(pointer), reader.read(count)) else { return table };
        for _ in 0..count.min(1 << 20) {
            let (Some(start), Some(entry)) = (reader.read(entries), reader.read(entries)) else { break };
            if self.code_end(start).is_none() { continue; }
            table.insert(start, self.fde_length(entry).unwrap_or(0));
        }
        table
    }

    /// The address range length of the unwind entry at `at`.
    fn fde_length(&self, at: u64) -> Option<u64> {
        let fde = self.bytes(at)?;
        let length = u32::from_le_bytes(fde.get(..4)?.try_into().ok()?);
        if length == 0 || length == u32::MAX { return None; }
        let cie_offset = u32::from_le_bytes(fde.get(4..8)?.try_into().ok()?);
        let cie = (at + 4).checked_sub(u64::from(cie_offset)).filter(|_| cie_offset != 0)?;
        let encoding = self.cie_encoding(cie)?;
        let mut reader = Encoded { data: fde, origin: at, data_base: 0, pos: 8 };
        reader.read(encoding)?;
        reader.read(encoding & 0x0f)
    }

    /// The pointer encoding a CIE gives its entries' address range.
    fn cie_encoding(&self, at: u64) -> Option<u8> {
        let cie = self.bytes(at)?;
        let length = u32::from_le_bytes(cie.get(..4)?.try_into().ok()?);
        if length == 0 || length == u32::MAX || u32::from_le_bytes(cie.get(4..8)?.try_into().ok()?) != 0 { return None; }
        let version = *cie.get(8)?;
        let augmentation_end = 9 + cie.get(9..)?.iter().position(|&b| b == 0)?;
        let augmentation = cie.get(9..augmentation_end)?;
        let mut reader = Encoded { data: cie, origin: at, data_base: 0, pos: augmentation_end + 1 };
        reader.uleb()?;
        reader.sleb()?;
        if version == 1 { reader.pos += 1; } else { reader.uleb()?; }
        let Some((b'z', rest)) = augmentation.split_first() else {
            return augmentation.is_empty().then_some(0);
        };
        reader.uleb()?;
        for &c in rest {
            match c {
                b'R' => return reader.byte(),
                b'P' => { let encoding = reader.byte()?; reader.read(encoding)?; }
                b'L' => { reader.byte()?; }
                b'S' | b'B' => {}
                _ => return None,
            }
        }
        Some(0)
    }
}

/// The immutable spans: `spans` merged, without the `holes`.
fn immutable(mut spans: Vec<(u64, u64)>, holes: &[(u64, u64)]) -> Vec<(u64, u64)> {
    spans.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for (start, end) in spans {
        match merged.last_mut() {
            Some(last) if start <= last.1 => last.1 = last.1.max(end),
            _ => merged.push((start, end)),
        }
    }
    let mut holes = holes.to_vec();
    holes.sort_unstable();
    let mut result = Vec::new();
    for (mut start, end) in merged {
        for &(hole, hole_end) in &holes {
            if hole >= end || hole_end <= start { continue; }
            if hole > start { result.push((start, hole)); }
            start = start.max(hole_end);
        }
        if start < end { result.push((start, end)); }
    }
    result
}

/// Reads DWARF exception-handling pointer encodings from `data`, which is
/// loaded at `origin`.
struct Encoded<'a> {
    data: &'a [u8],
    origin: u64,
    data_base: u64,
    pos: usize,
}

impl Encoded<'_> {
    fn byte(&mut self) -> Option<u8> {
        let byte = *self.data.get(self.pos)?;
        self.pos += 1;
        Some(byte)
    }

    fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let bytes = self.data.get(self.pos..self.pos.checked_add(N)?)?.try_into().ok()?;
        self.pos += N;
        Some(bytes)
    }

    fn uleb(&mut self) -> Option<u64> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 { return Some(value); }
        }
        None
    }

    fn sleb(&mut self) -> Option<i64> {
        let mut value = 0i64;
        let mut shift = 0;
        loop {
            let byte = self.byte()?;
            value |= i64::from(byte & 0x7f).checked_shl(shift)?;
            shift += 7;
            if byte & 0x80 == 0 {
                if shift < 64 && byte & 0x40 != 0 { value |= -1i64 << shift; }
                return Some(value);
            }
            if shift >= 64 { return None; }
        }
    }

    /// One pointer in `encoding`: absolute, relative to its own address,
    /// or relative to the data base. `None` for an omitted, indirect or
    /// unknown form.
    fn read(&mut self, encoding: u8) -> Option<u64> {
        if encoding == 0xff || encoding & 0x80 != 0 { return None; }
        let field = self.origin.wrapping_add(self.pos as u64);
        let value = match encoding & 0x0f {
            0x00 | 0x04 => u64::from_le_bytes(self.fixed()?),
            0x01 => self.uleb()?,
            0x02 => u64::from(u16::from_le_bytes(self.fixed()?)),
            0x03 => u64::from(u32::from_le_bytes(self.fixed()?)),
            0x09 => self.sleb()? as u64,
            0x0a => i64::from(i16::from_le_bytes(self.fixed()?)) as u64,
            0x0b => i64::from(i32::from_le_bytes(self.fixed()?)) as u64,
            0x0c => u64::from_le_bytes(self.fixed()?),
            _ => return None,
        };
        let base = match encoding & 0x70 {
            0x00 => 0,
            0x10 => field,
            0x30 => self.data_base,
            _ => return None,
        };
        Some(base.wrapping_add(value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn holes_split_immutable_spans() {
        assert_eq!(immutable(vec![(0x100, 0x200), (0x180, 0x300)], &[(0x110, 0x118), (0x2f8, 0x308)]),
            [(0x100, 0x110), (0x118, 0x2f8)]);
    }

    #[test]
    fn pointer_encodings_follow_their_application() {
        let data = [0xfc, 0xff, 0xff, 0xff, 0x10, 0x00, 0x00, 0x00, 0x7f];
        let mut pcrel = Encoded { data: &data, origin: 0x1000, data_base: 0x2000, pos: 0 };
        assert_eq!(pcrel.read(0x1b), Some(0x1000 - 4));
        assert_eq!(pcrel.read(0x3b), Some(0x2010));
        assert_eq!(pcrel.sleb(), Some(-1));
    }
}
