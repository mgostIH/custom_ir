//! Verified GBA cartridge images: ARM32 ELF admission, ROM/ELF byte agreement,
//! independent ARM/Thumb code ranges and explicit checkout resolution. Analysis,
//! index and report types are built from these by their consumers.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    io,
    path::{Path, PathBuf},
};

use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::gba::{ARM, THUMB};
use ir_core::{ast::ContextId, provenance::Address};
use object::{
    Architecture, LittleEndian, Object, ObjectKind, ObjectSection, ObjectSymbol,
    SectionFlags, SectionIndex, SectionKind,
    elf::{SHF_ALLOC, STT_FUNC, STT_NOTYPE, STT_OBJECT}, read::elf::ElfFile32,
};

pub const ROM: u64 = 0x0800_0000;
pub const ROM_END: u64 = 0x0a00_0000;
/// An unstripped ELF can include non-ROM debug, symbol and string tables.
pub const MAX_ELF_BYTES: usize = 128 * 1024 * 1024;
pub const MAX_ROM_BYTES: usize = (ROM_END - ROM) as usize;
// The cartridge entry branch itself is not patched by gbafix.
pub const OVERLAY_START: u64 = ROM + 4;
pub const HEADER_END: u64 = ROM + 0xc0;
// The first 0x100 bytes include memory-mapped Game Pak GPIO (RTC and other peripherals).
pub const FOLDABLE_START: u64 = ROM + 0x100;

pub type Elf<'a> = ElfFile32<'a, LittleEndian>;
pub type Readonly<'a> = Vec<(u64, &'a [u8])>;
pub type Mappings = HashMap<SectionIndex, BTreeMap<u64, Option<ContextId>>>;

/// Environment variable naming the pokeemerald checkout for explicit real runs.
pub const CHECKOUT_ENV: &str = "POKEEMERALD_DIR";

/// The directory holding `pokeemerald.elf` and `pokeemerald.gba` for an explicit
/// real run: `--checkout DIR` when given, else `$POKEEMERALD_DIR`. No path is
/// guessed, and a missing image is an error for the caller, never a skip.
pub fn checkout(explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    explicit
        .or_else(|| std::env::var_os(CHECKOUT_ENV).filter(|dir| !dir.is_empty()).map(PathBuf::from))
        .ok_or_else(|| format!("a real Emerald run needs --checkout DIR or the {CHECKOUT_ENV} environment variable"))
}

pub struct Images {
    pub elf: Vec<u8>,
    pub rom: Vec<u8>,
}

pub fn read_images(dir: &Path) -> Result<Option<Images>, String> {
    let read = |name, limit| {
        let path = dir.join(name);
        match ir_core::io::read_file(&path, limit) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(format!("{}: {err}", path.display())),
        }
    };
    let Some(elf) = read("pokeemerald.elf", MAX_ELF_BYTES)? else { return Ok(None) };
    Ok(read("pokeemerald.gba", MAX_ROM_BYTES)?.map(|rom| Images { elf, rom }))
}

pub fn parse_elf(bytes: &[u8]) -> Result<Elf<'_>, String> {
    let elf = Elf::parse(bytes).map_err(|e| format!("Emerald ELF: {e}"))?;
    validate_elf(&elf)?;
    Ok(elf)
}

fn validate_elf(elf: &Elf<'_>) -> Result<(), String> {
    if elf.architecture() != Architecture::Arm || elf.kind() != ObjectKind::Executable {
        return Err("expected a linked little-endian ARM32 ELF".into());
    }
    if elf.symbol_table().is_none() {
        return Err("missing ELF symbol table; use an unstripped Emerald ELF".into());
    }
    Ok(())
}

pub fn allocated(flags: SectionFlags) -> bool {
    matches!(flags, SectionFlags::Elf { sh_flags, .. } if sh_flags & SHF_ALLOC == SHF_ALLOC)
}

pub fn entry_address(tagged: u64, mode: ContextId) -> Result<Address, String> {
    let pc = tagged & !1;
    let width = match mode { THUMB => 2, ARM => 4, _ => return Err("expected ARM or Thumb mode".into()) };
    if (tagged != pc && mode != THUMB) || !pc.is_multiple_of(width) {
        return Err(format!("invalid {} entry alignment or Thumb tag at {tagged:#010x}", if mode == THUMB { "Thumb" } else { "ARM" }));
    }
    Ok(Address { pc, context: mode })
}

pub fn rom_bytes(rom: &[u8], start: u64, len: usize) -> Result<&[u8], String> {
    start.checked_sub(ROM).and_then(|offset| usize::try_from(offset).ok())
        .and_then(|offset| rom.get(offset..)).and_then(|suffix| suffix.get(..len))
        .ok_or_else(|| format!("ROM does not contain {len} bytes at {start:#010x}"))
}

pub fn verified_rom<'a>(elf: &Elf<'_>, rom: &'a [u8]) -> Result<Readonly<'a>, String> {
    if rom.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let mut sections = Vec::new();
    for section in elf.sections() {
        let start = section.address();
        let end = start + section.size(); // ELF32 address and size widened to u64.
        if !allocated(section.flags()) || section.file_range().is_none() || end <= ROM || start >= ROM_END {
            continue;
        }
        if start < ROM || end > ROM_END {
            return Err(format!("ELF section crosses the primary ROM window at {start:#010x}"));
        }
        let bytes = section.data().map_err(|e| format!("ELF section at {start:#010x}: {e}"))?;
        if !bytes.is_empty() { sections.push((start, bytes)); }
    }
    sections.sort_unstable_by_key(|&(start, _)| start);
    let mut previous_end = ROM;
    let mut readonly = Vec::new();
    for (start, bytes) in sections {
        if start < previous_end {
            return Err(format!("overlapping ELF ROM sections at {start:#010x}"));
        }
        previous_end = start + bytes.len() as u64;
        check_section(start, bytes, rom, &mut readonly)?;
    }
    Ok(readonly)
}

fn check_section<'a>(start: u64, expected: &[u8], rom: &'a [u8], readonly: &mut Readonly<'a>) -> Result<(), String> {
    let len = expected.len();
    let actual = rom_bytes(rom, start, len)?;
    let before = OVERLAY_START.saturating_sub(start).min(len as u64) as usize;
    let after = HEADER_END.saturating_sub(start).min(len as u64) as usize;
    for (lo, hi) in [(0, before), (after, len)] {
        let bytes = &actual[lo..hi];
        let expected = &expected[lo..hi];
        if bytes != expected && let Some(diff) = bytes.iter().zip(expected).position(|(r, e)| r != e) {
            let address = start + (lo + diff) as u64;
            return Err(format!("ROM/ELF byte mismatch at {address:#010x}"));
        }
    }
    let foldable = FOLDABLE_START.saturating_sub(start).min(len as u64) as usize;
    if foldable < len { readonly.push((start + foldable as u64, &actual[foldable..])); }
    Ok(())
}

/// Absence of a mapping never authorizes decoding; `None` in a section map
/// is an explicit `$d` data range continuing to the next mapping boundary.
pub fn read_mappings(elf: &Elf<'_>) -> Result<Mappings, String> {
    let mut mappings: Mappings = HashMap::new();
    for symbol in elf.symbols() {
        let Some(section) = symbol.section_index() else { continue };
        if symbol.elf_symbol().st_type() != STT_NOTYPE { continue; }
        let raw = symbol.name_bytes().map_err(|e| format!("ELF mapping name: {e}"))?;
        let mode = match raw.split(|&byte| byte == b'.').next() {
            Some(b"$a") => Some(ARM),
            Some(b"$t") => Some(THUMB),
            Some(b"$d") => None,
            _ => continue,
        };
        let pc = symbol.address();
        if let Some(old) = mappings.entry(section).or_default().insert(pc, mode) && old != mode {
            return Err(format!("conflicting ELF mapping symbols at {pc:#010x}"));
        }
    }
    Ok(mappings)
}

struct Code<'a> {
    start: Address,
    section: SectionIndex,
    bytes: &'a [u8],
}

/// Static queries over independently mapped instructions in a ROM matched to its linked ELF.
pub struct ExecutableRom<'elf, 'rom> {
    elf: &'elf Elf<'elf>,
    rom: &'rom [u8],
    code: Vec<Code<'rom>>,
    readonly: Readonly<'rom>,
}

/// An allocated `STT_OBJECT` symbol: a name for observed data, not a type or bound proof.
pub struct DataObject<'elf> {
    pub base: u64,
    pub size: u64,
    pub name: &'elf str,
}

pub struct Selection {
    pub roots: Vec<Address>,
    pub names: BTreeMap<Address, String>,
}

impl<'elf, 'rom> ExecutableRom<'elf, 'rom> {
    pub fn new(elf: &'elf Elf<'elf>, rom: &'rom [u8]) -> Result<Self, String> {
        validate_elf(elf)?;
        let readonly = verified_rom(elf, rom)?;
        let maps = read_mappings(elf)?;
        let mut code = Vec::new();
        for section in elf.sections() {
            if section.kind() != SectionKind::Text || !allocated(section.flags()) || section.file_range().is_none() {
                continue;
            }
            let Some(map) = maps.get(&section.index()) else { continue };
            let section_start = section.address();
            let section_end = section_start + section.size();
            let mut mappings = map.range(section_start..section_end).peekable();
            while let Some((&start, &context)) = mappings.next() {
                let Some(context) = context else { continue };
                // Redundant same-mode markers do not cut an instruction bundle.
                while mappings.peek().is_some_and(|(_, next)| **next == Some(context)) {
                    mappings.next();
                }
                let end = mappings.peek().map_or(section_end, |(pc, _)| **pc);
                for (lo, hi) in [(ROM, OVERLAY_START), (HEADER_END, ROM_END)] {
                    if lo == ROM && context != ARM { continue; }
                    let width = if context == THUMB { 2 } else { 4 };
                    let start = start.max(lo).next_multiple_of(width);
                    let end = end.min(hi) & !(width - 1);
                    if start >= end { continue; }
                    code.push(Code {
                        start: Address { context, pc: start },
                        section: section.index(),
                        bytes: rom_bytes(rom, start, (end - start) as usize)?,
                    });
                }
            }
        }
        code.sort_unstable_by_key(|range| range.start.pc);
        Ok(Self { elf, rom, code, readonly })
    }

    pub fn readonly(&self) -> &[(u64, &'rom [u8])] { &self.readonly }

    /// Byte length of the cartridge file, mapped one-to-one at [`ROM`].
    pub fn rom_len(&self) -> u64 { self.rom.len() as u64 }
    pub fn image_bytes(&self) -> &'rom [u8] { self.rom }

    /// The mode-specific windows and alignments used to decode this executable.
    pub fn code_windows(&self) -> impl Iterator<Item = (Window<'rom>, u8)> + '_ {
        self.code.iter().map(|range| (Window { address: range.start, bytes: range.bytes }, instruction_alignment(range.start.context)))
    }

    /// Execution modes the ELF admits somewhere in the cartridge. Neither the
    /// file mapping nor the readonly ranges admit execution by themselves.
    pub fn code_contexts(&self) -> Vec<ContextId> {
        [ARM, THUMB].into_iter()
            .filter(|&context| self.code.iter().any(|range| range.start.context == context))
            .collect()
    }

    /// Half-open mode-specific decode ranges; excludes data mappings.
    pub fn code_ranges(&self) -> impl Iterator<Item = (Address, u64)> + '_ {
        self.code.iter().map(|range| (range.start, range.start.pc + range.bytes.len() as u64))
    }

    fn code_at(&self, pc: u64) -> Option<&Code<'rom>> {
        let index = self.code.partition_point(|range| range.start.pc <= pc).checked_sub(1)?;
        let range = &self.code[index];
        (pc - range.start.pc < range.bytes.len() as u64).then_some(range)
    }

    fn range(&self, address: Address) -> Option<&Code<'rom>> {
        let range = self.code_at(address.pc)?;
        (range.start.context == address.context && address.pc.is_multiple_of(u64::from(instruction_alignment(address.context)))).then_some(range)
    }

    fn mapped_symbol(&self, section: SectionIndex, raw: u64, ty: object::elf::SymbolType) -> Option<Address> {
        let mapping = self.code_at(raw & !1).filter(|r| r.section == section)?;
        let addr = entry_address(raw, mapping.start.context).ok()?;
        (ty != STT_FUNC || (raw & 1 != 0) == (addr.context == THUMB)).then_some(addr)
    }

    /// All mapped names, including aliases at the same executable address.
    pub fn executable_symbols(&self) -> impl Iterator<Item = (&'elf str, Address)> + '_ {
        self.elf.symbols().filter_map(|symbol| {
            let ty = symbol.elf_symbol().st_type();
            if !matches!(ty, STT_FUNC | STT_NOTYPE) { return None; }
            let address = self.mapped_symbol(symbol.section_index()?, symbol.address(), ty)?;
            let name = symbol.name().ok()?;
            (!name.is_empty() && !name.starts_with('$')).then_some((name, address))
        })
    }

    /// Typed functions at independently executable addresses, not labels in
    /// literal pools or symbols in debug sections. The size is an ELF byte extent.
    pub fn function_catalog(&self) -> BTreeMap<Address,(String,u64)> {
        let mut entries = BTreeMap::new();
        for symbol in self.elf.symbols() {
            if symbol.elf_symbol().st_type() != STT_FUNC { continue; }
            let Some(section) = symbol.section_index() else { continue };
            let Some(addr) = self.mapped_symbol(section, symbol.address(), STT_FUNC) else { continue };
            let Ok(name) = symbol.name() else { continue };
            if !name.is_empty() && !name.starts_with('$') {
                entries.entry(addr).or_insert_with(|| (name.to_owned(),symbol.size()));
            }
        }
        entries
    }

    /// ELF-declared data bounds for naming observations. These do not imply
    /// immutability or authorize new executable windows.
    pub fn data_objects(&self) -> impl Iterator<Item = DataObject<'elf>> + '_ {
        self.elf.symbols().filter_map(|s| {
            if s.elf_symbol().st_type() != STT_OBJECT { return None; }
            let sec = self.elf.section_by_index(s.section_index()?).ok()?;
            let name = s.name().ok()?;
            if !allocated(sec.flags()) || name.is_empty() { return None; }
            Some(DataObject { base: s.address(), size: s.size(), name })
        })
    }

    /// `mode` constrains the requested roots, not interworking discovered later.
    /// A tagged address requests Thumb; an even address without `mode` follows the ELF mapping.
    pub fn select(&self, symbols: &[String], entries: &[u64], mode: Option<ContextId>) -> Result<Selection, String> {
        if symbols.is_empty() && entries.is_empty() {
            return Err("ELF query requires a symbol or entry".into());
        }
        let mut roots = Vec::new();
        let mut names = BTreeMap::new();
        let mut requested: HashMap<&str, Option<Address>> = symbols.iter()
            .map(|symbol| (symbol.as_str(), None)).collect();
        for symbol in self.elf.symbols() {
            let ty = symbol.elf_symbol().st_type();
            let Some(section) = symbol.section_index() else { continue; };
            if !matches!(ty, STT_FUNC | STT_NOTYPE) { continue; }
            let raw = symbol.address();
            let Some(address) = self.mapped_symbol(section, raw, ty) else { continue };
            let Ok(name) = symbol.name() else { continue; };
            if name.is_empty() || name.starts_with('$') { continue; }
            if ty == STT_FUNC { names.entry(address).or_insert_with(|| name.to_owned()); }
            if let Some(selected) = requested.get_mut(name) {
                if selected.is_some_and(|last| last != address) {
                    return Err(format!("multiple executable ELF symbols named {name:?}; select with --entry"));
                }
                *selected = Some(address);
            }
        }
        for name in symbols {
            let address = requested[name.as_str()].ok_or_else(|| format!("ELF symbol {name:?} is missing or not mapped executable ROM code"))?;
            if mode.is_some_and(|mode| mode != address.context) {
                return Err(format!("requested mode disagrees with ELF mapping for {name:?} at {:#010x}", address.pc));
            }
            names.insert(address, name.clone());
            roots.push(address);
        }
        for &raw in entries {
            let range = self.code_at(raw & !1)
                .ok_or_else(|| format!("entry {raw:#010x} is not in an executable ELF ARM/Thumb mapping"))?;
            let mode = mode.unwrap_or(if raw & 1 != 0 { THUMB } else { range.start.context });
            let address = entry_address(raw, mode)?;
            if self.range(address).is_none() {
                return Err(format!("entry {raw:#010x} mode disagrees with the executable ELF mapping"));
            }
            roots.push(address);
        }
        let mut seen = BTreeSet::new();
        roots.retain(|&address| seen.insert(address));
        Ok(Selection { roots, names })
    }

    pub fn decode(&self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        let Some(range) = self.range(address) else { return Ok(None) };
        let offset = (address.pc - range.start.pc) as usize;
        lifter.lift(Window { address, bytes: &range.bytes[offset..] }).map(Some)
    }
}

fn instruction_alignment(context: ContextId) -> u8 {
    if context == THUMB { 2 } else { 4 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cartridge_gpio_is_compared_but_not_foldable() -> Result<(), String> {
        let expected = [0; 0x104];
        let mut actual = expected;
        actual[4..0xc0].fill(0xff);
        let mut readonly = Vec::new();
        check_section(ROM, &expected, &actual, &mut readonly)?;
        assert_eq!(readonly, [(FOLDABLE_START, &actual[0x100..])]);
        actual[0xc4] = 1;
        let mismatch = check_section(ROM, &expected, &actual, &mut Vec::new());
        assert_eq!(mismatch, Err("ROM/ELF byte mismatch at 0x080000c4".into()));
        Ok(())
    }
}
