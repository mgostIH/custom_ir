use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs, io,
    ops::Bound::Excluded,
    path::Path,
};

use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::dossier::{FORMAT, Image, ImageMapping, write_row};
use ir_core::{ast::ContextId, provenance::Address};
use object::{
    Architecture, LittleEndian, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionFlags,
    SectionIndex, SectionKind,
    elf::{SHF_ALLOC, STT_FUNC, STT_NOTYPE},
    read::elf::ElfFile32,
};

use super::target::{Target, hex_digest};

pub(super) const ROM: u64 = 0x0800_0000;
pub(super) const ROM_END: u64 = 0x0a00_0000;
// The cartridge entry branch itself is not patched by gbafix.
const OVERLAY_START: u64 = ROM + 4;
const HEADER_END: u64 = ROM + 0xc0;
// The first 0x100 bytes include memory-mapped Game Pak GPIO (RTC and other peripherals).
const FOLDABLE_START: u64 = ROM + 0x100;
const SAVE_ROOTS: &[&str] = &["GetSaveValidStatus"];
const SAVE_HELPERS: &[&str] = &["CalculateChecksum", "ReadFlashSector"];
const SAVE_EXTERNAL: &str = "ReadFlash";
const FIELD_ROOTS: &[&str] = &[
    "GetCameraCoords",
    "SetCameraCoords",
    "GetBackgroundEventAtPosition",
];

type Elf<'a> = ElfFile32<'a, LittleEndian>;
type Readonly<'a> = Vec<(u64, &'a [u8])>;
type Mapping = BTreeMap<u64, Option<ContextId>>;

pub(super) struct Images {
    pub elf: Vec<u8>,
    pub rom: Vec<u8>,
}

pub(super) fn read_images(dir: &Path) -> Result<Option<Images>, String> {
    let read = |name| {
        let path = dir.join(name);
        match fs::read(&path) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(format!("{}: {err}", path.display())),
        }
    };
    let Some(elf) = read("pokeemerald.elf")? else { return Ok(None) };
    Ok(read("pokeemerald.gba")?.map(|rom| Images { elf, rom }))
}

pub(super) fn parse_elf(bytes: &[u8]) -> Result<Elf<'_>, String> {
    let elf = Elf::parse(bytes).map_err(|e| format!("Emerald ELF: {e}"))?;
    if elf.architecture() != Architecture::Arm || elf.kind() != ObjectKind::Executable {
        return Err("expected a linked little-endian ARM32 ELF".into());
    }
    if elf.symbol_table().is_none() {
        return Err("missing ELF symbol table; use an unstripped Emerald ELF".into());
    }
    Ok(elf)
}

pub(super) fn run(dir: &Path, dossier: bool) -> Result<(), String> {
    let Some(Images { elf: elf_bytes, rom }) = read_images(dir)? else {
        let message = format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display());
        if dossier {
            write_row(&mut std::io::stdout().lock(), &serde_json::json!({
                "format": FORMAT,
                "kind": "input_unavailable",
                "message": message,
            })).map_err(|error| error.to_string())?;
        } else {
            println!("SKIP: {message}");
        }
        return Ok(());
    };
    let elf = parse_elf(&elf_bytes)?;
    let readonly = verified_rom(&elf, &rom)?;
    let symbols = Symbols::read(&elf, None)?;
    let save = Program::new(
        &elf,
        &rom,
        &symbols,
        SAVE_ROOTS,
        SAVE_HELPERS,
        &[SAVE_EXTERNAL],
    )?;
    let field = Program::new(&elf, &rom, &symbols, FIELD_ROOTS, &[], &[])?;
    let digest = dossier.then(|| hex_digest(image_sha1(&rom)));
    save.inspect("Emerald save", &readonly, digest.as_deref())?;
    field.inspect("Emerald camera/field", &readonly, digest.as_deref())
}

fn allocated(flags: SectionFlags) -> bool {
    matches!(flags, SectionFlags::Elf { sh_flags, .. } if sh_flags & SHF_ALLOC == SHF_ALLOC)
}

pub(super) fn rom_bytes(rom: &[u8], start: u64, len: usize) -> Result<&[u8], String> {
    start
        .checked_sub(ROM)
        .and_then(|offset| usize::try_from(offset).ok())
        .and_then(|offset| rom.get(offset..))
        .and_then(|suffix| suffix.get(..len))
        .ok_or_else(|| format!("ROM does not contain {len} bytes at {start:#010x}"))
}

pub(super) fn verified_rom<'a>(elf: &Elf<'_>, rom: &'a [u8]) -> Result<Readonly<'a>, String> {
    if rom.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let mut sections = Vec::new();
    for section in elf.sections() {
        let start = section.address();
        let end = start + section.size(); // ELF32 address and size widened to u64.
        if !allocated(section.flags())
            || section.file_range().is_none()
            || end <= ROM
            || start >= ROM_END
        {
            continue;
        }
        if start < ROM || end > ROM_END {
            return Err(format!(
                "ELF section crosses the primary ROM window at {start:#010x}"
            ));
        }
        let bytes = section
            .data()
            .map_err(|e| format!("ELF section at {start:#010x}: {e}"))?;
        if !bytes.is_empty() {
            sections.push((start, bytes));
        }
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

fn check_section<'a>(
    start: u64,
    expected: &[u8],
    rom: &'a [u8],
    readonly: &mut Readonly<'a>,
) -> Result<(), String> {
    let len = expected.len();
    let actual = rom_bytes(rom, start, len)?;
    let before = OVERLAY_START.saturating_sub(start).min(len as u64) as usize;
    let after = HEADER_END.saturating_sub(start).min(len as u64) as usize;
    for (lo, hi) in [(0, before), (after, len)] {
        if lo == hi {
            continue;
        }
        let bytes = &actual[lo..hi];
        let expected = &expected[lo..hi];
        if bytes != expected
            && let Some(diff) = bytes.iter().zip(expected).position(|(r, e)| r != e)
        {
            let address = start + (lo + diff) as u64;
            return Err(format!("ROM/ELF byte mismatch at {address:#010x}"));
        }
    }
    let foldable = FOLDABLE_START.saturating_sub(start).min(len as u64) as usize;
    if foldable < len {
        readonly.push((start + foldable as u64, &actual[foldable..]));
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Symbol {
    section: SectionIndex,
    tagged_pc: u64,
    size: u64,
}

impl Symbol {
    fn entry(self) -> Address {
        let pc = self.tagged_pc & !1;
        let context = if pc == self.tagged_pc { ARM } else { THUMB };
        Address { context, pc }
    }
}

struct Symbols<'a> {
    functions: HashMap<&'a str, Symbol>,
    mappings: HashMap<SectionIndex, Mapping>,
    sampled: Vec<(&'a str, Symbol)>,
}

impl<'a> Symbols<'a> {
    fn read(elf: &Elf<'a>, observed: Option<&BTreeSet<Address>>) -> Result<Self, String> {
        let mut functions = HashMap::new();
        let mut sampled = Vec::new();
        let mut mappings: HashMap<SectionIndex, Mapping> = HashMap::new();
        let names = SAVE_ROOTS
            .iter()
            .chain(SAVE_HELPERS)
            .chain(FIELD_ROOTS)
            .copied();
        let names = names.chain(std::iter::once(SAVE_EXTERNAL));
        for symbol in elf.symbols() {
            let Some(section) = symbol.section_index() else {
                continue;
            };
            match symbol.elf_symbol().st_type() {
                STT_FUNC if symbol.size() != 0 => {
                    let entry = Symbol {
                        section,
                        tagged_pc: symbol.address(),
                        size: symbol.size(),
                    };
                    if let Some(observed) = observed {
                        let start = entry.entry();
                        let end = Address { pc: start.pc + entry.size, ..start };
                        if observed.range(start..end).next().is_some() {
                            let name = symbol.name().map_err(|e| format!("ELF function name: {e}"))?;
                            sampled.push((name, entry));
                        }
                    } else {
                        let raw = symbol.name_bytes().map_err(|e| format!("ELF function name: {e}"))?;
                        if let Some(name) = names.clone().find(|name| name.as_bytes() == raw)
                            && functions.insert(name, entry).is_some()
                        {
                            return Err(format!("multiple defined, sized function symbols for {name}"));
                        }
                    }
                }
                STT_NOTYPE => {
                    let raw = symbol
                        .name_bytes()
                        .map_err(|e| format!("ELF mapping name: {e}"))?;
                    let mode = match raw.split(|&byte| byte == b'.').next() {
                        Some(b"$a") => Some(ARM),
                        Some(b"$t") => Some(THUMB),
                        Some(b"$d") => None,
                        _ => continue,
                    };
                    let pc = symbol.address();
                    if let Some(old) = mappings.entry(section).or_default().insert(pc, mode)
                        && old != mode
                    {
                        return Err(format!("conflicting ELF mapping symbols at {pc:#010x}"));
                    }
                }
                _ => {}
            }
        }
        Ok(Self {
            functions,
            mappings,
            sampled,
        })
    }
}

struct Code<'a> {
    start: Address,
    entry: Address,
    bytes: &'a [u8],
}

pub(super) struct Program<'a> {
    pub(super) names: BTreeMap<Address, String>,
    roots: Vec<Address>,
    code: Vec<Code<'a>>,
}

impl<'a> Program<'a> {
    fn new(
        elf: &Elf<'_>,
        rom: &'a [u8],
        symbols: &Symbols<'_>,
        roots: &[&str],
        helpers: &[&str],
        externals: &[&str],
    ) -> Result<Self, String> {
        let mut selected = Vec::new();
        for &name in roots.iter().chain(helpers).chain(externals) {
            let external = externals.contains(&name);
            match symbols.functions.get(name) {
                Some(&symbol) => selected.push((name, symbol, external)),
                None if external => (),
                None => return Err(format!("missing defined, sized function symbol for {name}")),
            }
        }
        let mut program = Self::mapped(elf, rom, symbols, selected)?;
        for &name in roots {
            program.roots.push(symbols.functions[name].entry());
        }
        Ok(program)
    }

    pub(super) fn for_hardware(
        elf: &Elf<'_>,
        rom: &'a [u8],
        addresses: &BTreeSet<Address>,
    ) -> Result<Self, String> {
        let symbols = Symbols::read(elf, Some(addresses))?;
        // A non-ROM symbol may correspond to BIOS code or a RAM copy, not
        // independently available executable bytes from this image.
        let selected = symbols.sampled.iter().filter_map(|&(name, symbol)| {
            (HEADER_END..ROM_END).contains(&symbol.entry().pc).then_some((name, symbol, false))
        });
        Self::mapped(elf, rom, &symbols, selected)
    }

    fn mapped<'s>(
        elf: &Elf<'_>,
        rom: &'a [u8],
        symbols: &Symbols<'_>,
        selected: impl IntoIterator<Item = (&'s str, Symbol, bool)>,
    ) -> Result<Self, String> {
        let mut program = Self {
            names: BTreeMap::new(),
            roots: Vec::new(),
            code: Vec::new(),
        };
        let mut extents = Vec::new();
        for (name, symbol, external) in selected {
            let entry = symbol.entry();
            let Address { pc, context: mode } = entry;
            let end = pc + symbol.size;
            if program.names.insert(entry, name.to_owned()).is_some() {
                return Err(format!("multiple named function entries at {pc:#010x}"));
            }
            // External symbols label diagnostics, but never authorize a decode.
            if external {
                continue;
            }
            let section = elf
                .section_by_index(symbol.section)
                .map_err(|e| e.to_string())?;
            if pc < HEADER_END
                || end > ROM_END
                || section.kind() != SectionKind::Text
                || !allocated(section.flags())
                || section
                    .data_range(pc, symbol.size)
                    .map_err(|e| e.to_string())?
                    .is_none()
            {
                return Err(format!("{name} extends outside file-backed executable ROM"));
            }
            let map = symbols
                .mappings
                .get(&symbol.section)
                .ok_or_else(|| format!("missing ELF mapping symbols for {name}"))?;
            let mut active = map.range(..=pc).next_back().and_then(|(_, &mode)| mode);
            if active != Some(mode) {
                return Err(format!("entry mode and ELF mapping disagree for {name}"));
            }
            let mut start = pc;
            for (&boundary, &next) in map
                .range((Excluded(pc), Excluded(end)))
                .chain(std::iter::once((&end, &None)))
            {
                if let Some(context) = active {
                    let width = if context == THUMB { 2 } else { 4 };
                    if !start.is_multiple_of(width) || !boundary.is_multiple_of(width) {
                        return Err(format!(
                            "misaligned ELF code range for {name} at {start:#010x}"
                        ));
                    }
                    program.code.push(Code {
                        start: Address { context, pc: start },
                        entry,
                        bytes: rom_bytes(rom, start, (boundary - start) as usize)?,
                    });
                }
                start = boundary;
                active = next;
            }
            extents.push((pc, end, name));
        }
        extents.sort_unstable();
        for pair in extents.windows(2) {
            if pair[0].1 > pair[1].0 {
                return Err(format!(
                    "overlapping ELF functions {} and {}",
                    pair[0].2, pair[1].2
                ));
            }
        }
        program.code.sort_unstable_by_key(|r| r.start.pc);
        Ok(program)
    }

    fn range(&self, address: Address) -> Option<&Code<'a>> {
        let index = self
            .code
            .partition_point(|r| r.start.pc <= address.pc)
            .checked_sub(1)?;
        let range = &self.code[index];
        let width = if address.context == THUMB { 2 } else { 4 };
        (range.start.context == address.context
            && address.pc.is_multiple_of(width)
            && address.pc - range.start.pc < range.bytes.len() as u64)
            .then_some(range)
    }

    pub(super) fn entry_containing(&self, address: Address) -> Option<Address> {
        self.range(address).map(|range| range.entry)
    }

    pub(super) fn decode(&self, address: Address) -> Result<Option<Lifted>, String> {
        let Some(range) = self.range(address) else {
            return Ok(None);
        };
        let offset = address.pc - range.start.pc;
        Gba.lift(Window {
            address,
            bytes: &range.bytes[offset as usize..],
        })
        .map(Some)
    }

    pub(super) fn mappings(&self) -> Vec<ImageMapping> {
        self.code.iter().map(|range| ImageMapping {
            guest: range.start,
            file_offset: range.start.pc - ROM,
            len: range.bytes.len() as u64,
        }).collect()
    }

    fn inspect(&self, label: &str, readonly: &[(u64, &[u8])], digest: Option<&str>) -> Result<(), String> {
        let mappings = digest.map(|_| self.mappings());
        let dossier = mappings.as_deref().map(|mappings| (Target::Gba, Image {
            origin: "pokeemerald.gba; code restricted to selected ELF symbol extents and ARM/Thumb mappings; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes",
            digest,
            mappings,
            readonly,
        }));
        super::inspect(label, &AAPCS, &self.names, &self.roots, readonly, dossier, |addr| {
            self.decode(addr)
        })
    }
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

    #[test]
    fn decode_does_not_read_into_a_literal_pool() -> Result<(), String> {
        let bytes = [0x00, 0xf0, 0x00, 0xf8]; // A BL if both halfwords were executable.
        let start = Address {
            context: THUMB,
            pc: HEADER_END,
        };
        let program = Program {
            names: BTreeMap::new(),
            roots: vec![start],
            code: vec![Code {
                start,
                entry: start,
                bytes: &bytes[..2],
            }],
        };
        assert_eq!(program.decode(start)?.map(|unit| unit.len), Some(2));
        assert!(
            program
                .decode(Address {
                    pc: start.pc + 2,
                    ..start
                })?
                .is_none()
        );
        assert!(
            program
                .decode(Address {
                    context: ARM,
                    ..start
                })?
                .is_none()
        );
        Ok(())
    }
}
