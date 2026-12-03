use std::{collections::{BTreeMap, BTreeSet, VecDeque}, fs, path::Path};

use arch_common::{Lifted, Lifter, Window};
use arch_gba::{ARM, Gba, THUMB, checked_assume_aligned_loads};
use emerald_save::cartridge::{ExecutableRom, HEADER_END, OVERLAY_START, ROM, ROM_END, entry_address, parse_elf};
use ir_core::{ast::{ContextId, Function}, provenance::Address};
use ir_passes::cfg::{link, window_exits};

use super::cli::Guest;

pub(super) const DEFAULT_LIFT_BUDGET: usize = 4096;
// Thumb adds r0, #1; bx lr. The padding is outside the fixture's executed code.
pub(super) const FIXTURE_ENTRY: u64 = HEADER_END;
const FIXTURE_ROM: [u8; (HEADER_END - ROM) as usize + 4] = {
    let mut image = [0; (HEADER_END - ROM) as usize + 4];
    let offset = (HEADER_END - ROM) as usize;
    image[offset] = 0x01;
    image[offset + 1] = 0x30;
    image[offset + 2] = 0x70;
    image[offset + 3] = 0x47;
    image
};

#[derive(Clone, Copy)]
pub(super) enum ElfEntry<'a> { Symbol(&'a str), Address(u64) }

pub(super) fn read(path: &Path) -> Result<Vec<u8>, String> {
    fs::read(path).map_err(|error| format!("{}: {error}", path.display()))
}

pub(super) fn ir(path: &Path) -> Result<Function, String> {
    let text = fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    ir_core::text::parse(&text).map_err(|error| format!("{}: {error}", path.display()))
}

pub(super) fn guest(source: Guest<'_>, aligned: bool, budget: usize) -> Result<Function, String> {
    match source {
        Guest::Ir(path) => ir(path),
        Guest::Elf { elf, rom, entry, mode } => {
            let elf_bytes = read(elf)?;
            let elf = parse_elf(&elf_bytes)?;
            let image = read(rom)?;
            let cartridge = ExecutableRom::new(&elf, &image)?;
            elf_guest(&cartridge, entry, mode, aligned, budget)
        }
        Guest::Raw { rom, entry, mode } => raw_guest(&read(rom)?, entry, mode, aligned, budget),
        Guest::Fixture => raw_guest(&FIXTURE_ROM, FIXTURE_ENTRY, THUMB, aligned, budget),
    }
}

pub(super) fn elf_guest(
    cartridge: &ExecutableRom<'_, '_>, entry: ElfEntry<'_>, mode: Option<ContextId>, aligned: bool,
    budget: usize,
) -> Result<Function, String> {
    let selection = match entry {
        ElfEntry::Symbol(name) => cartridge.select(&[name.to_owned()], &[], mode)?,
        ElfEntry::Address(raw) => cartridge.select(&[], &[raw], mode)?,
    };
    let entry = selection.roots[0];
    // ROM bytes here establish the executable image only. A data read, even an
    // ELF literal, is evaluated from the bytes declared in the interface contract.
    lift(entry, aligned, budget, |address, lifter| cartridge.decode(address, lifter))
}

fn raw_guest(
    bytes: &[u8], tagged: u64, mode: ContextId, aligned: bool, budget: usize,
) -> Result<Function, String> {
    if bytes.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let entry = entry_address(tagged, mode)?;
    let window = |address: Address| {
        let width = if mode == THUMB { 2 } else { 4 };
        if address.context != mode || !address.pc.is_multiple_of(width) { return None; }
        let offset = usize::try_from(address.pc.checked_sub(ROM)?).ok()?;
        let data = if address.pc == ROM && mode == ARM {
            bytes.get(..(OVERLAY_START - ROM) as usize)?
        } else if address.pc >= HEADER_END {
            bytes.get(offset..)?
        } else {
            return None;
        };
        (data.len() >= width as usize).then_some(Window { address, bytes: data })
    };
    if window(entry).is_none() {
        return Err(format!("entry {tagged:#010x} is not file-backed raw ROM code for the selected mode"));
    }
    // A raw ROM has no independent code map: only direct same-mode exits found
    // while lifting the explicitly declared entry can admit another window.
    lift(entry, aligned, budget, |address, lifter| {
        window(address).map(|window| lifter.lift(window)).transpose()
    })
}

fn lift(
    entry: Address, aligned: bool, budget: usize,
    mut decode: impl FnMut(Address, &dyn Lifter) -> Result<Option<Lifted>, String>,
) -> Result<Function, String> {
    let alternate = checked_assume_aligned_loads();
    let lifter: &dyn Lifter = if aligned { &alternate } else { &Gba };
    let mut seen = BTreeSet::from([entry]);
    let mut pending = VecDeque::from([entry]);
    let mut units = BTreeMap::new();
    while let Some(address) = pending.pop_front() {
        let Some(unit) = decode(address, lifter).map_err(|error| format!("lift at {address:?}: {error}"))? else {
            continue;
        };
        if units.len() == budget {
            return Err(format!("lift window budget exhausted at {address:?} (limit {budget})"));
        }
        let (_, exits) = window_exits(address, &unit)?;
        for (_, target) in exits {
            if seen.insert(target) { pending.push_back(target); }
        }
        units.insert(address, unit);
    }
    link(entry, &units)
}
