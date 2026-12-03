use std::{borrow::Cow, path::Path};

use arch_gba::{C, LR, N, PC, SP, T, THUMB, V, Z};
use emerald_save::cartridge::{Elf, ExecutableRom, FOLDABLE_START, ROM, entry_address, parse_elf, read_images};
use ir_core::{
    ast::{Bits, Endian, Function, RegId, Width},
    provenance::Address,
    text,
};
use ir_sat::spec::{BinaryExit, Bus, Byte, Contract, MemoryWord, Output, Region, RegionKind, Source, WordInit};
use object::{Object, ObjectSection, ObjectSymbol};

use super::load::{ElfEntry, elf_guest};

const FIXTURE_ELF: &[u8] = include_bytes!("data/thumb.elf");
const SAVE: u64 = 0x0200_0000;
const OUT_X: u64 = 0x0200_0100;
const OUT_Y: u64 = 0x0200_0104;
const BUFFER: u64 = 0x0200_0000;
const MAX_LENGTH: usize = 4096;
const MAP: u64 = 0x0200_1000;
const EVENTS: u64 = 0x0200_1100;
const TABLE: u64 = 0x0200_1200;
const ROW_SIZE: usize = 12;
const STACK_TOP: u64 = 0x0300_7f00;
const RETURN: Address = Address { pc: 0x0800_ff00, context: THUMB };
const X: RegId = RegId(1);
const Y: RegId = RegId(2);
const ELEVATION: RegId = RegId(3);

#[derive(Clone, Copy)]
enum Demo {
    GetCamera,
    SetCamera,
    Checksum,
    Search,
}

impl Demo {
    fn named(name: &str) -> Result<Self, String> {
        match name {
            "GetCameraCoords" => Ok(Self::GetCamera),
            "SetCameraCoords" => Ok(Self::SetCamera),
            "CalculateChecksum" => Ok(Self::Checksum),
            "GetBackgroundEventAtPosition" => Ok(Self::Search),
            _ => Err(format!("unknown demo {name:?}; choose GetCameraCoords, SetCameraCoords, CalculateChecksum or GetBackgroundEventAtPosition")),
        }
    }

    fn spec(self, mutant: bool) -> Result<Function, String> {
        text::parse(match (self, mutant) {
            (Self::GetCamera, false) => include_str!("data/get_camera_coords.ir"),
            (Self::GetCamera, true) => include_str!("data/get_camera_coords_mutant.ir"),
            (Self::SetCamera, false) => include_str!("data/set_camera_coords.ir"),
            (Self::SetCamera, true) => include_str!("data/set_camera_coords_mutant.ir"),
            (Self::Checksum, false) => include_str!("data/calculate_checksum.ir"),
            (Self::Checksum, true) => include_str!("data/calculate_checksum_mutant.ir"),
            (Self::Search, false) => include_str!("data/get_background_event_at_position.ir"),
            (Self::Search, true) => return Err("search has no mutant; omit --assume-aligned-loads to compare lossless GBA with the clean spec on the odd-address domain".into()),
        })
    }
}

pub(super) fn domain(name: &str, assume_aligned_loads: bool) -> Result<(&'static str, &'static str), String> {
    let demo = Demo::named(name)?;
    let layer = if matches!(demo, Demo::Checksum) { "canonical L1" } else { "L0" };
    let description = match demo {
        Demo::GetCamera => "fixed, disjoint, aligned pointer cell/SaveBlock/X and Y destinations; arbitrary entry coordinate halfwords and destination bytes; final X/Y and ordered halfword stores; SP preserved",
        Demo::SetCamera => "fixed, disjoint, aligned pointer cell and SaveBlock; arbitrary u16 coordinates and previous coordinate bytes; final X/Y and ordered halfword stores; SP preserved",
        Demo::Checksum => "4096 arbitrary bytes at a fixed word-aligned address, any byte length 0..4096, trailing incomplete word ignored; private initialized stack and initialized register cells; r4 and SP preserved",
        Demo::Search if assume_aligned_loads => "fixed aligned MapHeader, MapEvents and table, 0..3 rows; arbitrary row and query X/Y/elevation; first match (including zero elevation) or null; private stack; r4-r7 and SP preserved",
        Demo::Search => "separate lossless GBA domain outside the aligned precondition; one concrete 12-byte row at odd table address 0x02001201, query (0x1234, 0x5678, 7), row elevation zero",
    };
    Ok((description, layer))
}

pub(super) fn load(
    name: &str,
    real: Option<&Path>,
    mutant: bool,
    assume_aligned_loads: bool,
    lift_budget: usize,
) -> Result<(Function, Function, Contract), String> {
    let demo = Demo::named(name)?;
    let spec = demo.spec(mutant)?;
    let images = real.map(|dir| {
        read_images(dir)?.ok_or_else(|| format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display()))
    }).transpose()?;
    let elf = parse_elf(images.as_ref().map_or(FIXTURE_ELF, |images| &images.elf))?;
    let rom = match &images {
        Some(images) => Cow::Borrowed(images.rom.as_slice()),
        None => Cow::Owned(fixture_rom(&elf)?),
    };
    let cart = ExecutableRom::new(&elf, &rom)?;
    let binary = elf_guest(&cart, ElfEntry::Symbol(name), Some(THUMB), assume_aligned_loads, lift_budget)?;
    let mut contract = Contract { binary_bus: Bus::Gba, binary_exit: BinaryExit::Indirect(RETURN), ..Contract::default() };
    fixed(&mut contract, LR, RETURN.pc | 1);
    fixed(&mut contract, SP, STACK_TOP);
    contract.preserved.push(SP);
    match demo {
        Demo::GetCamera | Demo::SetCamera => camera(&mut contract, &elf, &cart, name, demo)?,
        Demo::Checksum => {
            let entry = elf.symbol_by_name(name).ok_or_else(|| format!("missing {name} in ELF"))?;
            checksum(&mut contract, entry_address(entry.address(), THUMB)?.pc);
            // Promote the ordinary-RAM guest to L1 without folding any image data.
            return Ok((ir_passes::canonicalize(&binary)?, spec, contract));
        }
        Demo::Search => search(&mut contract, assume_aligned_loads),
    }
    Ok((binary, spec, contract))
}

fn fixture_rom(elf: &Elf<'_>) -> Result<Vec<u8>, String> {
    // The offline cartridge is only a byte-addressed view of the linked fixture's .text.
    let text = elf.section_by_name(".text").ok_or("fixture has no .text")?;
    if text.address() != FOLDABLE_START {
        return Err("fixture .text does not start after the cartridge header".into());
    }
    let mut rom = vec![0; (FOLDABLE_START - ROM) as usize];
    rom.extend_from_slice(text.data().map_err(|error| error.to_string())?);
    Ok(rom)
}

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B32, value)
}

fn fixed(contract: &mut Contract, register: RegId, value: u64) {
    contract.registers.insert(register, WordInit::Fixed(word(value)));
}

fn range(contract: &mut Contract, register: RegId, hi: u64) {
    contract.registers.insert(register, WordInit::Range { width: Width::B32, lo: 0, hi });
}

fn memory(address: u64, width: Width) -> MemoryWord {
    MemoryWord { address, width, endian: Endian::Little }
}

fn fixed_bytes(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::fixed).collect()
}

fn private_stack(contract: &mut Contract, callee_saved: &[RegId]) {
    let bytes = (callee_saved.len() + 1) * 4; // Callee-saved spills and the saved Thumb link.
    contract.regions.push(Region { base: STACK_TOP - bytes as u64, bytes: vec![Byte::ANY; bytes], kind: RegionKind::Ram });
    for &register in callee_saved {
        range(contract, register, u64::from(u32::MAX));
        contract.preserved.push(register);
    }
}

fn camera(
    contract: &mut Contract,
    elf: &Elf<'_>,
    cart: &ExecutableRom<'_, '_>,
    name: &str,
    demo: Demo,
) -> Result<(), String> {
    let entry = elf.symbol_by_name(name).ok_or_else(|| format!("missing {name} in ELF"))?;
    let pc = entry_address(entry.address(), THUMB)?.pc;
    let read = |addr: u64, len: usize| {
        cart.readonly().iter().find_map(|&(base, bytes)| {
            let start = usize::try_from(addr.checked_sub(base)?).ok()?;
            bytes.get(start..)?.get(..len)
        })
    };
    let [lo, hi] = read(pc, 2).ok_or("camera entry missing from verified ROM bytes")? else {
        return Err("truncated camera entry".into());
    };
    let opcode = u16::from_le_bytes([*lo, *hi]);
    if opcode & 0xf800 != 0x4800 {
        return Err(format!("{name} does not begin with the expected Thumb LDR literal"));
    }
    let literal = ((pc + 4) & !3) + u64::from(opcode & 0xff) * 4;
    let bytes = read(literal, 4).ok_or("camera LDR literal missing from verified ROM bytes")?;
    let cell = elf.symbol_by_name("gSaveBlock1Ptr").ok_or("missing gSaveBlock1Ptr in ELF")?;
    let cell_address = cell.address();
    if cell.size() != 4 || !cell_address.is_multiple_of(4)
        || bytes != (cell_address as u32).to_le_bytes()
        || ![0x0200_0000..=0x0203_fffc, 0x0300_0000..=0x0300_7ffc].iter().any(|r| r.contains(&cell_address))
    {
        return Err(format!("{name} literal does not name a four-byte aligned GBA RAM gSaveBlock1Ptr cell"));
    }
    contract.regions.extend([
        Region { base: literal, bytes: fixed_bytes(bytes), kind: RegionKind::ReadOnly },
        Region { base: cell_address, bytes: fixed_bytes(&(SAVE as u32).to_le_bytes()), kind: RegionKind::ReadOnly },
    ]);
    let output_addresses = if matches!(demo, Demo::GetCamera) {
        fixed(contract, RegId(0), OUT_X);
        fixed(contract, RegId(1), OUT_Y);
        contract.regions.push(Region { base: SAVE, bytes: vec![Byte::ANY; 4], kind: RegionKind::ReadOnly });
        for base in [OUT_X, OUT_Y] {
            contract.regions.push(Region { base, bytes: vec![Byte::ANY; 2], kind: RegionKind::ObservedRam });
        }
        contract.spec_args = vec![
            Source::Register(RegId(0)), Source::Register(RegId(1)),
            Source::Memory(memory(SAVE, Width::B16)), Source::Memory(memory(SAVE + 2, Width::B16)),
        ];
        [OUT_X, OUT_Y]
    } else {
        range(contract, RegId(0), u64::from(u16::MAX));
        range(contract, RegId(1), u64::from(u16::MAX));
        contract.regions.push(Region { base: SAVE, bytes: vec![Byte::ANY; 4], kind: RegionKind::ObservedRam });
        contract.spec_args = vec![Source::Constant(word(SAVE)), Source::Register(RegId(0)), Source::Register(RegId(1))];
        [SAVE, SAVE + 2]
    };
    for address in output_addresses {
        let output = Output::Memory(memory(address, Width::B16));
        contract.outputs.push((output, output));
    }
    Ok(())
}

fn checksum(contract: &mut Contract, entry: u64) {
    fixed(contract, RegId(0), BUFFER);
    range(contract, RegId(1), MAX_LENGTH as u64);
    // L1 promotion assumes initialized independent cells, including clobbers.
    // r2/r3 and the condition flags are irrelevant at entry and left arbitrary.
    for register in [RegId(2), RegId(3)] {
        range(contract, register, u64::from(u32::MAX));
    }
    for register in [N, Z, C, V] {
        contract.registers.insert(register, WordInit::Range { width: Width::B1, lo: 0, hi: 1 });
    }
    fixed(contract, PC, entry);
    contract.registers.insert(T, WordInit::Fixed(Bits::from_u64(Width::B1, 1)));
    contract.regions.push(Region { base: BUFFER, bytes: vec![Byte::ANY; MAX_LENGTH], kind: RegionKind::ReadOnly });
    private_stack(contract, &[RegId(4)]);
    contract.spec_args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    contract.outputs.push((Output::Register(RegId(0)), Output::Return(0)));
}

fn search(contract: &mut Contract, aligned: bool) {
    fixed(contract, RegId(0), MAP);
    let table = if aligned {
        range(contract, X, u64::from(u16::MAX));
        range(contract, Y, u64::from(u16::MAX));
        range(contract, ELEVATION, u64::from(u8::MAX));
        let mut bytes = vec![Byte::fixed(0); 3 * ROW_SIZE];
        for row in bytes.as_chunks_mut::<ROW_SIZE>().0 {
            row[..5].fill(Byte::ANY);
        }
        contract.regions.push(Region { base: TABLE, bytes, kind: RegionKind::ReadOnly });
        TABLE
    } else {
        fixed(contract, X, 0x1234);
        fixed(contract, Y, 0x5678);
        fixed(contract, ELEVATION, 7);
        // ARM7TDMI LDRH at TABLE+1 reads the aligned-down halfword 0x349a,
        // then rotates it by 8 in bv32. The sequential spec reads 0x1234.
        let mut bytes = vec![Byte::fixed(0); 1 + ROW_SIZE];
        bytes[..5].copy_from_slice(&[0x9a, 0x34, 0x12, 0x78, 0x56].map(Byte::fixed));
        contract.regions.push(Region { base: TABLE, bytes, kind: RegionKind::ReadOnly });
        TABLE + 1
    };
    let mut events = [Byte::fixed(0); 20];
    events[3] = if aligned { Byte { value: 0, free: 3 } } else { Byte::fixed(1) };
    events[16..20].copy_from_slice(&(table as u32).to_le_bytes().map(Byte::fixed));
    let mut map = [Byte::fixed(0); 8];
    map[4..8].copy_from_slice(&(EVENTS as u32).to_le_bytes().map(Byte::fixed));
    contract.regions.extend([
        Region { base: MAP, bytes: map.to_vec(), kind: RegionKind::ReadOnly },
        Region { base: EVENTS, bytes: events.to_vec(), kind: RegionKind::ReadOnly },
    ]);
    private_stack(contract, &[RegId(4), RegId(5), RegId(6), RegId(7)]);
    contract.spec_args = vec![
        Source::Memory(memory(EVENTS + 16, Width::B32)), Source::Memory(memory(EVENTS + 3, Width::B8)),
        Source::Register(X), Source::Register(Y), Source::Register(ELEVATION),
    ];
    contract.outputs.push((Output::Register(RegId(0)), Output::Return(0)));
}

#[cfg(test)]
#[path = "demo_tests.rs"]
mod tests;
