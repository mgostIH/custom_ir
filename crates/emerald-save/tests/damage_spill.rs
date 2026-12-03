use std::{collections::{BTreeMap, BTreeSet}, path::PathBuf};

use arch_gba::{AAPCS, Gba, THUMB};
use emerald_save::cartridge::{ExecutableRom, ROM, ROM_END, parse_elf, read_images, rom_bytes};
use ir_analysis::mem2reg::promote;
use ir_core::{ast::{Bits, Endian, Function, Op, RegId, Width}, provenance::{Address, Provenance, Site}};
use ir_cranelift::Native;
use ir_eval::{Event, Exit, MachineEnv, memory::Ram, trace::{Record, Recorder, Request}};
use ir_passes::{ReadOnlyImage, canonicalize_with_sources, cfg::link_with_provenance};

const SP: u64 = 0x0202_5000;
const SPILL: u64 = SP - 72; // 32 bytes pushed, then sub sp,#48, and slot at +8.

fn word(n: u64) -> Bits {
    Bits::from_u64(Width::B32, n)
}

struct Bus<'a> {
    rom: &'a [u8],
    ram: Ram,
}

impl<'a> Bus<'a> {
    fn new(rom: &'a [u8], saved_word: u16, move_id: u32) -> Self {
        let mut ram = Ram { base: 0x0202_4000, bytes: vec![0x5a; 0x2000], regs: BTreeMap::new() };
        let args = (SP - ram.base) as usize;
        ram.bytes[args..args + 4].copy_from_slice(&u32::from(saved_word).to_le_bytes());
        for reg in 0..=15 {
            ram.regs.insert(RegId(reg), word(0));
        }
        for reg in 16..=20 {
            ram.regs.insert(RegId(reg), Bits::from_u64(Width::B1, 0));
        }
        ram.regs.extend([
            (RegId(0), word(0x0202_4100)), (RegId(1), word(0x0202_4200)),
            (RegId(2), word(u64::from(move_id))), (RegId(13), word(SP)),
        ]);
        Self { rom, ram }
    }
}

impl MachineEnv for Bus<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadMem(addr, access) = event && (ROM..ROM_END).contains(&addr) {
            if !addr.is_multiple_of(u64::from(access.align)) {
                return Err(format!("ROM read misaligned at {addr:#x}"));
            }
            let bytes = rom_bytes(self.rom, addr, usize::from(access.width.bits() / 8))?;
            return Ok(Some(match access.endian {
                Endian::Little => Bits::from_le_bytes(access.width, bytes),
                Endian::Big => Bits::from_be_bytes(access.width, bytes),
            }));
        }
        self.ram.event(event)
    }
}

fn memory_sources(f: &Function, source: &Provenance) -> BTreeSet<Address> {
    source.iter().filter_map(|(&site, bundle)| {
        let Site::Inst(block, index) = site else { return None };
        if matches!(f.blocks[block.0 as usize].insts[index].op, Op::ReadMem(_) | Op::WriteMem(_)) {
            Some(bundle.last().expect("actual ROM source").address)
        } else {
            None
        }
    }).collect()
}

#[test]
#[ignore = "requires the matched pokeemerald ELF and ROM"]
fn calculate_base_damage_spill_slice_native_differential() -> Result<(), String> {
    let configured = std::env::var_os("POKEEMERALD_DIR").map(PathBuf::from);
    let default = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../Github/pokeemerald"));
    let dir = configured.as_ref().unwrap_or(&default);
    let Some(images) = read_images(dir)? else {
        let missing = format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display());
        if configured.is_some() { return Err(missing); }
        eprintln!("SKIP: {missing}");
        return Ok(());
    };
    let elf = parse_elf(&images.elf)?;
    let cartridge = ExecutableRom::new(&elf, &images.rom)?;
    let entry = cartridge.select(&["CalculateBaseDamage".into()], &[], Some(THUMB))?.roots[0];
    let addr = |offset| Address { pc: entry.pc + offset, ..entry };
    // Extract the real prologue and the first branch's spill-consuming arm, through
    // its halfword store to the dynamic base-power global. Both outgoing targets end
    // the slice; no continuation may inspect the omitted private local bytes.
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < 0x4e {
        let address = addr(offset);
        let unit = cartridge.decode(address, &Gba)?.ok_or_else(|| format!("slice address {address:?} is not executable"))?;
        offset += unit.len as u64;
        units.insert(address, unit);
    }
    assert_eq!(offset, 0x4e, "cut must end on a real Thumb boundary");
    let (mut original, source) = link_with_provenance(entry, &units)?;
    let source = canonicalize_with_sources(&mut original, &source, &ReadOnlyImage::new(&[])?)?.provenance;
    let mut promoted = original.clone();
    let remapped = promote(&mut promoted, &source, &AAPCS)?;
    let before = memory_sources(&original, &source);
    let after = memory_sources(&promoted, &remapped);
    assert_eq!(before.difference(&after).copied().collect::<Vec<_>>(), [addr(0x10), addr(0x3e)]);
    assert!(after.is_subset(&before));
    assert!(after.contains(&addr(0x4a)), "the nonprivate halfword store must survive");

    let original = Native::compile(&original)?;
    let promoted = Native::compile(&promoted)?;
    for (incoming, move_id, expected_exit, removed) in [(0, 1, 0x5c, 2), (0, 31, 0x5c, 2), (0x1234, 72, 0x58, 1)] {
        let run = |program: &Native<'_>| -> Result<_, String> {
            let mut bus = Bus::new(&images.rom, incoming, move_id);
            let mut public = Vec::new();
            let mut spill_events = 0;
            let mut trace = Recorder::new(&mut bus, |event, reply| {
                if matches!(event, Event::ReadMem(SPILL, _) | Event::WriteMem(SPILL, _, _)) {
                    spill_events += 1;
                } else {
                    public.push(Record::capture(event, reply));
                }
                Ok(())
            });
            let exit = program.start(&[])?.run(&mut trace, 128)?;
            Ok((exit, bus.ram, public, spill_events))
        };
        let (expected, base, expected_trace, spill_events) = run(&original)?;
        let (actual, result, trace, promoted_spill_events) = run(&promoted)?;
        assert_eq!(expected, Exit::IndirectJump(addr(expected_exit)));
        assert_eq!(actual, expected);
        assert_eq!(trace, expected_trace);
        assert_eq!(spill_events, removed);
        assert_eq!(promoted_spill_events, 0);
        assert_eq!(result.regs, base.regs);
        let spill_offset = (SPILL - base.base) as usize;
        assert_eq!(result.bytes[..spill_offset], base.bytes[..spill_offset]);
        assert_eq!(result.bytes[spill_offset + 4..], base.bytes[spill_offset + 4..]);
        assert_eq!(
            trace.iter().any(|r| matches!(r.request, Request::WriteMem(0x0202_44e0, _, _))),
            incoming == 0,
        );
    }
    Ok(())
}
