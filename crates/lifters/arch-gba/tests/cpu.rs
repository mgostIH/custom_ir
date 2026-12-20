use arch_common::registers::gba::{C, T};
use arch_gba::{bus::{Region, region},
    cpu::RegisterFile,};
use ir_core::ast::{Bits, RegId, Width};
#[test]
fn mode_switches_preserve_inactive_banks_and_status_bits() -> Result<(), String> {
    let mut cpu = RegisterFile::new(0x8000_00d0)?;
    for (mode, bank) in [
        (0x10, 0),
        (0x11, 1),
        (0x12, 2),
        (0x13, 3),
        (0x17, 4),
        (0x1b, 5),
    ] {
        cpu.set_cpsr(0x8000_00c0 | mode)?;
        for (reg, value) in [
            (0, 7),
            (8, if bank == 1 { 100 } else { 200 }),
            (13, 1000 + bank),
            (14, 2000 + bank),
            (15, 0x8000_0000),
        ] {
            cpu.write(RegId(reg), &Bits::from_u64(Width::B32, value))?;
        }
    }
    for (mode, bank) in [
        (0x1f, 0),
        (0x10, 0),
        (0x11, 1),
        (0x12, 2),
        (0x13, 3),
        (0x17, 4),
        (0x1b, 5),
    ] {
        cpu.set_cpsr(0x8000_00c0 | mode)?;
        assert_eq!(
            cpu.read(RegId(8))?.low_u64(),
            if bank == 1 { 100 } else { 200 }
        );
        assert_eq!(cpu.read(RegId(13))?.low_u64(), 1000 + bank);
        assert_eq!(cpu.read(RegId(14))?.low_u64(), 2000 + bank);
        assert_eq!(cpu.read(RegId(15))?.low_u64(), 0x8000_0000);
        for reg in [C, T] {
            cpu.write(reg, &Bits::from_u64(Width::B1, 1))?;
        }
        assert_eq!(cpu.cpsr(), 0xa000_00e0 | mode);
        assert!(cpu.set_cpsr(0).is_err());
        assert_eq!(cpu.cpsr(), 0xa000_00e0 | mode);
    }
    Ok(())
}
#[test]
fn bus_windows_do_not_alias_bios_or_io_to_ram() {
    for (address, expect) in [
        (0x3fff, Region::Bios),
        (0x4000, Region::Unmapped),
        (0x0200_0000, Region::ExternalRam),
        (0x03ff_ffff, Region::InternalRam),
        (0x0400_0120, Region::Io),
        (0x0500_0000, Region::Palette),
        (0x0601_0000, Region::Vram),
        (0x0700_0000, Region::Oam),
        (0x09ff_ffff, Region::GamePak(0)),
        (0x0aff_ffff, Region::GamePak(1)),
        (0x0d00_0000, Region::GamePak(2)),
        (0x0e00_0000, Region::GamePakSave),
        (0xffff_ffff, Region::Unmapped),
    ] {
        assert_eq!(region(address), expect);
    }
}
