mod common;
use arch_common::registers::gba::ARM;
use arch_gba::bus::GbaBus;
use ir_core::ast::{Access, Bits, Endian, RegId, Width};
use ir_eval::{Event, MachineEnv};
// Measured single-transfer values: https://github.com/mgba-emu/suite/blob/master/src/memory.c (SRAM load).
#[test]
fn unaligned_save_word_and_halfword_access_the_original_byte_lane() -> Result<(), String> {
    let mut ram = common::state();
    for base in [0x0e000000, 0x0f000000] {
        ram.base = base;
        for (opcode, lane, expected) in [
            (0xe5910000u32, 1, 0x61616161),
            (0xe5910000, 2, 0x6d6d6d6d),
            (0xe1d100b0, 1, 0x61000061),
            (0xe1d100f0, 1, 0x61),
            (0xe1d100f0, 0, 0x4747),
            (0xe8910001, 3, 0x65656565),
        ] {
            ram.bytes[..4].copy_from_slice(b"Game");
            ram.regs
                .insert(RegId(1), Bits::from_u64(Width::B32, base + lane));
            common::run(&opcode.to_le_bytes(), ARM, 0x0800_0000, &mut ram)?;
            assert_eq!(ram.regs[&RegId(0)].low_u64(), expected);
        }
        ram.bytes[..2].copy_from_slice(&[0x80, 0x81]);
        for (lane, expected) in [(0, 0xffff_8080), (1, 0xffff_ff81)] {
            ram.regs
                .insert(RegId(1), Bits::from_u64(Width::B32, base + lane));
            common::run(&0xe1d1_00f0u32.to_le_bytes(), ARM, 0x0800_0000, &mut ram)?;
            assert_eq!(ram.regs[&RegId(0)].low_u64(), expected);
        }
        for (opcode, lane, byte) in [
            (0xe5810000u32, 1, 0x22),
            (0xe5810000, 3, 0x44),
            (0xe1c100b0, 3, 0x22),
            (0xe8810001, 2, 0x33),
        ] {
            ram.bytes[..4].fill(0xff);
            ram.regs
                .insert(RegId(0), Bits::from_u64(Width::B32, 0x44332211));
            ram.regs
                .insert(RegId(1), Bits::from_u64(Width::B32, base + lane));
            common::run(&opcode.to_le_bytes(), ARM, 0x0800_0000, &mut ram)?;
            let mut expected = [0xff; 4];
            expected[lane as usize] = byte;
            assert_eq!(ram.bytes[..4], expected);
        }
    }
    Ok(())
}

/// Every transaction that reaches the physical host, in order: any entry is a side effect.
#[derive(Default)]
struct Transactions(Vec<(u64, Access, Option<u64>)>);

impl MachineEnv for Transactions {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(address, access) => {
                self.0.push((address, access, None));
                Ok(Some(Bits::from_u64(access.width, 0x5a)))
            }
            Event::WriteMem(address, access, value) => {
                self.0.push((address, access, Some(value.low_u64())));
                Ok(None)
            }
            other @ (Event::ReadReg(..) | Event::WriteReg(..) | Event::ReadInput(..) | Event::Trap(_)
            | Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..)) => Err(format!("unexpected {other:?}")),
        }
    }
}

#[test]
fn misaligned_checked_access_fails_before_any_save_transaction_or_rounding() -> Result<(), String> {
    let byte = Access { width: Width::B8, endian: Endian::Little, align: 1 };
    let value = Bits::from_u64(Width::B32, 0x4433_2211);
    // SRAM/Flash and its mirror, the EEPROM window of the Game Pak bus, and ROM.
    for base in [0x0e00_0000u64, 0x0f00_0000, 0x0d00_0000, 0x0800_0000] {
        for (width, lanes) in [(Width::B16, &[1][..]), (Width::B32, &[1, 2, 3])] {
            let checked = Access { width, endian: Endian::Little, align: width.bits() / 8 };
            for &lane in lanes {
                let address = base + lane;
                let value = Bits::from_u64(width, value.low_u64());
                for event in [Event::ReadMem(address, checked), Event::WriteMem(address, checked, &value)] {
                    let mut bus = GbaBus { inner: Transactions::default() };
                    let error = bus.event(event).expect_err("a checked access must be naturally aligned");
                    // The diagnostic names the original address: nothing was rounded first.
                    assert_eq!(error, format!("misaligned access at {address:#x}"), "{event:?}");
                    assert!(bus.inner.0.is_empty(), "{event:?} reached the host: {:?}", bus.inner.0);
                }
            }
        }
    }
    // Controls: the lossless view (align=1) and an aligned checked access reach the
    // save chip as one byte transaction at the original address.
    for (address, access) in [
        (0x0e00_0003, Access { width: Width::B32, endian: Endian::Little, align: 1 }),
        (0x0e00_0004, Access { width: Width::B32, endian: Endian::Little, align: 4 }),
    ] {
        let mut bus = GbaBus { inner: Transactions::default() };
        assert_eq!(bus.event(Event::ReadMem(address, access))?, Some(Bits::from_u64(Width::B32, 0x5a5a_5a5a)));
        bus.event(Event::WriteMem(address, access, &value))?;
        let lane = address & 3;
        assert_eq!(bus.inner.0, [(address, byte, None), (address, byte, Some((0x4433_2211 >> (8 * lane)) & 0xff))]);
    }
    Ok(())
}
