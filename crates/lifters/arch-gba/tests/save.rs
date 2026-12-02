mod common;
use arch_gba::ARM;
use ir_core::ast::{Bits, RegId, Width};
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
