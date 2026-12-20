mod common;

use arch_common::registers::gba::{ARM, C, N, T, THUMB, V, Z};
use ir_core::{
    ast::{Bits, ContextId, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_eval::{Exit, memory::Ram};

const PC: u32 = 0x0800_0000;

fn put(ram: &mut Ram, reg: u16, value: u32) {
    ram.regs
        .insert(RegId(reg), Bits::from_u64(Width::B32, value.into()));
}

fn get(ram: &Ram, reg: RegId) -> u64 {
    ram.regs[&reg].low_u64()
}

fn set_flags(ram: &mut Ram, nzcv: u8) {
    for (i, flag) in [V, C, Z, N].into_iter().enumerate() {
        ram.regs
            .insert(flag, Bits::from_u64(Width::B1, ((nzcv >> i) & 1).into()));
    }
}

fn flags(ram: &Ram) -> u8 {
    (get(ram, N) << 3 | get(ram, Z) << 2 | get(ram, C) << 1 | get(ram, V)) as u8
}

fn next(ram: &mut Ram, code: &[u8], context: ContextId) {
    let target = u64::from(PC) + code.len() as u64;
    assert_eq!(
        common::run(code, context, PC, ram).expect("execute multiply"),
        Exit::IndirectJump(Address {
            context,
            pc: target
        })
    );
    assert_eq!(get(ram, RegId(15)), target);
    assert_eq!(get(ram, T), u64::from(context == THUMB));
}

fn state(regs: [u32; 4], initial_flags: u8) -> Ram {
    let mut ram = common::state();
    for (reg, value) in (0..4).zip(regs) {
        put(&mut ram, reg, value);
    }
    set_flags(&mut ram, initial_flags);
    ram
}

#[test]
fn arm_short_multiply_without_s_preserves_flags_and_allows_aliases() {
    let mut ram = state([7, u32::MAX, 4, 8], 0b1111);
    next(&mut ram, &0xe002_0291u32.to_le_bytes(), ARM); // mul r2, r1, r2
    assert_eq!(get(&ram, RegId(2)), 0xffff_fffc);
    assert_eq!(flags(&ram), 0b1111);

    next(&mut ram, &0xe020_0291u32.to_le_bytes(), ARM); // mla r0, r1, r2, r0
    assert_eq!(get(&ram, RegId(0)), 11);
    assert_eq!(flags(&ram), 0b1111);
}

#[test]
fn arm_short_carry_for_all_cycle_counts() {
    // The zero-multiplicand cases are in zaydlang's hardware carry regression:
    // https://github.com/zaydlang/multiplication-algorithm/blob/29cef09501154a8d6ed63c52cde9c3e8be1b5034/main.c#L37-L79
    let cases = [
        (0, 0xffff_ffa5, 0, 0b0111), // one cycle, sign termination, C set on zero
        (0, 0xffff_ffff, 0, 0b0101), // one cycle, sign termination, C clear
        (0x1234_5678, 0x0000_00a5, 0xbbbb_bb58, 0b1011), // one cycle, zero termination
        (0x7fff_ffff, 0x0000_55a5, 0x7fff_aa5b, 0b0011), // two cycles
        (0x1234_5678, 0x0055_a555, 0x7cf4_0dd8, 0b0011), // three cycles
        (0x1234_5678, 0x8000_0000, 0, 0b0111), // four cycles
        (0x1234_5678, 0x7fff_ffff, 0xedcb_a988, 0b1001), // four cycles
    ];
    for (x, y, result, nzcv) in cases {
        let mut ram = state([0xbaad_f00d, x, y, 0], nzcv ^ 0b1110);
        next(&mut ram, &0xe010_0291u32.to_le_bytes(), ARM); // muls r0, r1, r2
        assert_eq!(get(&ram, RegId(0)), result, "{x:08x} * {y:08x}");
        assert_eq!(flags(&ram), nzcv, "{x:08x} * {y:08x}");
    }
}

#[test]
fn arm_short_accumulator_changes_carry_and_nz() {
    let mut ram = state([0, u32::MAX, 0xff, 0x4000_0000], 0b1101);
    next(&mut ram, &0xe030_3291u32.to_le_bytes(), ARM); // mlas r0, r1, r2, r3
    assert_eq!(get(&ram, RegId(0)), 0x3fff_ff01);
    assert_eq!(flags(&ram), 0b0011);

    let mut ram = state([0, 4, 0xffff_fff8, 32], 0b1010);
    next(&mut ram, &0xe030_3291u32.to_le_bytes(), ARM);
    assert_eq!(get(&ram, RegId(0)), 0);
    assert_eq!(flags(&ram), 0b0100);
}

#[test]
fn arm_long_hardware_carry_and_full_width_nz() {
    // Selected GBA hardware vectors from the mGBA suite's Multiply Long test:
    // https://github.com/mgba-emu/suite/blob/a3ae1069302dc92ca062536dbb1138e587e287c2/src/multiply-long.c#L33-L168
    // The CPSR high nibble is used here with V initially set to also check preservation.
    let cases = [
        (0xe0d3_0291u32, 0, 0x8000_0000, 0, 0b0110), // SMULLS: C despite zero result
        (0xe093_0291, 0, 0x8000_0000, 0, 0b0100),    // UMULLS: same inputs, no carry
        (0xe0d3_0291, u32::MAX, u32::MAX, 1, 0b0000), // SMULLS: sign termination
        (
            0xe093_0291,
            u32::MAX,
            u32::MAX,
            0xffff_fffe_0000_0001,
            0b1010,
        ), // UMULLS: four cycles
        (
            0xe093_0291,
            0x8000_0000,
            0x8000_0000,
            0x4000_0000_0000_0000,
            0b0010,
        ), // nonzero high word
        (0xe0d3_0291, 0x8000_0001, 1, 0xffff_ffff_8000_0001, 0b1000), // SMULLS: zero termination
    ];
    for (opcode, x, y, result, nzcv) in cases {
        let mut ram = state([1, x, y, 2], nzcv ^ 0b1111);
        next(&mut ram, &opcode.to_le_bytes(), ARM);
        let got = get(&ram, RegId(3)) << 32 | get(&ram, RegId(0));
        assert_eq!(got, result, "{opcode:08x}: {x:08x} * {y:08x}");
        assert_eq!(flags(&ram), nzcv | 1, "{opcode:08x}: {x:08x} * {y:08x}");
    }
}

#[test]
fn arm_long_accumulation_wraps_and_feeds_carry() {
    let cases = [
        // SMLALS cancels to zero, using an early-terminating negative multiplier.
        (0xe0f3_0291u32, [32, 4, 0xffff_fff8, 0], 0, 0b0100),
        // UMLALS reaches the 64-bit wrap boundary; the carry lane includes the high accumulator word.
        (
            0xe0b3_0291,
            [0xffff_fffe, u32::MAX, u32::MAX, 1],
            u64::MAX,
            0b1010,
        ),
        (0xe0b3_0291, [u32::MAX, u32::MAX, u32::MAX, 1], 0, 0b0110),
        (
            0xe0b3_0291,
            [0, u32::MAX, u32::MAX, 0x4000_0000],
            0x3fff_fffe_0000_0001,
            0b0000,
        ),
        (
            0xe0f3_0291,
            [0, 0, 0x8000_0000, 0x4000_0000],
            0x4000_0000_0000_0000,
            0b0000,
        ),
        // UMLAL uses old RdLo even when RdLo is also the multiplier, and does not update flags.
        (
            0xe0a3_0091,
            [2, u32::MAX, 0, 1],
            0x0000_0003_0000_0000,
            0b1110,
        ),
    ];
    for (opcode, regs, result, nzcv) in cases {
        let mut ram = state(
            regs,
            if opcode & (1 << 20) != 0 {
                nzcv ^ 0b1110
            } else {
                nzcv
            },
        );
        next(&mut ram, &opcode.to_le_bytes(), ARM);
        assert_eq!(
            get(&ram, RegId(3)) << 32 | get(&ram, RegId(0)),
            result,
            "{opcode:08x}"
        );
        assert_eq!(flags(&ram), nzcv, "{opcode:08x}");
    }
}

#[test]
fn thumb_carry_uses_old_destination_as_the_multiplier() {
    let mut ram = state([0x8000_0000, 0x1234_5678, 0, 0], 0b1001);
    next(&mut ram, &0x4348u16.to_le_bytes(), THUMB); // muls r0, r1
    assert_eq!(get(&ram, RegId(0)), 0);
    assert_eq!(flags(&ram), 0b0111);

    let mut ram = state([0x1234_5678, 0x8000_0000, 0, 0], 0b1010);
    next(&mut ram, &0x4348u16.to_le_bytes(), THUMB);
    assert_eq!(get(&ram, RegId(0)), 0);
    assert_eq!(flags(&ram), 0b0100);

    let mut ram = state([3, 0, 0, 0], 0b1111);
    next(&mut ram, &0x4340u16.to_le_bytes(), THUMB); // muls r0, r0 is valid
    assert_eq!(get(&ram, RegId(0)), 9);
    assert_eq!(flags(&ram), 0b0001);
}

#[test]
fn arm_multiply_traps_unpredictable_registers_and_reserved_bits() {
    for opcode in [
        0xe010_0290u32, // Rd = Rm
        0xe010_1291,    // unused accumulator field nonzero in MULS
        0xe01f_0291,    // Rd = PC
        0xe010_029f,    // Rm = PC
        0xe010_0f91,    // Rs = PC
        0xe030_f291,    // MLA accumulator = PC
        0xe090_0291,    // RdLo = RdHi
        0xe093_0290,    // RdLo = Rm
        0xe091_0291,    // RdHi = Rm
        0xe09f_0291,    // RdHi = PC
    ] {
        let mut ram = state([1, 2, 3, 4], 0b1011);
        assert_eq!(
            common::run(&opcode.to_le_bytes(), ARM, PC, &mut ram).expect("execute trapping form"),
            Exit::Trap(TrapReason::Unimplemented),
            "{opcode:08x}"
        );
        assert_eq!(flags(&ram), 0b1011);
        assert_eq!(get(&ram, RegId(15)), u64::from(PC));
        for reg in 0..4 {
            assert_eq!(get(&ram, RegId(reg)), u64::from(reg + 1));
        }
    }

    let mut ram = state([1, 2, 3, 4], 0b1011);
    next(&mut ram, &0x0010_0290u32.to_le_bytes(), ARM); // invalid MULSEQ, but Z is clear
    assert_eq!(get(&ram, RegId(0)), 1);
    assert_eq!(flags(&ram), 0b1011);
}
