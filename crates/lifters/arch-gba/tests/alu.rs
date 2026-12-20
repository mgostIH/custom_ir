mod common;

use arch_common::registers::gba::{ARM, C, N, T, THUMB, V, Z};
use common::{run, state};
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

fn set_flags(ram: &mut Ram, nzcv: u8) {
    for (shift, flag) in [V, C, Z, N].into_iter().enumerate() {
        ram.regs.insert(
            flag,
            Bits::from_u64(Width::B1, ((nzcv >> shift) & 1).into()),
        );
    }
}

fn flags(ram: &Ram) -> u8 {
    [V, C, Z, N]
        .into_iter()
        .enumerate()
        .fold(0, |nzcv, (shift, flag)| {
            nzcv | ((ram.regs[&flag].low_u64() as u8) << shift)
        })
}

fn replay(code: &[u8], ctx: ContextId, pc: u32, next: u32, ram: &mut Ram) {
    assert_eq!(
        run(code, ctx, pc, ram).expect("execute ALU instruction"),
        Exit::IndirectJump(Address {
            context: ctx,
            pc: next.into()
        }),
        "opcode {code:02x?}",
    );
    assert_eq!(
        ram.regs[&RegId(15)],
        Bits::from_u64(Width::B32, next.into())
    );
    assert_eq!(ram.regs[&T].low_u64(), u64::from(ctx == THUMB));
}

fn check(code: &[u8], ctx: ContextId, regs: [u32; 3], input: u8, result: Option<u32>, output: u8) {
    let mut ram = state();
    for (reg, value) in regs.into_iter().enumerate() {
        put(&mut ram, reg as u16, value);
    }
    set_flags(&mut ram, input);
    replay(code, ctx, PC, PC + code.len() as u32, &mut ram);
    let want = [result.unwrap_or(regs[0]), regs[1], regs[2]];
    for (reg, value) in want.into_iter().enumerate() {
        assert_eq!(
            ram.regs[&RegId(reg as u16)],
            Bits::from_u64(Width::B32, value.into()),
            "r{reg}, opcode {code:02x?}"
        );
    }
    assert_eq!(flags(&ram), output, "NZCV, opcode {code:02x?}");
}

fn arm_dp(op: u32, s: bool, rn: u32, rd: u32, op2: u32) -> [u8; 4] {
    (0xe000_0000 | (op << 21) | (u32::from(s) << 20) | (rn << 16) | (rd << 12) | op2).to_le_bytes()
}

#[test]
fn arm_data_processing_families() {
    // Opcode, Rn value, Rm value, input NZCV, result in R0 (if any), output NZCV.
    let cases = [
        (0, 0xf000_00ff, 0x0ff0_0000, 3, Some(0), 7),    // ANDS
        (1, 0x8000_1234, 0x34, 1, Some(0x8000_1200), 9), // EORS
        (2, 0x8000_0000, 1, 0, Some(0x7fff_ffff), 3),    // SUBS
        (3, 0x8000_0000, 1, 0, Some(0x8000_0001), 9),    // RSBS
        (4, 0x7fff_ffff, 1, 2, Some(0x8000_0000), 9),    // ADDS
        (5, 0xffff_ffff, 0, 2, Some(0), 6),              // ADCS
        (6, 0, 0, 1, Some(0xffff_ffff), 8),              // SBCS (incoming borrow)
        (6, 0x8000_0000, 0xffff_ffff, 0, Some(0x8000_0000), 8), // SBCS boundary
        (7, 2, 7, 0, Some(4), 2),                        // RSCS
        (8, 0x8000_0001, 0x8000_0000, 3, None, 11),      // TST
        (9, 7, 7, 1, None, 5),                           // TEQ
        (10, 0, 1, 3, None, 8),                          // CMP
        (11, 0xffff_ffff, 1, 1, None, 6),                // CMN
        (12, 0x0100_0000, 0x8000_0000, 3, Some(0x8100_0000), 11), // ORRS
        (13, 0, 0x0800_0000, 15, Some(0x0800_0000), 3),  // MOVS
        (14, 0x8000_0003, 0x8000_0001, 3, Some(2), 3),   // BICS
        (15, 0, 0xffff_ffff, 1, Some(0), 5),             // MVNS
    ];
    for (op, left, right, input, result, output) in cases {
        let rn = if matches!(op, 13 | 15) { 0 } else { 1 };
        check(
            &arm_dp(op, true, rn, 0, 2),
            ARM,
            [0xabad_1dea, left, right],
            input,
            result,
            output,
        );
    }
}

#[test]
fn arm_arithmetic_without_flag_writes() {
    for (op, input, result) in [(4, 11, 9), (5, 11, 10), (6, 9, 4), (7, 9, 0xffff_fffa)] {
        check(
            &arm_dp(op, false, 1, 0, 2),
            ARM,
            [0, 7, 2],
            input,
            Some(result),
            input,
        );
    }
}

#[test]
fn arm_shifter_carry_and_pc_read_phases() {
    // Register or rotated-immediate Operand2, R1, R2, input NZCV, result, output NZCV.
    let moves = [
        (0x000_0062, 0, 2, 3, 0x8000_0001, 9), // RRX with carry in and out
        (0x000_0271, 1, 33, 1, 0x8000_0000, 11), // ROR by >32 uses count modulo 32
        (0x000_0022, 0, 0x8000_0000, 1, 0, 7), // LSR #32
        (0x000_0042, 0, 0x8000_0000, 1, 0xffff_ffff, 11), // ASR #32
        (0x000_00e2, 0, 1, 1, 0x8000_0000, 11), // ROR #1
        (0x000_0211, 3, 0x120, 1, 0, 7),       // LSL by low byte = 32
        (0x000_0211, 3, 33, 3, 0, 5),          // LSL by >32 clears carry
        (0x000_0211, 3, 0x100, 3, 3, 3),       // LSL by low byte = 0 preserves carry
        (0x000_0271, 0x8000_0001, 32, 0, 0x8000_0001, 10), // ROR by 32 supplies bit 31
        (0x200_0102, 0, 0, 1, 0x8000_0000, 11), // Rotated immediate sets carry
        (0x200_0002, 0, 0, 3, 2, 3),           // Unrotated immediate preserves carry
        (0x200_0100, 0, 0, 3, 0, 5),           // Rotated zero still writes carry
        (0x000_000f, 0, 0, 3, PC + 8, 3),      // Pipeline PC with immediate shift
        (0x000_021f, 0, 0, 3, PC + 12, 3),     // Pipeline PC with register shift
    ];
    for (op2, r1, r2, input, result, output) in moves {
        check(
            &arm_dp(13, true, 0, 0, op2),
            ARM,
            [0, r1, r2],
            input,
            Some(result),
            output,
        );
    }
    check(
        &arm_dp(13, false, 0, 0, 0x62),
        ARM,
        [0, 0, 3],
        7,
        Some(0x8000_0001),
        7,
    );
    check(&arm_dp(0, true, 1, 0, 0xa2), ARM, [0, 0, 1], 1, Some(0), 7); // ANDS uses shift carry
    check(&arm_dp(4, true, 1, 0, 0xa2), ARM, [0, 0, 1], 1, Some(0), 4); // ADDS uses arithmetic carry
    check(
        &arm_dp(5, true, 1, 0, 0x62),
        ARM,
        [0, 0x7fff_ffff, 0],
        2,
        Some(0),
        6,
    ); // ADCS RRX consumes old C twice
    check(
        &arm_dp(4, false, 15, 0, 0x81),
        ARM,
        [0, 1, 0],
        3,
        Some(PC + 10),
        3,
    );
    check(
        &arm_dp(4, false, 15, 0, 0x21f),
        ARM,
        [0, 0, 1],
        3,
        Some((PC + 12) * 3),
        3,
    );
    check(
        &arm_dp(4, false, 15, 0, 0x0200_000c),
        ARM,
        [0; 3],
        3,
        Some(PC + 20),
        3,
    ); // ADR forward
    check(
        &arm_dp(2, false, 15, 0, 0x0200_000c),
        ARM,
        [0; 3],
        3,
        Some(PC - 4),
        3,
    ); // ADR backward
}

#[test]
fn thumb_register_alu_families() {
    // Thumb format 4, with Rd=R0 and Rs=R1.
    let cases = [
        (0, 0xf0, 0xf, 3, Some(0), 7),                   // ANDS
        (1, 0x8000_00ff, 0xff, 1, Some(0x8000_0000), 9), // EORS
        (2, 3, 32, 1, Some(0), 7),                       // LSLS
        (3, 0x8000_0000, 32, 0, Some(0), 6),             // LSRS
        (4, 0x8000_0000, 35, 1, Some(0xffff_ffff), 11),  // ASRS
        (5, 0xffff_ffff, 0, 2, Some(0), 6),              // ADCS
        (6, 0, 0, 1, Some(0xffff_ffff), 8),              // SBCS
        (7, 0x8000_0001, 32, 0, Some(0x8000_0001), 10),  // RORS
        (8, 3, 4, 3, None, 7),                           // TST
        (9, 3, 0x8000_0000, 2, Some(0x8000_0000), 9),    // NEGS
        (10, 5, 5, 1, None, 6),                          // CMP
        (11, 0x7fff_ffff, 1, 2, None, 9),                // CMN
        (12, 3, 4, 1, Some(7), 1),                       // ORRS
        (14, 7, 3, 2, Some(4), 2),                       // BICS
        (15, 1, 0, 3, Some(0xffff_ffff), 11),            // MVNS
    ];
    for (op, left, right, input, result, output) in cases {
        let code = (0x4008u16 | (op << 6)).to_le_bytes();
        check(&code, THUMB, [left, right, 0], input, result, output);
    }
}

#[test]
fn thumb_immediates_and_move_aliases() {
    let cases = [
        (0x0008, [99, 0, 0], 3, Some(0), 7), // MOVS R0,R1 via LSL #0
        (0x1c08, [99, 0, 0], 3, Some(0), 4), // MOVS R0,R1 via ADDS #0
        (0x0048, [99, 0x8000_0000, 0], 1, Some(0), 7), // LSLS R0,R1,#1
        (0x0808, [99, 0x8000_0000, 0], 1, Some(0), 7), // LSRS R0,R1,#32
        (0x1008, [99, 0x8000_0000, 0], 1, Some(0xffff_ffff), 11), // ASRS R0,R1,#32
        (0x1888, [99, 3, 2], 3, Some(5), 0), // ADDS R0,R1,R2
        (0x1a88, [99, 3, 2], 3, Some(1), 2), // SUBS R0,R1,R2
        (0x1dc8, [99, 3, 0], 3, Some(10), 0), // ADDS R0,R1,#7
        (0x1fc8, [99, 3, 0], 3, Some(0xffff_fffc), 8), // SUBS R0,R1,#7
        (0x20ff, [99, 0, 0], 15, Some(255), 3), // MOVS R0,#255
        (0x2801, [1, 0, 0], 9, None, 6),     // CMP R0,#1
        (0x3001, [0x7fff_ffff, 0, 0], 2, Some(0x8000_0000), 9), // ADDS R0,#1
        (0x3801, [0x8000_0000, 0, 0], 0, Some(0x7fff_ffff), 3), // SUBS R0,#1
    ];
    for (opcode, regs, input, result, output) in cases {
        check(
            &u16::to_le_bytes(opcode),
            THUMB,
            regs,
            input,
            result,
            output,
        );
    }
}

#[test]
fn thumb_high_registers_and_address_arithmetic() {
    let pc = PC + 2;
    let cases = [
        (0xa001, 0, PC + 8),       // ADR R0,PC,#4: align PC+4 before adding
        (0x4678, 0, PC + 6),       // MOV R0,PC: no word alignment
        (0x4478, 0, PC + 13),      // ADD R0,PC: no word alignment
        (0x4688, 8, 11),           // MOV R8,R1
        (0x4640, 0, PC + 6),       // MOV R0,R8
        (0xa801, 0, 0x0200_0084),  // ADD R0,SP,#4
        (0xb001, 13, 0x0200_0084), // ADD SP,#4
        (0xb081, 13, 0x0200_007c), // SUB SP,#4
        (0x4468, 0, 0x0200_0087),  // ADD R0,SP (decoder's SP source alias)
        (0x44fd, 13, 0x0a00_0086), // ADD SP,PC (decoder's SP destination alias)
    ];
    for (opcode, reg, result) in cases {
        let mut ram = state();
        put(&mut ram, 0, 7);
        put(&mut ram, 1, 11);
        put(&mut ram, 8, PC + 6);
        put(&mut ram, 13, 0x0200_0080);
        set_flags(&mut ram, 15);
        replay(&u16::to_le_bytes(opcode), THUMB, pc, pc + 2, &mut ram);
        assert_eq!(
            ram.regs[&RegId(reg)].low_u64(),
            u64::from(result),
            "opcode {opcode:04x}"
        );
        assert_eq!(flags(&ram), 15, "opcode {opcode:04x}");
    }
    let mut ram = state();
    put(&mut ram, 8, PC + 6);
    replay(&0x45f8u16.to_le_bytes(), THUMB, pc, pc + 2, &mut ram); // CMP R8,PC
    assert_eq!(flags(&ram), 6);
}

#[test]
fn alu_pc_writes_stay_in_mode() {
    let mut ram = state();
    set_flags(&mut ram, 11);
    put(&mut ram, 1, PC + 0x103);
    replay(&arm_dp(13, false, 0, 15, 1), ARM, PC, PC + 0x100, &mut ram); // MOV PC,R1
    put(&mut ram, 14, PC + 0x103);
    replay(
        &0x46f7u16.to_le_bytes(),
        THUMB,
        PC + 2,
        PC + 0x102,
        &mut ram,
    ); // MOV PC,LR
    put(&mut ram, 0, 7);
    replay(&0x4487u16.to_le_bytes(), THUMB, PC + 2, PC + 12, &mut ram); // ADD PC,R0
    assert_eq!(flags(&ram), 11);
}

#[test]
fn unmodeled_alu_forms_trap_without_changes() {
    let mut ram = state();
    put(&mut ram, 0, 9);
    set_flags(&mut ram, 15);
    for code in [arm_dp(13, true, 0, 15, 0), arm_dp(4, true, 0, 0, 0xf10)] {
        assert_eq!(
            run(&code, ARM, PC, &mut ram).expect("execute ARM trap"),
            Exit::Trap(TrapReason::Unimplemented)
        ); // MOVS PC,R0 or ADDS with Rs=PC
        assert_eq!(ram.regs[&RegId(15)].low_u64(), u64::from(PC));
        assert_eq!(ram.regs[&RegId(0)].low_u64(), 9);
        assert_eq!(flags(&ram), 15);
    }
    for opcode in [0x4408u16, 0x4508, 0x4608] {
        let pc = PC + 2;
        assert_eq!(
            run(&opcode.to_le_bytes(), THUMB, pc, &mut ram).expect("execute Thumb trap"),
            Exit::Trap(TrapReason::Unimplemented)
        );
        assert_eq!(ram.regs[&RegId(15)].low_u64(), u64::from(pc));
        assert_eq!(ram.regs[&RegId(0)].low_u64(), 9);
        assert_eq!(flags(&ram), 15);
    }
}
