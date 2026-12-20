mod common;

use arch_common::registers::mips::{FCSR, FPR0, MIPS, MIPS_FR1};
use common::run_observed_in_context;
use ir_core::{
    ast::{ContextId, RegId, TrapReason},
    provenance::Address,
};
use ir_eval::{Exit, memory::Ram};

const F4: u16 = FPR0.0 + 4;
const F5: u16 = FPR0.0 + 5;
const F6: u16 = FPR0.0 + 6;
const F7: u16 = FPR0.0 + 7;
const F8: u16 = FPR0.0 + 8;
const FPE: TrapReason = TrapReason::Arch(15);
const CONDITION: u64 = 1 << 23;
const FS: u64 = 1 << 24;
const E: u64 = 1 << 17;
const INVALID_CAUSE: u64 = 1 << 16;
const INVALID_ENABLE: u64 = 1 << 11;
const INVALID_FLAG: u64 = 1 << 6;
const SENTINEL: u64 = 0x1234_5678_89ab_cdef;

fn math(fmt: u32, ft: u32, fs: u32, fd: u32, fun: u32) -> u32 {
    (0x11 << 26) | (fmt << 21) | (ft << 16) | (fs << 11) | (fd << 6) | fun
}

fn run(context: ContextId, word: u32, regs: &[(u16, u64)]) -> Result<(Exit, Ram), String> {
    if context == MIPS {
        common::run(&[word], regs, &[])
    } else {
        run_observed_in_context(context, &[word], regs, &[], |_| {})
    }
}

fn next(context: ContextId) -> Exit {
    Exit::IndirectJump(Address {
        context,
        pc: 0x1004,
    })
}

fn reg(ram: &Ram, id: u16) -> u64 {
    ram.regs[&RegId(id)].low_u64()
}

#[test]
fn single_computation_and_move_write_different_parts_of_the_fpr_cell() -> Result<(), String> {
    const A: u64 = 0xa123_4567_3fc0_0000; // 1.5 in the low word.
    const B: u64 = 0xb123_4567_4010_0000; // 2.25 in the low word.
    let status = CONDITION | INVALID_CAUSE | INVALID_FLAG;
    for (context, rs, rt, rd, fs, ft, fd) in
        [(MIPS, 4, 6, 8, F4, F6, F8), (MIPS_FR1, 5, 7, 5, F5, F7, F5)]
    {
        let regs = [(F8, SENTINEL), (fs, A), (ft, B), (FCSR.0, status)];
        let (exit, ram) = run(context, math(16, 0, rt, rd, 6), &regs)?;
        assert_eq!(exit, next(context));
        assert_eq!(reg(&ram, fd), B, "MOV.S copies the whole physical cell");
        assert_eq!(reg(&ram, FCSR.0), status, "MOV.S leaves Cause unchanged");

        let (exit, ram) = run(context, math(16, rt, rs, rd, 0), &regs)?;
        assert_eq!(exit, next(context));
        assert_eq!(reg(&ram, fd), 0x4070_0000, "ADD.S clears the upper word");
        assert_eq!(reg(&ram, FCSR.0), CONDITION | INVALID_FLAG);
    }
    // Each odd arithmetic field is undefined in FR=0, including in .S.
    for (fs, ft, fd) in [(5, 6, 8), (4, 7, 8), (4, 6, 9)] {
        let (exit, ram) = run(
            MIPS,
            math(16, ft, fs, fd, 0),
            &[(F8, SENTINEL), (FCSR.0, status)],
        )?;
        assert_eq!(exit, Exit::Trap(TrapReason::Unimplemented));
        assert_eq!(reg(&ram, F8), SENTINEL);
        assert_eq!(reg(&ram, FCSR.0), status);
    }
    Ok(())
}

#[test]
fn comparisons_distinguish_legacy_nan_signaling_and_accept_subnormals() -> Result<(), String> {
    for (fun, left, right, enable, expected, trapped) in [
        (0x31, 0x7f80_0001, 0, 0, CONDITION, false), // C.UN with legacy quiet NaN.
        (
            0x31,
            0x7fc0_0001,
            0,
            0,
            CONDITION | INVALID_CAUSE | INVALID_FLAG,
            false,
        ),
        (0x31, 0x7fc0_0001, 0, INVALID_ENABLE, INVALID_CAUSE, true),
        (0x39, 0x7f80_0001, 0, INVALID_ENABLE, INVALID_CAUSE, true), // C.NGLE signals on any NaN.
        (0x34, 0x8000_0001, 0, 0, CONDITION, false), // C.OLT: negative subnormal < +0.
        (0x32, 0x8000_0000, 0, 0, CONDITION, false), // C.EQ: -0 == +0.
    ] {
        let (exit, ram) = run(
            MIPS,
            math(16, 6, 4, 0, fun),
            &[(F4, left), (F6, right), (FCSR.0, enable | 4)],
        )?;
        assert_eq!(exit, if trapped { Exit::Trap(FPE) } else { next(MIPS) });
        assert_eq!(reg(&ram, FCSR.0), expected | enable | 4);
    }
    Ok(())
}

#[test]
fn long_conversion_has_vr4300_bounds_narrower_than_i64() -> Result<(), String> {
    let status = CONDITION | INVALID_CAUSE | INVALID_FLAG;
    let word = math(17, 0, 4, 8, 0x25); // CVT.L.D
    let bound = 1i64 << 53;
    for (value, succeeds) in [
        (1 - bound, true),
        (bound - 1, true),
        (-bound, false),
        (bound, false),
    ] {
        let (exit, ram) = run(
            MIPS,
            word,
            &[
                (F4, (value as f64).to_bits()),
                (F8, SENTINEL),
                (FCSR.0, status),
            ],
        )?;
        let (expected, result, cause) = if succeeds {
            (next(MIPS), value as u64, 0)
        } else {
            (Exit::Trap(FPE), SENTINEL, E)
        };
        assert_eq!(exit, expected);
        assert_eq!(reg(&ram, F8), result);
        assert_eq!(reg(&ram, FCSR.0), CONDITION | INVALID_FLAG | cause);
    }
    Ok(())
}

#[test]
fn exact_tiny_result_obeys_flush_mode_and_exception_enables() -> Result<(), String> {
    // Minimum normal * 0.5 is exactly subnormal. FS follows VR4300's directed
    // rounding rule, not IEEE rounding or flush-to-zero in all directions.
    let mul = math(16, 6, 4, 8, 2);
    for sign in [0, 1 << 31] {
        for rm in 0..4 {
            for flush in [FS, 0, FS | (1 << 7), FS | (1 << 8)] {
                let status = CONDITION | INVALID_CAUSE | INVALID_FLAG | flush | rm;
                let (exit, ram) = run(
                    MIPS,
                    mul,
                    &[
                        (F4, sign | 0x0080_0000),
                        (F6, 0x3f00_0000),
                        (F8, SENTINEL),
                        (FCSR.0, status),
                    ],
                )?;
                let (exit_expected, result, new_flags) = if flush == FS {
                    let away = (sign == 0 && rm == 2) || (sign != 0 && rm == 3);
                    (
                        next(MIPS),
                        sign | if away { 0x0080_0000 } else { 0 },
                        0x300c,
                    )
                } else {
                    (Exit::Trap(TrapReason::FpSubnormal), SENTINEL, E)
                };
                assert_eq!(exit, exit_expected);
                assert_eq!(reg(&ram, F8), result);
                assert_eq!(reg(&ram, FCSR.0), (status & !INVALID_CAUSE) | new_flags);
            }
        }
    }
    Ok(())
}
