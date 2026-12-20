mod common;

use arch_common::registers::mips::{FCSR, FPR0, MIPS, MIPS_FR1, PC};
use common::run_observed_in_context;
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Exit, memory::Ram, trace::Request};

const RAM_BASE: u64 = 0x2000;
const BASE: RegId = RegId(1);
const RT: RegId = RegId(2);
const F4: RegId = RegId(FPR0.0 + 4);
const F5: RegId = RegId(FPR0.0 + 5);
const EVEN: u64 = 0x8123_4567_7654_3210;
const ODD: u64 = 0x9876_5432_fedc_ba09;
const GPR: u64 = 0xdead_beef_9345_6789;
const FPE: TrapReason = TrapReason::Arch(15);
const FCSR_MASK: u64 = 0x0183_ffff;
const E: u64 = 1 << 17;

const fn cop(sub: u32, rt: u32, fs: u32) -> u32 {
    (0x11 << 26) | (sub << 21) | (rt << 16) | (fs << 11)
}

const fn mem(op: u32, ft: u32, offset: i16) -> u32 {
    (op << 26) | (1 << 21) | (ft << 16) | offset as u16 as u32
}

fn next(context: ContextId) -> Exit {
    Exit::IndirectJump(Address {
        context,
        pc: 0x1004,
    })
}

fn observed(
    context: ContextId,
    word: u32,
    regs: &[(RegId, u64)],
    bytes: &[u8],
) -> Result<(Exit, Ram, Vec<Request>), String> {
    let regs: Vec<_> = regs.iter().map(|&(id, value)| (id.0, value)).collect();
    let mut trace = Vec::new();
    let (exit, ram) = run_observed_in_context(context, &[word], &regs, bytes, |event| {
        if !matches!(event, Event::WriteReg(PC, _)) {
            trace.push(event.into());
        }
    })?;
    Ok((exit, ram, trace))
}

#[test]
fn word_moves_select_the_correct_lane_and_sign_extend_the_read() -> Result<(), String> {
    let regs = [(F4, EVEN), (F5, ODD), (RT, GPR), (FCSR, E)];
    for (context, fs, from_reg, after_even, after_odd) in [
        (MIPS, 4, 0x7654_3210, 0x8123_4567_9345_6789, ODD),
        (MIPS, 5, 0xffff_ffff_8123_4567, 0x9345_6789_7654_3210, ODD),
        (MIPS_FR1, 4, 0x7654_3210, 0x8123_4567_9345_6789, ODD),
        (
            MIPS_FR1,
            5,
            0xffff_ffff_fedc_ba09,
            EVEN,
            0x9876_5432_9345_6789,
        ),
    ] {
        let (exit, ram, _) = observed(context, cop(0, 2, fs), &regs, &[])?;
        assert_eq!(exit, next(context));
        assert_eq!(ram.regs[&RT].low_u64(), from_reg);
        assert_eq!(ram.regs[&FCSR].low_u64(), E);

        let (exit, ram, _) = observed(context, cop(4, 2, fs), &regs, &[])?;
        assert_eq!(exit, next(context));
        assert_eq!(ram.regs[&F4].low_u64(), after_even);
        assert_eq!(ram.regs[&F5].low_u64(), after_odd);
        assert_eq!(ram.regs[&FCSR].low_u64(), E);
    }
    Ok(())
}

#[test]
fn move_from_cop1_to_gpr_zero_discards_the_value() -> Result<(), String> {
    let regs = [(0, GPR), (F4.0, EVEN), (FCSR.0, FCSR_MASK)];
    for word in [cop(0, 0, 4), cop(1, 0, 4), cop(2, 0, 0), cop(2, 0, 31)] {
        let (exit, ram) = common::run(&[word], &regs, &[])?;
        assert_eq!(exit, next(MIPS));
        assert_eq!(ram.regs[&RegId(0)].low_u64(), GPR);
    }
    Ok(())
}

#[test]
fn doubleword_moves_address_even_pairs_or_independent_fr1_cells() -> Result<(), String> {
    let regs = [(F4, EVEN), (F5, ODD), (RT, GPR)];
    for (context, fs, from_reg, after_even, after_odd) in [
        (MIPS, 4, EVEN, GPR, ODD),
        (MIPS_FR1, 4, EVEN, GPR, ODD),
        (MIPS_FR1, 5, ODD, EVEN, GPR),
    ] {
        let (exit, ram, _) = observed(context, cop(1, 2, fs), &regs, &[])?;
        assert_eq!(exit, next(context));
        assert_eq!(ram.regs[&RT].low_u64(), from_reg);

        let (exit, ram, _) = observed(context, cop(5, 2, fs), &regs, &[])?;
        assert_eq!(exit, next(context));
        assert_eq!(ram.regs[&F4].low_u64(), after_even);
        assert_eq!(ram.regs[&F5].low_u64(), after_odd);
    }
    Ok(())
}

#[test]
fn fp_memory_transfers_use_big_endian_signed_offsets_and_exact_lanes() -> Result<(), String> {
    const DATA: u64 = 0xf102_0304_0506_0708;
    let mut bytes = [0xaa; 24];
    bytes[8..16].copy_from_slice(&DATA.to_be_bytes());
    let regs = [(BASE, RAM_BASE + 16), (F4, EVEN), (F5, ODD), (FCSR, E)];
    for (context, ft, width, store, after_even, after_odd) in [
        (MIPS, 4, Width::B32, 0x7654_3210, 0x8123_4567_f102_0304, ODD),
        (MIPS, 5, Width::B32, 0x8123_4567, 0xf102_0304_7654_3210, ODD),
        (
            MIPS_FR1,
            4,
            Width::B32,
            0x7654_3210,
            0x8123_4567_f102_0304,
            ODD,
        ),
        (
            MIPS_FR1,
            5,
            Width::B32,
            0xfedc_ba09,
            EVEN,
            0x9876_5432_f102_0304,
        ),
        (MIPS, 4, Width::B64, EVEN, DATA, ODD),
        (MIPS_FR1, 4, Width::B64, EVEN, DATA, ODD),
        (MIPS_FR1, 5, Width::B64, ODD, EVEN, DATA),
    ] {
        let (load_op, store_op) = if width == Width::B32 {
            (0x31, 0x39)
        } else {
            (0x35, 0x3d)
        };
        let align = width.bits() / 8;
        let access = Access {
            width,
            endian: Endian::Big,
            align,
        };
        let (exit, ram, trace) = observed(context, mem(load_op, ft, -8), &regs, &bytes)?;
        assert_eq!(exit, next(context));
        assert_eq!(trace[1], Request::ReadMem(RAM_BASE + 8, access));
        assert_eq!(ram.regs[&F4].low_u64(), after_even);
        assert_eq!(ram.regs[&F5].low_u64(), after_odd);
        assert_eq!(ram.regs[&FCSR].low_u64(), E);
        assert_eq!(ram.bytes, bytes);

        let (exit, ram, trace) = observed(context, mem(store_op, ft, -8), &regs, &bytes)?;
        assert_eq!(exit, next(context));
        assert_eq!(
            trace.last(),
            Some(&Request::WriteMem(
                RAM_BASE + 8,
                access,
                Bits::from_u64(width, store)
            ))
        );
        let mut expected = bytes;
        expected[8..8 + usize::from(align)]
            .copy_from_slice(&store.to_be_bytes()[8 - usize::from(align)..]);
        assert_eq!(ram.bytes, expected);
        assert_eq!(ram.regs[&F4].low_u64(), EVEN);
        assert_eq!(ram.regs[&F5].low_u64(), ODD);
        assert_eq!(ram.regs[&FCSR].low_u64(), E);
    }
    Ok(())
}

#[test]
fn misaligned_fp_memory_accesses_trap_before_touching_data() -> Result<(), String> {
    let regs = [(BASE, RAM_BASE), (F4, EVEN), (F5, ODD), (FCSR, E)];
    let bytes = [0xaa; 16];
    for (context, ft) in [(MIPS, 4), (MIPS_FR1, 5)] {
        for (opcode, align, cause) in [(0x31, 4, 4), (0x35, 8, 4), (0x39, 4, 5), (0x3d, 8, 5)] {
            for offset in 1..align {
                let (exit, ram, trace) = observed(context, mem(opcode, ft, offset), &regs, &bytes)?;
                let reason = TrapReason::Arch(cause);
                assert_eq!(exit, Exit::Trap(reason));
                assert_eq!(
                    trace,
                    [Request::ReadReg(BASE, Width::B64), Request::Trap(reason)]
                );
                assert_eq!(ram.regs[&F4].low_u64(), EVEN);
                assert_eq!(ram.regs[&F5].low_u64(), ODD);
                assert_eq!(ram.regs[&FCSR].low_u64(), E);
                assert_eq!(ram.bytes, bytes);
            }
        }
    }
    Ok(())
}

#[test]
fn undefined_transfer_encodings_are_rejected_without_effects() -> Result<(), String> {
    let regs = [(BASE, RAM_BASE), (F4, EVEN), (F5, ODD), (FCSR, E)];
    let reason = TrapReason::Unimplemented;
    for word in [
        cop(1, 2, 31),
        cop(5, 2, 31),
        mem(0x35, 31, 1),
        mem(0x3d, 31, 1),
    ] {
        let (exit, _, trace) = observed(MIPS, word, &regs, &[])?;
        assert_eq!(exit, Exit::Trap(reason));
        assert_eq!(trace, [Request::Trap(reason)]);
    }
    for context in [MIPS, MIPS_FR1] {
        for word in [
            cop(0, 2, 4) | 1,
            cop(4, 2, 4) | (1 << 10),
            cop(2, 2, 4),
            cop(6, 2, 4),
        ] {
            let (exit, _, trace) = observed(context, word, &regs, &[])?;
            assert_eq!(exit, Exit::Trap(reason));
            assert_eq!(trace, [Request::Trap(reason)]);
        }
    }
    assert!(observed(ContextId(2), cop(0, 2, 4), &regs, &[]).is_err());
    Ok(())
}

#[test]
fn fir_is_read_only_and_fcsr_transfers_mask_reserved_bits() -> Result<(), String> {
    let regs = [(RT, GPR), (FCSR, u64::from(u32::MAX))];
    let (exit, ram, _) = observed(MIPS, cop(2, 2, 0), &regs, &[])?;
    assert_eq!(exit, next(MIPS));
    assert_eq!(ram.regs[&RT].low_u64(), 0x0a00);

    let (exit, ram, trace) = observed(MIPS, cop(6, 2, 0), &regs, &[])?;
    assert_eq!(exit, next(MIPS));
    assert_eq!(ram.regs[&FCSR].low_u64(), u64::from(u32::MAX));
    assert!(trace.is_empty());

    let (exit, ram, _) = observed(MIPS, cop(2, 2, 31), &regs, &[])?;
    assert_eq!(exit, next(MIPS));
    assert_eq!(ram.regs[&RT].low_u64(), FCSR_MASK);

    let value = 0xdead_beef_fffc_07ff;
    let regs = [(RT, value), (FCSR, FCSR_MASK)];
    let (exit, ram, _) = observed(MIPS, cop(6, 2, 31), &regs, &[])?;
    assert_eq!(exit, next(MIPS));
    assert_eq!(ram.regs[&FCSR].low_u64(), 0x0180_07ff);

    let (exit, ram, _) = observed(MIPS, cop(6, 0, 31), &regs, &[])?;
    assert_eq!(exit, next(MIPS));
    assert_eq!(ram.regs[&FCSR].low_u64(), 0);
    Ok(())
}

#[test]
fn ctc1_commits_causes_before_trap_and_requires_corresponding_enable() -> Result<(), String> {
    let fcsr_write = cop(6, 2, 31);
    for bit in 0..5 {
        let cause = 1 << (12 + bit);
        let enable = 1 << (7 + bit);
        let other_enable = 1 << (7 + (bit + 1) % 5);
        for (value, traps) in [
            (enable, false),
            (cause | other_enable, false),
            (cause | enable, true),
        ] {
            let expected = 0x0180_0035 | value;
            let (exit, ram, trace) = observed(MIPS, fcsr_write, &[(RT, expected), (FCSR, 2)], &[])?;
            assert_eq!(exit, if traps { Exit::Trap(FPE) } else { next(MIPS) });
            assert_eq!(ram.regs[&FCSR].low_u64(), expected);
            assert_eq!(
                trace[1],
                Request::WriteReg(FCSR, Bits::from_u64(Width::B32, expected))
            );
            assert_eq!(trace.get(2), traps.then_some(&Request::Trap(FPE)));
        }
    }
    let (exit, _, trace) = observed(MIPS, fcsr_write, &[(RT, E)], &[])?;
    assert_eq!(exit, Exit::Trap(FPE));
    assert_eq!(
        trace,
        [
            Request::ReadReg(RT, Width::B64),
            Request::WriteReg(FCSR, Bits::from_u64(Width::B32, E)),
            Request::Trap(FPE)
        ]
    );
    Ok(())
}

#[test]
fn unsupported_doubleword_control_and_compute_formats_set_cause_e() -> Result<(), String> {
    let old = 0x0181_0035;
    for word in [cop(3, 2, 31), cop(7, 2, 31), cop(0x13, 2, 4)] {
        let (exit, ram, trace) = observed(MIPS, word, &[(FCSR, old), (RT, GPR), (F4, EVEN)], &[])?;
        let expected = 0x0182_0035;
        assert_eq!(exit, Exit::Trap(FPE));
        assert_eq!(ram.regs[&FCSR].low_u64(), expected);
        assert_eq!(
            trace,
            [
                Request::ReadReg(FCSR, Width::B32),
                Request::WriteReg(FCSR, Bits::from_u64(Width::B32, expected)),
                Request::Trap(FPE)
            ]
        );
    }
    Ok(())
}
