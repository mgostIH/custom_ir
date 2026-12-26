use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::x86::{AF, CF, DF, LONG, MXCSR, OF, PF, RIP, SF, ZF};
use arch_x86::{GP, X86, assume_canonical_memory_and_control_targets};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");
const XMM0: RegId = RegId(32);
const XMM1: RegId = RegId(33);
const PC: u64 = 0x1000;
const RESET: u32 = 0x1f80;
const IE: u32 = 1;
const DE: u32 = 1 << 1;
const ZE: u32 = 1 << 2;
const OE: u32 = 1 << 3;
const UE: u32 = 1 << 4;
const PE: u32 = 1 << 5;
const UPPER: u128 = 0xfeed_beef_0123_4567_7654_3210_0000_0000;
const SRC_UPPER: u128 = 0xdeaf_cafe_9876_5432_1357_9bdf_0000_0000;

fn xmm(value: u128) -> Bits {
    Bits::from_le_bytes(XMM_WIDTH, &value.to_le_bytes())
}

struct State {
    ram: Ram,
    writes: Vec<RegId>,
    traps: Vec<TrapReason>,
}

impl State {
    fn new(dst: u128, src: u128, mxcsr: u32) -> Self {
        let mut ram = Ram::default();
        ram.regs.extend([
            (RIP, Bits::from_u64(Width::B64, PC)),
            (MXCSR, Bits::from_u64(Width::B32, mxcsr.into())),
            (XMM0, xmm(dst)),
            (XMM1, xmm(src)),
        ]);
        Self {
            ram,
            writes: Vec::new(),
            traps: Vec::new(),
        }
    }
}

impl MachineEnv for State {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::Trap(reason) = event {
            self.traps.push(reason);
            return Ok(None);
        }
        if let Event::WriteReg(reg, _) = event {
            self.writes.push(reg);
        }
        self.ram.event(event)
    }
}

fn lift(code: &[u8]) -> Result<Lifted, String> {
    X86.lift(Window {
        address: Address {
            context: LONG,
            pc: PC,
        },
        bytes: code,
    })
}

fn executed(code: &[u8], exit: Exit, state: &State, dst: u128, src: u128, mxcsr: u32) {
    let next = PC + code.len() as u64;
    assert_eq!(
        exit,
        Exit::IndirectJump(Address {
            context: LONG,
            pc: next,
        }),
        "{code:02x?}"
    );
    assert_eq!(state.ram.regs[&RIP].low_u64(), next, "{code:02x?}");
    assert_eq!(state.ram.regs[&XMM0], xmm(dst), "{code:02x?}");
    assert_eq!(state.ram.regs[&XMM1], xmm(src), "{code:02x?}");
    assert_eq!(
        state.ram.regs[&MXCSR].low_u64(),
        u64::from(mxcsr),
        "{code:02x?}"
    );
    assert!(state.traps.is_empty(), "{code:02x?}");
}

fn check(
    code: &[u8],
    dst: u128,
    src: u128,
    mxcsr: u32,
    result: u128,
    result_mxcsr: u32,
) -> Result<(), String> {
    let lifted = lift(code)?;
    let mut state = State::new(dst, src, mxcsr);
    let exit = Executable::new(&lifted.function)?
        .start(&[])?
        .run(&mut state, 256)?;
    executed(code, exit, &state, result, src, result_mxcsr);
    Ok(())
}

fn check_trap(exec: &Executable<'_>, mut state: State, reason: TrapReason) -> Result<(), String> {
    assert_eq!(
        exec.start(&[])?.run(&mut state, 256)?,
        Exit::Trap(reason)
    );
    assert_eq!(state.traps, [reason]);
    assert!(state.writes.is_empty());
    Ok(())
}

#[test]
fn canonical_address_assumptions_do_not_omit_xmm_alignment_faults() -> Result<(), String> {
    let bytes = &[0x66, 0x0f, 0x6f, 0x00]; // MOVDQA xmm0, [rax]
    let window = Window { address: Address { context: LONG, pc: PC }, bytes };
    for lifted in [
        X86.lift(window)?,
        assume_canonical_memory_and_control_targets().lift(window)?,
    ] {
        let mut state = State::new(UPPER, SRC_UPPER, RESET);
        state.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 1));
        let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut state, 256)?;
        assert_eq!(exit, Exit::Trap(GP));
        assert_eq!(state.traps, [GP]);
        assert!(state.writes.is_empty());
    }
    Ok(())
}

#[test]
fn packed_moves_and_bitwise_ops_ignore_fp_control_state() -> Result<(), String> {
    // Use both opcode directions (MOVDQU's second encoding reverses reg and r/m).
    let dst = 0x0123_4567_89ab_cdef_ffff_0000_ffff_0000;
    let src = 0xf0f0_f0f0_f0f0_f0f0_f0f0_f0f0_f0f0_f0f0;
    let csr = RESET | 0x8040 | IE;
    for (code, expected) in [
        ([0x66, 0x0f, 0x6f, 0xc1], src),
        ([0xf3, 0x0f, 0x7f, 0xc8], src),
        ([0x66, 0x0f, 0xef, 0xc1], dst ^ src),
        ([0x66, 0x0f, 0xeb, 0xc1], dst | src),
        ([0x66, 0x0f, 0xdb, 0xc1], dst & src),
        ([0x66, 0x0f, 0xef, 0xc0], 0),
    ] {
        check(&code, dst, src, csr, expected, csr)?;
    }
    let code = [0x66, 0x45, 0x0f, 0x6f, 0xfe]; // MOVDQA xmm15, xmm14
    let lifted = lift(&code)?;
    let mut state = State::new(dst, src, csr);
    state
        .ram
        .regs
        .extend([(RegId(47), xmm(dst)), (RegId(46), xmm(src))]);
    let exit = Executable::new(&lifted.function)?
        .start(&[])?
        .run(&mut state, 256)?;
    executed(&code, exit, &state, dst, src, csr);
    assert_eq!(state.ram.regs[&RegId(47)], xmm(src));
    assert_eq!(state.ram.regs[&RegId(46)], xmm(src));
    Ok(())
}

#[test]
fn packed_integers_wrap_per_lane_without_crossing_boundaries() -> Result<(), String> {
    for (lane, add, sub) in [
        (Width::B8, 0xfc, 0xf8),
        (Width::B16, 0xfd, 0xf9),
        (Width::B32, 0xfe, 0xfa),
        (Width::B64, 0xd4, 0xfb),
    ] {
        let mask = (1_u128 << lane.bits()) - 1;
        let high_shift = 128 - lane.bits();
        let src = 1 | (2 << high_shift);
        let add_result = (u128::MAX ^ (mask | (mask << high_shift))) | (1 << high_shift);
        let sub_result = mask | ((mask - 1) << high_shift);
        for (opcode, op, dst, expected) in [
            (add, Binary::Add, u128::MAX, add_result),
            (sub, Binary::Sub, 0, sub_result),
        ] {
            let code = [0x66, 0x0f, opcode, 0xc1];
            let lifted = lift(&code)?;
            let expected_op = Op::LaneMap { lane, op };
            assert!(
                lifted
                    .function
                    .blocks
                    .iter()
                    .flat_map(|bb| &bb.insts)
                    .any(|inst| inst.op == expected_op)
            );
            let mut state = State::new(dst, src, RESET);
            let exit = Executable::new(&lifted.function)?
                .start(&[])?
                .run(&mut state, 256)?;
            executed(&code, exit, &state, expected, src, RESET);
        }
    }
    Ok(())
}

#[test]
fn scalar_arithmetic_preserves_the_old_destination_upper_bits() -> Result<(), String> {
    let csr = RESET | IE | DE;
    for (opcode, result) in [(0x58, 6.0_f32), (0x5c, 2.0), (0x59, 8.0), (0x5e, 2.0)] {
        check(
            &[0xf3, 0x0f, opcode, 0xc1],
            UPPER | u128::from(4.0_f32.to_bits()),
            SRC_UPPER | u128::from(2.0_f32.to_bits()),
            csr,
            UPPER | u128::from(result.to_bits()),
            csr,
        )?;
    }
    let dst_upper = UPPER & !u128::from(u64::MAX);
    let src_upper = SRC_UPPER & !u128::from(u64::MAX);
    for (opcode, result) in [(0x58, 6.0_f64), (0x5c, 2.0), (0x59, 8.0), (0x5e, 2.0)] {
        check(
            &[0xf2, 0x0f, opcode, 0xc1],
            dst_upper | u128::from(4.0_f64.to_bits()),
            src_upper | u128::from(2.0_f64.to_bits()),
            csr,
            dst_upper | u128::from(result.to_bits()),
            csr,
        )?;
    }
    // SQRTSS and SQRTSD ignore the old destination, including a signaling NaN.
    check(
        &[0xf3, 0x0f, 0x51, 0xc1],
        UPPER | 0x7f80_0001,
        SRC_UPPER | u128::from(4.0_f32.to_bits()),
        csr,
        UPPER | u128::from(2.0_f32.to_bits()),
        csr,
    )?;
    check(
        &[0xf2, 0x0f, 0x51, 0xc1],
        dst_upper | 0x7ff0_0000_0000_0001,
        src_upper | u128::from(4.0_f64.to_bits()),
        csr,
        dst_upper | u128::from(2.0_f64.to_bits()),
        csr,
    )?;
    Ok(())
}

#[test]
fn scalar_rounding_and_negative_zero_follow_mxcsr() -> Result<(), String> {
    for (rc, pos_increment, neg_increment) in [(0, 1, 1), (1, 0, 1), (2, 1, 0), (3, 0, 0)] {
        let csr = RESET | (rc << 13) | ZE;
        for (sign, increment) in [(0, pos_increment), (0x8000_0000, neg_increment)] {
            // +/-1 +/− (0.75 ulp), with each operand exactly represented.
            check(
                &[0xf3, 0x0f, 0x58, 0xc1],
                UPPER | sign | 0x3f80_0000,
                SRC_UPPER | sign | 0x33c0_0000,
                csr,
                UPPER | sign | (0x3f80_0000 + increment),
                csr | PE,
            )?;
        }
        check(
            &[0xf3, 0x0f, 0x5c, 0xc1],
            UPPER | 0x3f80_0000,
            SRC_UPPER | 0x3f80_0000,
            csr,
            UPPER | if rc == 1 { 0x8000_0000 } else { 0 },
            csr,
        )?;
    }
    // At halfway, the next significand is even.
    check(
        &[0xf2, 0x0f, 0x58, 0xc1],
        0x3ff0_0000_0000_0001,
        0x3ca0_0000_0000_0000,
        RESET,
        0x3ff0_0000_0000_0002,
        RESET | PE,
    )?;
    check(
        &[0xf2, 0x0f, 0x51, 0xc1],
        (UPPER & !u128::from(u64::MAX)) | 0x3ff0_0000_0000_0000,
        0x8000_0000_0000_0000,
        RESET,
        (UPPER & !u128::from(u64::MAX)) | 0x8000_0000_0000_0000,
        RESET,
    )?;
    Ok(())
}

#[test]
fn scalar_exceptions_are_sticky_and_invalid_results_are_indefinite() -> Result<(), String> {
    for (opcode, lhs, rhs, result, status) in [
        (0x5e, 0, 0x8000_0000, 0xffc0_0000, IE),
        (0x51, 0, 0xbf80_0000, 0xffc0_0000, IE),
        (0x5e, 0xbf80_0000, 0, 0xff80_0000, ZE),
        (0x59, 0x7f7f_ffff, 0x4000_0000, 0x7f80_0000, OE | PE),
        (0x5e, 0x0080_0000, 0x4040_0000, 0x002a_aaab, UE | PE),
        (0x59, 0x0080_0000, 0x3f7f_ffff, 0x0080_0000, UE | PE),
        (0x59, 0x0080_0000, 0x3f00_0000, 0x0040_0000, 0),
    ] {
        check(
            &[0xf3, 0x0f, opcode, 0xc1],
            UPPER | lhs,
            SRC_UPPER | rhs,
            RESET | DE,
            UPPER | result,
            RESET | DE | status,
        )?;
    }
    check(
        &[0xf2, 0x0f, 0x5e, 0xc0],
        UPPER & !u128::from(u64::MAX),
        0x7ff0_0000_0000_0001,
        RESET | PE,
        (UPPER & !u128::from(u64::MAX)) | 0xfff8_0000_0000_0000,
        RESET | IE | PE,
    )?;
    Ok(())
}

#[test]
fn scalar_special_values_follow_sse_rules() -> Result<(), String> {
    for (prefix, one, inf, sign, quiet) in [
        (
            0xf3,
            0x3f80_0000,
            0x7f80_0000,
            0x8000_0000_u128,
            0x0040_0000,
        ),
        (
            0xf2,
            0x3ff0_0000_0000_0000,
            0x7ff0_0000_0000_0000,
            0x8000_0000_0000_0000,
            0x0008_0000_0000_0000,
        ),
    ] {
        let upper_mask = !((sign << 1) - 1);
        let dst = UPPER & upper_mask;
        let src = SRC_UPPER & upper_mask;
        let csr = RESET | DE | PE;
        let check_case = |opcode, lhs, rhs, result, status| {
            check(
                &[prefix, 0x0f, opcode, 0xc1],
                dst | lhs,
                src | rhs,
                csr,
                dst | result,
                csr | status,
            )
        };
        let ninf = sign | inf;
        let indefinite = ninf | quiet;
        let qnan = indefinite | 0x51;
        let snan = inf | 0x137;
        let other_qnan = inf | quiet | 0x25;
        let other_snan = ninf | 0x185;

        for opcode in [0x58, 0x5c, 0x59, 0x5e] {
            // Legacy SSE prefers the destination NaN even if the source is signaling.
            // An unselected sNaN still raises IE; a selected one is quieted in-place.
            for (lhs, rhs, result, status) in [
                (qnan, one, qnan, 0),
                (one, qnan, qnan, 0),
                (snan, one, snan | quiet, IE),
                (one, snan, snan | quiet, IE),
                (qnan, snan, qnan, IE),
                (snan, qnan, snan | quiet, IE),
                (qnan, other_qnan, qnan, 0),
                (snan, other_snan, snan | quiet, IE),
            ] {
                check_case(opcode, lhs, rhs, result, status)?;
            }
        }
        for (opcode, lhs, rhs, result, status) in [
            (0x58, inf, ninf, indefinite, IE), // +inf + -inf
            (0x58, ninf, inf, indefinite, IE),
            (0x58, ninf, ninf, ninf, 0),
            (0x5c, inf, inf, indefinite, IE),
            (0x5c, one, inf, ninf, 0),
            (0x5c, inf, ninf, inf, 0),
            (0x59, inf, 0, indefinite, IE),
            (0x59, sign, ninf, indefinite, IE),
            (0x59, ninf, sign | one, inf, 0),
            (0x5e, inf, ninf, indefinite, IE),
            (0x5e, 0, sign, indefinite, IE),
            (0x5e, ninf, sign, inf, 0),
            (0x5e, sign | one, inf, sign, 0),
            (0x51, snan, inf, inf, 0), // SQRT ignores the destination.
            (0x51, 0, ninf, indefinite, IE),
            (0x51, 0, sign, sign, 0),
            (0x51, snan, qnan, qnan, 0),
            (0x51, qnan, other_snan, other_snan | quiet, IE),
        ] {
            check_case(opcode, lhs, rhs, result, status)?;
        }
    }
    Ok(())
}

#[test]
fn nondefault_controls_trap_unless_explicitly_assumed() -> Result<(), String> {
    let code = [0xf3, 0x0f, 0x58, 0xc1]; // ADDSS xmm0, xmm1
    let window = Window { address: Address { context: LONG, pc: PC }, bytes: &code };
    let lifted = lift(&code)?;
    let optimized = ir_passes::optimize(&lifted.function)?;
    let address_view = assume_canonical_memory_and_control_targets();
    let assumed = address_view.lift(window)?;
    let default_mxcsr = address_view.and_default_mxcsr().lift(window)?;
    let normal = u128::from(1.0_f32.to_bits());
    for function in [&lifted.function, &optimized, &assumed.function] {
        let exec = Executable::new(function)?;
        assert!(function.blocks.iter().any(|block| block.term == Term::TrapExit(TrapReason::FpControlState)));
        for csr in [RESET | 0x40, RESET | 0x8000, RESET | 0x10000, RESET & !0x80] {
            check_trap(&exec, State::new(UPPER | normal, normal, csr), TrapReason::FpControlState)?;
        }
    }
    assert_eq!(default_mxcsr.function.blocks.len(), 1);
    for (rc, next) in [(0, normal), (2, normal + 1)] {
        let csr = RESET | IE | (rc << 13);
        for function in [&lifted.function, &optimized, &assumed.function, &default_mxcsr.function] {
            let mut state = State::new(UPPER | normal, 1, csr);
            let exit = Executable::new(function)?.start(&[])?.run(&mut state, 256)?;
            executed(&code, exit, &state, UPPER | next, 1, csr | DE | PE);
        }
    }
    Ok(())
}

#[test]
fn denormal_uses_only_fp_sources_and_respects_exception_priority() -> Result<(), String> {
    let one = 0x3f80_0000;
    let inf = 0x7f80_0000;
    let qnan = inf | 0x0040_0051;
    let snan = inf | 0x51;
    for (opcode, lhs, rhs, value, flags) in [
        (0x58, 1, one, one, DE | PE),
        (0x58, one, 1, one, DE | PE),
        (0x58, qnan, 1, qnan, 0),
        (0x58, 1, qnan, qnan, 0),
        (0x58, 1, snan, qnan, IE),
        (0x5d, qnan, 1, 1, IE),      // MIN returns the source on NaN.
        (0x5f, 1, snan, snan, IE),  // MAX returns the source sNaN unchanged.
        (0x5e, 1, 0, inf, ZE),      // #Z wins over DE.
        (0x5e, 0, 1, 0, DE),
        (0x5e, one, 1, inf, DE | OE | PE),
        (0x59, 1, 0x3f00_0000, 0, DE | UE | PE),
        (0x51, 1, one, one, 0),     // SQRT ignores its old destination.
        (0x51, one, 0x8000_0001, 0xffc0_0000, IE),
    ] {
        check(&[0xf3, 0x0f, opcode, 0xc1], UPPER | lhs, rhs, RESET, UPPER | value, RESET | flags)?;
    }
    check(&[0xf3, 0x0f, 0x58, 0xc0], UPPER | 1, qnan, RESET, UPPER | 2, RESET | DE)?;
    for (opcode, rhs, flags) in [(0x2e, qnan, 0), (0x2f, qnan, IE), (0x2e, snan, IE), (0x2e, one, DE)] {
        check(&[0x0f, opcode, 0xc1], 1, rhs, RESET, 1, RESET | flags)?;
    }
    Ok(())
}

#[test]
fn denormal_exceptions_follow_the_conversion_form() -> Result<(), String> {
    check(&[0xf3, 0x0f, 0x5a, 0xc1], 0, 1, RESET,
        u128::from(f64::from(f32::from_bits(1)).to_bits()), RESET | DE)?;
    check(&[0xf2, 0x0f, 0x5a, 0xc1], UPPER, 1, RESET, UPPER, RESET | DE | UE | PE)?;
    let rax = RegId(0);
    for prefix in [0xf3, 0xf2] {
        let code = [prefix, 0x0f, 0x2c, 0xc1]; // CVTTSS2SI / CVTTSD2SI eax, xmm1
        let mut state = State::new(UPPER, 1, RESET);
        let lifted = lift(&code)?;
        let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut state, 256)?;
        executed(&code, exit, &state, UPPER, 1, RESET | PE);
        assert_eq!(state.ram.regs[&rax].low_u64(), 0);
    }
    let code = [0xf3, 0x0f, 0x2a, 0xc0]; // CVTSI2SS xmm0, eax
    let mut state = State::new(UPPER | 1, 1, RESET);
    state.ram.regs.insert(rax, Bits::from_u64(Width::B64, 1));
    let lifted = lift(&code)?;
    let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut state, 256)?;
    executed(&code, exit, &state, UPPER | 0x3f80_0000, 1, RESET);
    Ok(())
}

#[test]
fn packed_conversions_use_the_correct_lanes_and_memory_widths() -> Result<(), String> {
    let cases = [
        // CVTDQ2PS: all four signed dwords; 2^24 + 1 rounds to 2^24.
        (&[0x0f, 0x5b][..], 16, 0x0000_0000_0100_0001_ffff_fffe_0000_0001,
            0x0000_0000_4b80_0000_c000_0000_3f80_0000, PE),
        // CVTDQ2PD: low two signed dwords; exact even for i32::MAX.
        (&[0xf3, 0x0f, 0xe6], 8, 0xffff_ffff_ffff_ffff_7fff_ffff_ffff_fffe,
            0x41df_ffff_ffc0_0000_c000_0000_0000_0000, 0),
        // CVTPS2PD: one denormal and one signaling NaN raise both DE and IE.
        (&[0x0f, 0x5a], 8, 0xffff_ffff_ffff_ffff_7f80_0001_0000_0001,
            0x7ff8_0000_2000_0000_36a0_0000_0000_0000, DE | IE),
        // CVTPD2PS: clear the high half; a tiny input rounds to +0.
        (&[0x66, 0x0f, 0x5a], 16, 0x7ff0_0000_2000_0000_0000_0000_0000_0001,
            0x7fc0_0001_0000_0000, DE | IE | UE | PE),
    ];
    let csr = RESET | ZE;
    for (opcode, mem_bytes, src, result, flags) in cases {
        let mut code = opcode.to_vec();
        code.push(0xc1); // xmm0, xmm1
        check(&code, UPPER, src, csr, result, csr | flags)?;
        check_trap(&Executable::new(&lift(&code)?.function)?,
            State::new(UPPER, src, csr | 0x40), TrapReason::FpControlState)?;

        *code.last_mut().expect("ModRM") = 0x00; // xmm0, [rax]
        let lifted = lift(&code)?;
        let exec = Executable::new(&lifted.function)?;
        let address = if mem_bytes == 16 { 0x2000 } else { 0x2001 };
        let mut state = State::new(UPPER, SRC_UPPER, csr);
        state.ram.base = address;
        state.ram.bytes = src.to_le_bytes()[..mem_bytes].to_vec();
        state.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, address));
        let exit = exec.start(&[])?.run(&mut state, 256)?;
        executed(&code, exit, &state, result, SRC_UPPER, csr | flags);
        if mem_bytes == 16 {
            let mut state = State::new(UPPER, SRC_UPPER, csr);
            state.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, address + 1));
            assert_eq!(exec.start(&[])?.run(&mut state, 256)?, Exit::Trap(GP));
            assert_eq!(state.traps, [GP]);
            assert!(state.writes.is_empty());
        }
    }
    Ok(())
}

#[test]
fn non_legacy_xmm_forms_are_explicitly_unsupported() -> Result<(), String> {
    let mmx = &[0x0f, 0xef, 0xc1][..]; // PXOR mm0, mm1 (still unsupported)
    let lifted = lift(mmx)?;
    assert_eq!(lifted.len, mmx.len());
    for source in lifted.provenance.values() {
        assert_eq!(source[0].bytes.as_ref(), mmx);
    }
    check_trap(
        &Executable::new(&lifted.function)?,
        State::new(UPPER, SRC_UPPER, RESET),
        TrapReason::Unimplemented,
    )?;

    // VEX.128 VPXOR xmm0, xmm0, xmm1 is now supported (Round 73) and zeroes ymm0h.
    let vpxor = &[0xc5, 0xf9, 0xef, 0xc1][..];
    let v_lifted = lift(vpxor)?;
    assert_eq!(v_lifted.len, vpxor.len());
    let mut state = State::new(UPPER, SRC_UPPER, RESET);
    state.ram.regs.insert(RegId(48), Bits::from_u64(XMM_WIDTH, 0xdead_beef));
    let exit = Executable::new(&v_lifted.function)?.start(&[])?.run(&mut state, 256)?;
    assert_eq!(exit, Exit::IndirectJump(Address { context: LONG, pc: PC + vpxor.len() as u64 }));
    assert_eq!(state.ram.regs[&RegId(32)], xmm(UPPER ^ SRC_UPPER));
    assert_eq!(state.ram.regs[&RegId(48)], Bits::from_u64(XMM_WIDTH, 0));
    Ok(())
}

fn clmul64(a: u64, b: u64) -> u128 {
    let mut acc = 0u128;
    for bit in 0..64u32 {
        if ((b >> bit) & 1) != 0 {
            acc ^= u128::from(a) << bit;
        }
    }
    acc
}

fn pmaddubsw_ref_128(a: u128, b: u128) -> u128 {
    let ab = a.to_le_bytes();
    let bb = b.to_le_bytes();
    let mut out = [0u8; 16];
    for lane in 0..8 {
        let p0 = i32::from(ab[2 * lane]) * i32::from(bb[2 * lane] as i8);
        let p1 = i32::from(ab[2 * lane + 1]) * i32::from(bb[2 * lane + 1] as i8);
        let sum = (p0 + p1).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
        out[2 * lane..2 * lane + 2].copy_from_slice(&sum.to_le_bytes());
    }
    u128::from_le_bytes(out)
}

fn seed_all_flags(state: &mut State) {
    // Mixed arithmetic flags (CF=1, PF=0, AF=1, ZF=0, SF=1, DF=1, OF=1) must stay untouched.
    for (reg, val) in [(CF, 1), (PF, 0), (AF, 1), (ZF, 0), (SF, 1), (DF, 1), (OF, 1)] {
        state.ram.regs.insert(reg, Bits::from_u64(Width::B1, val));
    }
}

fn assert_flags_preserved(state: &State, label: &str) {
    for (reg, expected) in [(CF, 1), (PF, 0), (AF, 1), (ZF, 0), (SF, 1), (DF, 1), (OF, 1)] {
        assert_eq!(state.ram.regs[&reg].low_u64(), expected, "{label}: flag {reg:?} changed");
        assert!(!state.writes.contains(&reg), "{label}: unexpected write to flag {reg:?}");
    }
}

#[test]
fn pclmulqdq_selectors_ignored_bits_aliasing_flags_and_alignment() -> Result<(), String> {
    let a: u128 = 0x8000_0000_0000_0003_8123_4567_89ab_cdef;
    let b: u128 = 0x8fed_cba9_8765_4321_ffff_ffff_ffff_ffff;
    let ymm0h_sentinel = xmm(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210);

    let qword = |v: u128, hi: bool| if hi { (v >> 64) as u64 } else { v as u64 };
    // Test all 4 meaningful selectors plus ignored mid/high immediate bits.
    for (imm, a_hi, b_hi) in [
        (0x00u8, false, false),
        (0x01, true, false),
        (0x10, false, true),
        (0x11, true, true),
        (0xee, false, false),
        (0xef, true, false),
        (0xfe, false, true),
        (0xff, true, true),
    ] {
        let code = [0x66, 0x0f, 0x3a, 0x44, 0xc1, imm]; // pclmulqdq xmm0, xmm1, imm8
        let lifted = lift(&code)?;
        assert_eq!(lifted.len, code.len());
        let mut state = State::new(a, b, RESET);
        state.ram.regs.insert(RegId(48), ymm0h_sentinel.clone());
        seed_all_flags(&mut state);
        let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut state, 512)?;
        let expected = clmul64(qword(a, a_hi), qword(b, b_hi));
        executed(&code, exit, &state, expected, b, RESET);
        assert_eq!(state.ram.regs[&RegId(48)], ymm0h_sentinel, "imm={imm:#04x}: ymm0h clobbered");
        assert_flags_preserved(&state, &format!("pclmulqdq imm={imm:#04x}"));
    }

    // Explicit bit-63 * bit-63 -> bit-126 check (no wrap, no sign extension).
    let hi_bit = 1u128 << 63;
    let code_hi = [0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00];
    let lifted_hi = lift(&code_hi)?;
    let mut state_hi = State::new(hi_bit, hi_bit, RESET);
    let exit_hi = Executable::new(&lifted_hi.function)?.start(&[])?.run(&mut state_hi, 512)?;
    executed(&code_hi, exit_hi, &state_hi, 1u128 << 126, hi_bit, RESET);

    // Overlapping operands (src1 == src2 == dst).
    let code_alias = [0x66, 0x0f, 0x3a, 0x44, 0xc0, 0x10]; // pclmulqdq xmm0, xmm0, 0x10
    let lifted_alias = lift(&code_alias)?;
    let mut state = State::new(a, b, RESET);
    seed_all_flags(&mut state);
    let exit = Executable::new(&lifted_alias.function)?.start(&[])?.run(&mut state, 512)?;
    executed(&code_alias, exit, &state, clmul64(qword(a, false), qword(a, true)), b, RESET);
    assert_flags_preserved(&state, "pclmulqdq alias");

    // Memory operand: aligned succeeds, unaligned faults #GP with zero writes.
    let code_mem = [0x66, 0x0f, 0x3a, 0x44, 0x00, 0x11]; // pclmulqdq xmm0, [rax], 0x11
    let lifted_mem = lift(&code_mem)?;
    let exec_mem = Executable::new(&lifted_mem.function)?;
    let mut aligned = State::new(a, SRC_UPPER, RESET);
    aligned.ram.base = 0x2000;
    aligned.ram.bytes = b.to_le_bytes().to_vec();
    aligned.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2000));
    seed_all_flags(&mut aligned);
    let exit = exec_mem.start(&[])?.run(&mut aligned, 512)?;
    executed(&code_mem, exit, &aligned, clmul64(qword(a, true), qword(b, true)), SRC_UPPER, RESET);
    assert_flags_preserved(&aligned, "pclmulqdq mem aligned");

    let mut unaligned = State::new(a, SRC_UPPER, RESET);
    unaligned.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2001));
    check_trap(&exec_mem, unaligned, GP)?;

    // VEX.128, VEX.256, and EVEX VPCLMULQDQ forms remain explicitly unsupported.
    for (label, bytes) in [
        ("vex128 vpclmulqdq", &[0xc4u8, 0xe3, 0x71, 0x44, 0xc2, 0x00][..]),
        ("vex256 vpclmulqdq", &[0xc4u8, 0xe3, 0x75, 0x44, 0xc2, 0x00][..]),
        ("evex vpclmulqdq", &[0x62u8, 0xf3, 0x75, 0x08, 0x44, 0xc2, 0x00][..]),
    ] {
        let lifted = lift(bytes)?;
        assert_eq!(lifted.len, bytes.len(), "{label}: decode length");
        check_trap(&Executable::new(&lifted.function)?, State::new(a, b, RESET), TrapReason::Unimplemented)?;
    }
    Ok(())
}

#[test]
fn pmaddubsw_legacy_and_vex_saturation_lanes_flags_and_alignment() -> Result<(), String> {
    // 8 byte pairs covering every required boundary and saturation case:
    // lane 0: 255*127 + 255*127 = +64770 -> +32767 (positive saturation)
    // lane 1: 255*-128 + 255*-128 = -65280 -> -32768 (negative saturation)
    // lane 2: 255*127 + 191*2 = +32767 -> +32767 (exact max)
    // lane 3: 255*-128 + 1*-128 = -32768 -> -32768 (exact min)
    // lane 4: 254*127 + 255*2 = +32768 -> +32767 (just above max)
    // lane 5: 255*-128 + 129*-1 = -32769 -> -32768 (just below min)
    // lane 6: 255*127 + 255*-128 = -255 -> -255 (mixed signs, unsaturated!)
    // lane 7: 255*-1 + 255*-1 = -510 -> -510 (confirms src1 unsigned, src2 signed)
    let lo_a = u128::from_le_bytes([
        255, 255, 255, 255, 255, 191, 255, 1, 254, 255, 255, 129, 255, 255, 255, 255,
    ]);
    let lo_b = u128::from_le_bytes([
        127, 127, 0x80, 0x80, 127, 2, 0x80, 0x80, 127, 2, 0x80, 0xff, 127, 0x80, 0xff, 0xff,
    ]);
    let expected_lo_words: [i16; 8] = [32767, -32768, 32767, -32768, 32767, -32768, -255, -510];
    let expected_lo = u128::from_le_bytes(
        expected_lo_words.map(i16::to_le_bytes).as_flattened().try_into().expect("16 bytes"),
    );
    assert_eq!(pmaddubsw_ref_128(lo_a, lo_b), expected_lo);

    // Distinct upper 128-bit lane for VEX.256 independence check.
    let hi_a = u128::from_le_bytes([
        0, 0, 200, 100, 128, 128, 255, 0, 1, 2, 3, 4, 255, 255, 10, 20,
    ]);
    let hi_b = u128::from_le_bytes([
        0x80, 127, 100, 127, 127, 127, 0x80, 127, 0xff, 0xfe, 0xfd, 0xfc, 127, 126, 0x81, 0x7f,
    ]);
    let expected_hi = pmaddubsw_ref_128(hi_a, hi_b);
    let ymm0h_sentinel = xmm(0xdead_beef_cafe_babe_1122_3344_5566_7788);

    // Legacy SSE PMADDUBSW preserves ymm0h and leaves flags untouched.
    let legacy = [0x66, 0x0f, 0x38, 0x04, 0xc1]; // pmaddubsw xmm0, xmm1
    let lifted = lift(&legacy)?;
    assert_eq!(lifted.len, legacy.len());
    let mut state = State::new(lo_a, lo_b, RESET);
    state.ram.regs.insert(RegId(48), ymm0h_sentinel.clone());
    seed_all_flags(&mut state);
    let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut state, 512)?;
    executed(&legacy, exit, &state, expected_lo, lo_b, RESET);
    assert_eq!(state.ram.regs[&RegId(48)], ymm0h_sentinel);
    assert_flags_preserved(&state, "legacy pmaddubsw");

    // Legacy SSE PMADDUBSW memory operand enforces 16-byte alignment (#GP).
    let legacy_mem = [0x66, 0x0f, 0x38, 0x04, 0x00]; // pmaddubsw xmm0, [rax]
    let lifted_legacy_mem = lift(&legacy_mem)?;
    let exec_legacy_mem = Executable::new(&lifted_legacy_mem.function)?;
    let mut unaligned = State::new(lo_a, SRC_UPPER, RESET);
    unaligned.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2001));
    check_trap(&exec_legacy_mem, unaligned, GP)?;

    // VEX.128 VPMADDUBSW zeros ymm0h and accepts unaligned memory operands.
    let vex128_reg = [0xc4, 0xe2, 0x71, 0x04, 0xc2]; // vpmaddubsw xmm0, xmm1, xmm2
    let lifted_v128 = lift(&vex128_reg)?;
    assert_eq!(lifted_v128.len, vex128_reg.len());
    let mut s128 = State::new(UPPER, lo_a, RESET);
    s128.ram.regs.insert(RegId(34), xmm(lo_b));
    s128.ram.regs.insert(RegId(48), ymm0h_sentinel.clone());
    seed_all_flags(&mut s128);
    let exit = Executable::new(&lifted_v128.function)?.start(&[])?.run(&mut s128, 512)?;
    executed(&vex128_reg, exit, &s128, expected_lo, lo_a, RESET);
    assert_eq!(s128.ram.regs[&RegId(48)], xmm(0), "vex128 vpmaddubsw must zero ymm0h");
    assert_flags_preserved(&s128, "vex128 vpmaddubsw");

    let vex128_mem = [0xc4, 0xe2, 0x71, 0x04, 0x00]; // vpmaddubsw xmm0, xmm1, [rax]
    let mut s128m = State::new(UPPER, lo_a, RESET);
    s128m.ram.base = 0x2001;
    s128m.ram.bytes = lo_b.to_le_bytes().to_vec();
    s128m.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2001));
    s128m.ram.regs.insert(RegId(48), ymm0h_sentinel.clone());
    let exit = Executable::new(&lift(&vex128_mem)?.function)?.start(&[])?.run(&mut s128m, 512)?;
    executed(&vex128_mem, exit, &s128m, expected_lo, lo_a, RESET);
    assert_eq!(s128m.ram.regs[&RegId(48)], xmm(0));

    // VEX.256 VPMADDUBSW operates on two independent 128-bit lanes and accepts unaligned memory.
    let vex256_reg = [0xc4, 0xe2, 0x75, 0x04, 0xc2]; // vpmaddubsw ymm0, ymm1, ymm2
    let lifted_v256 = lift(&vex256_reg)?;
    assert_eq!(lifted_v256.len, vex256_reg.len());
    let mut s256 = State::new(UPPER, lo_a, RESET);
    s256.ram.regs.insert(RegId(49), xmm(hi_a));
    s256.ram.regs.insert(RegId(34), xmm(lo_b));
    s256.ram.regs.insert(RegId(50), xmm(hi_b));
    s256.ram.regs.insert(RegId(48), ymm0h_sentinel);
    seed_all_flags(&mut s256);
    let exit = Executable::new(&lifted_v256.function)?.start(&[])?.run(&mut s256, 512)?;
    executed(&vex256_reg, exit, &s256, expected_lo, lo_a, RESET);
    assert_eq!(s256.ram.regs[&RegId(48)], xmm(expected_hi));
    assert_flags_preserved(&s256, "vex256 vpmaddubsw");

    let vex256_mem = [0xc4, 0xe2, 0x75, 0x04, 0x00]; // vpmaddubsw ymm0, ymm1, [rax]
    let mut s256m = State::new(UPPER, lo_a, RESET);
    s256m.ram.regs.insert(RegId(49), xmm(hi_a));
    s256m.ram.base = 0x2001;
    let mut mem_bytes = Vec::with_capacity(32);
    mem_bytes.extend_from_slice(&lo_b.to_le_bytes());
    mem_bytes.extend_from_slice(&hi_b.to_le_bytes());
    s256m.ram.bytes = mem_bytes;
    s256m.ram.regs.insert(RegId(0), Bits::from_u64(Width::B64, 0x2001));
    let exit = Executable::new(&lift(&vex256_mem)?.function)?.start(&[])?.run(&mut s256m, 512)?;
    executed(&vex256_mem, exit, &s256m, expected_lo, lo_a, RESET);
    assert_eq!(s256m.ram.regs[&RegId(48)], xmm(expected_hi));

    // MMX and EVEX forms remain explicitly unsupported.
    for (label, bytes) in [
        ("mmx pmaddubsw", &[0x0fu8, 0x38, 0x04, 0xc1][..]),
        ("evex vpmaddubsw xmm", &[0x62u8, 0xf2, 0x75, 0x08, 0x04, 0xc2][..]),
        ("evex vpmaddubsw ymm", &[0x62u8, 0xf2, 0x75, 0x28, 0x04, 0xc2][..]),
    ] {
        let lifted = lift(bytes)?;
        assert_eq!(lifted.len, bytes.len(), "{label}: decode length");
        check_trap(&Executable::new(&lifted.function)?, State::new(lo_a, lo_b, RESET), TrapReason::Unimplemented)?;
    }
    Ok(())
}
