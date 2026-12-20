use arch_common::{Lifter, Window};
use arch_common::registers::mips::{FCSR, FPR0, MIPS, MIPS_FR1, PC};
use arch_mips::Vr4300;
use ir_core::{
    MemoryContract,
    ast::{Access, Bits, ContextId, Endian, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_cranelift::Native;
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    memory::Ram,
    trace::{Record, Recorder, Request},
};
use ir_passes::optimize_with_contract;

const START: u64 = 0x1000;
const RAM_BASE: u64 = 0x2000;
const S: u32 = 16;
const D: u32 = 17;
const W: u32 = 20;
const L: u32 = 21;
const ADD: u32 = 0;
const SUB: u32 = 1;
const MUL: u32 = 2;
const DIV: u32 = 3;
const SQRT: u32 = 4;
const ABS: u32 = 5;
const MOV: u32 = 6;
const NEG: u32 = 7;
const CVT_S: u32 = 32;
const CVT_D: u32 = 33;
const CVT_W: u32 = 36;
const CVT_L: u32 = 37;
const I: u64 = 1;
const U: u64 = 2;
const O: u64 = 4;
const Z: u64 = 8;
const V: u64 = 16;
const E: u64 = 32;
const CC: u64 = 1 << 23;
const FS: u64 = 1 << 24;
const FPE: TrapReason = TrapReason::Arch(15);
const F2: RegId = fpr(2);
const F4: RegId = fpr(4);
const F6: RegId = fpr(6);
const DEST: u64 = 0x9abc_def0_feed_face;

const fn cause(exceptions: u64) -> u64 {
    exceptions << 12
}
const fn enable(exceptions: u64) -> u64 {
    exceptions << 7
}
const fn flags(exceptions: u64) -> u64 {
    exceptions << 2
}
const fn fpr(reg: u16) -> RegId {
    RegId(FPR0.0 + reg)
}
const fn fp(fmt: u32, funct: u32, fd: u32, fs: u32, ft: u32) -> u32 {
    (0x11 << 26) | (fmt << 21) | (ft << 16) | (fs << 11) | (fd << 6) | funct
}
const fn cmp(fmt: u32, predicate: u32) -> u32 {
    fp(fmt, 0x30 | predicate, 0, 2, 4)
}
const fn branch(tf_likely: u32) -> u32 {
    // BC1{F,T,FL,TL} with target START + 4 + 3*4.
    (0x11 << 26) | (8 << 21) | (tf_likely << 16) | 3
}

fn put(ram: &mut Ram, reg: RegId, value: u64) {
    let width = if reg == FCSR { Width::B32 } else { Width::B64 };
    ram.regs.insert(reg, Bits::from_u64(width, value));
}

fn seed(fs: u64, ft: u64, fcsr: u64) -> Ram {
    let mut ram = Ram {
        base: RAM_BASE,
        bytes: vec![0xa5; 16],
        ..Ram::default()
    };
    for desc in (0..).map(RegId).map_while(|r| Vr4300.register(r)) {
        ram.regs.insert(desc.id, Bits::from_u64(desc.width, 0));
    }
    for (reg, value) in [(PC, START), (F2, fs), (F4, ft), (F6, DEST), (FCSR, fcsr)] {
        put(&mut ram, reg, value);
    }
    ram
}

struct Host(Ram);

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(event, Event::Trap(_)) {
            Ok(None)
        } else {
            self.0.event(event)
        }
    }
}

fn record<'a>(host: &'a mut Host, trace: &'a mut Vec<Record>) -> impl MachineEnv + 'a {
    Recorder::new(host, |event, reply| {
        trace.push(Record::capture(event, reply));
        Ok(())
    })
}

struct Engines<'a> {
    words: &'a [u32],
    context: ContextId,
    eval: Executable<'a>,
    native: Native<'a>,
}

fn lift(
    context: ContextId,
    words: &[u32],
    check: impl FnOnce(&Engines<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let bytes: Vec<_> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
    let lifted = Vr4300.lift(Window {
        address: Address { context, pc: START },
        bytes: &bytes,
    })?;
    assert_eq!(lifted.len, bytes.len(), "encoded bundle {words:08x?}");
    let optimized = optimize_with_contract(&lifted.function, MemoryContract::PreciseFaults)?;
    check(&Engines {
        words,
        context,
        eval: Executable::new(&optimized)?,
        native: Native::compile(&optimized)?,
    })
}

impl Engines<'_> {
    fn jump(&self, pc: u64) -> Exit {
        Exit::IndirectJump(Address {
            context: self.context,
            pc,
        })
    }

    fn run(&self, initial: &Ram, exit: Exit, expected: &Ram) -> Result<Vec<Record>, String> {
        let mut eval_host = Host(initial.clone());
        let mut native_host = Host(initial.clone());
        let mut eval_trace = Vec::new();
        let mut native_trace = Vec::new();
        let reference = self
            .eval
            .start(&[])?
            .run(&mut record(&mut eval_host, &mut eval_trace), 4096);
        let native = self
            .native
            .start(&[])?
            .run(&mut record(&mut native_host, &mut native_trace), 256);
        assert_eq!(native, reference, "backend exit for {:08x?}", self.words);
        assert_eq!(
            native_trace, eval_trace,
            "backend trace for {:08x?}",
            self.words
        );
        assert_eq!(
            native_host.0.regs, eval_host.0.regs,
            "backend registers for {:08x?}",
            self.words
        );
        assert_eq!(
            native_host.0.bytes, eval_host.0.bytes,
            "backend RAM for {:08x?}",
            self.words
        );
        assert_eq!(reference, Ok(exit), "golden exit for {:08x?}", self.words);
        assert_eq!(
            eval_host.0.regs, expected.regs,
            "golden registers for {:08x?}",
            self.words
        );
        assert_eq!(
            eval_host.0.bytes, expected.bytes,
            "golden RAM for {:08x?}",
            self.words
        );
        Ok(eval_trace)
    }

    fn scalar(&self, initial: &Ram, updates: &[(RegId, u64)]) -> Result<Vec<Record>, String> {
        let mut expected = initial.clone();
        put(&mut expected, PC, START + 4);
        for &(reg, value) in updates {
            put(&mut expected, reg, value);
        }
        self.run(initial, self.jump(START + 4), &expected)
    }

    fn trap(&self, initial: &Ram, reason: TrapReason, fcsr: Option<u64>) -> Result<(), String> {
        let mut expected = initial.clone();
        if let Some(value) = fcsr {
            put(&mut expected, FCSR, value);
        }
        let trace = self.run(initial, Exit::Trap(reason), &expected)?;
        let effects: Vec<_> = trace
            .into_iter()
            .filter(|r| !matches!(r.request, Request::ReadReg(..)))
            .collect();
        let mut expected_effects = Vec::new();
        if fcsr.is_some() {
            expected_effects.push(Record {
                request: Request::WriteReg(FCSR, expected.regs[&FCSR].clone()),
                outcome: Ok(None),
            });
        }
        expected_effects.push(Record {
            request: Request::Trap(reason),
            outcome: Ok(None),
        });
        assert_eq!(
            effects, expected_effects,
            "effects before trap for {:08x?}",
            self.words
        );
        Ok(())
    }
}

#[test]
fn cop1_arithmetic_and_bit_operations_in_both_formats() -> Result<(), String> {
    let cases = [
        // 6 op 2; sqrt(9); abs(-6); mov(-6); neg(6).
        (
            ADD,
            0x40c0_0000,
            0x4100_0000,
            0x4018_0000_0000_0000,
            0x4020_0000_0000_0000,
        ),
        (
            SUB,
            0x40c0_0000,
            0x4080_0000,
            0x4018_0000_0000_0000,
            0x4010_0000_0000_0000,
        ),
        (
            MUL,
            0x40c0_0000,
            0x4140_0000,
            0x4018_0000_0000_0000,
            0x4028_0000_0000_0000,
        ),
        (
            DIV,
            0x40c0_0000,
            0x4040_0000,
            0x4018_0000_0000_0000,
            0x4008_0000_0000_0000,
        ),
        (
            SQRT,
            0x4110_0000,
            0x4040_0000,
            0x4022_0000_0000_0000,
            0x4008_0000_0000_0000,
        ),
        (
            ABS,
            0xc0c0_0000,
            0x40c0_0000,
            0xc018_0000_0000_0000,
            0x4018_0000_0000_0000,
        ),
        (
            MOV,
            0xc0c0_0000,
            0x7777_7777_c0c0_0000,
            0xc018_0000_0000_0000,
            0xc018_0000_0000_0000,
        ),
        (
            NEG,
            0x40c0_0000,
            0xc0c0_0000,
            0x4018_0000_0000_0000,
            0xc018_0000_0000_0000,
        ),
    ];
    for (op, sf, sr, df, dr) in cases {
        for (fmt, a, b, result) in [
            (S, 0x7777_7777_0000_0000 | sf, 0xaaaa_aaaa_4000_0000, sr),
            (D, df, 0x4000_0000_0000_0000, dr),
        ] {
            let sticky = CC | flags(O) | 3;
            let initial = seed(a, b, sticky | cause(Z));
            let fcsr = if op == MOV { sticky | cause(Z) } else { sticky };
            lift(
                MIPS,
                &[fp(fmt, op, 6, 2, if op <= DIV { 4 } else { 0 })],
                |engines| {
                    engines.scalar(&initial, &[(F6, result), (FCSR, fcsr)])?;
                    Ok(())
                },
            )?;
        }
    }
    Ok(())
}

#[test]
fn mips_rounding_modes_round_positive_and_negative_halfway_values() -> Result<(), String> {
    for (fmt, sign, one, half_ulp) in [
        (S, 0x8000_0000, 0x3f80_0000, 0x3380_0000),
        (
            D,
            0x8000_0000_0000_0000,
            0x3ff0_0000_0000_0000,
            0x3ca0_0000_0000_0000,
        ),
    ] {
        lift(MIPS, &[fp(fmt, ADD, 6, 2, 4)], |engines| {
            for (sgn, away_mode) in [(0, 2), (sign, 3)] {
                for rm in 0..4 {
                    let fcsr = CC | flags(Z) | rm;
                    let initial = seed(sgn | one, sgn | half_ulp, fcsr | cause(V));
                    let result = sgn | (one + u64::from(rm == away_mode));
                    engines.scalar(
                        &initial,
                        &[(F6, result), (FCSR, fcsr | cause(I) | flags(I))],
                    )?;
                }
            }
            let fcsr = CC | flags(Z) | enable(I) | 2;
            engines.trap(
                &seed(one, half_ulp, fcsr | cause(V)),
                FPE,
                Some(fcsr | cause(I)),
            )
        })?;
    }
    Ok(())
}

#[test]
fn cop1_cross_format_and_signed_integer_conversions() -> Result<(), String> {
    for (src, op, a, rm, result, exceptions) in [
        (S, CVT_D, 0x8123_4567_bfc0_0000, 0, 0xbff8_0000_0000_0000, 0), // -1.5
        (D, CVT_S, 0x3ff0_0000_1000_0000, 0, 0x3f80_0000, I),           // 1 + 2^-24, RN
        (D, CVT_S, 0x3ff0_0000_1000_0000, 2, 0x3f80_0001, I),           // 1 + 2^-24, RP
        (W, CVT_S, 0x0123_4567_ffff_fffd, 0, 0xc040_0000, 0),           // -3
        (W, CVT_D, 0x0123_4567_ffff_fffd, 0, 0xc008_0000_0000_0000, 0),
        (L, CVT_S, 0x0100_0001, 2, 0x4b80_0001, I), // 2^24 + 1, RP
        (L, CVT_D, 0xffff_ffff_ffff_fffd, 0, 0xc008_0000_0000_0000, 0),
        (S, CVT_L, 0xc040_0000, 0, 0xffff_ffff_ffff_fffd, 0),
        (D, CVT_W, 0xc008_0000_0000_0000, 0, 0xffff_fffd, 0),
        (D, CVT_L, 0x433f_ffff_ffff_ffff, 0, 0x001f_ffff_ffff_ffff, 0), // 2^53 - 1
        (L, CVT_D, 0xff80_0000_0000_0000, 0, 0xc360_0000_0000_0000, 0), // -2^55
    ] {
        lift(MIPS, &[fp(src, op, 6, 2, 0)], |engines| {
            let fcsr = flags(Z) | rm;
            engines.scalar(
                &seed(a, 0, fcsr | cause(V)),
                &[
                    (F6, result),
                    (FCSR, fcsr | cause(exceptions) | flags(exceptions)),
                ],
            )?;
            Ok(())
        })?;
    }
    for (fmt, src, op, result_mask, overflow) in [
        (S, 0xc020_0000, CVT_W, 0xffff_ffff, 0x4f00_0000), // -2.5 / +2^31
        (
            D,
            0xc004_0000_0000_0000,
            CVT_L,
            u64::MAX,
            0x4340_0000_0000_0000,
        ), // -2.5 / +2^53 (VR4300 limit)
    ] {
        lift(MIPS, &[fp(fmt, op, 6, 2, 0)], |engines| {
            for (rm, integer) in [(0, -2i64), (1, -2), (2, -2), (3, -3)] {
                engines.scalar(
                    &seed(src, 0, rm),
                    &[
                        (F6, integer as u64 & result_mask),
                        (FCSR, rm | flags(I) | cause(I)),
                    ],
                )?;
            }
            let special = if fmt == S {
                [0x7f80_0000, 0x7fc0_0001]
            } else {
                [0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0001]
            };
            for value in [overflow, special[0], special[1]] {
                engines.trap(
                    &seed(value, 0, flags(I) | cause(V)),
                    FPE,
                    Some(flags(I) | cause(E)),
                )?;
            }
            Ok(())
        })?;
    }
    lift(MIPS, &[fp(L, CVT_D, 6, 2, 0)], |engines| {
        engines.trap(&seed(0x0080_0000_0000_0000, 0, 0), FPE, Some(cause(E))) // +2^55
    })
}

#[test]
fn cop1_fixed_integer_conversions_ignore_fcsr_rounding() -> Result<(), String> {
    for (fmt, positive, negative) in [
        (S, 0x4060_0000, 0xc060_0000),
        (D, 0x400c_0000_0000_0000, 0xc00c_0000_0000_0000),
    ] {
        for (first, mask) in [(8, u64::MAX), (12, 0xffff_ffff)] {
            // ROUND uses nearest/even; TRUNC toward zero; CEIL toward +inf; FLOOR toward -inf.
            for (offset, p, n) in [(0, 4i64, -4i64), (1, 3, -3), (2, 4, -3), (3, 3, -4)] {
                lift(MIPS, &[fp(fmt, first + offset, 6, 2, 0)], |engines| {
                    for (src, result, rm) in [
                        (positive, p, if p == 3 { 2 } else { 3 }),
                        (negative, n, if n == -3 { 3 } else { 2 }),
                    ] {
                        engines.scalar(
                            &seed(src, 0, rm),
                            &[(F6, result as u64 & mask), (FCSR, rm | flags(I) | cause(I))],
                        )?;
                    }
                    Ok(())
                })?;
            }
        }
    }
    Ok(())
}

#[test]
fn ieee_causes_sticky_flags_and_enables_control_result_commit() -> Result<(), String> {
    lift(MIPS, &[fp(D, DIV, 6, 2, 4)], |engines| {
        let fcsr = CC | flags(V);
        let initial = seed(
            0x3ff0_0000_0000_0000,
            0x8000_0000_0000_0000,
            fcsr | cause(I),
        );
        engines.scalar(
            &initial,
            &[
                (F6, 0xfff0_0000_0000_0000),
                (FCSR, fcsr | flags(Z) | cause(Z)),
            ],
        )?;
        let enabled = fcsr | enable(Z);
        engines.trap(
            &seed(0x3ff0_0000_0000_0000, 0, enabled),
            FPE,
            Some(enabled | cause(Z)),
        )
    })?;
    lift(MIPS, &[fp(S, MUL, 6, 2, 4)], |engines| {
        let max = 0x7f7f_ffff;
        for (rm, result) in [(0, 0x7f80_0000), (1, max), (2, 0x7f80_0000), (3, max)] {
            let fcsr = flags(V) | rm;
            engines.scalar(
                &seed(max, 0x4000_0000, fcsr),
                &[(F6, result), (FCSR, fcsr | flags(O | I) | cause(O | I))],
            )?;
        }
        for enabled in [enable(O), enable(I)] {
            engines.trap(
                &seed(max, 0x4000_0000, enabled | flags(Z)),
                FPE,
                Some(enabled | flags(Z) | cause(O | I)),
            )?;
        }
        Ok(())
    })
}

#[test]
fn subnormals_are_catchable_and_fs_flushes_by_result_sign_and_mode() -> Result<(), String> {
    for (fmt, sign, min_normal, half) in [
        (S, 0x8000_0000, 0x0080_0000, 0x3f00_0000),
        (
            D,
            0x8000_0000_0000_0000,
            0x0010_0000_0000_0000,
            0x3fe0_0000_0000_0000,
        ),
    ] {
        lift(MIPS, &[fp(fmt, MUL, 6, 2, 4)], |engines| {
            let sticky = CC | flags(Z);
            let subnormal_trap = TrapReason::FpSubnormal;
            // FS cannot legalize a subnormal source.
            engines.trap(
                &seed(1, half, sticky | FS | cause(V)),
                subnormal_trap,
                Some(sticky | FS | cause(E)),
            )?;
            for control in [0, FS | enable(I), FS | enable(U)] {
                let fcsr = sticky | control;
                engines.trap(
                    &seed(min_normal, half, fcsr | cause(V)),
                    subnormal_trap,
                    Some(fcsr | cause(E)),
                )?;
            }
            for (sgn, away_mode) in [(0, 2), (sign, 3)] {
                for rm in 0..4 {
                    let fcsr = sticky | FS | rm;
                    let result = sgn | if rm == away_mode { min_normal } else { 0 };
                    engines.scalar(
                        &seed(sgn | min_normal, half, fcsr | cause(V)),
                        &[(F6, result), (FCSR, fcsr | flags(U | I) | cause(U | I))],
                    )?;
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn legacy_nan_encodings_and_invalid_operation() -> Result<(), String> {
    for (fmt, one, minus_one, qnan, snan, default_nan) in [
        (
            S,
            0x3f80_0000,
            0xbf80_0000,
            0x7f80_0123,
            0x7fc0_0123,
            0x7fbf_ffff,
        ),
        (
            D,
            0x3ff0_0000_0000_0000,
            0xbff0_0000_0000_0000,
            0x7ff0_0000_0000_0123,
            0x7ff8_0000_0000_0123,
            0x7ff7_ffff_ffff_ffff,
        ),
    ] {
        let sticky = CC | flags(Z);
        lift(MIPS, &[fp(fmt, ADD, 6, 2, 4)], |engines| {
            engines.trap(
                &seed(qnan, one, sticky | cause(Z)),
                FPE,
                Some(sticky | cause(E)),
            )?;
            engines.scalar(
                &seed(one, snan, sticky),
                &[(F6, default_nan), (FCSR, sticky | cause(V) | flags(V))],
            )?;
            let enabled = sticky | enable(V);
            engines.trap(&seed(snan, one, enabled), FPE, Some(enabled | cause(V)))
        })?;
        lift(MIPS, &[fp(fmt, SQRT, 6, 2, 0)], |engines| {
            engines.scalar(
                &seed(minus_one, 0, sticky),
                &[(F6, default_nan), (FCSR, sticky | cause(V) | flags(V))],
            )?;
            Ok(())
        })?;
        for op in [ABS, NEG] {
            lift(MIPS, &[fp(fmt, op, 6, 2, 0)], |engines| {
                engines.trap(&seed(qnan, 0, sticky), FPE, Some(sticky | cause(E)))?;
                engines.scalar(
                    &seed(snan, 0, sticky),
                    &[(F6, default_nan), (FCSR, sticky | cause(V) | flags(V))],
                )?;
                Ok(())
            })?;
        }
        lift(MIPS, &[fp(fmt, MOV, 6, 2, 0)], |engines| {
            let fcsr = sticky | cause(V) | enable(I);
            for value in [qnan, snan, 1] {
                engines.scalar(&seed(value, 0, fcsr), &[(F6, value)])?;
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn cop1_comparison_predicates_use_order_unordered_and_signaling_bits() -> Result<(), String> {
    for (fmt, sign, one, qnan, snan) in [
        (S, 0x8000_0000, 0x3f80_0000, 0x7f80_0123, 0x7fc0_0123),
        (
            D,
            0x8000_0000_0000_0000,
            0x3ff0_0000_0000_0000,
            0x7ff0_0000_0000_0123,
            0x7ff8_0000_0000_0123,
        ),
    ] {
        for predicate in 0..16 {
            lift(MIPS, &[cmp(fmt, predicate)], |engines| {
                for (a, b, relation) in [
                    (0, sign, 2),
                    (sign | one, one, 4),
                    (one, 0, 0),
                    (0, 1, 4),
                    (qnan, one, 1),
                ] {
                    let invalid = relation == 1 && predicate & 8 != 0;
                    let condition = if predicate & relation != 0 { CC } else { 0 };
                    let exceptions = if invalid { cause(V) | flags(V) } else { 0 };
                    let sticky = flags(Z);
                    // Start with the opposite FCC bit and a stale cause to require both updates.
                    let initial = seed(a, b, sticky | (condition ^ CC) | cause(O));
                    engines.scalar(&initial, &[(FCSR, sticky | condition | exceptions)])?;
                }
                Ok(())
            })?;
        }
        lift(MIPS, &[cmp(fmt, 2)], |engines| {
            let fcsr = CC | flags(Z);
            engines.scalar(
                &seed(snan, one, fcsr),
                &[(FCSR, flags(Z) | flags(V) | cause(V))],
            )?;
            let enabled = fcsr | enable(V);
            engines.trap(&seed(snan, one, enabled), FPE, Some(enabled | cause(V)))
        })?;
    }
    Ok(())
}

#[test]
fn cop1_branches_snapshot_fcc_before_slot_and_likely_annuls_it() -> Result<(), String> {
    for encoding in 0..4 {
        let likely = encoding & 2 != 0;
        let branch_true = encoding & 1 != 0;
        lift(MIPS, &[branch(encoding), cmp(S, 2)], |engines| {
            for condition in [false, true] {
                let (a, b) = if condition { (0, 0x3f80_0000) } else { (0, 0) };
                let fcsr = if condition { CC } else { 0 };
                let initial = seed(a, b, fcsr | cause(I));
                let taken = condition == branch_true;
                let annul = likely && !taken;
                let target = START + if taken { 16 } else { 8 };
                let mut expected = initial.clone();
                put(&mut expected, PC, target);
                if !annul {
                    put(&mut expected, FCSR, fcsr ^ CC);
                }
                let trace = engines.run(&initial, engines.jump(target), &expected)?;
                if annul {
                    assert!(!trace.iter().any(|r| matches!(
                        r.request,
                        Request::ReadReg(F2 | F4, _) | Request::WriteReg(FCSR, _)
                    )));
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn cop1_likely_slot_preserves_ram_and_trap_order() -> Result<(), String> {
    // BC1TL; SDC1 $f2,8($at). The taken slot emits an actual big-endian memory event.
    let store = (0x3d << 26) | (1 << 21) | (2 << 16) | 8;
    lift(MIPS, &[branch(3), store], |engines| {
        let data = 0x4009_21fb_5444_2d18_u64;
        let mut initial = seed(data, 0, 0);
        // Deliberately misaligned. The annulled slot must not check or access this address.
        put(&mut initial, RegId(1), RAM_BASE + 1);
        let mut expected = initial.clone();
        put(&mut expected, PC, START + 8);
        let trace = engines.run(&initial, engines.jump(START + 8), &expected)?;
        assert!(!trace.iter().any(|r| matches!(
            r.request,
            Request::ReadMem(..) | Request::WriteMem(..) | Request::Trap(_)
        )));

        put(&mut initial, FCSR, CC);
        let mut expected = initial.clone();
        put(&mut expected, PC, START + 4);
        let trace = engines.run(&initial, Exit::Trap(TrapReason::Arch(5)), &expected)?;
        assert!(matches!(
            trace.last().map(|r| &r.request),
            Some(Request::Trap(TrapReason::Arch(5)))
        ));
        assert!(
            !trace
                .iter()
                .any(|r| matches!(r.request, Request::WriteMem(..)))
        );

        put(&mut initial, RegId(1), RAM_BASE);
        let mut expected = initial.clone();
        put(&mut expected, PC, START + 16);
        expected.bytes[8..].copy_from_slice(&data.to_be_bytes());
        let trace = engines.run(&initial, engines.jump(START + 16), &expected)?;
        let writes: Vec<_> = trace
            .iter()
            .filter(|r| matches!(r.request, Request::WriteMem(..)))
            .collect();
        assert_eq!(
            writes,
            [&Record {
                request: Request::WriteMem(
                    RAM_BASE + 8,
                    Access {
                        width: Width::B64,
                        endian: Endian::Big,
                        align: 8
                    },
                    Bits::from_u64(Width::B64, data)
                ),
                outcome: Ok(None),
            }]
        );
        Ok(())
    })
}

#[test]
fn fr1_odd_registers_are_independent_and_invalid_format_latches_cause() -> Result<(), String> {
    for (fmt, a, b, result) in [
        (S, 0xffff_ffff_3fc0_0000, 0xdead_beef_4000_0000, 0x4060_0000),
        (
            D,
            0x3ff8_0000_0000_0000,
            0x4000_0000_0000_0000,
            0x400c_0000_0000_0000,
        ),
    ] {
        let word = fp(fmt, ADD, 7, 3, 5);
        let fcsr = CC | flags(Z);
        let mut initial = seed(0x9999_0000_0000_0000, 0x8888_0000_0000_0000, fcsr);
        for (reg, value) in [(fpr(3), a), (fpr(5), b), (fpr(7), DEST)] {
            put(&mut initial, reg, value);
        }
        lift(MIPS_FR1, &[word], |engines| {
            engines.scalar(&initial, &[(fpr(7), result)])?;
            Ok(())
        })?;
        for (fd, fs, ft) in [(7, 2, 4), (6, 3, 4), (6, 2, 5)] {
            lift(MIPS, &[fp(fmt, ADD, fd, fs, ft)], |engines| {
                engines.trap(&initial, TrapReason::Unimplemented, None)
            })?;
        }
    }
    // MOV.S copies the entire physical cell, unlike the zero-extended arithmetic result.
    let mut initial = seed(0, 0, CC | cause(Z));
    let payload = 0xdead_beef_3fc0_0000;
    put(&mut initial, fpr(3), payload);
    lift(MIPS_FR1, &[fp(S, MOV, 7, 3, 0)], |engines| {
        engines.scalar(&initial, &[(fpr(7), payload)])?;
        Ok(())
    })?;
    lift(MIPS, &[fp(S, CVT_S, 6, 2, 0)], |engines| {
        let fcsr = CC | flags(I);
        engines.trap(
            &seed(0x3f80_0000, 0, fcsr | cause(V)),
            FPE,
            Some(fcsr | cause(E)),
        )
    })
}
