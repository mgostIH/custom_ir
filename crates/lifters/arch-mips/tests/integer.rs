mod common;

use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::mips::{HI, LO, MIPS, PC};
use arch_mips::{UNPREDICTABLE_HI, UNPREDICTABLE_LO, Vr4300};
use common::run;
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram, trace::Request};

const BASE: u64 = 0x1000;
const NEXT: u64 = BASE + 4;
const ZERO: RegId = RegId(0);
const DEST: RegId = RegId(3);
const SENTINEL: u64 = 0x0123_4567_89ab_cdef;
const MIN32: u64 = i32::MIN as i64 as u64;
const MAX32: u64 = i32::MAX as u64;
const MIN64: u64 = i64::MIN as u64;
const MAX64: u64 = i64::MAX as u64;

fn r(fun: u32, rs: u32, rt: u32, rd: u32, sa: u32) -> u32 {
    rs << 21 | rt << 16 | rd << 11 | sa << 6 | fun
}

fn i(op: u32, rs: u32, rt: u32, imm: u16) -> u32 {
    op << 26 | rs << 21 | rt << 16 | u32::from(imm)
}

fn bits(n: u64) -> Bits {
    Bits::from_u64(Width::B64, n)
}

fn reg(ram: &Ram, id: RegId) -> u64 {
    ram.regs[&id].low_u64()
}

fn next() -> Exit {
    Exit::IndirectJump(Address {
        context: MIPS,
        pc: NEXT,
    })
}

fn lift(word: u32) -> Result<Lifted, String> {
    Vr4300.lift(Window {
        address: Address {
            context: MIPS,
            pc: BASE,
        },
        bytes: &word.to_be_bytes(),
    })
}

fn expect_gpr(word: u32, left: u64, right: u64, expected: u64) -> Result<(), String> {
    let (exit, ram) = run(&[word], &[(1, left), (2, right), (3, SENTINEL)], &[])?;
    assert_eq!(exit, next(), "{word:08x}");
    assert_eq!(reg(&ram, DEST), expected, "{word:08x}");
    assert_eq!(reg(&ram, PC), NEXT, "{word:08x}");
    Ok(())
}

#[test]
fn word_and_doubleword_add_sub_use_their_own_width() -> Result<(), String> {
    for (word, l, rhs, expected) in [
        (r(0x20, 1, 2, 3, 0), MAX32, 0, MAX32),                 // ADD
        (r(0x21, 1, 2, 3, 0), MAX32, 1, MIN32),                 // ADDU
        (r(0x22, 1, 2, 3, 0), 0, 1, u64::MAX),                  // SUB
        (r(0x23, 1, 2, 3, 0), MIN32, 1, MAX32),                 // SUBU
        (r(0x2c, 1, 2, 3, 0), MAX32, 1, 0x8000_0000),           // DADD
        (r(0x2d, 1, 2, 3, 0), MAX64, 1, MIN64),                 // DADDU
        (r(0x2e, 1, 2, 3, 0), 0x1_0000_0000, 1, 0xffff_ffff),   // DSUB
        (r(0x2f, 1, 2, 3, 0), MIN64, 1, MAX64),                 // DSUBU
        (i(0x08, 1, 3, 0xffff), 0, 0, u64::MAX),                // ADDI
        (i(0x09, 1, 3, 0x8000), MIN32, 0, 0x7fff_8000),         // ADDIU
        (i(0x18, 1, 3, 0xffff), 0x1_0000_0000, 0, 0xffff_ffff), // DADDI
        (i(0x19, 1, 3, 1), MAX64, 0, MIN64),                    // DADDIU
    ] {
        expect_gpr(word, l, rhs, expected)?;
    }
    let (exit, ram) = run(&[r(0x21, 1, 2, 1, 0)], &[(1, MAX32), (2, 1)], &[])?;
    assert_eq!(exit, next());
    assert_eq!(reg(&ram, RegId(1)), MIN32);
    Ok(())
}

#[test]
fn signed_overflow_traps_before_destination_or_pc_write() -> Result<(), String> {
    for (word, left, right) in [
        (r(0x20, 1, 2, 3, 0), MAX32, 1),
        (r(0x20, 1, 2, 3, 0), MIN32, u64::MAX),
        (r(0x20, 1, 2, 0, 0), MAX32, 1), // Trapping instruction still executes for $zero.
        (r(0x22, 1, 2, 3, 0), MIN32, 1),
        (r(0x22, 1, 2, 3, 0), MAX32, u64::MAX),
        (r(0x2c, 1, 2, 3, 0), MAX64, 1),
        (r(0x2c, 1, 2, 3, 0), MIN64, u64::MAX),
        (r(0x2e, 1, 2, 3, 0), MIN64, 1),
        (r(0x2e, 1, 2, 3, 0), MAX64, u64::MAX),
        (i(0x08, 1, 3, 1), MAX32, 0),
        (i(0x08, 1, 0, 0xffff), MIN32, 0),
        (i(0x18, 1, 3, 1), MAX64, 0),
        (i(0x18, 1, 3, 0xffff), MIN64, 0),
    ] {
        let mut host = Host::new(&[(1, left), (2, right), (3, SENTINEL)]);
        assert_eq!(
            host.execute(word)?,
            Exit::Trap(TrapReason::Arch(12)),
            "{word:08x}"
        );
        assert_eq!(reg(&host.ram, DEST), SENTINEL);
        assert_eq!(reg(&host.ram, PC), BASE);
        assert_eq!(
            host.events.last(),
            Some(&Request::Trap(TrapReason::Arch(12)))
        );
        assert!(
            !host
                .events
                .iter()
                .any(|e| matches!(e, Request::WriteReg(..)))
        );
    }
    Ok(())
}

#[test]
fn logic_and_comparison_immediate_extension_is_operation_specific() -> Result<(), String> {
    let l = 0xf0f0_1111_8000_8001;
    let rhs = 0x0ff0_2222_8001_1001;
    for (word, l, rhs, expected) in [
        (r(0x24, 1, 2, 3, 0), l, rhs, l & rhs),
        (r(0x25, 1, 2, 3, 0), l, rhs, l | rhs),
        (r(0x26, 1, 2, 3, 0), l, rhs, l ^ rhs),
        (r(0x27, 1, 2, 3, 0), l, rhs, !(l | rhs)),
        (r(0x2a, 1, 2, 3, 0), MIN64, 1, 1),
        (r(0x2b, 1, 2, 3, 0), MIN64, 1, 0),
        (r(0x2b, 1, 2, 3, 0), 1, MIN64, 1),
        (i(0x0a, 1, 3, 0xffff), 0, 0, 0),
        (i(0x0a, 1, 3, 0x8000), MIN64, 0, 1),
        (i(0x0b, 1, 3, 0xffff), 0x1_0000_0000, 0, 1),
        (i(0x0b, 1, 3, 0xffff), u64::MAX, 0, 0),
        (i(0x0c, 1, 3, 0xf00f), l, 0, l & 0xf00f),
        (i(0x0d, 1, 3, 0xf00f), l, 0, l | 0xf00f),
        (i(0x0e, 1, 3, 0xf00f), l, 0, l ^ 0xf00f),
        (i(0x0f, 0, 3, 0x8001), 0, 0, 0xffff_ffff_8001_0000),
    ] {
        expect_gpr(word, l, rhs, expected)?;
    }
    Ok(())
}

#[test]
fn shifts_sign_extend_words_and_mask_register_counts() -> Result<(), String> {
    let data = 0x8000_0000_8000_0001;
    let count = 0xfedc_ba98_7654_3261; // 1 mod 32, 33 mod 64.
    for (word, expected) in [
        (r(0x00, 0, 2, 3, 1), 2),
        (r(0x02, 0, 2, 3, 0), 0xffff_ffff_8000_0001),
        (r(0x02, 0, 2, 3, 1), 0x4000_0000),
        (r(0x03, 0, 2, 3, 1), 0xffff_ffff_c000_0000),
        (r(0x04, 1, 2, 3, 0), 2),
        (r(0x06, 1, 2, 3, 0), 0x4000_0000),
        (r(0x07, 1, 2, 3, 0), 0xffff_ffff_c000_0000),
        (r(0x38, 0, 2, 3, 1), 0x0000_0001_0000_0002),
        (r(0x3a, 0, 2, 3, 1), 0x4000_0000_4000_0000),
        (r(0x3b, 0, 2, 3, 1), 0xc000_0000_4000_0000),
        (r(0x3c, 0, 2, 3, 1), 0x0000_0002_0000_0000),
        (r(0x3e, 0, 2, 3, 1), 0x4000_0000),
        (r(0x3f, 0, 2, 3, 1), 0xffff_ffff_c000_0000),
        (r(0x3c, 0, 2, 3, 31), MIN64),
        (r(0x14, 1, 2, 3, 0), 0x0000_0002_0000_0000),
        (r(0x16, 1, 2, 3, 0), 0x4000_0000),
        (r(0x17, 1, 2, 3, 0), 0xffff_ffff_c000_0000),
    ] {
        expect_gpr(word, count, data, expected)?;
    }
    Ok(())
}

#[test]
fn hilo_moves_transfer_all_64_bits() -> Result<(), String> {
    let hi = 0xfedc_ba98_7654_3210;
    let lo = 0x0123_4567_89ab_cdef;
    let regs = [(1, SENTINEL), (HI.0, hi), (LO.0, lo)];
    for (fun, expected_hi, expected_lo, expected_dst) in [
        (0x10, hi, lo, hi),      // MFHI
        (0x11, SENTINEL, lo, 0), // MTHI
        (0x12, hi, lo, lo),      // MFLO
        (0x13, hi, SENTINEL, 0), // MTLO
    ] {
        let word = if fun & 1 == 0 {
            r(fun, 0, 0, 3, 0)
        } else {
            r(fun, 1, 0, 0, 0)
        };
        let (exit, ram) = run(&[word], &regs, &[])?;
        assert_eq!(exit, next());
        assert_eq!(reg(&ram, HI), expected_hi);
        assert_eq!(reg(&ram, LO), expected_lo);
        assert_eq!(reg(&ram, DEST), expected_dst);
    }
    Ok(())
}

#[test]
fn multiply_and_defined_divide_write_the_right_halves() -> Result<(), String> {
    let neg = |n: u64| n.wrapping_neg();
    for (fun, l, rhs, hi, lo) in [
        (0x18, neg(2), 3, u64::MAX, neg(6)),
        (0x19, u64::MAX, u64::MAX, neg(2), 1),
        (0x19, u64::MAX, 1, 0, u64::MAX),
        (0x1c, neg(2), 3, u64::MAX, neg(6)),
        (0x1c, MIN64, 2, u64::MAX, 0),
        (0x1d, u64::MAX, u64::MAX, neg(2), 1),
        (0x1a, neg(7), 3, neg(1), neg(2)),
        (0x1a, 7, neg(3), 1, neg(2)),
        (0x1a, MIN32, 1, 0, MIN32),
        (0x1b, u64::MAX, 1, 0, u64::MAX),
        (0x1b, MIN32, u64::MAX, MIN32, 0),
        (0x1e, neg(7), 3, neg(1), neg(2)),
        (0x1e, MIN64, 1, 0, MIN64),
        (0x1f, u64::MAX, MIN64, MAX64, 1),
    ] {
        // The bare RAM host rejects all ReadInputs; a defined result must not need one.
        let (exit, ram) = run(&[r(fun, 1, 2, 0, 0)], &[(1, l), (2, rhs)], &[])?;
        assert_eq!(exit, next());
        assert_eq!(reg(&ram, HI), hi, "function {fun:#x}: HI");
        assert_eq!(reg(&ram, LO), lo, "function {fun:#x}: LO");
    }
    Ok(())
}

struct Host {
    ram: Ram,
    hi: Option<u64>,
    lo: Option<u64>,
    events: Vec<Request>,
}

impl Host {
    fn new(regs: &[(u16, u64)]) -> Self {
        let mut ram = Ram::default();
        ram.regs.insert(PC, bits(BASE));
        ram.regs
            .extend(regs.iter().map(|&(r, n)| (RegId(r), bits(n))));
        Self {
            ram,
            hi: None,
            lo: None,
            events: Vec::new(),
        }
    }

    fn execute(&mut self, word: u32) -> Result<Exit, String> {
        let unit = lift(word)?;
        Executable::new(&unit.function)?.start(&[])?.run(self, 128)
    }
}

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        self.events.push(event.into());
        if matches!(event, Event::Trap(_)) {
            Ok(None)
        } else if event == Event::ReadInput(UNPREDICTABLE_HI, Width::B64) {
            self.hi
                .map(bits)
                .map(Some)
                .ok_or_else(|| "HI input rejected".into())
        } else if event == Event::ReadInput(UNPREDICTABLE_LO, Width::B64) {
            self.lo
                .map(bits)
                .map(Some)
                .ok_or_else(|| "LO input rejected".into())
        } else {
            self.ram.event(event)
        }
    }
}

#[test]
fn exceptional_division_gets_both_host_inputs_before_writing() -> Result<(), String> {
    let hi = 0x1234_5678_89ab_cdef;
    let lo = 0xfedc_ba98_7654_3210;
    for (fun, l, rhs) in [
        (0x1a, 7, 0),
        (0x1b, 7, 0),
        (0x1e, 7, 0),
        (0x1f, 7, 0),
        (0x1a, MIN32, u64::MAX),
        (0x1e, MIN64, u64::MAX),
    ] {
        let mut host = Host::new(&[(1, l), (2, rhs)]);
        host.hi = Some(hi);
        host.lo = Some(lo);
        assert_eq!(host.execute(r(fun, 1, 2, 0, 0))?, next());
        assert_eq!(
            host.events,
            [
                Request::ReadReg(RegId(1), Width::B64),
                Request::ReadReg(RegId(2), Width::B64),
                Request::ReadInput(UNPREDICTABLE_HI, Width::B64),
                Request::ReadInput(UNPREDICTABLE_LO, Width::B64),
                Request::WriteReg(HI, bits(hi)),
                Request::WriteReg(LO, bits(lo)),
                Request::WriteReg(PC, bits(NEXT)),
            ],
            "function {fun:#x}"
        );
    }

    let mut host = Host::new(&[(1, 7), (HI.0, 42), (LO.0, 43)]);
    host.hi = Some(hi);
    let error = host
        .execute(r(0x1f, 1, 0, 0, 0))
        .expect_err("missing LO reply must fail");
    assert!(error.contains("LO input rejected"), "{error}");
    assert_eq!(reg(&host.ram, HI), 42);
    assert_eq!(reg(&host.ram, LO), 43);
    assert_eq!(reg(&host.ram, PC), BASE);
    assert_eq!(
        host.events.last(),
        Some(&Request::ReadInput(UNPREDICTABLE_LO, Width::B64))
    );
    Ok(())
}

#[test]
fn syscall_break_sync_and_zero_register_have_exact_events() -> Result<(), String> {
    for (word, exc) in [(0x03ff_ffcc, 8), (0x03ff_ffcd, 9)] {
        let mut host = Host::new(&[]);
        assert_eq!(host.execute(word)?, Exit::Trap(TrapReason::Arch(exc)));
        assert_eq!(host.events, [Request::Trap(TrapReason::Arch(exc))]);
        assert_eq!(reg(&host.ram, PC), BASE);
    }

    let mut sync = Host::new(&[]);
    assert_eq!(sync.execute(0x0000_000f)?, next());
    assert_eq!(
        sync.events,
        [
            Request::Barrier(BarrierReason::Fence),
            Request::WriteReg(PC, bits(NEXT))
        ]
    );

    for word in [0, r(0x25, 1, 2, 0, 0), i(0x0f, 0, 0, 0x1234)] {
        let mut discard = Host::new(&[(ZERO.0, SENTINEL)]);
        assert_eq!(discard.execute(word)?, next());
        assert_eq!(discard.events, [Request::WriteReg(PC, bits(NEXT))]);
        assert_eq!(reg(&discard.ram, ZERO), SENTINEL);
    }
    let mut source = Host::new(&[(ZERO.0, SENTINEL)]);
    assert_eq!(source.execute(i(0x09, 0, 3, 7))?, next());
    assert_eq!(
        source.events,
        [
            Request::WriteReg(DEST, bits(7)),
            Request::WriteReg(PC, bits(NEXT))
        ]
    );
    Ok(())
}

#[test]
fn conditional_traps_use_full_width_and_sign_extend_immediates() -> Result<(), String> {
    for (selector, l, rhs, taken) in [
        (0, u64::MAX, 1, false), // TGE
        (0, 1, 1, true),
        (1, 1, -1, false), // TGEU
        (1, u64::MAX, 1, true),
        (2, 1, 1, false), // TLT
        (2, MIN64, 1, true),
        (3, u64::MAX, 1, false), // TLTU
        (3, 1, -1, true),
        (4, 0x1_0000_0000, 0, false), // TEQ
        (4, u64::MAX, -1, true),
        (6, 1, 1, false), // TNE
        (6, 0x1_0000_0000, 0, true),
    ] {
        let rhs = i64::from(rhs) as u64;
        for word in [
            r(0x30 + selector, 1, 2, 31, 31),
            i(1, 1, 0x08 + selector, rhs as u16),
        ] {
            let (exit, ram) = run(&[word], &[(1, l), (2, rhs)], &[])?;
            assert_eq!(
                exit,
                if taken {
                    Exit::Trap(TrapReason::Arch(13))
                } else {
                    next()
                },
                "{word:08x}"
            );
            assert_eq!(reg(&ram, PC), if taken { BASE } else { NEXT }, "{word:08x}");
        }
    }
    Ok(())
}

#[test]
fn reserved_fields_never_decode_as_integer_operations() -> Result<(), String> {
    let rs = 31 << 21;
    let rt = 31 << 16;
    let rd = 31 << 11;
    let sa = 31 << 6;
    for (canonical, reserved) in [
        (r(0x02, 0, 2, 3, 0), rs), // Includes the later ISA ROTR encoding.
        (r(0x3f, 0, 2, 3, 0), rs),
        (r(0x06, 1, 2, 3, 0), sa),
        (r(0x16, 1, 2, 3, 0), sa),
        (r(0x20, 1, 2, 3, 0), sa),
        (r(0x27, 1, 2, 3, 0), sa),
        (r(0x2a, 1, 2, 3, 0), sa),
        (r(0x2f, 1, 2, 3, 0), sa),
        (r(0x10, 0, 0, 3, 0), rs | rt | sa),
        (r(0x12, 0, 0, 3, 0), rs | rt | sa),
        (r(0x11, 1, 0, 0, 0), rt | rd | sa),
        (r(0x13, 1, 0, 0, 0), rt | rd | sa),
        (r(0x18, 1, 2, 0, 0), rd | sa),
        (r(0x1f, 1, 2, 0, 0), rd | sa),
        (0x0f, rs | rt | rd | sa),
        (i(0x0f, 0, 3, 0x1234), rs),
    ] {
        for bit in (6..26).map(|k| 1 << k).filter(|bit| reserved & bit != 0) {
            expect_unimplemented(canonical | bit)?;
        }
    }
    for word in [
        0x01,
        0x05,
        0x0a,
        0x0b,
        0x28,
        0x29,
        0x35,
        0x37,
        0x39,
        0x3d,
        i(1, 1, 0x0d, 0),
        i(1, 1, 0x0f, 0),
    ] {
        expect_unimplemented(word)?;
    }
    Ok(())
}

fn expect_unimplemented(word: u32) -> Result<(), String> {
    let mut host = Host::new(&[]);
    assert_eq!(
        host.execute(word)?,
        Exit::Trap(TrapReason::Unimplemented),
        "{word:08x}"
    );
    assert_eq!(
        host.events,
        [Request::Trap(TrapReason::Unimplemented)],
        "{word:08x}"
    );
    assert_eq!(reg(&host.ram, PC), BASE);
    Ok(())
}

#[test]
fn dmultu_and_ddiv_lower_to_explicit_bitvectors_and_edges() -> Result<(), String> {
    assert_eq!(
        lift(0x0022_001d)?.function,
        ir_core::text::parse(
            "\
fn @vr4300() -> () {
  bb0:
    %0: bv64 = read_reg[1, bv64]
    %1: bv64 = read_reg[2, bv64]
    %2: bv128 = zext[bv128] %0
    %3: bv128 = zext[bv128] %1
    %4: bv128 = mul %2, %3
    %5: bv64 = extract[64, bv64] %4
    %6: bv64 = trunc[bv64] %4
    write_reg[32, bv64] %5
    write_reg[33, bv64] %6
    write_reg[34, bv64] 0x1004:bv64
    indirect_jump 0:bv32, 0x1004:bv64
}"
        )?
    );
    assert_eq!(
        lift(0x0022_001e)?.function,
        ir_core::text::parse(
            "\
fn @vr4300() -> () {
  bb0:
    %0: bv64 = read_reg[1, bv64]
    %1: bv64 = read_reg[2, bv64]
    %2: bv1 = eq %1, 0:bv64
    %3: bv1 = eq %0, 0x8000000000000000:bv64
    %4: bv1 = eq %1, 0xffffffffffffffff:bv64
    %5: bv1 = and %3, %4
    %6: bv1 = or %2, %5
    br_if %6, bb1, bb2
  bb1:
    %7: bv64 = read_input[0, bv64]
    %8: bv64 = read_input[1, bv64]
    write_reg[32, bv64] %7
    write_reg[33, bv64] %8
    jump bb3
  bb2:
    %9: bv64 = sdiv %0, %1
    %10: bv64 = srem %0, %1
    write_reg[32, bv64] %10
    write_reg[33, bv64] %9
    jump bb3
  bb3:
    write_reg[34, bv64] 0x1004:bv64
    indirect_jump 0:bv32, 0x1004:bv64
}"
        )?
    );
    Ok(())
}
