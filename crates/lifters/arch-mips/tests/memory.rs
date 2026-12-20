mod common;

use arch_common::registers::mips::MIPS;
use common::{run, run_observed};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Exit, memory::Ram, trace::Request};

const RAM_BASE: u64 = 0x2000;
const RT: RegId = RegId(2);
const OLD: u64 = 0x1122_3344_d5e6_f708;
const WORD: [u8; 4] = [0x81, 0xa2, 0x43, 0xe4];
const NEXT: Exit = Exit::IndirectJump(Address {
    context: MIPS,
    pc: 0x1004,
});

const fn be(bits: u16, align: u16) -> Access {
    Access {
        width: Width::new(bits).expect("nonempty test access"),
        endian: Endian::Big,
        align,
    }
}

const BYTE: Access = be(8, 1);
const HALF: Access = be(16, 2);
const TRIPLE: Access = be(24, 1);
const FULL: Access = be(32, 4);

const fn mem(op: u32, base: u32, rt: u32, imm: i16) -> u32 {
    (op << 26) | (base << 21) | (rt << 16) | imm as u16 as u32
}

fn observed(word: u32, base: u64, bytes: &[u8]) -> Result<(Exit, Ram, Vec<Request>), String> {
    let mut trace = Vec::new();
    let (exit, ram) = run_observed(&[word], &[(1, base), (RT.0, OLD)], bytes, |event| {
        if matches!(
            event,
            Event::ReadMem(..) | Event::WriteMem(..) | Event::Trap(_) | Event::WriteReg(RT, _)
        ) {
            trace.push(event.into());
        }
    })?;
    Ok((exit, ram, trace))
}

#[test]
fn aligned_integer_loads_use_big_endian_and_sign_extended_offsets() -> Result<(), String> {
    let bytes = [0x81, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef];
    for (op, expected) in [
        (0x20, 0xffff_ffff_ffff_ff81), // LB
        (0x24, 0x81),                  // LBU
        (0x21, 0xffff_ffff_ffff_8123), // LH
        (0x25, 0x8123),                // LHU
        (0x23, 0xffff_ffff_8123_4567), // LW
        (0x27, 0x8123_4567),           // LWU
        (0x37, 0x8123_4567_89ab_cdef), // LD
    ] {
        let (exit, ram) = run(&[mem(op, 1, 2, -8)], &[(1, RAM_BASE + 8), (2, OLD)], &bytes)?;
        assert_eq!(exit, NEXT, "opcode {op:#x}");
        assert_eq!(ram.regs[&RT].low_u64(), expected, "opcode {op:#x}");
        assert_eq!(ram.bytes, bytes);
    }
    Ok(())
}

#[test]
fn aligned_integer_stores_write_only_the_low_bytes_in_big_endian_order() -> Result<(), String> {
    for &(op, access, value, bytes) in &[
        (0x28, BYTE, 0x08, &[0x08][..]),
        (0x29, HALF, 0xf708, &[0xf7, 0x08]),
        (0x2b, FULL, 0xd5e6_f708, &[0xd5, 0xe6, 0xf7, 0x08]),
        (
            0x3f,
            be(64, 8),
            OLD,
            &[0x11, 0x22, 0x33, 0x44, 0xd5, 0xe6, 0xf7, 0x08],
        ),
    ] {
        let (exit, ram, trace) = observed(mem(op, 1, 2, 8), RAM_BASE, &[0xee; 24])?;
        let mut expected = [0xee; 24];
        expected[8..8 + bytes.len()].copy_from_slice(bytes);
        assert_eq!(exit, NEXT, "opcode {op:#x}");
        assert_eq!(ram.bytes, expected, "opcode {op:#x}");
        assert_eq!(
            trace,
            [Request::WriteMem(
                RAM_BASE + 8,
                access,
                Bits::from_u64(access.width, value)
            )],
            "opcode {op:#x}"
        );
    }
    Ok(())
}

#[test]
fn misaligned_integer_accesses_trap_before_memory() -> Result<(), String> {
    for (op, align, cause) in [
        (0x21, 2, 4),
        (0x25, 2, 4),
        (0x23, 4, 4),
        (0x27, 4, 4),
        (0x37, 8, 4),
        (0x29, 2, 5),
        (0x2b, 4, 5),
        (0x3f, 8, 5),
    ] {
        for offset in 1..align {
            let reason = TrapReason::Arch(cause);
            let (exit, ram, trace) = observed(mem(op, 1, 2, offset), RAM_BASE, &[0xee; 16])?;
            assert_eq!(exit, Exit::Trap(reason), "opcode {op:#x}, offset {offset}");
            assert_eq!(
                trace,
                [Request::Trap(reason)],
                "opcode {op:#x}, offset {offset}"
            );
            assert_eq!(ram.regs[&RT].low_u64(), OLD);
            assert_eq!(ram.bytes, [0xee; 16]);
        }
    }
    Ok(())
}

#[test]
fn merge_loads_issue_exact_big_endian_lane_reads_before_writing_rt() -> Result<(), String> {
    for (op, cases) in [
        (
            0x22,
            [
                // LWL always sign-extends the merged word.
                (0, FULL, 0xffff_ffff_81a2_43e4),
                (1, TRIPLE, 0xffff_ffff_a243_e408),
                (2, HALF, 0x0000_0000_43e4_f708),
                (3, BYTE, 0xffff_ffff_e4e6_f708),
            ],
        ),
        (
            0x26,
            [
                // LWR preserves upper bits until bit 31 is loaded.
                (0, BYTE, 0x1122_3344_d5e6_f781),
                (0, HALF, 0x1122_3344_d5e6_81a2),
                (0, TRIPLE, 0x1122_3344_d581_a243),
                (0, FULL, 0xffff_ffff_81a2_43e4),
            ],
        ),
    ] {
        for (lane, (start, access, expected)) in cases.into_iter().enumerate() {
            let (exit, ram, trace) =
                observed(mem(op, 1, 2, -1), RAM_BASE + lane as u64 + 1, &WORD)?;
            assert_eq!(exit, NEXT, "opcode {op:#x}, lane {lane}");
            assert_eq!(
                ram.regs[&RT].low_u64(),
                expected,
                "opcode {op:#x}, lane {lane}"
            );
            assert_eq!(
                trace,
                [
                    Request::ReadMem(RAM_BASE + start, access),
                    Request::WriteReg(RT, Bits::from_u64(Width::B64, expected)),
                ],
                "opcode {op:#x}, lane {lane}",
            );
        }
    }
    Ok(())
}

#[test]
fn merge_stores_touch_exact_big_endian_lanes_without_reading_memory() -> Result<(), String> {
    for (op, cases) in [
        (
            0x2a,
            [
                // SWL
                (0, FULL, 0xd5e6_f708, [0xd5, 0xe6, 0xf7, 0x08]),
                (1, TRIPLE, 0xd5_e6_f7, [0x81, 0xd5, 0xe6, 0xf7]),
                (2, HALF, 0xd5e6, [0x81, 0xa2, 0xd5, 0xe6]),
                (3, BYTE, 0xd5, [0x81, 0xa2, 0x43, 0xd5]),
            ],
        ),
        (
            0x2e,
            [
                // SWR
                (0, BYTE, 0x08, [0x08, 0xa2, 0x43, 0xe4]),
                (0, HALF, 0xf708, [0xf7, 0x08, 0x43, 0xe4]),
                (0, TRIPLE, 0xe6_f7_08, [0xe6, 0xf7, 0x08, 0xe4]),
                (0, FULL, 0xd5e6_f708, [0xd5, 0xe6, 0xf7, 0x08]),
            ],
        ),
    ] {
        for (lane, (start, access, value, word)) in cases.into_iter().enumerate() {
            let word_addr = RAM_BASE + 4;
            let mut initial = [0xee; 12];
            initial[4..8].copy_from_slice(&WORD);
            let (exit, ram, trace) = observed(mem(op, 1, 2, 0), word_addr + lane as u64, &initial)?;
            let mut expected = initial;
            expected[4..8].copy_from_slice(&word);
            assert_eq!(exit, NEXT, "opcode {op:#x}, lane {lane}");
            assert_eq!(ram.bytes, expected, "opcode {op:#x}, lane {lane}");
            assert_eq!(
                trace,
                [Request::WriteMem(
                    word_addr + start,
                    access,
                    Bits::from_u64(access.width, value)
                )],
                "opcode {op:#x}, lane {lane}",
            );
        }
    }
    Ok(())
}

#[test]
fn loads_to_zero_still_read_memory() -> Result<(), String> {
    for (op, offset) in [(0x20, 1), (0x26, 0)] {
        let mut trace = Vec::new();
        let (exit, _) = run_observed(&[mem(op, 1, 0, offset)], &[(1, RAM_BASE)], &WORD, |event| {
            if matches!(event, Event::ReadMem(..) | Event::WriteReg(RegId(0), _)) {
                trace.push(Request::from(event));
            }
        })?;
        assert_eq!(exit, NEXT);
        assert_eq!(trace, [Request::ReadMem(RAM_BASE + offset as u64, BYTE)]);
    }
    Ok(())
}
