use arch_common::{Lifter, Window};
use arch_common::registers::x86::*;
use arch_x86::*;
use ir_core::{ast::*, provenance::*};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

#[test]
fn syscall_facts_require_an_actual_decoded_syscall() -> Result<(), String> {
    use arch_common::TrapClass;
    let decode = |bytes: &[u8]| X86.lift(Window { address: Address { context: LONG, pc: 0x1000 }, bytes });
    for bytes in [&[0x0f, 0x05][..], &[0x66, 0x48, 0x0f, 0x05]] {
        let unit = decode(bytes)?;
        assert_eq!(unit.facts.traps.get(&Site::Inst(BlockId(0), 0)), Some(&TrapClass::Syscall));
        assert_eq!(unit.facts.traps.get(&Site::Term(BlockId(0))), Some(&TrapClass::Syscall));
    }
    assert!(decode(&[0xf0, 0x0f, 0x05]).is_err());
    let other = decode(&[0x0f, 0x07])?;
    assert_eq!(other.facts.traps.get(&Site::Term(BlockId(0))), Some(&TrapClass::Unmodeled));
    Ok(())
}
const BASE: u64 = 0x1000;
fn code(bytes: &[u8]) -> Result<arch_common::Lifted, String> {
    X86.lift(Window {
        address: Address {
            context: LONG,
            pc: BASE,
        },
        bytes,
    })
}
struct Bus {
    ram: Ram,
    flag_input: Option<u64>,
    flag_reads: usize,
    deny_store: bool,
}
impl MachineEnv for Bus {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::Trap(_)) {
            Ok(None)
        } else if let Event::ReadInput(UNDEFINED_FLAGS, Width::B16) = e {
            self.flag_reads += 1;
            let bits = self.flag_input.ok_or("undefined flag input rejected")?;
            Ok(Some(Bits::from_u64(Width::B16, bits)))
        } else if self.deny_store && matches!(e, Event::WriteMem(..)) {
            Err("write protected".into())
        } else {
            self.ram.event(e)
        }
    }
}
fn env() -> Bus {
    let mut bus = Bus {
        ram: Ram {
            base: BASE,
            bytes: vec![0; 128],
            ..Ram::default()
        },
        flag_input: None,
        flag_reads: 0,
        deny_store: false,
    };
    for n in 0..=22 {
        let w = X86.register(RegId(n)).expect("modeled reg").width;
        bus.ram.regs.insert(RegId(n), Bits::from_u64(w, 0));
    }
    bus
}
fn run(bytes: &[u8], bus: &mut Bus) -> Result<Exit, String> {
    let f = code(bytes)?.function;
    Executable::new(&f)?.start(&[])?.run(bus, 200)
}
fn reg(bus: &Bus, r: RegId) -> u64 {
    bus.ram.regs[&r].low_u64()
}
fn set(bus: &mut Bus, r: RegId, n: u64) {
    bus.ram
        .regs
        .insert(r, Bits::from_u64(X86.register(r).expect("reg").width, n));
}

#[test]
fn rep_movsb_commits_only_successful_iterations_before_a_fault() -> Result<(), String> {
    let unit = code(&[0xf3, 0xa4])?;
    let optimized = ir_passes::optimize_with_contract(
        &unit.function,
        ir_core::memory::MemoryContract::PreciseFaults,
    )?;
    for function in [&unit.function, &optimized] {
        let mut b = env();
        let (rcx, rsi, rdi) = (RegId(1), RegId(6), RegId(7));
        set(&mut b, DF, 0);
        set(&mut b, RIP, BASE);
        set(&mut b, rcx, 2);
        set(&mut b, rsi, BASE);
        set(&mut b, rdi, BASE + 127);
        b.ram.bytes[..2].copy_from_slice(&[0x12, 0x34]);
        let result = Executable::new(function)?.start(&[])?.run(&mut b, 256);
        assert!(result.is_err());
        assert_eq!(b.ram.bytes[127], 0x12);
        assert_eq!(reg(&b, rsi), BASE + 1);
        assert_eq!(reg(&b, rdi), BASE + 128);
        assert_eq!(reg(&b, rcx), 1);
        assert_eq!(reg(&b, RIP), BASE);
    }
    Ok(())
}

#[test]
fn partial_register_writes_obey_rex_and_zero_extension() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RegId(0), 0x1122_3344_5566_7788);
    set(&mut b, RegId(4), 0xff00);
    for (bytes, expected) in [
        (&[0xb4, 0xab][..], 0x112233445566ab88),
        (&[0xb0, 0x01], 0x112233445566ab01),
        (&[0x66, 0xb8, 0x78, 0x56], 0x1122334455665678),
        (&[0x40, 0xb4, 0x22], 0x1122334455665678),
        (&[0xb8, 0xef, 0xcd, 0xab, 0x89], 0x89abcdef),
    ] {
        run(bytes, &mut b)?;
        assert_eq!(reg(&b, RegId(0)), expected);
    }
    assert_eq!(reg(&b, RegId(4)), 0xff22);
    Ok(())
}
#[test]
fn signed_immediates_parity_aux_carry_and_overflow() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RegId(0), 0x7f);
    run(&[0x04, 1], &mut b)?;
    for (r, value) in [(OF, 1), (CF, 0), (AF, 1), (ZF, 0), (SF, 1), (PF, 0)] {
        assert_eq!(reg(&b, r), value);
    }
    set(&mut b, RegId(0), 0);
    run(&[0x48, 0x83, 0xc0, 0xff], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), u64::MAX);
    set(&mut b, CF, 1);
    run(&[0x48, 0xff, 0xc0], &mut b)?;
    assert_eq!(reg(&b, CF), 1);
    assert_eq!(reg(&b, ZF), 1);
    run(&[0x48, 0x83, 0xd8, 0], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), u64::MAX);
    assert_eq!(reg(&b, CF), 1);
    Ok(())
}
#[test]
fn rip_relative_sib_and_address_size_override() -> Result<(), String> {
    let mut b = env();
    b.ram.bytes[8..12].copy_from_slice(&0x80000081u32.to_le_bytes());
    run(&[0x48, 0x63, 0x05, 1, 0, 0, 0], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), 0xffff_ffff_8000_0081);
    set(&mut b, RegId(0), 0xffff_0000_0000_1000);
    set(&mut b, RegId(1), 2);
    run(&[0x67, 0x8b, 0x14, 0x88], &mut b)?;
    assert_eq!(reg(&b, RegId(2)), 0x8000_0081);
    run(&[0x48, 0x8d, 0x54, 0x48, 0x20], &mut b)?;
    assert_eq!(reg(&b, RegId(2)), 0xffff000000001024);
    Ok(())
}

#[test]
fn segment_base_is_added_to_the_effective_offset_not_used_by_lea() -> Result<(), String> {
    let mut b = env();
    let rax = RegId(0);
    set(&mut b, FS_BASE, 16);
    b.ram.bytes[16..24].copy_from_slice(&0x0102_0304_0506_0708u64.to_le_bytes());
    // mov rax, fs:[rip - 8], then lea rax, fs:[rip - 8]
    run(&[0x64, 0x48, 0x8b, 0x05, 0xf8, 0xff, 0xff, 0xff], &mut b)?;
    assert_eq!(reg(&b, rax), 0x0102_0304_0506_0708);
    run(&[0x64, 0x48, 0x8d, 0x05, 0xf8, 0xff, 0xff, 0xff], &mut b)?;
    assert_eq!(reg(&b, rax), BASE);

    // The full GS base can itself push a stack-based access out of canonical range.
    set(&mut b, GS_BASE, (1 << 47) - BASE);
    set(&mut b, RSP, BASE);
    assert_eq!(run(&[0x65, 0x8b, 0x04, 0x24], &mut b)?, Exit::Trap(GP));
    assert_eq!(reg(&b, rax), BASE);
    Ok(())
}

#[test]
fn invalid_faulting_and_unsupported_instructions_are_distinct() -> Result<(), String> {
    let mut b = env();
    assert!(code(&[0x48, 0x8b]).is_err());
    assert!(code(&[0xf0, 0x01, 0xc8]).is_err()); // lock add eax, ecx
    assert!(code(&[0xf0, 0x39, 0x08]).is_err()); // lock cmp [rax], ecx
    for (r, bytes, reason) in [
        (RegId(0), &[0x8b, 0x00][..], GP),
        (RegId(4), &[0x8b, 0x04, 0x24][..], SS),
        (RegId(4), &[0x3e, 0x8b, 0x04, 0x24][..], SS),
        (RegId(0), &[0x36, 0x8b, 0x00][..], GP),
    ] {
        set(&mut b, r, 0x8000_0000_0000);
        assert_eq!(run(bytes, &mut b)?, Exit::Trap(reason));
    }
    set(&mut b, RegId(0), 0x7fff_ffff_fffe);
    assert_eq!(run(&[0x8b, 0x00], &mut b)?, Exit::Trap(GP));
    assert_eq!(
        run(&[0x0f, 0x05], &mut b)?,
        Exit::Trap(TrapReason::Unimplemented)
    ); // SYSCALL
    let unit = code(&[0x48, 0x01, 0xc8, 0xff])?;
    assert_eq!(unit.len, 3);
    for bundle in unit.provenance.values() {
        assert_eq!(
            bundle[0].address,
            Address {
                pc: BASE,
                context: LONG
            }
        );
        assert_eq!(&*bundle[0].bytes, [0x48, 0x01, 0xc8]);
    }
    Ok(())
}

#[test]
fn canonical_memory_view_preserves_source_bytes_and_host_memory_events() -> Result<(), String> {
    let window = Window {
        address: Address {
            context: LONG,
            pc: BASE,
        },
        bytes: &[0x48, 0x89, 0x08, 0xff], // mov [rax], rcx; trailing byte is not consumed
    };
    let l0 = X86.lift(window)?;
    let view = assume_canonical_memory().lift(window)?;
    assert_eq!(l0.function.blocks.len(), 5);
    assert_eq!(view.function.blocks.len(), 1);
    for unit in [&l0, &view] {
        assert_eq!(unit.len, 3);
        let entry = &unit.provenance[&Site::Term(BlockId(0))];
        assert_eq!(entry[0].address, window.address);
        assert_eq!(entry[0].bytes.as_ref(), &window.bytes[..unit.len]);

        let exec = Executable::new(&unit.function)?;
        let mut b = env();
        let value = 0x0123_4567_89ab_cdefu64;
        set(&mut b, RegId(0), BASE);
        set(&mut b, RegId(1), value);
        b.deny_store = true;
        assert!(exec.start(&[])?.run(&mut b, 200).is_err());
        assert_eq!(&b.ram.bytes[..8], &[0; 8]);
        b.deny_store = false;
        assert_eq!(
            exec.start(&[])?.run(&mut b, 200)?,
            Exit::IndirectJump(Address {
                context: LONG,
                pc: BASE + 3,
            })
        );
        assert_eq!(&b.ram.bytes[..8], &value.to_le_bytes());
    }
    Ok(())
}

#[test]
fn canonical_memory_view_keeps_statically_noncanonical_ranges() -> Result<(), String> {
    let hole = 1u64 << 47;
    for pc in [hole - 8, hole - 7] {
        let window = Window {
            address: Address { context: LONG, pc },
            bytes: &[0x48, 0x8b, 0x05, 0, 0, 0, 0], // mov rax, [rip]
        };
        // The first access crosses the boundary; the second starts in the hole.
        let unit = assume_canonical_memory().lift(window)?;
        assert_eq!(
            Executable::new(&unit.function)?
                .start(&[])?
                .run(&mut env(), 200)?,
            Exit::Trap(GP)
        );
    }
    Ok(())
}

const RAX: RegId = RegId(0);
const RCX: RegId = RegId(1);
const RBX: RegId = RegId(3);
const C: u64 = 1 << 0;
const P: u64 = 1 << 2;
const A: u64 = 1 << 4;
const Z: u64 = 1 << 6;
const S: u64 = 1 << 7;
const O: u64 = 1 << 11;
const ALL: u64 = C | P | A | Z | S | O;
const FLAGS: [(RegId, u64); 6] = [(CF, C), (PF, P), (AF, A), (ZF, Z), (SF, S), (OF, O)];

fn set_flags(b: &mut Bus, bits: u64) {
    for (r, bit) in FLAGS {
        set(b, r, u64::from(bits & bit != 0));
    }
}

fn flags(b: &Bus) -> u64 {
    FLAGS.iter().map(|&(r, bit)| reg(b, r) * bit).sum()
}

#[test]
fn logical_operations_use_only_the_auxiliary_witness_bit() -> Result<(), String> {
    for (code, al, result, defined) in [
        ([0x24, 0x81], 0xc3, 0x81, S | P), // AND
        ([0x0c, 1], 0x80, 0x81, S | P),    // OR
        ([0x34, 0xff], 0xff, 0, Z | P),    // XOR
        ([0xa8, 0x40], 0x81, 0x81, Z | P), // TEST
    ] {
        for witness in [A, C | O] {
            let mut b = env();
            let upper = 0xff00_aa00_5566_7700;
            set(&mut b, RAX, upper | al);
            set_flags(&mut b, ALL);
            b.flag_input = Some(witness);
            run(&code, &mut b)?;
            assert_eq!(reg(&b, RAX), upper | result);
            assert_eq!(flags(&b), defined | (witness & A));
            assert_eq!(b.flag_reads, 1);
        }
    }
    Ok(())
}

#[test]
fn not_preserves_status_and_neg_defines_all_arithmetic_flags() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RAX, 0x1122_3344_5566_7788);
    set_flags(&mut b, ALL);
    run(&[0xf6, 0xd4], &mut b)?; // NOT AH
    assert_eq!(reg(&b, RAX), 0x1122_3344_5566_8888);
    assert_eq!(flags(&b), ALL);
    for (input, value, expected) in [
        (0, 0, Z | P),
        (1, 0xff, C | A | P | S),
        (0x10, 0xf0, C | P | S),
        (0x80, 0x80, C | S | O),
    ] {
        set(&mut b, RAX, 0x7700 | input);
        set_flags(&mut b, ALL);
        run(&[0xf6, 0xd8], &mut b)?; // NEG AL
        assert_eq!(reg(&b, RAX), 0x7700 | value);
        assert_eq!(flags(&b), expected);
    }
    assert_eq!(b.flag_reads, 0);
    Ok(())
}

#[test]
fn shift_flags_at_one_and_at_or_beyond_operand_width() -> Result<(), String> {
    type ShiftCase = (&'static [u8], u64, u64, u64, u64, u64);
    let cases: &[ShiftCase] = &[
        (&[0xd0, 0xf0], 0x80, 0, 0, C | O | Z | P, A), // SAL AL,1
        (&[0xd0, 0xe8], 0x81, 0, 0x40, C | O, A),      // SHR AL,1
        (&[0xd0, 0xf8], 0x81, 0, 0xc0, C | S | P, A),  // SAR AL,1
        (&[0xc0, 0xe0, 7], 1, 0, 0x80, S, A | O),
        (&[0xc0, 0xe0, 8], 0x81, 0, 0, Z | P, C | A | O),
        (&[0xc0, 0xe8, 31], 0x81, 0, 0, Z | P, C | A | O),
        (
            &[0x66, 0xd3, 0xe8],
            0xff00_8001,
            0x30,
            0xff00_0000,
            Z | P,
            C | A | O,
        ),
        (
            &[0x66, 0xd3, 0xf8],
            0xff00_8001,
            0x5f,
            0xff00_ffff,
            C | S | P,
            A | O,
        ),
        (
            &[0xd3, 0xe8],
            0xff00_0000_8000_0001,
            0x21,
            0x4000_0000,
            C | O | P,
            A,
        ),
        (
            &[0x48, 0xc1, 0xe0, 0x61],
            0x8000_0000_0000_0001,
            0,
            0x2_0000_0000,
            P,
            A | O,
        ),
    ];
    for &(code, input, cl, result, defined, undefined) in cases {
        for witness in [0, C | A | O] {
            let mut b = env();
            set(&mut b, RAX, input);
            set(&mut b, RCX, cl);
            set_flags(&mut b, ALL);
            b.flag_input = Some(witness);
            run(code, &mut b)?;
            assert_eq!(reg(&b, RAX), result, "{code:02x?}");
            assert_eq!(flags(&b), defined | (witness & undefined), "{code:02x?}");
            assert_eq!(b.flag_reads, 1, "{code:02x?}");
        }
    }
    Ok(())
}

#[test]
fn masked_zero_preserves_flags_but_still_zero_extends_r32() -> Result<(), String> {
    let input = 0x1122_3344_5566_7788;
    for (code, cl, expected) in [
        (&[0xc0, 0xe0, 32][..], 0, input),
        (&[0x66, 0xd3, 0xf8], 0xa0, input),
        (&[0xd3, 0xe8], 32, input & u64::from(u32::MAX)),
        (&[0xc1, 0xc8, 0xe0], 0, input & u64::from(u32::MAX)),
        (&[0x48, 0xc1, 0xe0, 0x80], 0, input),
        (&[0x48, 0xd3, 0xc0], 0x40, input),
    ] {
        let mut b = env();
        set(&mut b, RAX, input);
        set(&mut b, RCX, cl);
        set_flags(&mut b, ALL ^ A);
        run(code, &mut b)?;
        assert_eq!(reg(&b, RAX), expected);
        assert_eq!(flags(&b), ALL ^ A);
        assert_eq!(b.flag_reads, 0);
    }
    Ok(())
}

#[test]
fn rotate_carry_uses_wrapped_result_but_overflow_uses_masked_count() -> Result<(), String> {
    let kept = A | Z | P | S;
    for (code, input, cl, result, expected, reads) in [
        (&[0xd0, 0xc0][..], 0x80, 0, 1, C | O, 0), // ROL AL,1
        (&[0xd2, 0xc8], 1, 33, 0x80, C | O, 0),    // ROR AL,CL (masked to 1)
        (&[0xd2, 0xc0], 0x81, 8, 0x81, C, 1),
        (&[0xd2, 0xc0], 0x80, 9, 1, C, 1),
        (&[0x66, 0xc1, 0xc8, 16], 0x7eff, 0, 0x7eff, 0, 1),
        (&[0x66, 0xd3, 0xc8], 1, 17, 0x8000, C, 1),
        (&[0x48, 0xc1, 0xc0, 65], 1 << 63, 0, 1, C | O, 0),
    ] {
        let mut b = env();
        set(&mut b, RAX, input);
        set(&mut b, RCX, cl);
        set_flags(&mut b, kept | O | (expected ^ C) & C);
        b.flag_input = (reads != 0).then_some(A);
        run(code, &mut b)?;
        assert_eq!(reg(&b, RAX), result, "{code:02x?}");
        assert_eq!(flags(&b), expected | kept, "{code:02x?}");
        assert_eq!(b.flag_reads, reads, "{code:02x?}");
    }
    Ok(())
}

#[test]
fn cmov_and_set_cover_all_condition_codes() -> Result<(), String> {
    let mut b = env();
    for state in 0..32_u8 {
        let [of, cf, zf, sf, pf] = [1, 2, 4, 8, 16].map(|mask| state & mask != 0);
        let bits = u64::from(of) * O
            + u64::from(cf) * C
            + u64::from(zf) * Z
            + u64::from(sf) * S
            + u64::from(pf) * P;
        let less = sf != of;
        let conditions = [
            of,
            !of,
            cf,
            !cf,
            zf,
            !zf,
            cf || zf,
            !cf && !zf,
            sf,
            !sf,
            pf,
            !pf,
            less,
            !less,
            less || zf,
            !less && !zf,
        ];
        set_flags(&mut b, bits | A);
        for (cc, yes) in (0..16).zip(conditions) {
            set(&mut b, RAX, 0x1234_5678_aabb_ccdd);
            set(&mut b, RCX, 0xfedc_ba98_8877_6655);
            run(&[0x0f, 0x40 + cc, 0xc1], &mut b)?;
            assert_eq!(reg(&b, RAX), if yes { 0x8877_6655 } else { 0xaabb_ccdd });
            run(&[0x0f, 0x90 + cc, 0xc4], &mut b)?; // SETcc AH
            assert_eq!((reg(&b, RAX) >> 8) & 0xff, u64::from(yes));
            assert_eq!(flags(&b), bits | A);
        }
    }
    assert_eq!(b.flag_reads, 0);
    Ok(())
}

#[test]
fn cmov_memory_reads_even_when_false() -> Result<(), String> {
    let mut b = env();
    let input = 0x1122_3344_5566_7788;
    set(&mut b, RAX, input);
    set(&mut b, RBX, 0x8000_0000_0000);
    let cmov32 = [0x0f, 0x44, 0x03]; // CMOVE EAX,[RBX]
    assert_eq!(run(&cmov32, &mut b)?, Exit::Trap(GP));
    assert_eq!(reg(&b, RAX), input);
    set(&mut b, RBX, BASE + 128);
    assert!(run(&cmov32, &mut b).is_err());
    assert_eq!(reg(&b, RAX), input);
    set(&mut b, RBX, BASE);
    b.ram.bytes[..8].copy_from_slice(&0x1122_3344_8877_6655_u64.to_le_bytes());
    let cmov64 = [0x48, 0x0f, 0x44, 0x03];
    run(&cmov64, &mut b)?;
    assert_eq!(reg(&b, RAX), input);
    run(&cmov32, &mut b)?;
    assert_eq!(reg(&b, RAX), 0x5566_7788);
    set(&mut b, ZF, 1);
    run(&[0x66, 0x0f, 0x44, 0x03], &mut b)?;
    assert_eq!(reg(&b, RAX), 0x5566_6655);
    run(&cmov64, &mut b)?;
    assert_eq!(reg(&b, RAX), 0x1122_3344_8877_6655);
    let setz = [0x0f, 0x94, 0x03];
    run(&setz, &mut b)?;
    assert_eq!(&b.ram.bytes[..2], &[1, 0x66]);
    assert_eq!(flags(&b), Z);
    Ok(())
}

#[test]
fn rejected_writes_leave_status_and_fallthrough_untouched() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RBX, BASE);
    set(&mut b, RAX, 0x81);
    set_flags(&mut b, ALL);
    b.deny_store = true;
    b.flag_input = Some(0);
    b.ram.bytes[0] = 0xce;
    for (code, cl) in [
        (&[0x20, 0x03][..], 0), // AND [RBX],AL
        (&[0xf6, 0x1b], 0),     // NEG byte [RBX]
        (&[0xd2, 0x23], 3),     // SHL byte [RBX],CL
        (&[0xd2, 0x23], 32),    // SHL with masked count zero
        (&[0xc0, 0x0b, 8], 0),  // ROR byte [RBX],8
        (&[0xc0, 0x0b, 0], 0),  // ROR with masked count zero
    ] {
        set(&mut b, RCX, cl);
        assert_eq!(run(code, &mut b), Err("write protected".into()));
        assert_eq!(flags(&b), ALL);
        assert_eq!(reg(&b, RIP), 0);
        assert_eq!(b.ram.bytes[0], 0xce);
    }
    assert_eq!(b.flag_reads, 3);

    b.deny_store = false;
    b.flag_input = None;
    set(&mut b, RCX, 2);
    for code in [
        &[0x20, 0x03][..],
        &[0xd2, 0x23],
        &[0xc0, 0x0b, 2],
        &[0x24, 0x00],
        &[0xd0, 0xe0],
        &[0xc0, 0xc8, 2],
    ] {
        assert_eq!(
            run(code, &mut b),
            Err("undefined flag input rejected".into())
        );
        assert_eq!(reg(&b, RAX), 0x81);
        assert_eq!(flags(&b), ALL);
        assert_eq!(reg(&b, RIP), 0);
        assert_eq!(b.ram.bytes[0], 0xce);
    }
    assert_eq!(b.flag_reads, 9);
    Ok(())
}

#[test]
fn memory_logic_shift_and_rotate_write_the_result() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RBX, BASE + 8);
    set(&mut b, RCX, 8);
    b.ram.bytes[8] = 0x81;
    b.flag_input = Some(A | O);
    for (code, value, expected) in [
        (&[0x80, 0x33, 0xff][..], 0x7e, P | A), // XOR byte [RBX],0xff
        (&[0xd0, 0x23], 0xfc, S | P | A | O),   // SHL byte [RBX],1
        (&[0xd2, 0x0b], 0xfc, C | S | P | A | O), // ROR byte [RBX],CL
        (&[0xc0, 0x23, 32], 0xfc, C | S | P | A | O), // SHL by masked zero
    ] {
        run(code, &mut b)?;
        assert_eq!(b.ram.bytes[8], value);
        assert_eq!(flags(&b), expected);
    }
    assert_eq!(b.flag_reads, 3);
    Ok(())
}
