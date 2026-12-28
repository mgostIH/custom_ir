//! Synthetic x86-64 fixtures interpreted in private guest RAM only. The two
//! D2b arithmetic fixtures now run through their final RET without a handoff.

use ir_core::ast::{Bits, Width};
use ir_sdk::{
    ByteLen, DynamicCursor, DynamicExec, DynamicExecBuilder, DynamicExecError, DynamicLimits,
    DynamicStep, DynamicStop, X86Reg,
    dynamic_exec::{MemoryAccess, MemoryError, Permissions},
};

const CODE: u64 = 0x1000;
const OUT: u64 = 0x500000;
const DATA: u64 = 0x600000;
const WORK: u64 = 0x601000;
const STACK: u64 = 0x7ff8;
const RETURN: u64 = 0x9000;
const ADD: [u8; 4] = [0x8d, 0x47, 7, 0xc3]; // lea eax,[rdi+7]; ret

type Test = Result<(), DynamicExecError>;

fn with_stack(entry: u64) -> Result<DynamicExecBuilder, DynamicExecError> {
    Ok(DynamicExec::x86_64(entry)
        .reg_u64(X86Reg::RSP, STACK)?
        .map(STACK - 8, [0; 8], Permissions::RW)?
        .map(STACK, RETURN.to_le_bytes(), Permissions::RW)?
        .return_to(RETURN))
}

fn arithmetic_guest() -> Result<DynamicExecBuilder, DynamicExecError> {
    with_stack(CODE)?
        .reg_u64(X86Reg::RDI, OUT)?
        .reg_u64(X86Reg::RSI, DATA)?
        .map(OUT, [0xcc; 4], Permissions::RWX)
}

fn assert_arithmetic_return(guest: &DynamicExec) -> Test {
    assert_eq!(guest.cursor().pc, RETURN);
    assert_eq!(guest.read_bytes_at(OUT, ByteLen::new(4))?.as_ref(), ADD);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), OUT + 7);
    assert_eq!(guest.register(X86Reg::RSP)?.low_u64(), STACK + 8);
    Ok(())
}

#[test]
fn fixed_xor_runs_from_producer_entry_through_generated_arithmetic_return() -> Test {
    let mut guest = arithmetic_guest()?
        .map(
            CODE,
            [
                0x8b, 6, // mov eax,[rsi]
                0x35, 0xa5, 0xa5, 0xa5, 0xa5, // xor eax,0xa5a5a5a5
                0x89, 7, 0xff, 0xe7, // mov [rdi],eax; jmp rdi
            ],
            Permissions::RX,
        )?
        .map(DATA, [0x28, 0xe2, 0xa2, 0x66], Permissions::R)?
        .build()?;
    let run = guest.run(6)?;
    assert_eq!((run.stop, run.steps), (DynamicStop::Returned, 6));
    assert_arithmetic_return(&guest)
}

#[test]
fn rfc8439_block_vector_runs_through_generated_arithmetic_return() -> Test {
    // Same four-byte test and RFC 8439 §2.3.2 initial state as dynamic_d2b.
    // The guest computes all ten double rounds, then only the first output
    // word is needed. No host decryption or intermediate run/patch occurs.
    let initial: Vec<_> = [
        0x61707865u32,
        0x3320646e,
        0x79622d32,
        0x6b206574,
        0x03020100,
        0x07060504,
        0x0b0a0908,
        0x0f0e0d0c,
        0x13121110,
        0x17161514,
        0x1b1a1918,
        0x1f1e1d1c,
        1,
        0x09000000,
        0x4a000000,
        0,
    ]
    .into_iter()
    .flat_map(u32::to_le_bytes)
    .collect();
    let mut code = vec![0x41, 0xbb, 10, 0, 0, 0]; // mov r11d,10
    let top = code.len();
    for [a, b, c, d] in [
        [0, 4, 8, 12],
        [1, 5, 9, 13],
        [2, 6, 10, 14],
        [3, 7, 11, 15],
        [0, 5, 10, 15],
        [1, 6, 11, 12],
        [2, 7, 8, 13],
        [3, 4, 9, 14],
    ] {
        code.extend([
            0x8b,
            0x42,
            4 * a,
            0x8b,
            0x4a,
            4 * b,
            0x44,
            0x8b,
            0x42,
            4 * c,
            0x44,
            0x8b,
            0x4a,
            4 * d,
        ]);
        for (x, y) in [(16, 12), (8, 7)] {
            code.extend([
                0x01, 0xc8, 0x41, 0x31, 0xc1, 0x41, 0xc1, 0xc1, x, 0x45, 0x01, 0xc8, 0x44, 0x31,
                0xc1, 0xc1, 0xc1, y,
            ]);
        }
        code.extend([
            0x89,
            0x42,
            4 * a,
            0x89,
            0x4a,
            4 * b,
            0x44,
            0x89,
            0x42,
            4 * c,
            0x44,
            0x89,
            0x4a,
            4 * d,
        ]);
    }
    code.extend([0x41, 0x83, 0xeb, 1, 0x0f, 0x85]); // sub r11d,1; jnz top
    let displacement = i32::try_from(top).expect("fixed fixture")
        - i32::try_from(code.len()).expect("fixed fixture")
        - 4;
    code.extend(displacement.to_le_bytes());
    code.extend([
        0x8b, 2, 0x05, 0x65, 0x78, 0x70, 0x61, // working[0] + initial[0]
        0x33, 6, 0x89, 7, 0xff, 0xe7, // xor eax,[rsi]; mov [rdi],eax; jmp rdi
    ]);
    let mut guest = arithmetic_guest()?
        .reg_u64(X86Reg::RDX, WORK)?
        .map(CODE, code, Permissions::RX)?
        .map(WORK, initial, Permissions::RW)?
        .map(DATA, [0x9d, 0xb6, 0xe0, 0x27], Permissions::R)?
        .build()?;
    let run = guest.run(2048)?;
    assert_eq!((run.stop, run.steps), (DynamicStop::Returned, 1628));
    assert_eq!(guest.register(X86Reg::R11)?.low_u64(), 0);
    // RFC 8439 state word before feed-forward, independent of the leaf result.
    assert_eq!(
        guest.read_bytes_at(WORK, ByteLen::new(4))?.as_ref(),
        0x837778abu32.to_le_bytes()
    );
    assert_arithmetic_return(&guest)
}

#[test]
fn zero_count_repne_scasb_skips_unbound_inputs_and_xor_needs_no_old_value() -> Test {
    let mut guest = DynamicExec::x86_64(CODE)
        .reg_u64(X86Reg::RCX, 0)?
        .map(CODE, [0xf2, 0xae, 0x31, 0xc0], Permissions::RX)? // repne scasb; xor eax,eax
        .build()?;
    assert_eq!(guest.step()?, DynamicStep::Advanced);
    assert_eq!(guest.cursor().pc, CODE + 2);
    assert_eq!(guest.register(X86Reg::RCX)?.low_u64(), 0);
    guest.step()?;
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 0);
    Ok(())
}

#[test]
fn self_patch_changes_the_immediately_following_instruction() -> Test {
    let mut guest = with_stack(CODE)?
        .map(
            CODE,
            [
                0xc6, 5, 1, 0, 0, 0, 42, // mov byte [rip+1],42
                0xb8, 1, 0, 0, 0, 0xc3, // mov eax,1; ret
            ],
            Permissions::RWX,
        )?
        .build()?;
    assert_eq!(guest.run(3)?.stop, DynamicStop::Returned);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 42);
    assert_eq!(
        guest.read_bytes_at(CODE + 8, ByteLen::new(1))?.as_ref(),
        [42]
    );
    Ok(())
}

#[test]
fn overlapping_guest_stores_redecode_both_original_and_interior_starts() -> Test {
    for (entry, expected, next) in [
        (CODE, 0x442ab011, CODE + 5),
        (CODE + 2, 0x4455552a, CODE + 4),
    ] {
        let mut guest = DynamicExec::x86_64(CODE)
            .reg_u64(X86Reg::RDI, CODE)?
            .reg_u64(X86Reg::RSI, entry)?
            .map(
                CODE,
                [
                    0xb8, 0x11, 0xb4, 0x55, 0x44, // mov eax,0x4455b411; +2: mov ah,0x55
                    0x66, 0xc7, 0x47, 2, 0xb0, 7, // mov word [rdi+2],0x07b0
                    0xc6, 0x47, 3, 42, // mov byte [rdi+3],42
                    0xff, 0xe6, // jmp rsi
                ],
                Permissions::RWX,
            )?
            .build()?;
        guest.step()?;
        assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 0x4455b411);
        guest.set_pc(CODE + 2)?;
        guest.step()?;
        assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 0x44555511);
        guest.set_pc(CODE + 5)?;
        assert_eq!(guest.run(3)?.cursor.pc, entry);
        guest.step()?;
        assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), expected);
        assert_eq!(
            guest.cursor(),
            DynamicCursor {
                pc: next,
                instructions: 6
            }
        );
    }
    Ok(())
}

#[test]
fn cross_page_decode_requires_every_consumed_byte_but_not_lookahead() -> Test {
    let mut left = vec![0; 4096];
    left[4094..].copy_from_slice(&[0xb8, 42]);
    let mut right = vec![0; 4096];
    right[3] = 0xc3;
    let mut guest = with_stack(0x1ffe)?
        .map(CODE, left, Permissions::RX)?
        .build()?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Decode {
            pc: 0x1ffe,
            boundary: Some(MemoryError::Unmapped {
                address: 0x2000,
                access: MemoryAccess::Execute
            }),
            ..
        })
    ));
    guest.map(0x2000, right, Permissions::RW)?;
    assert!(matches!(
        guest.run(2),
        Err(DynamicExecError::Decode {
            pc: 0x1ffe,
            boundary: Some(MemoryError::PermissionDenied {
                address: 0x2000,
                access: MemoryAccess::Execute,
                ..
            }),
            ..
        })
    ));
    assert_eq!(
        guest.cursor(),
        DynamicCursor {
            pc: 0x1ffe,
            instructions: 0
        }
    );
    guest.protect(0x2000, Permissions::X)?;
    assert_eq!(guest.run(2)?.stop, DynamicStop::Returned);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 42);

    guest.protect(0x2000, Permissions::NONE)?;
    guest.protect(CODE, Permissions::RWX)?;
    guest.patch(0x1fff, &[0x90])?;
    guest.set_pc(0x1fff)?;
    assert_eq!(guest.step()?, DynamicStep::Advanced);
    assert_eq!(guest.cursor().pc, 0x2000);
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
            address: 0x2000,
            access: MemoryAccess::Execute,
            ..
        }))
    ));
    Ok(())
}

#[test]
fn suspended_native_caller_resumes_from_live_stack_and_live_code() -> Test {
    let mut guest = with_stack(CODE)?
        .reg_u64(X86Reg::RDI, OUT)?
        .map(OUT, [0; 4], Permissions::RWX)?
        .map(
            CODE,
            [
                0xc7, 7, 0x8d, 0x47, 7, 0xc3, // mov dword [rdi],ADD
                0xff, 0xd7, // call rdi
                0x83, 0xc0, 1, 0xc3, // add eax,1; ret
            ],
            Permissions::RWX,
        )?
        .build()?;
    assert_eq!(guest.run(2)?.cursor.pc, OUT);
    assert_eq!(guest.register(X86Reg::RSP)?.low_u64(), STACK - 8);
    assert_eq!(
        guest.read_bytes_at(STACK - 8, ByteLen::new(8))?.as_ref(),
        (CODE + 8).to_le_bytes()
    );
    let suspended = guest.checkpoint()?;
    guest.patch(CODE + 10, &[5])?;
    assert_eq!(guest.run(4)?.stop, DynamicStop::Returned);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), OUT + 12);
    assert_eq!(guest.register(X86Reg::RSP)?.low_u64(), STACK + 8);

    guest.restore(&suspended)?;
    assert_eq!(
        guest.cursor(),
        DynamicCursor {
            pc: OUT,
            instructions: 2
        }
    );
    // The target matches, but the nested RET consumes a different stack slot.
    guest.patch(STACK - 8, &RETURN.to_le_bytes())?;
    guest.step()?; // lea
    assert_eq!(guest.step()?, DynamicStep::Advanced);
    assert_eq!(guest.cursor().pc, RETURN);
    assert_eq!(guest.register(X86Reg::RSP)?.low_u64(), STACK);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), OUT + 7);
    guest.restore(&suspended)?;
    assert_eq!(guest.run(4)?.stop, DynamicStop::Returned);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), OUT + 8);
    guest.release_checkpoint(&suspended)
}

#[test]
fn ret_imm16_is_not_an_ordinary_return_even_at_the_initial_slot() -> Test {
    for discard in [0, 16] {
        let mut guest = with_stack(CODE)?
            .map(CODE, [0xc2, discard, 0], Permissions::RX)?
            .build()?;
        assert_eq!(guest.step()?, DynamicStep::Advanced);
        assert_eq!(guest.cursor().pc, RETURN);
        assert_eq!(
            guest.register(X86Reg::RSP)?.low_u64(),
            STACK + 8 + u64::from(discard)
        );
    }
    Ok(())
}

#[test]
fn host_patch_after_inspection_or_execution_never_reuses_a_lift() -> Test {
    let mut guest = DynamicExec::x86_64(CODE)
        .map(CODE, [0xb8, 1, 0, 0, 0, 0xeb, 0xf9], Permissions::RWX)?
        .build()?;
    assert_eq!(guest.run(2)?.cursor.pc, CODE);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 1);
    let old = guest.fetch()?;
    guest.patch(CODE + 1, &[77])?;
    guest.step()?;
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 77);
    let original = old
        .lifted
        .provenance
        .values()
        .next()
        .expect("instruction provenance");
    assert_eq!(original[0].bytes[1], 1);
    assert_eq!(old.address.pc, CODE);
    guest.unmap(CODE)?;
    guest.map(CODE, [0xb8, 33, 0, 0, 0], Permissions::RX)?;
    guest.set_pc(CODE)?;
    guest.step()?;
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 33);
    Ok(())
}

#[test]
fn checkpoint_rewinds_registers_validity_ram_permissions_mappings_and_cursor_not_clock() -> Test {
    let original = [
        0x89, 7, // mov [rdi],eax
        0xb9, 99, 0, 0, 0, // mov ecx,99
        0x48, 0xff, 0xc7, // inc rdi
        0x31, 0xc0, // xor eax,eax (invalidates AF)
    ];
    let wide = Bits::from_le_bytes(Width::new(128).expect("128-bit cell"), &[0x5a; 16]);
    let mut guest = DynamicExec::x86_64(CODE)
        .reg_u64(X86Reg::RAX, 0x44332211)?
        .reg_u64(X86Reg::RDI, DATA)?
        .reg_u64(X86Reg::RFLAGS, 0x203)?
        .reg(X86Reg::XMM0, wide.clone())?
        .map(CODE, original, Permissions::RX)?
        .map(DATA, [8, 7, 6, 5], Permissions::RW)?
        .build()?;
    let initial = guest.checkpoint()?;
    let initial_cursor = guest.cursor();
    guest.run(4)?;
    let changed = guest.checkpoint()?;
    assert_eq!(
        guest.read_bytes_at(DATA, ByteLen::new(4))?.as_ref(),
        [0x11, 0x22, 0x33, 0x44]
    );
    assert_eq!(guest.register(X86Reg::RDI)?.low_u64(), DATA + 1);
    assert_eq!(guest.register(X86Reg::RCX)?.low_u64(), 99);
    assert!(matches!(
        guest.register(X86Reg::AF),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    guest.protect(DATA, Permissions::X)?;
    guest.unmap(CODE)?;
    guest.map(CODE, [0xcc], Permissions::X)?;
    guest.map(OUT, [0x90], Permissions::RX)?;
    guest.set_pc(OUT)?;
    let epoch = guest.epoch();
    guest.restore(&initial)?;
    assert!(guest.epoch() > epoch);
    assert_eq!(guest.cursor(), initial_cursor);
    assert_eq!(guest.register(X86Reg::RIP)?.low_u64(), CODE);
    assert_eq!(guest.register(X86Reg::RDI)?.low_u64(), DATA);
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 0x44332211);
    assert_eq!(guest.register(X86Reg::XMM0)?, wide);
    assert_eq!(guest.register(X86Reg::RFLAGS)?.low_u64(), 0x203);
    assert!(matches!(
        guest.register(X86Reg::RCX),
        Err(DynamicExecError::Runtime(
            ir_protocol::RuntimeError::MissingRegister(_)
        ))
    ));
    assert_eq!(guest.permissions(OUT), None);
    assert_eq!(guest.permissions(CODE), Some(Permissions::RX));
    assert_eq!(guest.permissions(DATA), Some(Permissions::RW));
    assert_eq!(
        guest
            .read_bytes_at(CODE, ByteLen::new(original.len()))?
            .as_ref(),
        original
    );
    assert_eq!(
        guest.read_bytes_at(DATA, ByteLen::new(4))?.as_ref(),
        [8, 7, 6, 5]
    );
    guest.restore(&changed)?;
    assert_eq!(
        guest.cursor(),
        DynamicCursor {
            pc: CODE + 12,
            instructions: 4
        }
    );
    assert_eq!(guest.register(X86Reg::RAX)?.low_u64(), 0);
    assert!(matches!(
        guest.register(X86Reg::RFLAGS),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    guest.restore(&initial)?;
    guest.step()?;
    assert_eq!(
        guest.read_bytes_at(DATA, ByteLen::new(4))?.as_ref(),
        [0x11, 0x22, 0x33, 0x44]
    );
    Ok(())
}

#[test]
fn a_jump_to_the_return_address_is_still_an_ordinary_checked_fetch() -> Test {
    let mut guest = with_stack(CODE)?
        .reg_u64(X86Reg::RDI, RETURN)?
        .map(CODE, [0xff, 0xe7], Permissions::RX)?
        .build()?;
    assert!(matches!(
        guest.run(2),
        Err(DynamicExecError::Memory(MemoryError::Unmapped {
            address: RETURN,
            access: MemoryAccess::Execute
        }))
    ));
    assert_eq!(
        guest.cursor(),
        DynamicCursor {
            pc: RETURN,
            instructions: 1
        }
    );
    guest.map(RETURN, [0x90], Permissions::RW)?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
            address: RETURN,
            access: MemoryAccess::Execute,
            ..
        }))
    ));
    guest.protect(RETURN, Permissions::RX)?;
    guest.step()?;
    assert_eq!(guest.cursor().pc, RETURN + 1);
    Ok(())
}

#[test]
fn budgets_distinguish_resumable_instruction_stops_from_intra_unit_exhaustion() -> Test {
    let mut guest = DynamicExec::x86_64(CODE).build()?;
    let empty = guest.run(0)?;
    assert_eq!((empty.stop, empty.steps), (DynamicStop::StepLimit, 0));
    guest.map(CODE, [0xeb, 0xfe], Permissions::RX)?; // jmp self
    let first = guest.run(3)?;
    assert_eq!((first.stop, first.steps), (DynamicStop::StepLimit, 3));
    assert_eq!(
        guest.run(2)?.cursor,
        DynamicCursor {
            pc: CODE,
            instructions: 5
        }
    );
    let mut short = DynamicExec::x86_64(CODE)
        .limits(DynamicLimits {
            ir_steps_per_instruction: 1,
            ..Default::default()
        })
        .reg_u64(X86Reg::RAX, 10)?
        .map(CODE, [0xb8, 42, 0, 0, 0], Permissions::RX)?
        .build()?;
    assert!(matches!(
        short.run(1),
        Err(DynamicExecError::IrStepLimit { pc: CODE, limit: 1 })
    ));
    assert_eq!(short.register(X86Reg::RAX)?.low_u64(), 10);
    assert_eq!(
        short.cursor(),
        DynamicCursor {
            pc: CODE,
            instructions: 0
        }
    );
    Ok(())
}

#[test]
fn invalid_initial_bindings_and_missing_inputs_fail_closed() -> Test {
    assert!(matches!(
        DynamicExec::x86_64(CODE).reg_u64(X86Reg::CF, 2),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    assert!(matches!(
        DynamicExec::x86_64(CODE).reg_u64(X86Reg::RIP, CODE),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    assert!(matches!(
        DynamicExec::x86_64(CODE)
            .reg_u64(X86Reg::RFLAGS, 0x302)?
            .build(),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    let conflict = DynamicExec::x86_64(CODE)
        .reg_u64(X86Reg::CF, 1)?
        .reg_u64(X86Reg::RFLAGS, 0x202)?;
    assert!(matches!(
        conflict.build(),
        Err(DynamicExecError::Runtime(
            ir_protocol::RuntimeError::ContradictoryFlags(_)
        ))
    ));
    let mut guest = DynamicExec::x86_64(CODE)
        .map(CODE, [0xc3], Permissions::RX)?
        .build()?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Runtime(
            ir_protocol::RuntimeError::MissingRegister(_)
        ))
    ));
    assert_eq!(guest.cursor().pc, CODE);
    Ok(())
}
