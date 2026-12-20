use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::x86::{LONG, RIP, ZF};
use arch_x86::{GP, SS, X86, assume_canonical_memory, assume_canonical_memory_and_control_targets,};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const RSP: RegId = RegId(4);
const ENTRY: Address = Address {
    context: LONG,
    pc: 0x4000,
};
struct Host(Ram);
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::Trap(_)) {
            Ok(None)
        } else {
            self.0.event(e)
        }
    }
}
fn host(base: u64, sp: u64, data: &[u8]) -> Host {
    Host(Ram {
        base,
        bytes: data.to_vec(),
        regs: [
            (RSP, Bits::from_u64(Width::B64, sp)),
            (RIP, Bits::from_u64(Width::B64, ENTRY.pc)),
        ]
        .into(),
    })
}
fn lift(bytes: &[u8]) -> Result<Lifted, String> {
    X86.lift(Window {
        address: ENTRY,
        bytes,
    })
}
fn exec(unit: &Lifted, host: &mut Host) -> Result<Exit, String> {
    Executable::new(&unit.function)?.start(&[])?.run(host, 256)
}

#[test]
fn call_and_ret_commit_the_return_address_and_stack_cleanup() -> Result<(), String> {
    let mut h = host(0x1000, 0x1010, &[0; 16]);
    let bytes = &[0xe8, 0xfb, 0x0f, 0, 0];
    let call = lift(bytes)?;
    let meta = call.exits.direct_call().ok_or("missing direct call")?;
    assert_eq!(meta.target.pc, 0x5000);
    assert_eq!(meta.resume.pc, 0x4005);
    assert!(matches!(
        call.function.blocks[meta.block.0 as usize].term,
        Term::IndirectJump { .. }
    ));
    let view = assume_canonical_memory().lift(Window {
        address: ENTRY,
        bytes,
    })?;
    assert_eq!(
        view.exits.direct_call(),
        Some(arch_common::DirectCall {
            block: BlockId(0),
            ..meta
        })
    );
    assert_eq!(exec(&call, &mut h)?, Exit::IndirectJump(meta.target));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1008);
    assert_eq!(&h.0.bytes[8..], &0x4005u64.to_le_bytes());
    assert_eq!(
        exec(&lift(&[0xc2, 0x01, 0x80])?, &mut h)?,
        Exit::IndirectJump(meta.resume)
    );
    // Intel's imm16 is unsigned; Unicorn 2.1.4 sign-extends this encoding.
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1010 + 0x8001);
    Ok(())
}

#[test]
fn computed_call_metadata_points_to_the_taken_exit() -> Result<(), String> {
    for (bytes, block) in [(&[0xff, 0xd0][..], BlockId(6)), (&[0xff, 0x10], BlockId(10))] {
        let call = lift(bytes)?;
        assert_eq!(
            call.exits.transfer,
            arch_common::Transfer::ComputedCall(arch_common::ComputedCall {
                block,
                resume: Address { context: LONG, pc: ENTRY.pc + 2 },
            })
        );
        assert!(matches!(
            call.function.blocks[block.0 as usize].term,
            Term::IndirectJump { .. }
        ));
    }
    for bytes in [[0xff, 0xe0], [0xff, 0x20]] {
        assert!(lift(&bytes)?.exits.is_jump());
    }
    Ok(())
}

#[test]
fn stack_and_target_faults_do_not_commit_partial_state() -> Result<(), String> {
    let bad = 1u64 << 47;
    let mut h = host(0x1000, 0x1010, &[0x55; 16]);
    h.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, bad));
    let indirect = lift(&[0xff, 0xd0])?; // call rax
    assert_eq!(indirect.exits.direct_call(), None);
    assert_eq!(exec(&indirect, &mut h)?, Exit::Trap(GP));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1010);
    assert_eq!(h.0.bytes, [0x55; 16]);
    assert_eq!(h.0.regs[&RIP].low_u64(), ENTRY.pc);
    let mut both = host(0x1000, bad + 16, &[]);
    both.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, bad));
    assert_eq!(exec(&indirect, &mut both)?, Exit::Trap(SS));
    assert_eq!(both.0.regs[&RSP].low_u64(), bad + 16);
    let mut h = host(0x1000, 0x1000, &bad.to_le_bytes());
    assert_eq!(exec(&lift(&[0xc3])?, &mut h)?, Exit::Trap(GP));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1000);
    // The implicit stack read succeeds. The destination is post-pop [rsp]
    // and unmapped; the fault must leave the pre-instruction stack intact.
    assert!(exec(&lift(&[0x8f, 0x04, 0x24])?, &mut h).is_err());
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1000);
    assert_eq!(h.0.bytes, bad.to_le_bytes());
    let mut h = host(0x1000, bad - 1, &[]);
    assert_eq!(exec(&lift(&[0x58])?, &mut h)?, Exit::Trap(SS));
    assert_eq!(h.0.regs[&RSP].low_u64(), bad - 1);
    Ok(())
}

#[test]
fn canonical_control_targets_require_separate_opt_in() -> Result<(), String> {
    let target = 0x5000u64;
    let bad = 1u64 << 47;
    let sp = 0x1000;
    for (bytes, sp_delta) in [(&[0xc3][..], 8), (&[0xff, 0x20], 0)] {
        // RET reads the implicit stack slot; JMP [RAX] reads explicit memory.
        let window = Window {
            address: ENTRY,
            bytes,
        };
        let l0 = X86.lift(window)?;
        let memory = assume_canonical_memory().lift(window)?;
        let both = assume_canonical_memory_and_control_targets().lift(window)?;
        for (unit, blocks) in [(&l0, 7), (&memory, 3), (&both, 1)] {
            assert_eq!(unit.function.blocks.len(), blocks);
            let mut h = host(sp, sp, &target.to_le_bytes());
            h.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, sp));
            assert_eq!(
                exec(unit, &mut h)?,
                Exit::IndirectJump(Address {
                    context: LONG,
                    pc: target
                })
            );
            assert_eq!(h.0.regs[&RSP].low_u64(), sp + sp_delta);
        }
        let mut h = host(sp, sp, &bad.to_le_bytes());
        h.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, sp));
        assert_eq!(exec(&memory, &mut h)?, Exit::Trap(GP));
        assert_eq!(h.0.regs[&RSP].low_u64(), sp);
        assert_eq!(h.0.regs[&RIP].low_u64(), ENTRY.pc);
    }
    Ok(())
}

#[test]
fn specialization_keeps_statically_noncanonical_control_targets() -> Result<(), String> {
    let hole = 1u64 << 47;
    for (bytes, distance) in [
        (&[0xeb, 1][..], 3),       // jmp rel8
        (&[0x74, 1], 3),           // jz rel8 (taken)
        (&[0xe8, 1, 0, 0, 0], 6), // call rel32
    ] {
        let pc = hole - distance;
        let unit = assume_canonical_memory_and_control_targets().lift(Window {
            address: Address { context: LONG, pc },
            bytes,
        })?;
        assert_eq!(unit.exits.call_site(), None);
        let mut h = host(0x1000, 0x1008, &[0x55; 8]);
        h.0.regs.insert(ZF, Bits::from_u64(Width::B1, 1));
        h.0.regs.insert(RIP, Bits::from_u64(Width::B64, pc));
        assert_eq!(exec(&unit, &mut h)?, Exit::Trap(GP));
        assert_eq!(h.0.regs[&RSP].low_u64(), 0x1008);
        assert_eq!(h.0.regs[&RIP].low_u64(), pc);
        assert_eq!(h.0.bytes, [0x55; 8]);
    }
    Ok(())
}

#[test]
fn word_pop_sp_preserves_high_bits_from_incremented_pointer() -> Result<(), String> {
    let mut h = host(0xfffe, 0xfffe, &[0x34, 0x12]);
    exec(&lift(&[0x66, 0x5c])?, &mut h)?;
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1_1234);
    Ok(())
}
