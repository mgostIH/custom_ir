use super::*;
use ir_core::{
    ast::{Inst, ObservationOp, Op},
    observation::{StatusBinding, StatusSlot},
};
use std::sync::LazyLock;

const CODE: u64 = 0x1000;
const DATA: u64 = 0x2000;
const RAX: RegId = RegId(0);
const RCX: RegId = RegId(1);
const RSI: RegId = RegId(6);
const RDI: RegId = RegId(7);

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B64, value)
}

fn machine(config: DynamicConfig) -> Result<DynamicMachine> {
    DynamicMachine::new(config, &arch_x86::X86, None)
}

#[test]
fn invalid_spans_overlaps_and_noncanonical_next_pc_are_atomic() -> Result<()> {
    let last = 0x7fff_ffff_ffff;
    let mut guest = machine(DynamicConfig::new(last))?;
    for (base, len) in [
        (0, 0),
        (u64::MAX, 2),
        (u64::MAX - 1, 3),
        (last, 2),
        (last + 1, 1),
    ] {
        assert!(matches!(
            guest.map(base, vec![0; len], Permissions::RW),
            Err(DynamicExecError::Memory(MemoryError::InvalidSpan { .. }))
        ));
    }
    guest.map(last, vec![0xb8], Permissions::RWX)?; // truncated mov eax,imm32
    assert!(matches!(
        guest.fetch(),
        Err(DynamicExecError::Decode {
            boundary: Some(MemoryError::InvalidSpan { start, len: 1 }),
            ..
        }) if start == last + 1
    ));
    for patch in [&[][..], &[0x90, 0x90]] {
        assert!(matches!(
            guest.patch(last, patch),
            Err(DynamicExecError::Memory(MemoryError::InvalidSpan { .. }))
        ));
    }
    guest.patch(last, &[0x90])?;
    guest.map(DATA, vec![1, 2], Permissions::RW)?;
    for (base, len) in [(DATA - 1, 2), (DATA, 1), (DATA + 1, 2), (DATA - 1, 4)] {
        assert!(matches!(
            guest.map(base, vec![0; len], Permissions::R),
            Err(DynamicExecError::Memory(MemoryError::Overlap { .. }))
        ));
    }
    assert!(matches!(
        guest.read(u64::MAX - 1, usize::MAX),
        Err(DynamicExecError::Memory(MemoryError::InvalidSpan { .. }))
    ));
    assert_eq!(guest.read(DATA, 2)?.as_ref(), [1, 2]);
    let before = (guest.cursor(), guest.epoch());
    assert!(
        matches!(guest.step(), Err(DynamicExecError::Runtime(RuntimeError::InvalidAddress(pc))) if pc == last + 1)
    );
    assert_eq!((guest.cursor(), guest.epoch()), before);
    Ok(())
}

#[test]
fn guest_store_and_host_patch_preflight_the_same_entire_span() -> Result<()> {
    let mut config = DynamicConfig::new(CODE);
    config.register(RDI, word(DATA))?;
    config.register(RAX, word(0x04030201))?;
    config.map(CODE, vec![0x89, 7], Permissions::X)?; // mov [rdi],eax
    config.map(DATA, vec![10], Permissions::RW)?;
    config.map(DATA + 1, vec![11, 12], Permissions::RW)?;
    config.map(DATA + 3, vec![13], Permissions::R)?;
    let mut guest = machine(config)?;
    let denied = |error| {
        matches!(error, DynamicExecError::Memory(MemoryError::PermissionDenied {
        address, access: MemoryAccess::Write, ..
    }) if address == DATA + 3)
    };
    assert!(denied(guest.step().expect_err("last byte read-only")));
    assert!(denied(
        guest.patch(DATA, &[0; 4]).expect_err("last byte read-only")
    ));
    assert_eq!(guest.read(DATA, 4)?.as_ref(), [10, 11, 12, 13]);
    assert_eq!(guest.epoch(), Epoch(0));
    guest.protect(DATA + 3, Permissions::RW)?;
    guest.step()?;
    assert_eq!(guest.read(DATA, 4)?.as_ref(), [1, 2, 3, 4]);
    guest.unmap(DATA + 1)?;
    assert!(
        matches!(guest.patch(DATA, &[5; 4]), Err(DynamicExecError::Memory(MemoryError::Unmapped {
        address, access: MemoryAccess::Write
    })) if address == DATA + 1)
    );
    assert_eq!(guest.read(DATA, 1)?.as_ref(), [1]);
    Ok(())
}

#[test]
fn execute_does_not_imply_data_read_or_write() -> Result<()> {
    let mut config = DynamicConfig::new(CODE);
    config.register(RDI, word(CODE))?;
    config.map(CODE, vec![0x8b, 7, 0, 0], Permissions::X)?; // mov eax,[rdi]
    let mut guest = machine(config)?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
            address: CODE,
            access: MemoryAccess::Read,
            ..
        }))
    ));
    assert!(matches!(
        guest.patch(CODE, &[0x90]),
        Err(DynamicExecError::Memory(MemoryError::PermissionDenied {
            address: CODE,
            access: MemoryAccess::Write,
            ..
        }))
    ));
    guest.protect(CODE, Permissions::RX)?;
    guest.step()?;
    assert_eq!(guest.register(RAX)?, word(0x078b));
    Ok(())
}

fn repeat(count: u64, ir_steps: usize) -> Result<DynamicMachine> {
    let mut config = DynamicConfig::new(CODE);
    config.limits.ir_steps_per_instruction = ir_steps;
    config.map(CODE, vec![0xf3, 0xa4], Permissions::RX)?; // rep movsb
    config.map(DATA, vec![7, 1, 2, 3, 4], Permissions::RW)?;
    config.register(x86::DF, Bits::from_u64(Width::B1, 0))?;
    config.register(RSI, word(DATA))?;
    config.register(RDI, word(DATA + 1))?;
    config.register(RCX, word(count))?;
    machine(config)
}

#[test]
fn repeated_stores_are_visible_inside_the_unit_and_undone_on_a_late_fault() -> Result<()> {
    let mut guest = repeat(5, 1000)?;
    let before = guest.state.registers.clone();
    assert!(
        matches!(guest.step(), Err(DynamicExecError::Memory(MemoryError::Unmapped {
        address, access: MemoryAccess::Write
    })) if address == DATA + 5)
    );
    assert_eq!(guest.state.registers, before);
    assert_eq!(guest.read(DATA, 5)?.as_ref(), [7, 1, 2, 3, 4]);
    guest.map(DATA + 5, vec![5], Permissions::RW)?;
    guest.step()?;
    assert_eq!(guest.read(DATA, 6)?.as_ref(), [7; 6]);
    assert_eq!(guest.register(RCX)?, word(0));
    assert_eq!(guest.register(RDI)?, word(DATA + 6));
    Ok(())
}

#[test]
fn late_rep_stosb_fault_restores_write_only_memory() -> Result<()> {
    let mut config = DynamicConfig::new(CODE);
    config.map(CODE, vec![0xf3, 0xaa], Permissions::RX)?; // rep stosb
    config.map(DATA, vec![1, 2, 3], Permissions::W)?;
    config.register(x86::DF, Bits::from_u64(Width::B1, 0))?;
    config.register(RDI, word(DATA))?;
    config.register(RAX, word(0x5a))?;
    config.register(RCX, word(4))?;
    let mut guest = machine(config)?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Memory(MemoryError::Unmapped {
            address, access: MemoryAccess::Write
        })) if address == DATA + 3
    ));
    assert_eq!(guest.register(RDI)?, word(DATA));
    assert_eq!(guest.register(RCX)?, word(4));
    guest.protect(DATA, Permissions::R)?;
    assert_eq!(guest.read(DATA, 3)?.as_ref(), [1, 2, 3]);
    Ok(())
}

#[test]
fn intra_instruction_limit_cannot_publish_half_a_repeat() -> Result<()> {
    let mut guest = repeat(4, 40)?;
    let before = guest.state.registers.clone();
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::IrStepLimit {
            pc: CODE,
            limit: 40
        })
    ));
    assert_eq!(guest.state.registers, before);
    assert_eq!(guest.epoch(), Epoch(0));
    assert_eq!(guest.read(DATA, 5)?.as_ref(), [7, 1, 2, 3, 4]);
    Ok(())
}

#[test]
fn replay_cannot_change_the_decoded_length() -> Result<()> {
    static LAYOUT: LazyLock<ReplayLayout> =
        LazyLock::new(|| ReplayLayout::new([], []).expect("empty layout"));
    let replay = DynamicReplay {
        layout: &LAYOUT,
        prepare: |unit| {
            unit.len = usize::MAX;
            Ok(())
        },
    };
    for mode in [FetchMode::Cached, FetchMode::Refetch] {
        let mut config = DynamicConfig::new(CODE);
        config.fetch_mode = mode;
        config.map(CODE, vec![0x90], Permissions::X)?;
        let mut guest = DynamicMachine::new(config, &arch_x86::X86, Some(replay))?;
        let before = guest.cursor();
        assert!(matches!(
            guest.step(),
            Err(DynamicExecError::InvalidUnit { pc: CODE, .. })
        ));
        assert_eq!(guest.cursor(), before);
    }
    Ok(())
}

// Invalidate a bound flag first, then enough independent slots that their
// payload alone exceeds the checkpoint budget, without growing guest RAM.
fn invalidating_replay(ir_steps: usize) -> Result<DynamicMachine> {
    static LAYOUT: LazyLock<ReplayLayout> = LazyLock::new(|| {
        let carriers = std::iter::once(x86::CF).chain((0x1000..0x1800).map(RegId));
        let bindings = carriers.enumerate().map(|(index, reg)| {
            StatusBinding::new(StatusSlot::new(index).expect("bounded slot"), reg)
        });
        ReplayLayout::new(bindings, []).expect("distinct carriers")
    });
    let replay = DynamicReplay {
        layout: &LAYOUT,
        prepare: |unit| {
            let invalidations = LAYOUT.status().iter().map(|binding| Inst {
                results: vec![],
                op: Op::Observe(ObservationOp::Invalidate(binding.slot())),
                args: vec![],
            });
            unit.function.blocks[0].insts.splice(..0, invalidations);
            Ok(())
        },
    };
    let mut config = DynamicConfig::new(CODE);
    config.limits.ir_steps_per_instruction = ir_steps;
    config.limits.checkpoints.max_total_bytes = 4096;
    config.register(x86::CF, Bits::from_u64(Width::B1, 1))?;
    config.map(CODE, vec![0x90], Permissions::X)?;
    DynamicMachine::new(config, &arch_x86::X86, Some(replay))
}

#[test]
fn checkpoint_charges_register_and_ram_roots_without_invalid_slots() -> Result<()> {
    let mut config = DynamicConfig::new(CODE);
    config.map(CODE, vec![0x90], Permissions::X)?;
    config.limits.checkpoints.max_total_bytes = 1024;
    assert!(matches!(
        machine(config)?.checkpoint(),
        Err(DynamicExecError::Runtime(
            RuntimeError::CheckpointBudgetExceeded { .. }
        ))
    ));
    Ok(())
}

#[test]
fn checkpoint_byte_limit_charges_invalid_replay_slots() -> Result<()> {
    let mut guest = invalidating_replay(4096)?;
    let initial = guest.checkpoint()?;
    guest.release_checkpoint(&initial)?;
    guest.step()?;
    assert!(matches!(
        guest.register(x86::CF),
        Err(DynamicExecError::InvalidRegister { .. })
    ));
    assert!(matches!(
        guest.checkpoint(),
        Err(DynamicExecError::Runtime(RuntimeError::CheckpointBudgetExceeded {
            requested_bytes, limit_bytes, active_checkpoints: 0, ..
        })) if requested_bytes > limit_bytes
    ));
    Ok(())
}

#[test]
fn intra_instruction_limit_restores_bound_flag_validity() -> Result<()> {
    let mut guest = invalidating_replay(1)?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::IrStepLimit { pc: CODE, limit: 1 })
    ));
    assert_eq!(guest.register(x86::CF)?, Bits::from_u64(Width::B1, 1));
    Ok(())
}

#[test]
fn handles_are_machine_local_budgeted_and_not_reused() -> Result<()> {
    let mut config = DynamicConfig::new(CODE);
    config.limits.checkpoints.max_checkpoints = 1;
    let mut first = machine(config)?;
    let mut second = machine(DynamicConfig::new(CODE))?;
    let saved = first.checkpoint()?;
    let foreign = second.checkpoint()?;
    assert!(matches!(
        first.restore(&foreign),
        Err(DynamicExecError::ForeignCheckpoint)
    ));
    assert!(matches!(
        first.release_checkpoint(&foreign),
        Err(DynamicExecError::ForeignCheckpoint)
    ));
    assert!(matches!(
        first.checkpoint(),
        Err(DynamicExecError::Runtime(
            RuntimeError::CheckpointBudgetExceeded { .. }
        ))
    ));
    first.release_checkpoint(&saved)?;
    let replacement = first.checkpoint()?;
    assert!(matches!(
        first.restore(&saved),
        Err(DynamicExecError::Runtime(RuntimeError::UnknownCheckpoint(
            _
        )))
    ));
    first.restore(&replacement)?;
    assert_eq!(first.epoch(), Epoch(1));
    let mut config = DynamicConfig::new(CODE);
    config.limits.checkpoints.max_total_bytes = 2048;
    config.map(DATA, vec![1; 4096], Permissions::RW)?;
    assert!(matches!(
        machine(config)?.checkpoint(),
        Err(DynamicExecError::Runtime(
            RuntimeError::CheckpointBudgetExceeded { .. }
        ))
    ));
    Ok(())
}

#[test]
fn malformed_encodings_and_traps_are_not_implicit_stops() -> Result<()> {
    let mut guest = machine(DynamicConfig::new(CODE))?;
    guest.map(CODE, vec![0x66; 15], Permissions::RWX)?;
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Decode {
            pc: CODE,
            boundary: None,
            ..
        })
    ));
    guest.patch(CODE, &[0x0f, 0x0b])?; // ud2
    assert!(matches!(
        guest.step(),
        Err(DynamicExecError::Trap { pc: CODE, .. })
    ));
    assert_eq!(
        guest.cursor(),
        DynamicCursor {
            pc: CODE,
            instructions: 0
        }
    );
    Ok(())
}
