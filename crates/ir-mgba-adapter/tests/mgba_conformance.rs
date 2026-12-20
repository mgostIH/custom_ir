//! Synthetic GBA ROM & reversible conformance tests for `ir-mgba-adapter`.
#![allow(clippy::unwrap_used, reason = "integration test assertions")]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use ir_core::ast::{Bits, RegId, Width};
use ir_mgba_adapter::{GBA_IWRAM_BASE, GBA_ROM_BASE, MgbaConfig, MgbaMachine, is_available};
use ir_runtime::engines::{Comparison, DivergenceKind, find_branch_divergence};
use ir_runtime::transport::TransportMachine;
use ir_runtime::{
    AccessKind, AddrSpan, Boundary, CheckpointBudget, CheckpointId, Coord, EventPayload,
    ImageContract, ImageDigest, MemSpanQuery, MutableMachine, ObservableMachine,
    PRIMARY_INPUT_PORT, Placement, ProbeMode, ProbeSpec, Projection, ReturnBoundary,
    ReversibleMachine, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason, TargetAddr,
    TransferKind, Trigger,
};

fn build_synthetic_rom() -> Vec<u8> {
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    let put16 = |buf: &mut [u8], off: usize, val: u16| {
        buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
    };

    // Header entry: b 0x0800_00c0
    put32(&mut rom, 0x00, 0xea00_002e);
    // Fixed value required by GBA header check (0x96) and title.
    rom[0xb2] = 0x96;
    rom[0xa0..0xac].copy_from_slice(b"IRMGBA_TEST ");

    // ARM entry @ 0x0800_00c0
    put32(&mut rom, 0xc0, 0xe59f_0038); // ldr r0, [pc, #0x38] -> 0x0400_0130 (KEYINPUT)
    put32(&mut rom, 0xc4, 0xe59f_2038); // ldr r2, [pc, #0x38] -> 0x0300_0000 (IWRAM)
    put32(&mut rom, 0xc8, 0xe1d0_30b0); // ldrh r3, [r0]
    put32(&mut rom, 0xcc, 0xe313_0001); // tst r3, #1 (A button is active-low bit 0)
    put32(&mut rom, 0xd0, 0x03a0_1011); // moveq r1, #0x11 (A pressed)
    put32(&mut rom, 0xd4, 0x13a0_1022); // movne r1, #0x22 (A released)
    put32(&mut rom, 0xd8, 0xe582_1000); // str r1, [r2]
    put32(&mut rom, 0xdc, 0x059f_4024); // ldreq r4, [pc, #0x24] -> target_a | 1
    put32(&mut rom, 0xe0, 0x159f_4024); // ldrne r4, [pc, #0x24] -> target_b | 1
    put32(&mut rom, 0xe4, 0xe12f_ff14); // bx r4 (indirect ARM -> Thumb interworking)
    for off in (0xe8..0x100).step_by(4) {
        put32(&mut rom, off, 0xe1a0_0000); // nop
    }

    // Literal pool @ 0x100
    put32(&mut rom, 0x100, 0x0400_0130); // KEYINPUT
    put32(&mut rom, 0x104, GBA_IWRAM_BASE);
    put32(&mut rom, 0x108, (GBA_ROM_BASE + 0x110) | 1); // target_a (Thumb)
    put32(&mut rom, 0x10c, (GBA_ROM_BASE + 0x120) | 1); // target_b (Thumb)

    // Thumb target_a @ 0x0800_0110 (A pressed)
    put16(&mut rom, 0x110, 0x25a5); // mov r5, #0xa5
    put16(&mut rom, 0x112, 0x6055); // str r5, [r2, #4]
    put16(&mut rom, 0x114, 0xe7fe); // b .

    // Thumb target_b @ 0x0800_0120 (A released)
    put16(&mut rom, 0x120, 0x255a); // mov r5, #0x5a
    put16(&mut rom, 0x122, 0x6055); // str r5, [r2, #4]
    put16(&mut rom, 0x124, 0xe7fe); // b .

    // Header complement checksum at 0xbd: -(sum(0xa0..0xbc) + 0x19)
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    rom
}

fn write_temp_rom(tag: &str) -> (PathBuf, Vec<u8>) {
    let bytes = build_synthetic_rom();
    let dir = std::env::temp_dir().join(format!("ir_mgba_test_{}_{tag}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("synthetic.gba");
    fs::write(&path, &bytes).expect("write synthetic rom");
    (path, bytes)
}

/// Shared reversible contract identical in spirit to `ir-runtime/tests/reversible_conformance.rs`.
fn check_gba_reversible_contract<M: MutableMachine + ReversibleMachine>(machine: &mut M) {
    let query = StateQuery {
        regs: vec![RegId(0), RegId(3), RegId(15), arch_common::registers::gba::T],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 8).unwrap())],
    };
    let initial = machine.snapshot(&query).expect("initial snapshot");
    assert_eq!(initial.location, TargetAddr::Module(Coord { context: 0, addr: u64::from(GBA_ROM_BASE) }));

    // 1. Checkpoint, mutate register + IWRAM + input, restore, release round-trip.
    let cp = machine.checkpoint().expect("first checkpoint");
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(RegId(3), Bits::from_u64(Width::B32, 0xdead_beef))]),
            mem: vec![(u64::from(GBA_IWRAM_BASE), 0x1234_5678u32.to_le_bytes().to_vec())],
            inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 0x0001)]),
        })
        .expect("mutate state");
    let mutated = machine.snapshot(&query).expect("after mutate");
    assert_eq!(mutated.regs[&RegId(3)].low_u64(), 0xdead_beef);
    assert_eq!(
        mutated.mem.read_exact(u64::from(GBA_IWRAM_BASE), 4).unwrap(),
        0x1234_5678u32.to_le_bytes()
    );
    machine.restore(cp).expect("restore checkpoint");
    let restored = machine.snapshot(&query).expect("after restore");
    assert_eq!(restored.regs, initial.regs);
    assert_eq!(restored.mem, initial.mem);
    machine.release_checkpoint(cp).expect("release checkpoint");

    // 2. Unknown / double release rejected.
    assert!(matches!(machine.release_checkpoint(cp), Err(RuntimeError::UnknownCheckpoint(id)) if id == cp));
    assert!(matches!(machine.restore(CheckpointId(u64::MAX)), Err(RuntimeError::UnknownCheckpoint(_))));

    // 3. Budget exhaustion (max_checkpoints = 1).
    let cp_only = machine.checkpoint().expect("single slot checkpoint");
    assert!(matches!(machine.checkpoint(), Err(RuntimeError::CheckpointBudgetExceeded { .. })));
    machine.release_checkpoint(cp_only).expect("release single slot");

    // 4. Memory permissions & input validation.
    assert!(matches!(
        machine.apply(&StateDelta { mem: vec![(u64::from(GBA_ROM_BASE), vec![0])], ..StateDelta::default() }),
        Err(RuntimeError::ReadOnlyMemory(_))
    ));
    assert!(matches!(
        machine.apply(&StateDelta { inputs: BTreeMap::from([(9u32, 0u64)]), ..StateDelta::default() }),
        Err(RuntimeError::UnsupportedInputPort(9))
    ));
    assert!(matches!(
        machine.snapshot(&StateQuery {
            regs: vec![],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(0x0100_0000, 4).unwrap())],
        }),
        Err(RuntimeError::MissingMemorySpan(_))
    ));

    // 5. Install indirect transfer + IWRAM write watchpoint, verify negative AND positive branch divergence.
    let bx_probe = machine
        .install(ProbeSpec {
            trigger: Trigger::Transfer {
                at: Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xe4) },
                kind: TransferKind::IndirectJump,
            },
            projections: vec![Projection::TransferTarget],
            mode: ProbeMode::Stream,
        })
        .expect("install bx probe");
    let watch_probe = machine
        .install(ProbeSpec {
            trigger: Trigger::MemAccess {
                span: AddrSpan::new(u64::from(GBA_IWRAM_BASE), 4).unwrap(),
                access: AccessKind::Write,
            },
            projections: vec![Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect("install watch probe");

    let idle = StateDelta { inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 0)]), ..StateDelta::default() };
    let press_a = StateDelta { inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 1)]), ..StateDelta::default() };

    // Negative check: identical inputs => no divergence (Equal or StepLimit Inconclusive).
    let eq = find_branch_divergence(machine, &idle, &idle, RunUntil::Steps(20)).expect("same keys diverge");
    assert!(matches!(eq, Comparison::Equal | Comparison::Inconclusive(_)), "unexpected same-key result: {eq:?}");
    assert_eq!(machine.snapshot(&query).unwrap().regs, initial.regs);

    // Positive check: idle vs A pressed => Diverged (first write delta 0x22 vs 0x11 or indirect target!).
    let div = find_branch_divergence(machine, &idle, &press_a, RunUntil::Steps(20)).expect("diff keys diverge");
    match div {
        Comparison::Diverged(d) => assert!(
            matches!(d.kind, DivergenceKind::WriteDelta | DivergenceKind::ControlTarget),
            "unexpected divergence kind: {d:?}"
        ),
        Comparison::Equal | Comparison::Inconclusive(_) => {
            panic!("expected divergence between idle and A pressed, got {div:?}")
        }
    }
    assert_eq!(machine.snapshot(&query).unwrap().regs, initial.regs);
    assert!(machine.drain_events().unwrap().is_empty());

    // 6. Execute A-pressed branch directly and verify exact WatchHit + ARM->Thumb Transfer + IWRAM values.
    let cp_run = machine.checkpoint().unwrap();
    machine.apply(&press_a).unwrap();
    let stop = machine.run(RunUntil::Steps(20)).expect("run 20 steps");
    assert_eq!(stop.reason, StopReason::StepLimit);
    let events = machine.drain_events().unwrap();
    assert!(events.windows(2).all(|w| w[0].epoch <= w[1].epoch), "monotonic epochs");

    let watch_hit = events.iter().find(|e| matches!(e.payload, EventPayload::WatchHit { .. })).expect("WatchHit event");
    let EventPayload::WatchHit { delta: Some(delta), .. } = &watch_hit.payload else {
        panic!("expected write delta on WatchHit");
    };
    assert_eq!(delta.old_bytes, [0, 0, 0, 0]);
    assert_eq!(delta.new_bytes, [0x11, 0, 0, 0]);

    let xfer = events.iter().find(|e| matches!(e.payload, EventPayload::Transfer { .. })).expect("Transfer event");
    let EventPayload::Transfer { src, dst, kind, .. } = &xfer.payload else { unreachable!() };
    assert_eq!(*src, Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xe4) });
    assert_eq!(*dst, TargetAddr::Module(Coord { context: 1, addr: u64::from(GBA_ROM_BASE + 0x110) }));
    assert_eq!(*kind, TransferKind::IndirectJump);

    let after_a = machine.snapshot(&query).unwrap();
    assert_eq!(after_a.regs[&arch_common::registers::gba::T].low_u64(), 1);
    assert_eq!(after_a.mem.read_exact(u64::from(GBA_IWRAM_BASE), 8).unwrap(), [0x11, 0, 0, 0, 0xa5, 0, 0, 0]);

    machine.restore(cp_run).unwrap();
    machine.release_checkpoint(cp_run).unwrap();
    machine.remove(watch_probe).unwrap();
    machine.remove(bx_probe).unwrap();
}

#[test]
fn mgba_machine_satisfies_reversible_conformance() {
    if !is_available() {
        eprintln!("skipping mgba_machine_satisfies_reversible_conformance: libmgba unavailable");
        return;
    }
    let (rom_path, _bytes) = write_temp_rom("direct");
    let mut cfg = MgbaConfig::new(rom_path.clone());
    cfg.checkpoint_budget = CheckpointBudget {
        max_checkpoints: 1,
        max_total_bytes: 16 * 1024 * 1024,
    };
    let mut machine = MgbaMachine::open(&cfg).expect("open MgbaMachine");
    check_gba_reversible_contract(&mut machine);
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}

#[test]
fn mgba_adapter_binary_satisfies_irpb_reversible_conformance() {
    if !is_available() {
        eprintln!("skipping mgba_adapter_binary_satisfies_irpb_reversible_conformance: libmgba unavailable");
        return;
    }
    let (rom_path, rom_bytes) = write_temp_rom("rpc");
    let adapter_bin = env!("CARGO_BIN_EXE_ir-mgba-adapter");
    let mut child = Command::new(adapter_bin)
        .args([
            "--rom",
            rom_path.to_str().unwrap(),
            "--max-checkpoints",
            "1",
            "--max-checkpoint-bytes",
            "16777216",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn ir-mgba-adapter");

    let contract = ImageContract {
        arch: arch_common::MachineTarget::GBA,
        sha1: ImageDigest(arch_common::image_sha1(&rom_bytes)),
        placement: Placement {
            static_base: u64::from(GBA_ROM_BASE),
            runtime_base: u64::from(GBA_ROM_BASE),
            mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), rom_bytes.len() as u64).unwrap()],
        },
    };
    let stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut client = TransportMachine::connect(stdout, stdin, &contract).expect("connect IRPB v4");
    check_gba_reversible_contract(&mut client);
    drop(client);
    let status = child.wait().expect("wait adapter");
    assert!(status.success(), "ir-mgba-adapter exited with {status}");
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}

fn finish_rom(mut rom: Vec<u8>) -> Vec<u8> {
    // Fixed value required by GBA header check (0x96) and title.
    rom[0xb2] = 0x96;
    rom[0xa0..0xac].copy_from_slice(b"IRMGBA_R49  ");
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    rom
}

fn write_custom_rom(tag: &str, bytes: &[u8]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ir_mgba_test_{}_{tag}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("synthetic.gba");
    fs::write(&path, bytes).expect("write synthetic rom");
    path
}

#[test]
fn thumb_pop_r0_bx_r0_counts_as_link_register_return() {
    if !is_available() {
        eprintln!("skipping thumb_pop_r0_bx_r0_counts_as_link_register_return: libmgba unavailable");
        return;
    }
    let mut rom = vec![0u8; 0x200];
    // Header entry @ 0x0800_0000: b 0x0800_00c0
    rom[0x00..0x04].copy_from_slice(&0xea00_002eu32.to_le_bytes());
    // ARM @ 0x0800_00c0: idle loop (we force-enter Thumb @ 0x0800_00d0)
    rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes());
    // Thumb @ 0x0800_00d0: push {lr}; mov r0, #0x42; pop {r0}; bx r0
    let thumb_fn: [u16; 4] = [0xb500, 0x2042, 0xbc01, 0x4700];
    for (i, inst) in thumb_fn.iter().enumerate() {
        rom[0xd0 + i * 2..0xd2 + i * 2].copy_from_slice(&inst.to_le_bytes());
    }
    let rom_path = write_custom_rom("thumb_bx_r0", &finish_rom(rom));
    let mut cfg = MgbaConfig::new(rom_path.clone());
    cfg.max_steps = 100;
    let mut machine = MgbaMachine::open(&cfg).expect("open MgbaMachine");

    let sentinel_lr = 0x09ff_fff1u64;
    let entry_pc = u64::from(GBA_ROM_BASE + 0xd0);
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([
                (arch_common::registers::gba::SP, Bits::from_u64(Width::B32, 0x0300_7f00)),
                (arch_common::registers::gba::LR, Bits::from_u64(Width::B32, sentinel_lr)),
                (arch_common::registers::gba::T, Bits::from_u64(Width::B1, 1)),
                (arch_common::registers::gba::PC, Bits::from_u64(Width::B32, entry_pc)),
            ]),
            ..StateDelta::default()
        })
        .expect("force enter thumb function");

    let stop = machine
        .run(RunUntil::Return(ReturnBoundary::LinkRegister { reg: arch_common::registers::gba::LR }))
        .expect("run until pop/bx return");
    assert_eq!(
        stop.reason,
        StopReason::Returned(TargetAddr::External { context: 1, addr: 0x09ff_fff0 })
    );
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}

#[test]
fn hardware_irq_during_return_stops_at_interrupt_boundary() {
    if !is_available() {
        eprintln!("skipping hardware_irq_during_return_stops_at_interrupt_boundary: libmgba unavailable");
        return;
    }
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    // Header entry @ 0x0800_0000: b 0x0800_00c0
    put32(&mut rom, 0x00, 0xea00_002e);
    // ARM @ 0x0800_00c0: configure Timer 0 IRQ via real STRH/STR writes and spin.
    // r0 = 0x0400_0100 (TM0CNT_L), r1 = 0x0400_0200 (IE/IF/IME), r2 = 0x0300_7ffc (IRQ vector)
    put32(&mut rom, 0xc0, 0xe59f_0038); // ldr r0, [pc, #0x38] -> 0x0400_0100
    put32(&mut rom, 0xc4, 0xe59f_1038); // ldr r1, [pc, #0x38] -> 0x0400_0200
    put32(&mut rom, 0xc8, 0xe59f_2038); // ldr r2, [pc, #0x38] -> 0x0300_7ffc
    put32(&mut rom, 0xcc, 0xe59f_3038); // ldr r3, [pc, #0x38] -> 0x0800_0110 (irq handler)
    put32(&mut rom, 0xd0, 0xe582_3000); // str r3, [r2]
    put32(&mut rom, 0xd4, 0xe3a0_3008); // mov r3, #8 (IRQ_TIMER0)
    put32(&mut rom, 0xd8, 0xe1c1_30b0); // strh r3, [r1] (REG_IE)
    put32(&mut rom, 0xdc, 0xe3a0_3001); // mov r3, #1
    put32(&mut rom, 0xe0, 0xe1c1_30b8); // strh r3, [r1, #8] (REG_IME)
    put32(&mut rom, 0xe4, 0xe3e0_3003); // mvn r3, #3 (0xfffc preload)
    put32(&mut rom, 0xe8, 0xe1c0_30b0); // strh r3, [r0] (TM0CNT_L)
    put32(&mut rom, 0xec, 0xe3a0_30c0); // mov r3, #0xc0 (enable + IRQ)
    put32(&mut rom, 0xf0, 0xe1c0_30b2); // strh r3, [r0, #2] (TM0CNT_H)
    put32(&mut rom, 0xf4, 0xeaff_fffe); // b . (spin waiting for timer IRQ)
    // Literal pool @ 0x100
    put32(&mut rom, 0x100, 0x0400_0100);
    put32(&mut rom, 0x104, 0x0400_0200);
    put32(&mut rom, 0x108, 0x0300_7ffc);
    put32(&mut rom, 0x10c, GBA_ROM_BASE + 0x110);
    // Dummy IRQ handler @ 0x0800_0110 (should never be executed)
    put32(&mut rom, 0x110, 0xeaff_fffe);

    let rom_path = write_custom_rom("timer_irq", &finish_rom(rom));
    let mut cfg = MgbaConfig::new(rom_path.clone());
    cfg.max_steps = 500;
    let mut machine = MgbaMachine::open(&cfg).expect("open MgbaMachine");
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(arch_common::registers::gba::LR, Bits::from_u64(Width::B32, 0x09ff_fff0))]),
            ..StateDelta::default()
        })
        .expect("set sentinel lr");

    let stop = machine
        .run(RunUntil::Return(ReturnBoundary::LinkRegister { reg: arch_common::registers::gba::LR }))
        .expect("run until timer irq boundary");
    assert!(
        matches!(stop.reason, StopReason::ExternalBoundary(Boundary::Interrupt(TargetAddr::Module(_)))),
        "expected Boundary::Interrupt, got {stop:?}"
    );
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}
