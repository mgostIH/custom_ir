//! Synthetic GBA ROM & reversible conformance tests for `ir-mgba-adapter`.
#![allow(clippy::unwrap_used, reason = "integration test assertions")]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use ir_mgba_adapter::{GBA_IWRAM_BASE, GBA_ROM_BASE, MgbaConfig, MgbaMachine, is_available};
use ir_protocol::transport::TransportMachine;
use ir_protocol::{
    AddrSpan, Bits, Boundary, CheckpointBudget, CheckpointId, Coord, EventPayload,
    ImageContract, ImageDigest, MemSpanQuery, MutableMachine, ObservableMachine,
    PRIMARY_INPUT_PORT, Placement, ProbeMode, RegId, ReturnGoal, ReversibleMachine, RunUntil,
    RuntimeError, StateDelta, StateQuery, StopReason, TargetAddr, TransferKind, Width,
};

mod support;
use support::{install_branch_probes, write_temp_rom};

/// Shared reversible contract identical in spirit to `ir-runtime/tests/reversible_conformance.rs`.
fn check_gba_reversible_contract<M: MutableMachine + ReversibleMachine>(machine: &mut M) {
    let query = StateQuery {
        regs: vec![RegId(0), RegId(3), RegId(15), ir_protocol::registers::gba::T],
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

    // 5. Install indirect transfer and IWRAM write probes.
    let (bx_probe, watch_probe) = install_branch_probes(machine);
    let press_a = StateDelta { inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, 1)]), ..StateDelta::default() };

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
    assert_eq!(after_a.regs[&ir_protocol::registers::gba::T].low_u64(), 1);
    assert_eq!(after_a.mem.read_exact(u64::from(GBA_IWRAM_BASE), 8).unwrap(), [0x11, 0, 0, 0, 0xa5, 0, 0, 0]);

    machine.restore(cp_run).unwrap();
    machine.release_checkpoint(cp_run).unwrap();
    machine.remove(watch_probe).unwrap();
    machine.remove(bx_probe).unwrap();
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

#[test]
fn mgba_machine_satisfies_reversible_conformance() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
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
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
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
        target: ir_protocol::MachineTarget::GBA,
        sha1: ImageDigest(ir_protocol::image_sha1(&rom_bytes)),
        placement: Placement {
            static_base: u64::from(GBA_ROM_BASE),
            runtime_base: u64::from(GBA_ROM_BASE),
            mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), rom_bytes.len() as u64).unwrap()],
        },
    };
    let stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut client = TransportMachine::connect(stdout, stdin, &contract).expect("connect IRPB v7");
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

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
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
                (ir_protocol::registers::gba::SP, Bits::from_u64(Width::B32, 0x0300_7f00)),
                (ir_protocol::registers::gba::LR, Bits::from_u64(Width::B32, sentinel_lr)),
                (ir_protocol::registers::gba::T, Bits::from_u64(Width::B1, 1)),
                (ir_protocol::registers::gba::PC, Bits::from_u64(Width::B32, entry_pc)),
            ]),
            ..StateDelta::default()
        })
        .expect("force enter thumb function");

    let stop = machine
        .run(RunUntil::Return(ReturnGoal::Abi))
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
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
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
            regs: BTreeMap::from([(ir_protocol::registers::gba::LR, Bits::from_u64(Width::B32, 0x09ff_fff0))]),
            ..StateDelta::default()
        })
        .expect("set sentinel lr");

    let stop = machine
        .run(RunUntil::Return(ReturnGoal::Abi))
        .expect("run until timer irq boundary");
    assert!(
        matches!(stop.reason, StopReason::ExternalBoundary(Boundary::Interrupt(TargetAddr::Module(_)))),
        "expected Boundary::Interrupt, got {stop:?}"
    );
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}

#[test]
fn multi_frame_boot_key_schedule_wram_mutate_checkpoint_and_watchpoint() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        eprintln!("skipping multi_frame_boot_key_schedule_wram_mutate_checkpoint_and_watchpoint: libmgba unavailable");
        return;
    }
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    // Header entry @ 0x0800_0000: b 0x0800_00c0
    put32(&mut rom, 0x00, 0xea00_002e);
    // ARM @ 0x0800_00c0:
    //   r0 = KEYINPUT (0x0400_0130), r1 = IWRAM (0x0300_0000)
    //   loop:
    //     r2 = [r1 + 0]; r2 += 1; [r1 + 0] = r2
    //     r3 = (~ldrh([r0])) & 0x03ff
    //     r4 = [r1 + 4]; r4 |= r3; [r1 + 4] = r4
    //     b loop
    put32(&mut rom, 0xc0, 0xe59f_0038); // ldr r0, [pc, #0x38] -> 0x100 (KEYINPUT)
    put32(&mut rom, 0xc4, 0xe59f_1038); // ldr r1, [pc, #0x38] -> 0x104 (IWRAM)
    put32(&mut rom, 0xc8, 0xe59f_5038); // ldr r5, [pc, #0x38] -> 0x108 (0x03ff)
    // loop @ 0xcc:
    put32(&mut rom, 0xcc, 0xe591_2000); // ldr r2, [r1]
    put32(&mut rom, 0xd0, 0xe282_2001); // add r2, r2, #1
    put32(&mut rom, 0xd4, 0xe581_2000); // str r2, [r1]
    put32(&mut rom, 0xd8, 0xe1d0_30b0); // ldrh r3, [r0]
    put32(&mut rom, 0xdc, 0xe1e0_3003); // mvn r3, r3
    put32(&mut rom, 0xe0, 0xe003_3005); // and r3, r3, r5
    put32(&mut rom, 0xe4, 0xe591_4004); // ldr r4, [r1, #4]
    put32(&mut rom, 0xe8, 0xe184_4003); // orr r4, r4, r3
    put32(&mut rom, 0xec, 0xe581_4004); // str r4, [r1, #4]
    put32(&mut rom, 0xf0, 0xeaff_fff5); // b 0xcc
    put32(&mut rom, 0x100, 0x0400_0130);
    put32(&mut rom, 0x104, GBA_IWRAM_BASE);
    put32(&mut rom, 0x108, 0x03ff);

    let rom_path = write_custom_rom("multiframe_sched", &finish_rom(rom));
    let _rom_dir_guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let schedule = ir_mgba_adapter::parse_key_schedule("1-2:A+Start,3:B").expect("parse schedule");
    assert_eq!(ir_mgba_adapter::keys_at_frame(&schedule, 0), 0);
    assert_eq!(ir_mgba_adapter::keys_at_frame(&schedule, 1), 0x0009);
    assert_eq!(ir_mgba_adapter::keys_at_frame(&schedule, 3), 0x0002);

    let run_once = || {
        let mut cfg = MgbaConfig::new(rom_path.clone());
        cfg.boot_frames = 4;
        cfg.key_schedule = schedule.clone();
        cfg.checkpoint_budget = CheckpointBudget {
            max_checkpoints: 2,
            max_total_bytes: 16 * 1024 * 1024,
        };
        let mut m = MgbaMachine::open(&cfg).expect("open MgbaMachine");
        let q = StateQuery {
            regs: vec![RegId(2), RegId(4), RegId(15)],
            mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 0x20).unwrap())],
        };
        let booted = m.snapshot(&q).expect("booted snapshot");
        let count = u32::from_le_bytes(booted.mem.read_exact(u64::from(GBA_IWRAM_BASE), 4).unwrap().try_into().unwrap());
        let seen_keys = u32::from_le_bytes(booted.mem.read_exact(u64::from(GBA_IWRAM_BASE + 4), 4).unwrap().try_into().unwrap());
        assert!(count > 100, "expected multi-frame loop progress, got {count}");
        assert_eq!(seen_keys, 0x000b, "expected A|Start|B observed across scheduled frames, got {seen_keys:#x}");

        // Checkpoint, mutate WRAM + verify readback, restore checkpoint + verify revert.
        let cp = m.checkpoint().expect("checkpoint");
        m.apply(&StateDelta {
            mem: vec![(u64::from(GBA_IWRAM_BASE + 0x10), 0xdead_beefu32.to_le_bytes().to_vec())],
            ..StateDelta::default()
        })
        .expect("wram mutate");
        let mutated = m.snapshot(&q).expect("mutated snapshot");
        assert_eq!(
            mutated.mem.read_exact(u64::from(GBA_IWRAM_BASE + 0x10), 4).unwrap(),
            0xdead_beefu32.to_le_bytes()
        );
        // ROM stays strictly read-only.
        assert!(matches!(
            m.apply(&StateDelta {
                mem: vec![(u64::from(GBA_ROM_BASE), vec![0x00])],
                ..StateDelta::default()
            }),
            Err(RuntimeError::ReadOnlyMemory(_))
        ));
        m.restore(cp).expect("restore");
        let restored = m.snapshot(&q).expect("restored snapshot");
        assert_eq!(restored.mem, booted.mem);
        m.release_checkpoint(cp).expect("release");

        // Install write watchpoint on loop counter IWRAM+0x00 and verify WatchHit delta fires.
        let wp = m
            .install(ir_protocol::ProbeSpec {
                trigger: ir_protocol::Trigger::MemAccess {
                    span: AddrSpan::new(u64::from(GBA_IWRAM_BASE), 4).unwrap(),
                    access: ir_protocol::AccessKind::Write,
                },
                projections: vec![ir_protocol::Projection::WriteDelta],
                mode: ProbeMode::Stream,
            })
            .expect("install counter watchpoint");
        let stop = m.run(RunUntil::Steps(30)).expect("step with watchpoint");
        assert_eq!(stop.reason, StopReason::StepLimit);
        let events = m.drain_events().expect("drain events");
        let hit = events
            .iter()
            .find(|e| matches!(e.payload, EventPayload::WatchHit { .. }))
            .expect("expected WatchHit on loop counter");
        let EventPayload::WatchHit { delta: Some(delta), .. } = &hit.payload else {
            panic!("expected WriteDelta on WatchHit");
        };
        let old_v = u32::from_le_bytes(delta.old_bytes.as_slice().try_into().unwrap());
        let new_v = u32::from_le_bytes(delta.new_bytes.as_slice().try_into().unwrap());
        assert_eq!(new_v, old_v.wrapping_add(1), "counter delta mismatch: {old_v} -> {new_v}");
        m.remove(wp).expect("remove wp");
        (booted.regs, booted.mem)
    };

    let first = run_once();
    let second = run_once();
    assert_eq!(first, second, "multi-frame scheduled boot must be deterministic");
    let _ = fs::remove_dir_all(rom_path.parent().unwrap());
}
