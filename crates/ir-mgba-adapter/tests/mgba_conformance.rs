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

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
#[test]
fn rom_path_digest_rejects_symlinks_even_without_live_mgba() {
    let (path, bytes) = write_temp_rom("digest");
    let link = path.with_file_name("link.gba");
    std::os::unix::fs::symlink(&path, &link).expect("link ROM");
    assert_eq!(MgbaMachine::rom_path_digest(&path).expect("regular ROM"), ImageDigest(ir_protocol::image_sha1(&bytes)));
    let error = MgbaMachine::rom_path_digest(&link).expect_err("digest must not follow symlinks");
    assert!(error.to_string().contains("symlink"), "{error}");
    fs::remove_dir_all(path.parent().expect("ROM directory")).expect("remove fixture");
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
    let mut client = TransportMachine::connect(stdout, stdin, &contract).expect("connect IRPB v8");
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
fn rtc_epoch_rejects_invalid_or_repeated_values_before_loading_the_rom() {
    for args in [
        &["--rtc-epoch"][..],
        &["--rtc-epoch", "-1"],
        &["--rtc-epoch", "0"],
        &["--rtc-epoch", "946684799"],
        &["--rtc-epoch", "4030862012"],
        &["--rtc-epoch", "9223372036854775808"],
        &["--rtc-epoch", "946684800", "--rtc-epoch", "946684801"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"))
            .args(["--rom", "unused.gba"]).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains("--rtc-epoch"), "{args:?}");
    }
}

#[cfg(unix)]
#[test]
fn pinned_rtc_stops_after_one_restart_if_tzdir_is_stripped() {
    let out = run_with_deadline(
        Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"))
            .env("IR_MGBA_RTC_REEXEC", "1")
            .env("TZ", "UTC0")
            .env_remove("TZDIR")
            .args(["--rom", "unused.gba", "--rtc-epoch", "946684800"]),
        std::time::Duration::from_secs(3),
    );
    assert_eq!(out.status.code(), Some(1));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("cannot retain TZ=UTC0 and TZDIR=/dev/null after restart"), "{err}");
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
mod rtc {
    use super::*;
    use ir_mgba_adapter::machine::supports_pinned_rtc;
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    const NARROW_TIME: &str = "--rtc-epoch requires 64-bit time_t";

    const EPOCH: i64 = 1_710_053_999; // One second before US spring DST, in UTC.
    const BEFORE: [u8; 7] = [0x24, 3, 0x10, 0, 6, 0x59, 0x59];
    const AFTER: [u8; 7] = [0x24, 3, 0x10, 0, 7, 0, 0];
    const Y2K: [u8; 7] = [0, 1, 1, 6, 0, 0, 0];

    // Synthetic ARM cartridge. Exercise the actual GPIO wire protocol, not a
    // helper that re-evaluates the host's clock formula on behalf of the test.
    fn cartridge() -> Vec<u8> {
        let mut rom = vec![0u8; 0x800];
        rom[0..4].copy_from_slice(&0xea00_002eu32.to_le_bytes()); // b 0x080000c0
        rom[0xac..0xb0].copy_from_slice(b"BPEE"); // mGBA override: RTC + Flash1M
        rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes()); // idle until sampled
        let mut code = Vec::new();
        let mut write = |off: u32, pins: u32| {
            code.extend([0xe3a0_1000 | pins, 0xe1c0_10b0 | off]); // mov r1,#pins; strh r1,[r0,#off]
        };
        write(4, 1); // enable GPIO reads
        write(2, 7); // CS, SIO and SCK outputs
        write(0, 1);
        write(0, 5); // assert CS
        for bit in 0..8 {
            let pins = 4 | (((0xa6 >> bit) & 1) << 1); // RTC_DATETIME read, LSB first
            write(0, pins);
            write(0, pins | 1);
        }
        write(2, 5); // switch SIO to input
        for _ in 0..56 {
            code.extend([
                0xe1c0_40b0, // strh r4,[r0]      SCK low: shift out one bit
                0xe1d0_20b0, // ldrh r2,[r0]
                0xe4c3_2001, // strb r2,[r3],#1   save pins to IWRAM
                0xe1c0_50b0, // strh r5,[r0]      SCK high
            ]);
        }
        code.push(0xeaff_fffe); // b .
        for (dst, word) in rom[0x100..].as_chunks_mut::<4>().0.iter_mut().zip(code) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        finish_rom(rom)
    }

    fn begin(machine: &mut impl MutableMachine) {
        let reg = |id, val: u32| (RegId(id), Bits::from_u64(Width::B32, u64::from(val)));
        machine.apply(&StateDelta {
            regs: BTreeMap::from([
                reg(0, GBA_ROM_BASE + 0xc4), reg(3, GBA_IWRAM_BASE),
                reg(4, 4), reg(5, 5), reg(15, GBA_ROM_BASE + 0x100),
            ]),
            ..StateDelta::default()
        }).unwrap();
        // 42 instructions to latch the date, then 12 of 56 bits (mid-byte).
        machine.run(RunUntil::Steps(42 + 12 * 4)).unwrap();
    }

    fn finish(machine: &mut impl ObservableMachine) -> [u8; 7] {
        machine.run(RunUntil::Steps(44 * 4)).unwrap();
        let addr = u64::from(GBA_IWRAM_BASE);
        let snap = machine.snapshot(&StateQuery {
            regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(addr, 56).unwrap())],
        }).unwrap();
        let pins = snap.mem.read_exact(addr, 56).unwrap();
        let mut bcd = [0; 7];
        for (bit, pins) in pins.into_iter().enumerate() {
            bcd[bit / 8] |= ((pins >> 1) & 1) << (bit % 8);
        }
        bcd
    }

    fn sample(machine: &mut impl MutableMachine) -> [u8; 7] {
        begin(machine);
        finish(machine)
    }

    fn narrow_time_t() -> bool {
        #[cfg(target_pointer_width = "64")]
        assert!(supports_pinned_rtc(), "64-bit mGBA must support --rtc-epoch");
        cfg!(target_pointer_width = "32") && !supports_pinned_rtc()
    }

    fn shadow_utc(dir: &Path) {
        // TZif v1: no transitions, one UTC-04:00 type, four abbreviation bytes.
        let mut tz = [0; 54];
        tz[..4].copy_from_slice(b"TZif");
        tz[39] = 1;
        tz[43] = 4;
        tz[44..48].copy_from_slice(&(-14_400_i32).to_be_bytes());
        tz[50..].copy_from_slice(b"EDT\0");
        fs::write(dir.join("UTC0"), tz).unwrap();
    }

    #[test]
    fn in_process_refuses_shadowable_or_non_utf8_timezone() {
        const ROM: &str = "IR_MGBA_REJECT_TZ_ROM";
        if let Some(path) = std::env::var_os(ROM) {
            let mut cfg = MgbaConfig::new(path.into());
            cfg.rtc_epoch = Some(EPOCH);
            let err = MgbaMachine::open(&cfg).err().expect("unsafe timezone must be refused");
            assert!(err.to_string().contains("TZ=UTC0 and TZDIR=/dev/null"), "{err}");
            return;
        }
        let path = write_custom_rom("rtc_env", &cartridge());
        let dir = path.parent().unwrap();
        let _guard = TempDirGuard(dir.to_path_buf());
        shadow_utc(dir);
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.args(["--exact", "rtc::in_process_refuses_shadowable_or_non_utf8_timezone"]).env(ROM, &path);
        for out in [
            cmd.env("TZ", "UTC0").env("TZDIR", dir).output().unwrap(),
            cmd.env("TZ", "UTC0").env_remove("TZDIR").output().unwrap(),
            cmd.env("TZ", OsStr::from_bytes(b"UTC0\xff")).env("TZDIR", "/dev/null").output().unwrap(),
        ] {
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.success() && stdout.contains("1 passed"), "{stdout} {}", String::from_utf8_lossy(&out.stderr));
        }
    }

    #[test]
    fn adapter_uses_utc_at_calendar_bounds_and_across_dst_transitions() {
        if !is_available() {
            assert!(!supports_pinned_rtc());
            assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba");
            return;
        }
        let rom = cartridge();
        let path = write_custom_rom("rtc_cli", &rom);
        let dir = path.parent().unwrap();
        let _guard = TempDirGuard(dir.to_path_buf());
        if narrow_time_t() {
            let out = Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"))
                .arg("--rom").arg(&path).args(["--rtc-epoch", &EPOCH.to_string()]).output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert_eq!(
                String::from_utf8_lossy(&out.stderr).trim_end(),
                format!("ir-mgba-adapter: cannot start mGBA with --rom {}: {NARROW_TIME}", path.display())
            );
            return;
        }
        let base = u64::from(GBA_ROM_BASE);
        let contract = ImageContract {
            target: ir_protocol::MachineTarget::GBA,
            sha1: ImageDigest(ir_protocol::image_sha1(&rom)),
            placement: Placement {
                static_base: base, runtime_base: base,
                mapping_spans: vec![AddrSpan::new(base, rom.len() as u64).unwrap()],
            },
        };
        let read_env = |zone: &OsStr, tzdir: Option<&Path>, epoch: i64, frames: u32| {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"));
            cmd.env("TZ", zone).env_remove("TZDIR").env_remove("IR_MGBA_RTC_REEXEC");
            if let Some(dir) = tzdir {
                cmd.env("TZDIR", dir);
            }
            let mut child = cmd.arg("--rom").arg(&path)
                .args(["--rtc-epoch", &epoch.to_string(), "--boot-frames", &frames.to_string()])
                .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            let mut machine = TransportMachine::connect(
                child.stdout.take().unwrap(), child.stdin.take().unwrap(), &contract,
            ).unwrap();
            let time = sample(&mut machine);
            drop(machine);
            assert!(child.wait().unwrap().success());
            time
        };
        shadow_utc(dir);
        // Both a forged zone and an inherited system default must trigger re-exec.
        for tzdir in [Some(dir), None] {
            assert_eq!(read_env(OsStr::new("UTC0"), tzdir, EPOCH, 60), AFTER, "{tzdir:?}");
        }
        let pinned = Some(Path::new("/dev/null"));
        assert_eq!(read_env(OsStr::from_bytes(b"UTC0\xff"), pinned, EPOCH, 60), AFTER);
        let read = |zone: &str, epoch, frames| read_env(OsStr::new(zone), pinned, epoch, frames);
        assert_eq!(read("America/New_York", 946_684_800, 0), Y2K);
        assert_eq!(read("Europe/Berlin", 4_030_862_011, 0), [0x97, 9, 0x24, 2, 0x11, 0x53, 0x31]);
        for zone in ["America/New_York", "Europe/Berlin", "UTC0"] {
            assert_eq!(read(zone, EPOCH, 59), BEFORE, "{zone}");
            assert_eq!(read(zone, EPOCH, 60), AFTER, "{zone}");
            assert_eq!(read(zone, 1_711_846_799, 59), [0x24, 3, 0x31, 0, 0, 0x59, 0x59], "{zone}");
            assert_eq!(read(zone, 1_711_846_799, 60), [0x24, 3, 0x31, 0, 1, 0, 0], "{zone}");
        }
    }

    #[test]
    fn pinned_checkpoint_rewinds_frame_and_preserves_partial_gpio_read() {
        if !is_available() {
            assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba");
            return;
        }
        // Run direct library calls in an isolated UTC process, never set TZ in
        // a running test harness (localtime_r is process-global).
        if !MgbaConfig::has_pinned_rtc_env() {
            let child = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "rtc::pinned_checkpoint_rewinds_frame_and_preserves_partial_gpio_read"])
                .env("TZ", "UTC0").env("TZDIR", "/dev/null").output().unwrap();
            let stdout = String::from_utf8_lossy(&child.stdout);
            assert!(child.status.success() && stdout.contains("1 passed"), "{stdout} {}", String::from_utf8_lossy(&child.stderr));
            return;
        }
        let path = write_custom_rom("rtc_checkpoint", &cartridge());
        let dir = path.parent().unwrap();
        let _guard = TempDirGuard(dir.to_path_buf());
        let save = dir.join("offset.sav");
        let mut bytes = vec![0xff; 128 * 1024];
        bytes.extend(Y2K);
        bytes.push(0x40); // 24h control
        bytes.extend(946_688_400i64.to_le_bytes()); // saved RTC offset of +1 hour
        fs::write(&save, bytes).unwrap();

        let mut cfg = MgbaConfig::new(path.clone());
        cfg.save_path = Some(save);
        cfg.rtc_epoch = Some(EPOCH);
        cfg.boot_frames = 59;
        if narrow_time_t() {
            let err = MgbaMachine::open(&cfg).err().expect("narrow time_t must refuse pinning");
            assert_eq!(err.to_string(), NARROW_TIME);
            return;
        }
        let mut machine = MgbaMachine::open(&cfg).unwrap();
        begin(&mut machine);
        let cp = machine.checkpoint().unwrap();
        let named = dir.join("partial.ss1");
        fs::write(&named, machine.save_state_bytes().unwrap()).unwrap();
        assert_eq!(finish(&mut machine), BEFORE);
        machine.run_frames(1, &[]);
        assert_eq!(machine.frame_counter(), 60);
        assert_eq!(sample(&mut machine), AFTER);
        machine.restore(cp).unwrap();
        assert_eq!(machine.frame_counter(), 59);
        assert_eq!(finish(&mut machine), BEFORE);
        machine.run_frames(1, &[]);
        assert_eq!(sample(&mut machine), AFTER);
        drop(machine);

        // A different session epoch must affect the next latch, not a read
        // already in flight in the saved state.
        let mut loaded = MgbaConfig::new(path.clone());
        loaded.state_path = Some(named.clone());
        loaded.rtc_epoch = Some(946_684_800);
        let mut fresh = MgbaMachine::open(&loaded).unwrap();
        assert_eq!(fresh.frame_counter(), 59);
        assert_eq!(finish(&mut fresh), BEFORE);
        assert_eq!(sample(&mut fresh), Y2K);
        fresh.run_frames(1, &[]);
        assert_eq!(sample(&mut fresh), [0, 1, 1, 6, 0, 0, 1]);
        drop(fresh);

        // Give a normal named state a conflicting mRTCGenericState. Its
        // EXTDATA_RTC header is (tag=4, size=16, absolute file offset).
        let mut src = MgbaMachine::open(&MgbaConfig::new(path)).unwrap();
        src.run_frames(60, &[]);
        let mut state = src.save_state_bytes().unwrap();
        drop(src);
        let header = state.windows(16).find(|w| w[..8] == [4, 0, 0, 0, 16, 0, 0, 0]).unwrap();
        let offset = usize::try_from(u64::from_le_bytes(header[8..].try_into().unwrap())).unwrap();
        let clock = &mut state[offset..offset + 16];
        assert_eq!(clock, [0; 16]); // RTC_NO_OVERRIDE
        clock[..4].copy_from_slice(&1i32.to_ne_bytes()); // RTC_FIXED
        clock[8..].copy_from_slice(&946_684_800_000i64.to_ne_bytes()); // milliseconds
        fs::write(&named, state).unwrap();
        loaded.rtc_epoch = None;
        assert_eq!(sample(&mut MgbaMachine::open(&loaded).unwrap()), Y2K, "fixed override must be effective unpinned");
        loaded.rtc_epoch = Some(EPOCH);
        assert_eq!(sample(&mut MgbaMachine::open(&loaded).unwrap()), AFTER, "pinned session ignores EXTDATA_RTC");
    }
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

#[test]
fn save_file_is_strictly_read_only_missing_refused_and_checkpoints_restore_savedata() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let mut rom = vec![0u8; 0x400];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    put32(&mut rom, 0x00, 0xea00_002e); // b 0x0800_00c0
    // ARM @ 0x0800_00c0: r0 = 0x0e00_0000 (SRAM), ldrb r2, [r0]; mov r1, #0x42; strb r1, [r0]; b .
    put32(&mut rom, 0xc0, 0xe59f_0018); // ldr r0, [pc, #0x18] -> 0xe0 (0x0e00_0000)
    put32(&mut rom, 0xc4, 0xe5d0_2000); // ldrb r2, [r0]
    put32(&mut rom, 0xc8, 0xe3a0_1042); // mov r1, #0x42
    put32(&mut rom, 0xcc, 0xe5c0_1000); // strb r1, [r0]
    put32(&mut rom, 0xd0, 0xe5d0_3000); // ldrb r3, [r0]
    put32(&mut rom, 0xd4, 0xeaff_fffe); // b .
    put32(&mut rom, 0xe0, 0x0e00_0000);
    // GBA SRAM save-type marker so mGBA initializes 32 KiB SRAM.
    rom[0x180..0x189].copy_from_slice(b"SRAM_V113");

    let rom_path = write_custom_rom("save_ro", &finish_rom(rom));
    let _guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let dir = rom_path.parent().unwrap();

    // Missing --save MUST fail without creating a file on disk.
    let missing_save = dir.join("missing.sav");
    let mut missing_cfg = MgbaConfig::new(rom_path.clone());
    missing_cfg.save_path = Some(missing_save.clone());
    assert!(MgbaMachine::open(&missing_cfg).is_err(), "missing --save must be refused");
    assert!(!missing_save.exists(), "missing --save must not be created on disk");

    // Existing .sav file: guest writes to SRAM, checkpoints & restores, and disk bytes NEVER change.
    let save_path = dir.join("game.sav");
    let orig_save = vec![0x11u8; 32 * 1024];
    fs::write(&save_path, &orig_save).expect("write initial sav");
    let orig_sha1 = ir_protocol::image_sha1(&orig_save);

    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    {
        let mut cfg = MgbaConfig::new(rom_path.clone());
        cfg.save_path = Some(save_path);
        let err = MgbaMachine::open(&cfg)
            .err()
            .expect("unsupported platform must refuse save_path");
        assert!(err.to_string().contains("unsupported platform"), "unexpected error: {err}");
        return;
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        let mut cfg = MgbaConfig::new(rom_path.clone());
        cfg.save_path = Some(save_path.clone());
        let mut machine = MgbaMachine::open(&cfg).expect("open with read-only save");
        let q = StateQuery { regs: vec![RegId(2), RegId(3)], mem_spans: vec![] };
        let cp0 = machine.checkpoint().expect("checkpoint before sram write");
        machine.run(RunUntil::Steps(10)).expect("execute sram write");
        let after = machine.snapshot(&q).expect("snapshot after write");
        assert_eq!(after.regs[&RegId(2)].low_u64(), 0x11, "guest must read initial .sav byte");
        assert_eq!(after.regs[&RegId(3)].low_u64(), 0x42, "guest must observe mutated private SRAM");

        // Restore checkpoint: SRAM must revert to 0x11, so re-running reads 0x11 again!
        machine.restore(cp0).expect("restore before sram write");
        machine.run(RunUntil::Steps(3)).expect("re-read sram after restore");
        let after_restore = machine.snapshot(&q).expect("snapshot after restore");
        assert_eq!(after_restore.regs[&RegId(2)].low_u64(), 0x11, "checkpoint restore must revert savedata");
        machine.release_checkpoint(cp0).expect("release cp");
        drop(machine);

        let disk_after = fs::read(&save_path).expect("re-read sav");
        assert_eq!(ir_protocol::image_sha1(&disk_after), orig_sha1, ".sav on disk must stay bit-identical");
    }
}

#[test]
fn thumb_bl_two_step_and_conditional_arm_call_boundary_causality() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let mut rom = vec![0u8; 0x300];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    let put16 = |buf: &mut [u8], off: usize, val: u16| {
        buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
    };
    // Header @ 0x00: b 0x0800_00c0
    put32(&mut rom, 0x00, 0xea00_002e);
    // ARM @ 0x0800_00c0:
    //   cmp r0, r0 (Z=1)
    //   blne 0x0800_00e0 (NOT taken)
    //   bleq 0x0800_00e0 (TAKEN; pc+8=0xd0, off=0x10 -> imm24=4)
    //   b .
    put32(&mut rom, 0xc0, 0xe150_0000);
    put32(&mut rom, 0xc4, 0x1b00_0005); // blne 0xe0 (skipped!)
    put32(&mut rom, 0xc8, 0x0b00_0004); // bleq 0xe0 (taken!)
    put32(&mut rom, 0xcc, 0xeaff_fffe);
    // ARM callee @ 0x0800_00e0: bx lr
    put32(&mut rom, 0xe0, 0xe12f_ff1e);

    // Thumb @ 0x0800_0100: BL 0x0800_0120 (pc_bl1+4=0x104, off=0x1c -> BL1=0xf000, BL2=0xf80e); b .
    put16(&mut rom, 0x100, 0xf000);
    put16(&mut rom, 0x102, 0xf80e);
    put16(&mut rom, 0x104, 0xe7fe);
    // Thumb callee @ 0x0800_0120: mov r0, #7; bx lr
    put16(&mut rom, 0x120, 0x2007);
    put16(&mut rom, 0x122, 0x4770);

    let rom_path = write_custom_rom("call_causality", &finish_rom(rom));
    let _guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let mut machine = MgbaMachine::open(&MgbaConfig::new(rom_path.clone())).expect("open");

    // 1. Conditional skipped ARM blne MUST NOT fire CallBoundary; taken bleq MUST fire.
    let skipped_probe = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::CallBoundary(Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xc4) }),
            projections: vec![ir_protocol::Projection::Count],
            mode: ProbeMode::Stream,
        })
        .expect("install skipped blne probe");
    let taken_probe = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::CallBoundary(Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xc8) }),
            projections: vec![ir_protocol::Projection::Count],
            mode: ProbeMode::Stream,
        })
        .expect("install taken bleq probe");
    machine.run(RunUntil::Steps(6)).expect("run arm calls");
    let arm_events = machine.drain_events().expect("drain arm events");
    assert!(
        !arm_events.iter().any(|e| e.probe_id == skipped_probe),
        "conditionally skipped ARM BL must not fire CallBoundary: {arm_events:?}"
    );
    assert_eq!(
        arm_events.iter().filter(|e| e.probe_id == taken_probe).count(),
        1,
        "taken ARM BL must fire CallBoundary exactly once: {arm_events:?}"
    );

    // 2. Thumb BL two-step across Steps(1) + checkpoint/restore between BL1 and BL2.
    let bl_call = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::CallBoundary(Coord { context: 1, addr: u64::from(GBA_ROM_BASE + 0x100) }),
            projections: vec![ir_protocol::Projection::Count],
            mode: ProbeMode::Stream,
        })
        .expect("install thumb bl call probe");
    let bl_xfer = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::Transfer {
                at: Coord { context: 1, addr: u64::from(GBA_ROM_BASE + 0x100) },
                kind: TransferKind::DirectCall,
            },
            projections: vec![ir_protocol::Projection::TransferTarget],
            mode: ProbeMode::Stream,
        })
        .expect("install thumb bl transfer probe");
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([
                (ir_protocol::registers::gba::T, Bits::from_u64(Width::B1, 1)),
                (ir_protocol::registers::gba::PC, Bits::from_u64(Width::B32, u64::from(GBA_ROM_BASE + 0x100))),
            ]),
            ..StateDelta::default()
        })
        .expect("enter thumb bl1");

    // Step 1 executes BL1 prefix ONLY: must NOT emit call or transfer yet!
    machine.run(RunUntil::Steps(1)).expect("step BL1");
    let after_bl1 = machine.drain_events().expect("drain after BL1");
    assert!(
        after_bl1.is_empty(),
        "Thumb BL1 prefix must not emit call/transfer before BL2 commits: {after_bl1:?}"
    );

    // Checkpoint right between BL1 and BL2, step BL2, verify single emission, restore & re-verify!
    let cp_mid = machine.checkpoint().expect("checkpoint between BL1 and BL2");
    for pass in 0..2 {
        if pass == 1 {
            machine.restore(cp_mid).expect("restore between BL1 and BL2");
        }
        machine.run(RunUntil::Steps(1)).expect("step BL2");
        let after_bl2 = machine.drain_events().expect("drain after BL2");
        assert_eq!(
            after_bl2.iter().filter(|e| e.probe_id == bl_call).count(),
            1,
            "pass {pass}: Thumb BL2 commit must emit CallBoundary once: {after_bl2:?}"
        );
        let xfer = after_bl2
            .iter()
            .find(|e| e.probe_id == bl_xfer)
            .expect("Thumb BL2 commit must emit Transfer");
        let EventPayload::Transfer { src, dst, kind, .. } = &xfer.payload else {
            panic!("expected Transfer, got {xfer:?}");
        };
        assert_eq!(*src, Coord { context: 1, addr: u64::from(GBA_ROM_BASE + 0x100) });
        assert_eq!(*dst, TargetAddr::Module(Coord { context: 1, addr: u64::from(GBA_ROM_BASE + 0x120) }));
        assert_eq!(*kind, TransferKind::DirectCall);
    }
    machine.release_checkpoint(cp_mid).expect("release cp_mid");
}

#[test]
fn chunk_equivalence_oracle_across_bulk_singlestep_breakpoint_and_checkpoint() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    put32(&mut rom, 0x00, 0xea00_002e); // b 0x0800_00c0
    // Tight loop accumulating counter + KEYINPUT into IWRAM+0 / IWRAM+4.
    put32(&mut rom, 0xc0, 0xe59f_0024); // ldr r0, [pc, #0x24] -> 0xec (KEYINPUT)
    put32(&mut rom, 0xc4, 0xe59f_1024); // ldr r1, [pc, #0x24] -> 0xf0 (IWRAM)
    put32(&mut rom, 0xc8, 0xe591_2000); // ldr r2, [r1]
    put32(&mut rom, 0xcc, 0xe282_2001); // add r2, r2, #1
    put32(&mut rom, 0xd0, 0xe581_2000); // str r2, [r1]
    put32(&mut rom, 0xd4, 0xe1d0_30b0); // ldrh r3, [r0]
    put32(&mut rom, 0xd8, 0xe591_4004); // ldr r4, [r1, #4]
    put32(&mut rom, 0xdc, 0xe024_4003); // eor r4, r4, r3
    put32(&mut rom, 0xe0, 0xe581_4004); // str r4, [r1, #4]
    put32(&mut rom, 0xe4, 0xeaff_fff7); // b 0xc8
    put32(&mut rom, 0xec, 0x0400_0130);
    put32(&mut rom, 0xf0, GBA_IWRAM_BASE);

    let rom_path = write_custom_rom("chunk_equiv", &finish_rom(rom));
    let _guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let schedule = ir_mgba_adapter::parse_key_schedule("0:None,1:A,2:B").expect("schedule");
    let query = StateQuery {
        regs: vec![RegId(0), RegId(1), RegId(2), RegId(3), RegId(4), RegId(15)],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 16).unwrap())],
    };
    let total_steps = 80u64;

    let open = || {
        let mut cfg = MgbaConfig::new(rom_path.clone());
        cfg.key_schedule = schedule.clone();
        MgbaMachine::open(&cfg).expect("open")
    };

    // 1. Bulk run
    let mut bulk = open();
    bulk.run(RunUntil::Steps(total_steps)).expect("bulk run");
    let bulk_snap = bulk.snapshot(&query).expect("bulk snap");

    // 2. Single-step run
    let mut single = open();
    for _ in 0..total_steps {
        single.run(RunUntil::Steps(1)).expect("single step");
    }
    let single_snap = single.snapshot(&query).expect("single snap");
    assert_eq!(single_snap.regs, bulk_snap.regs, "single-step regs diverged from bulk");
    assert_eq!(single_snap.mem, bulk_snap.mem, "single-step mem diverged from bulk");

    // 3. Breakpoint/resume run (breaking at loop head 0x0800_00c8 and consuming steps precisely)
    let mut bp = open();
    let bp_id = bp
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::Exec(Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xc8) }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .expect("install bp");
    let mut executed = 0u64;
    while executed < total_steps {
        let stop = bp.run(RunUntil::Steps(total_steps - executed)).expect("bp run");
        executed += stop.steps;
        if executed < total_steps {
            assert_eq!(stop.reason, StopReason::ProbeHit(bp_id));
        }
    }
    let bp_snap = bp.snapshot(&query).expect("bp snap");
    assert_eq!(bp_snap.regs, bulk_snap.regs, "breakpoint/resume regs diverged from bulk");
    assert_eq!(bp_snap.mem, bulk_snap.mem, "breakpoint/resume mem diverged from bulk");

    // 4. Checkpoint mid-run, diverge, restore, finish
    let mut cp_m = open();
    cp_m.run(RunUntil::Steps(35)).expect("first half");
    let cp = cp_m.checkpoint().expect("mid checkpoint");
    cp_m.run(RunUntil::Steps(25)).expect("diverged branch");
    cp_m.restore(cp).expect("restore mid checkpoint");
    cp_m.run(RunUntil::Steps(total_steps - 35)).expect("second half");
    let cp_snap = cp_m.snapshot(&query).expect("cp snap");
    assert_eq!(cp_snap.regs, bulk_snap.regs, "checkpoint replay regs diverged from bulk");
    assert_eq!(cp_snap.mem, bulk_snap.mem, "checkpoint replay mem diverged from bulk");
}

#[test]
fn unsupported_projections_unknown_trigger_apply_ram_before_pipeline_dma_and_ring_overflow() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let mut rom = vec![0u8; 0x300];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    put32(&mut rom, 0x00, 0xea00_002e); // b 0x0800_00c0
    // ARM @ 0x0800_00c0: DMA3 copy 4 words from 0x0300_0100 to 0x0300_0200, then b .
    put32(&mut rom, 0xc0, 0xe59f_0028); // ldr r0, [pc, #0x28] -> 0xf0 (DMA3 base 0x0400_00d4)
    put32(&mut rom, 0xc4, 0xe59f_1028); // ldr r1, [pc, #0x28] -> 0xf4 (src 0x0300_0100)
    put32(&mut rom, 0xc8, 0xe59f_2028); // ldr r2, [pc, #0x28] -> 0xf8 (dst 0x0300_0200)
    put32(&mut rom, 0xcc, 0xe59f_3028); // ldr r3, [pc, #0x28] -> 0xfc (cnt = 0x8400_0004: enable+32bit+4words)
    put32(&mut rom, 0xd0, 0xe580_1000); // str r1, [r0, #0] (DMA3SAD)
    put32(&mut rom, 0xd4, 0xe580_2004); // str r2, [r0, #4] (DMA3DAD)
    put32(&mut rom, 0xd8, 0xe580_3008); // str r3, [r0, #8] (DMA3CNT_L + DMA3CNT_H)
    put32(&mut rom, 0xdc, 0xeaff_fffe); // b .
    put32(&mut rom, 0xf0, 0x0400_00d4);
    put32(&mut rom, 0xf4, GBA_IWRAM_BASE + 0x100);
    put32(&mut rom, 0xf8, GBA_IWRAM_BASE + 0x200);
    put32(&mut rom, 0xfc, 0x8400_0004);

    // Second routine @ 0x0800_0110: DMA3 copy 300 words to 0x0300_0400 (overflows 256-entry watch ring in 1 step!)
    put32(&mut rom, 0x110, 0xe59f_0018); // ldr r0, [pc, #0x18] -> 0x130 (DMA3)
    put32(&mut rom, 0x114, 0xe59f_1018); // ldr r1, [pc, #0x18] -> 0x134 (src)
    put32(&mut rom, 0x118, 0xe59f_2018); // ldr r2, [pc, #0x18] -> 0x138 (dst)
    put32(&mut rom, 0x11c, 0xe59f_3018); // ldr r3, [pc, #0x18] -> 0x13c (cnt = 0x8400_012c: 300 words)
    put32(&mut rom, 0x120, 0xe580_1000);
    put32(&mut rom, 0x124, 0xe580_2004);
    put32(&mut rom, 0x128, 0xe580_3008);
    put32(&mut rom, 0x12c, 0xeaff_fffe);
    put32(&mut rom, 0x130, 0x0400_00d4);
    put32(&mut rom, 0x134, GBA_IWRAM_BASE + 0x100);
    put32(&mut rom, 0x138, GBA_IWRAM_BASE + 0x400);
    put32(&mut rom, 0x13c, 0x8400_012c);

    let rom_path = write_custom_rom("c4_dma_ring", &finish_rom(rom));
    let _guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let mut machine = MgbaMachine::open(&MgbaConfig::new(rom_path.clone())).expect("open");

    // C5: Clean non-GPIO ROM must report VerifiedInterval.
    assert_eq!(machine.attestation().evidence_level, ir_protocol::EvidenceLevel::VerifiedInterval);

    // C4: Unsupported projections rejected at install().
    assert!(machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::Exec(Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xc0) }),
            projections: vec![ir_protocol::Projection::MemSlice {
                base: RegId(0),
                offset: 0,
                len: 4,
            }],
            mode: ProbeMode::Stream,
        })
        .is_err());
    assert!(machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::Exec(Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xc0) }),
            projections: vec![ir_protocol::Projection::ReceiverVptr { reg: RegId(0), offset: 0, vptr_offset: None }],
            mode: ProbeMode::Stream,
        })
        .is_err());

    // C3: Unknown RunUntil::Trigger rejected before stepping.
    let pc_before = machine
        .snapshot(&StateQuery { regs: vec![RegId(15)], mem_spans: vec![] })
        .unwrap()
        .location;
    assert!(matches!(
        machine.run(RunUntil::Trigger(ir_protocol::ProbeId(9999))),
        Err(RuntimeError::UnknownProbe(_))
    ));
    let pc_after = machine
        .snapshot(&StateQuery { regs: vec![RegId(15)], mem_spans: vec![] })
        .unwrap()
        .location;
    assert_eq!(pc_before, pc_after, "unknown Trigger must fail before executing any steps");

    // C3: RAM writes applied BEFORE CPU PC/T pipeline refill in apply().
    let cp_init = machine.checkpoint().expect("cp_init");
    // Put `mov r7, #0x5a; b .` in IWRAM @ 0x0300_0080 and jump PC there in the SAME apply().
    let mut iwram_code = Vec::new();
    iwram_code.extend_from_slice(&0xe3a0_705au32.to_le_bytes()); // mov r7, #0x5a
    iwram_code.extend_from_slice(&0xeaff_fffeu32.to_le_bytes()); // b .
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([
                (ir_protocol::registers::gba::T, Bits::from_u64(Width::B1, 0)),
                (ir_protocol::registers::gba::PC, Bits::from_u64(Width::B32, u64::from(GBA_IWRAM_BASE + 0x80))),
            ]),
            mem: vec![(u64::from(GBA_IWRAM_BASE + 0x80), iwram_code)],
            inputs: BTreeMap::new(),
        })
        .expect("apply RAM code + PC atomically");
    machine.run(RunUntil::Steps(2)).expect("execute freshly written IWRAM code");
    let r7 = machine
        .snapshot(&StateQuery { regs: vec![RegId(7)], mem_spans: vec![] })
        .unwrap()
        .regs[&RegId(7)]
        .low_u64();
    assert_eq!(r7, 0x5a, "CPU pipeline refill must see RAM bytes written in the same apply()");
    machine.restore(cp_init).expect("restore cp_init");

    // C4: DMA write on a multi-word watched span MUST emit WatchHit (never MemAccess with fabricated CPU PC).
    machine
        .apply(&StateDelta {
            mem: vec![(u64::from(GBA_IWRAM_BASE + 0x100), 0x1234_5678u32.to_le_bytes().to_vec())],
            ..StateDelta::default()
        })
        .expect("seed dma src");
    let dma_wp = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::MemAccess {
                span: AddrSpan::new(u64::from(GBA_IWRAM_BASE + 0x200), 16).unwrap(),
                access: ir_protocol::AccessKind::Write,
            },
            projections: vec![ir_protocol::Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect("install dma watch");
    machine.run(RunUntil::Steps(12)).expect("run dma3");
    let dma_events = machine.drain_events().expect("drain dma events");
    assert!(!dma_events.is_empty(), "expected DMA watch events");
    assert!(
        dma_events.iter().all(|e| matches!(e.payload, EventPayload::WatchHit { delta: None, .. })),
        "sub-span DMA events must be WatchHit with delta: None for IRPB wire validity: {dma_events:?}"
    );
    // Also verify the exact sub-span DMA WatchHit drains cleanly over IRPB v8 TransportMachine!
    let mut rpc_child = Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"))
        .args(["--rom", rom_path.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ir-mgba-adapter for dma rpc");
    let rom_bytes = fs::read(&rom_path).expect("read dma rom");
    let rpc_contract = ImageContract {
        target: ir_protocol::MachineTarget::GBA,
        sha1: ImageDigest(ir_protocol::image_sha1(&rom_bytes)),
        placement: Placement {
            static_base: u64::from(GBA_ROM_BASE),
            runtime_base: u64::from(GBA_ROM_BASE),
            mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), rom_bytes.len() as u64).unwrap()],
        },
    };
    let mut rpc_client = TransportMachine::connect(
        rpc_child.stdout.take().unwrap(),
        rpc_child.stdin.take().unwrap(),
        &rpc_contract,
    )
    .expect("connect dma rpc");
    rpc_client
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::MemAccess {
                span: AddrSpan::new(u64::from(GBA_IWRAM_BASE + 0x200), 16).unwrap(),
                access: ir_protocol::AccessKind::Write,
            },
            projections: vec![ir_protocol::Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect("install rpc dma watch");
    rpc_client.run(RunUntil::Steps(12)).expect("run rpc dma");
    let rpc_events = rpc_client.drain_events().expect("sub-span DMA WatchHit must decode cleanly over IRPB v8");
    assert!(
        !rpc_events.is_empty()
            && rpc_events.iter().all(|e| matches!(e.payload, EventPayload::WatchHit { delta: None, .. })),
        "unexpected rpc dma events: {rpc_events:?}"
    );
    drop(rpc_client);
    let _ = rpc_child.wait();
    machine.remove(dma_wp).expect("remove dma_wp");

    // C4: 256-ring overflow (>256 DMA writes in one step) sets events_truncated = true and leaks no partial batch.
    machine.restore(cp_init).expect("restore for ring overflow");
    machine.release_checkpoint(cp_init).expect("release cp_init");
    let ring_wp = machine
        .install(ir_protocol::ProbeSpec {
            trigger: ir_protocol::Trigger::MemAccess {
                span: AddrSpan::new(u64::from(GBA_IWRAM_BASE + 0x400), 1200).unwrap(),
                access: ir_protocol::AccessKind::Write,
            },
            projections: vec![ir_protocol::Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect("install ring overflow watch");
    machine
        .apply(&StateDelta {
            regs: BTreeMap::from([(ir_protocol::registers::gba::PC, Bits::from_u64(Width::B32, u64::from(GBA_ROM_BASE + 0x110)))]),
            ..StateDelta::default()
        })
        .expect("jump to 300-word DMA");
    let stop = machine.run(RunUntil::Steps(12)).expect("run ring overflow DMA");
    assert!(stop.events_truncated, "300-word DMA must trigger events_truncated=true: {stop:?}");
    let leaked = machine.drain_events().expect("drain after overflow");
    assert!(leaked.is_empty(), "overflowed watch ring must not leak partial events: {leaked:?}");
    machine.remove(ring_wp).expect("remove ring_wp");
}

#[cfg(unix)]
#[test]
fn mgba_adapter_cli_accepts_non_utf8_rom_path() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let (src_rom, rom_bytes) = write_temp_rom("non_utf8");
    let dir = src_rom.parent().unwrap().to_path_buf();
    let _guard = TempDirGuard(dir.clone());
    let non_utf8_path = dir.join(OsStr::from_bytes(b"rom_\xff_test.gba"));
    fs::write(&non_utf8_path, &rom_bytes).expect("write non-utf8 rom");

    let adapter_bin = env!("CARGO_BIN_EXE_ir-mgba-adapter");
    let mut child = Command::new(adapter_bin)
        .arg("--rom")
        .arg(&non_utf8_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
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
    let stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let client = TransportMachine::connect(stdout, stdin, &contract).expect("connect non-utf8 rom");
    assert_eq!(client.attestation().evidence_level, ir_protocol::EvidenceLevel::VerifiedInterval);
    drop(client);
    let status = child.wait().expect("wait adapter");
    assert!(status.success(), "ir-mgba-adapter exited with {status}");
}

#[test]
fn parse_key_schedule_file_handles_comments_delimiters_and_rejects_invalid_inputs() {
    use ir_mgba_adapter::parse_key_schedule_file;

    let dir = std::env::temp_dir().join(format!("ir_mgba_keys_unit_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let _guard = TempDirGuard(dir.clone());

    let valid = dir.join("valid.keys");
    fs::write(
        &valid,
        "# full-line comment\r\n\
         \r\n\
         10-12:A+Start  # inline comment\r\n\
         12:B, 15:0x0010, # trailing comma + overlap at frame 12\r\n\
            \t  \n\
         20:Select+R\n",
    )
    .expect("write valid.keys");

    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    {
        let err = parse_key_schedule_file(&valid).expect_err("unsupported platform must fail closed");
        assert!(err.contains("unsupported platform"), "unexpected error: {err}");
        return;
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        use ir_mgba_adapter::{MAX_KEY_SCHEDULE_FILE_BYTES, keys_at_frame};

        let sched = parse_key_schedule_file(&valid).expect("parse valid.keys");
        assert_eq!(keys_at_frame(&sched, 9), 0);
        assert_eq!(keys_at_frame(&sched, 10), (1 << 0) | (1 << 3));
        assert_eq!(keys_at_frame(&sched, 12), (1 << 0) | (1 << 1) | (1 << 3));
        assert_eq!(keys_at_frame(&sched, 15), 1 << 4);
        assert_eq!(keys_at_frame(&sched, 20), (1 << 2) | (1 << 8));

        // Empty / comment-only file yields an empty schedule.
        let comments_only = dir.join("empty.keys");
        fs::write(&comments_only, "# nothing here\n   \n").expect("write empty.keys");
        assert!(parse_key_schedule_file(&comments_only).expect("empty").is_empty());

        // Missing file and directory rejected.
        assert!(parse_key_schedule_file(&dir.join("missing.keys")).is_err());
        assert!(parse_key_schedule_file(&dir).is_err());

        // Symlink rejected.
        let link = dir.join("link.keys");
        std::os::unix::fs::symlink(&valid, &link).expect("create symlink");
        let err = parse_key_schedule_file(&link).expect_err("symlink must be rejected");
        assert!(err.contains("symlink"), "unexpected symlink error: {err}");

        // Invalid UTF-8 rejected.
        let bad_utf8 = dir.join("utf8.keys");
        fs::write(&bad_utf8, [0xff, 0xfe, 0xfd]).expect("write bad utf8");
        assert!(parse_key_schedule_file(&bad_utf8).is_err());

        // Oversized file (> 4 MiB) rejected.
        let big = dir.join("big.keys");
        fs::write(&big, vec![b'#'; MAX_KEY_SCHEDULE_FILE_BYTES + 1]).expect("write big.keys");
        let big_err = parse_key_schedule_file(&big).expect_err("oversized must fail");
        assert!(big_err.contains("limit"), "unexpected big error: {big_err}");

        // Inverted range, unknown button, and out-of-range hex mask fail with line number.
        for (name, body, needle) in [
            ("inverted.keys", "# ok\n20-10:A\n", "line 2"),
            ("unknown.keys", "\n\n5:Turbo\n", "line 3"),
            ("oor.keys", "1:0x400\n", "line 1"),
            ("missing_colon.keys", "10-20\n", "line 1"),
        ] {
            let p = dir.join(name);
            fs::write(&p, body).expect("write bad schedule");
            let err = parse_key_schedule_file(&p).expect_err(name);
            assert!(err.contains(needle), "{name}: expected {needle:?} in {err:?}");
        }
    }
}

#[test]
fn mgba_adapter_cli_keys_file_replay_and_rejections() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    put32(&mut rom, 0x00, 0xea00_002e); // b 0x0800_00c0
    put32(&mut rom, 0xc0, 0xe59f_0038); // ldr r0, [pc, #0x38] -> KEYINPUT
    put32(&mut rom, 0xc4, 0xe59f_1038); // ldr r1, [pc, #0x38] -> IWRAM
    put32(&mut rom, 0xc8, 0xe59f_5038); // ldr r5, [pc, #0x38] -> 0x03ff
    put32(&mut rom, 0xcc, 0xe1d0_30b0); // ldrh r3, [r0]
    put32(&mut rom, 0xd0, 0xe1e0_3003); // mvn r3, r3
    put32(&mut rom, 0xd4, 0xe003_3005); // and r3, r3, r5
    put32(&mut rom, 0xd8, 0xe591_4000); // ldr r4, [r1]
    put32(&mut rom, 0xdc, 0xe184_4003); // orr r4, r4, r3
    put32(&mut rom, 0xe0, 0xe581_4000); // str r4, [r1]
    put32(&mut rom, 0xe4, 0xeaff_fff8); // b 0xcc
    put32(&mut rom, 0x100, 0x0400_0130);
    put32(&mut rom, 0x104, GBA_IWRAM_BASE);
    put32(&mut rom, 0x108, 0x03ff);

    let rom_bytes = finish_rom(rom);
    let rom_path = write_custom_rom("keys_file_cli", &rom_bytes);
    let dir = rom_path.parent().unwrap().to_path_buf();
    let _guard = TempDirGuard(dir.clone());

    let keys_path = dir.join("movie.keys");
    fs::write(&keys_path, "# comment\n1-2:A+Start # press\n\n3:B\n").expect("write movie.keys");

    let adapter_bin = env!("CARGO_BIN_EXE_ir-mgba-adapter");

    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    {
        let out = Command::new(adapter_bin)
            .arg("--rom")
            .arg(&rom_path)
            .args(["--keys-file"])
            .arg(&keys_path)
            .output()
            .expect("keys-file on unsupported platform");
        assert_eq!(out.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out.stderr).contains("unsupported platform"));
        return;
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        let contract = ImageContract {
            target: ir_protocol::MachineTarget::GBA,
            sha1: ImageDigest(ir_protocol::image_sha1(&rom_bytes)),
            placement: Placement {
                static_base: u64::from(GBA_ROM_BASE),
                runtime_base: u64::from(GBA_ROM_BASE),
                mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), rom_bytes.len() as u64).unwrap()],
            },
        };
        let read_seen_keys = |extra: &[&std::ffi::OsStr]| -> u32 {
            let mut child = Command::new(adapter_bin)
                .arg("--rom")
                .arg(&rom_path)
                .args(["--boot-frames", "4"])
                .args(extra)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn ir-mgba-adapter");
            let mut client = TransportMachine::connect(
                child.stdout.take().unwrap(),
                child.stdin.take().unwrap(),
                &contract,
            )
            .expect("connect");
            let snap = client
                .snapshot(&StateQuery {
                    regs: vec![],
                    mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 4).unwrap())],
                })
                .expect("snapshot");
            drop(client);
            let status = child.wait().expect("wait");
            assert!(status.success(), "adapter exited {status}");
            u32::from_le_bytes(snap.mem.read_exact(u64::from(GBA_IWRAM_BASE), 4).unwrap().try_into().unwrap())
        };

        let from_inline = read_seen_keys(&["--keys".as_ref(), "1-2:A+Start,3:B".as_ref()]);
        let from_file = read_seen_keys(&["--keys-file".as_ref(), keys_path.as_os_str()]);
        assert_eq!(from_inline, 0x000b);
        assert_eq!(from_file, from_inline);

        // Negative CLI controls (exit code 2).
        let both = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys", "0:A", "--keys-file"])
            .arg(&keys_path)
            .output()
            .expect("both");
        assert_eq!(both.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&both.stderr).contains("not both"));

        let repeated = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys-file"])
            .arg(&keys_path)
            .args(["--keys-file"])
            .arg(&keys_path)
            .output()
            .expect("repeated");
        assert_eq!(repeated.status.code(), Some(2));

        let repeated_keys = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys", "0:A", "--keys", "1:B"])
            .output()
            .expect("repeated keys");
        assert_eq!(repeated_keys.status.code(), Some(2));

        let missing = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys-file"])
            .arg(dir.join("nope.keys"))
            .output()
            .expect("missing");
        assert_eq!(missing.status.code(), Some(2));

        let inverted_path = dir.join("inv.keys");
        fs::write(&inverted_path, "10-5:A\n").expect("write inv.keys");
        let inverted = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys-file"])
            .arg(&inverted_path)
            .output()
            .expect("inverted");
        assert_eq!(inverted.status.code(), Some(2));

        let link_path = dir.join("link.keys");
        std::os::unix::fs::symlink(&keys_path, &link_path).expect("symlink");
        let sym = Command::new(adapter_bin)
            .args(["--rom"])
            .arg(&rom_path)
            .args(["--keys-file"])
            .arg(&link_path)
            .output()
            .expect("symlink cli");
        assert_eq!(sym.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&sym.stderr).contains("symlink"));

        let fifo_path = dir.join("pipe.keys");
        let mkfifo = Command::new("mkfifo").arg(&fifo_path).status().expect("mkfifo");
        assert!(mkfifo.success());
        let fifo = run_with_deadline(
            Command::new(adapter_bin)
                .args(["--rom"])
                .arg(&rom_path)
                .args(["--keys-file"])
                .arg(&fifo_path),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(fifo.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&fifo.stderr).contains("regular file"));

        // Direct `--state` admission checks: missing, empty, symlink, directory, FIFO, oversized.
        use ir_mgba_adapter::MAX_GBA_STATE_BYTES;
        let state_missing = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(dir.join("nope.ss1")),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_missing.status.code(), Some(1));

        let empty_state = dir.join("empty.ss1");
        fs::write(&empty_state, b"").expect("write empty state");
        let state_empty = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&empty_state),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_empty.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&state_empty.stderr).contains("empty"));

        let state_link = dir.join("link.ss1");
        std::os::unix::fs::symlink(&empty_state, &state_link).expect("symlink state");
        let state_sym = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&state_link),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_sym.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&state_sym.stderr).contains("symlink"));

        let state_dir = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&dir),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_dir.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&state_dir.stderr).contains("regular file"));

        let state_fifo_path = dir.join("pipe.ss1");
        let mkfifo_s = Command::new("mkfifo").arg(&state_fifo_path).status().expect("mkfifo state");
        assert!(mkfifo_s.success());
        let state_fifo = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&state_fifo_path),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_fifo.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&state_fifo.stderr).contains("regular file"));

        let big_state = dir.join("big.ss1");
        let f = fs::File::create(&big_state).expect("create big state");
        f.set_len((MAX_GBA_STATE_BYTES + 1) as u64).expect("set_len big state");
        drop(f);
        let state_big = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&big_state),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_big.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&state_big.stderr).contains("limit"));

        let bad_state = dir.join("malformed.ss1");
        fs::write(&bad_state, b"not-a-mgba-savestate").expect("write malformed state");
        let state_bad = run_with_deadline(
            Command::new(adapter_bin).arg("--rom").arg(&rom_path).arg("--state").arg(&bad_state),
            std::time::Duration::from_secs(5),
        );
        assert_eq!(state_bad.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&state_bad.stderr).contains("mCoreLoadStateNamed"),
            "expected mCoreLoadStateNamed failure: {}",
            String::from_utf8_lossy(&state_bad.stderr)
        );
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
#[test]
fn savestate_file_round_trip_restores_state_in_fresh_machine_and_cli() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let (rom_path, rom_bytes) = write_temp_rom("state_rt");
    let dir = rom_path.parent().unwrap().to_path_buf();
    let _guard = TempDirGuard(dir.clone());
    let state_path = dir.join("saved.ss1");

    let q = StateQuery {
        regs: vec![RegId(0), RegId(4), RegId(15)],
        mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(u64::from(GBA_IWRAM_BASE), 16).unwrap())],
    };

    let (expected_frame, expected_snap) = {
        let mut src = MgbaMachine::open(&MgbaConfig::new(rom_path.clone())).expect("open src");
        src.run_frames(3, &[]);
        src.apply(&StateDelta {
            regs: BTreeMap::from([(RegId(4), Bits::from_u64(Width::B32, 0xcafe_babe))]),
            mem: vec![(u64::from(GBA_IWRAM_BASE), 0x1122_3344u32.to_le_bytes().to_vec())],
            inputs: BTreeMap::new(),
        })
        .expect("seed state");
        let snap = src.snapshot(&q).expect("src snapshot");
        let frame = src.frame_counter();
        let bytes = src.save_state_bytes().expect("save named state");
        assert!(!bytes.is_empty());
        fs::write(&state_path, &bytes).expect("write saved.ss1");
        // Mutate and advance source after saving to ensure fresh load truly restores snapshot.
        src.apply(&StateDelta {
            regs: BTreeMap::from([(RegId(4), Bits::from_u64(Width::B32, 0))]),
            mem: vec![(u64::from(GBA_IWRAM_BASE), 0u32.to_le_bytes().to_vec())],
            inputs: BTreeMap::new(),
        })
        .expect("clobber src");
        src.run_frames(2, &[]);
        assert_ne!(src.frame_counter(), frame);
        (frame, snap)
    };

    // 1. Fresh in-process `MgbaMachine::open` with `state_path`.
    let mut cfg = MgbaConfig::new(rom_path.clone());
    cfg.state_path = Some(state_path.clone());
    let mut restored = MgbaMachine::open(&cfg).expect("open from saved.ss1");
    assert_eq!(restored.frame_counter(), expected_frame, "frame counter must restore from savestate");
    let restored_snap = restored.snapshot(&q).expect("restored snapshot");
    assert_eq!(restored_snap.regs, expected_snap.regs);
    assert_eq!(restored_snap.mem, expected_snap.mem);

    // 2. Fresh out-of-process `ir-mgba-adapter --state` over IRPB v8.
    let mut child = Command::new(env!("CARGO_BIN_EXE_ir-mgba-adapter"))
        .arg("--rom")
        .arg(&rom_path)
        .arg("--state")
        .arg(&state_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ir-mgba-adapter --state");
    let contract = ImageContract {
        target: ir_protocol::MachineTarget::GBA,
        sha1: ImageDigest(ir_protocol::image_sha1(&rom_bytes)),
        placement: Placement {
            static_base: u64::from(GBA_ROM_BASE),
            runtime_base: u64::from(GBA_ROM_BASE),
            mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), rom_bytes.len() as u64).unwrap()],
        },
    };
    let mut client = TransportMachine::connect(
        child.stdout.take().unwrap(),
        child.stdin.take().unwrap(),
        &contract,
    )
    .expect("connect restored adapter");
    let cli_snap = client.snapshot(&q).expect("cli restored snapshot");
    assert_eq!(cli_snap.regs, expected_snap.regs);
    assert_eq!(cli_snap.mem, expected_snap.mem);
    drop(client);
    let status = child.wait().expect("wait adapter");
    assert!(status.success(), "adapter exited {status}");
}

#[cfg(unix)]
fn run_with_deadline(cmd: &mut Command, timeout: std::time::Duration) -> std::process::Output {
    use std::io::Read as _;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn command");
    let deadline = std::time::Instant::now() + timeout;
    let status = loop {
        if let Some(st) = child.try_wait().expect("try_wait") {
            break st;
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("command exceeded {timeout:?} deadline");
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    if let Some(mut s) = child.stdout.take() {
        let _ = s.read_to_end(&mut stdout);
    }
    if let Some(mut s) = child.stderr.take() {
        let _ = s.read_to_end(&mut stderr);
    }
    std::process::Output { status, stdout, stderr }
}

#[test]
fn compiled_key_schedule_merges_overlaps_rewinds_and_scales() {
    use ir_mgba_adapter::{CompiledKeySchedule, KeyEvent, keys_at_frame};

    let events = vec![
        KeyEvent { start_frame: 10, end_frame: 20, keys: 1 << 0 },       // A
        KeyEvent { start_frame: 15, end_frame: 25, keys: 1 << 3 },       // Start (overlap)
        KeyEvent { start_frame: 26, end_frame: 30, keys: 1 << 3 },       // Start (adjacent coalesce)
        KeyEvent { start_frame: 40, end_frame: 45, keys: 0 },            // ignored zero mask
        KeyEvent { start_frame: 50, end_frame: 48, keys: 1 << 1 },       // ignored inverted
        KeyEvent { start_frame: u32::MAX - 1, end_frame: u32::MAX, keys: 1 << 9 }, // L at u32::MAX
    ];
    let compiled = CompiledKeySchedule::compile(&events);
    let mut cursor = 0usize;
    for frame in [0, 9, 10, 14, 15, 20, 21, 25, 26, 30, 31, 42, u32::MAX - 2, u32::MAX - 1, u32::MAX] {
        assert_eq!(
            compiled.keys_at(frame, &mut cursor),
            keys_at_frame(&events, frame),
            "mismatch at frame {frame}"
        );
    }
    // Rewind cursor backward and confirm binary-search reposition stays exact.
    assert_eq!(compiled.keys_at(16, &mut cursor), (1 << 0) | (1 << 3));
    assert_eq!(compiled.keys_at(28, &mut cursor), 1 << 3);
    assert_eq!(compiled.keys_at(0, &mut cursor), 0);
    // Adjacent Start ranges [21..=25] and [26..=30] coalesce into one interval.
    assert_eq!(
        compiled.intervals().len(),
        4,
        "expected [10..=14:A, 15..=20:A|Start, 21..=30:Start, MAX-1..=MAX:L], got {:?}",
        compiled.intervals()
    );

    // Scale test: 50,000 overlapping events across 108,000 frames (30 min @ 60 fps).
    let large: Vec<KeyEvent> = (0u32..50_000)
        .map(|i| KeyEvent {
            start_frame: i * 2,
            end_frame: i * 2 + 3,
            keys: 1 << (i % 10),
        })
        .collect();
    let start = std::time::Instant::now();
    let compiled_large = CompiledKeySchedule::compile(&large);
    let mut cur = 0usize;
    let mut active_frames = 0usize;
    for f in 0u32..108_000 {
        if compiled_large.keys_at(f, &mut cur) != 0 {
            active_frames += 1;
        }
    }
    let elapsed = start.elapsed();
    eprintln!("compiled_key_schedule 50k events / 108k frames: {elapsed:?}");
    assert_eq!(active_frames, 100_002, "expected frames 0..=100_001 active across 108k frames");
}

#[test]
fn explicit_zero_key_schedule_clears_stale_keys_on_frame_transition() {
    if !is_available() {
        assert!(!require_live(), "CUSTOM_IR_REQUIRE_LIVE=1 requires libmgba for mgba_conformance");
        return;
    }
    let (rom_path, _bytes) = write_temp_rom("zero_sched");
    let _guard = TempDirGuard(rom_path.parent().unwrap().to_path_buf());
    let mut cfg = MgbaConfig::new(rom_path);
    cfg.key_schedule = ir_mgba_adapter::parse_key_schedule("0:None").expect("parse 0:None");
    assert!(!cfg.key_schedule.is_empty(), "0:None must stay represented as an explicit schedule");

    let mut machine = MgbaMachine::open(&cfg).expect("open MgbaMachine");
    // Press A via direct setter (does not set `keys_overridden`), then advance one frame
    // via `run(Steps)` until `sync_scheduled_keys` observes the frame transition.
    machine.set_keys(1);
    assert_eq!(machine.get_keys(), 1);
    let start_frame = machine.frame_counter();
    for _ in 0..10 {
        machine.run(RunUntil::Steps(50_000)).expect("step toward next frame");
        if machine.frame_counter() != start_frame {
            break;
        }
    }
    assert_ne!(machine.frame_counter(), start_frame, "expected frame advance");
    assert_eq!(machine.get_keys(), 0, "explicit 0:None schedule must clear stale pressed keys");
}
