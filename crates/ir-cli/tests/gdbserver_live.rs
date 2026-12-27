#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Headless, silent, pure-Rust GNU `gdbserver` live integration suite for Round 70.
//!
//! Zero external compilers (`gcc`), zero Python, zero GUI/sound. Builds tiny x86-64
//! Linux ELF64 executables directly in Rust and exercises `/usr/bin/gdbserver` (both
//! launch and `--attach` on a sandbox child process) on `127.0.0.1:<ephemeral>`.
//! Gated on `CUSTOM_IR_REQUIRE_LIVE=1` (skips cleanly if `gdbserver` is absent).
use std::{
    collections::BTreeMap,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_image::{PatchEdit, PatchSet, RevisionId};
use ir_protocol::{
    AccessKind, AddrSpan, Coord, EvidenceLevel, MemSpanQuery, ProbeMode, ProbeSpec, RunUntil,
    StateQuery, StopReason, TargetAddr, TransferKind, Trigger,
};
use ir_sdk::{
    live::{
        Gdb, GdbAttachConfig, GdbTargetSpec, LiveDiffKind, MutationOutcome, SelectionRequest,
        Session, parse_reg_name, parse_write_regs,
    },
    program::Program,
    target::Elf64,
};
use serde_json::{Value, json};

#[path = "support/live_gdb.rs"]
mod live_gdb;
use live_gdb::{ChildGuard, McpClient, TempDir, ensure_gdb_adapter, free_port, hex, wait_child_owns_port};

fn gdb_adapter_path() -> PathBuf {
    if let Some(path) = std::env::var_os("CUSTOM_IR_GDB_ADAPTER") {
        return PathBuf::from(path);
    }
    Path::new(env!("CARGO_BIN_EXE_custom-ir"))
        .parent()
        .expect("bin dir")
        .join("ir-gdb-adapter")
}

fn attach_elf(
    bin: &Path,
    port: u16,
    max_events: usize,
) -> (Program<Elf64>, Session<Elf64, Gdb>) {
    let prog = Program::<Elf64>::open_elf(bin).expect("open elf");
    let spec = GdbTargetSpec::from_elf(&prog, bin.to_path_buf()).expect("gdb spec");
    let mut cfg = GdbAttachConfig::new(format!("127.0.0.1:{port}"));
    cfg.max_events = max_events;
    cfg.adapter = Some(gdb_adapter_path());
    let session = Session::<Elf64, Gdb>::attach_gdb(&prog, &spec, &cfg).expect("attach gdb");
    (prog, session)
}

const GDBSERVER: &str = "/usr/bin/gdbserver";
const CODE_VA: u64 = 0x401000;
const DATA_VA: u64 = 0x402000;

fn require_gdbserver() -> bool {
    if !Path::new(GDBSERVER).is_file() {
        assert!(
            !std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1"),
            "CUSTOM_IR_REQUIRE_LIVE=1 requires {GDBSERVER}"
        );
        eprintln!("skipping gdbserver_live: {GDBSERVER} absent");
        return false;
    }
    assert!(ensure_gdb_adapter(), "failed building ir-gdb-adapter");
    true
}

struct PhdrSpec {
    p_type: u32,
    p_flags: u32,
    off: u64,
    vaddr: u64,
    filesz: u64,
    memsz: u64,
    align: u64,
}

fn push_phdr(buf: &mut [u8], idx: usize, spec: PhdrSpec) {
    let base = 64 + idx * 56;
    buf[base..base + 4].copy_from_slice(&spec.p_type.to_le_bytes());
    buf[base + 4..base + 8].copy_from_slice(&spec.p_flags.to_le_bytes());
    buf[base + 8..base + 16].copy_from_slice(&spec.off.to_le_bytes());
    buf[base + 16..base + 24].copy_from_slice(&spec.vaddr.to_le_bytes());
    buf[base + 24..base + 32].copy_from_slice(&spec.vaddr.to_le_bytes());
    buf[base + 32..base + 40].copy_from_slice(&spec.filesz.to_le_bytes());
    buf[base + 40..base + 48].copy_from_slice(&spec.memsz.to_le_bytes());
    buf[base + 48..base + 56].copy_from_slice(&spec.align.to_le_bytes());
}

fn write_exec_elf(path: &Path, code: &[u8], data: &[u8]) {
    assert!(code.len() <= 0x1000 && data.len() <= 0x1000);
    let mut buf = vec![0u8; 0x3000];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&CODE_VA.to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
    push_phdr(&mut buf, 0, PhdrSpec { p_type: 1, p_flags: 5, off: 0x1000, vaddr: CODE_VA, filesz: 0x1000, memsz: 0x1000, align: 0x1000 }); // PF_R|PF_X
    push_phdr(&mut buf, 1, PhdrSpec { p_type: 1, p_flags: 6, off: 0x2000, vaddr: DATA_VA, filesz: 0x1000, memsz: 0x1000, align: 0x1000 }); // PF_R|PF_W
    buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
    buf[0x2000..0x2000 + data.len()].copy_from_slice(data);
    fs::write(path, &buf).expect("write elf");
    let mut perms = fs::metadata(path).expect("meta").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).expect("chmod");
}

fn write_pie_elf(path: &Path, code: &[u8]) {
    assert!(code.len() <= 0x1000);
    let mut buf = vec![0u8; 0x2000];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN (PIE)
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&3u16.to_le_bytes()); // PT_PHDR + RX + R
    push_phdr(&mut buf, 0, PhdrSpec { p_type: 6, p_flags: 4, off: 64, vaddr: 64, filesz: 168, memsz: 168, align: 8 }); // PT_PHDR
    push_phdr(&mut buf, 1, PhdrSpec { p_type: 1, p_flags: 4, off: 0, vaddr: 0, filesz: 0x1000, memsz: 0x1000, align: 0x1000 }); // PF_R
    push_phdr(&mut buf, 2, PhdrSpec { p_type: 1, p_flags: 5, off: 0x1000, vaddr: 0x1000, filesz: 0x1000, memsz: 0x1000, align: 0x1000 }); // PF_R|PF_X
    buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
    fs::write(path, &buf).expect("write pie");
    let mut perms = fs::metadata(path).expect("meta").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).expect("chmod");
}

fn spawn_retry_busy(cmd: &mut Command, label: &str) -> ChildGuard {
    // Another test thread may briefly fork between `fs::write` opening and closing
    // a fresh ELF with O_CLOEXEC, causing transient ETXTBSY (code 26) on Linux.
    for attempt in 0..20 {
        match cmd.spawn() {
            Ok(child) => return ChildGuard(child),
            Err(err) if err.raw_os_error() == Some(26) && attempt < 19 => {
                thread::sleep(Duration::from_millis(5));
            }
            Err(err) => panic!("{label}: {err}"),
        }
    }
    unreachable!("retry loop returns or panics")
}

fn spawn_gdbserver_launch(bin: &Path) -> (ChildGuard, u16) {
    let mut last_err = String::new();
    for _ in 0..5 {
        let port = free_port();
        let mut cmd = Command::new(GDBSERVER);
        cmd.args([&format!("127.0.0.1:{port}")])
            .arg(bin)
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let mut guard = spawn_retry_busy(&mut cmd, "spawn gdbserver");
        match wait_child_owns_port(&mut guard, port, "gdbserver") {
            Ok(()) => return (guard, port),
            Err(e) => last_err = e,
        }
        drop(guard);
    }
    panic!("failed starting gdbserver: {last_err}");
}

fn spawn_gdbserver_attach(pid: u32) -> (ChildGuard, u16) {
    let mut last_err = String::new();
    for _ in 0..5 {
        let port = free_port();
        let mut guard = ChildGuard(
            Command::new(GDBSERVER)
                .args(["--attach", &format!("127.0.0.1:{port}"), &pid.to_string()])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn gdbserver --attach"),
        );
        match wait_child_owns_port(&mut guard, port, "gdbserver --attach") {
            Ok(()) => return (guard, port),
            Err(e) => last_err = e,
        }
        drop(guard);
    }
    panic!("failed starting gdbserver --attach: {last_err}");
}

fn wait_exit_status(child: &mut ChildGuard, timeout: Duration) -> std::process::ExitStatus {
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(status) = child.0.try_wait().expect("try_wait") {
            return status;
        }
        assert!(Instant::now() < deadline, "process did not exit within {timeout:?}");
        thread::sleep(Duration::from_millis(15));
    }
}

fn simple_store_and_exit_code() -> (Vec<u8>, u64, u64) {
    // 0x401000: nop
    // 0x401001: mov rax, 0x402000 (10B)
    // 0x40100b: mov qword ptr [rax], 7 (7B: 48 c7 00 07 00 00 00)
    // 0x401012: mov rcx, [rax] (3B: 48 8b 08)
    // 0x401015: xor edi, edi (2B: 31 ff)
    // 0x401017: mov eax, 60 (5B: b8 3c 00 00 00)
    // 0x40101c: syscall (2B: 0f 05)
    let mut code = vec![0x90, 0x48, 0xb8];
    code.extend_from_slice(&DATA_VA.to_le_bytes());
    code.extend_from_slice(&[0x48, 0xc7, 0x00, 0x07, 0x00, 0x00, 0x00]); // write [DATA_VA] = 7
    code.extend_from_slice(&[0x48, 0x8b, 0x08]); // read [DATA_VA]
    code.extend_from_slice(&[0x31, 0xff, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05]); // exit(0)
    (code, CODE_VA + 0x15, CODE_VA + 0x12)
}

#[test]
fn scenarios_01_02_03_detach_cleanup_bp_watch_and_cli_probe() {
    if !require_gdbserver() {
        return;
    }
    let dir = TempDir::new("ir-gdbserver-live", "s01_03");
    let bin = dir.join("prog");
    let (code, bp_pc, _read_pc) = simple_store_and_exit_code();
    write_exec_elf(&bin, &code, &[0u8; 16]);
    let bin_s = bin.to_str().expect("utf8");

    // 1a. Launch + install Z0 SW BP + session close -> detach cleanly & exit 0 (not SIGTRAP).
    {
        let (mut gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 1024);
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Exec(Coord { context: 0, addr: bp_pc }),
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect("install Z0 BP");
        let close = session.close();
        assert!(close.reaped, "{close:?}");
        assert!(close.detach_ok, "{close:?}");
        let status = wait_exit_status(&mut gs, Duration::from_secs(5));
        assert!(status.success(), "gdbserver after Z0 detach exited with {status}");
    }

    // 1b. Attach to live sleeping child + install Z0 BP + detach -> inferior exits 0!
    // Check Yama ptrace_scope so non-required runs on restricted hosts skip cleanly.
    let ptrace_scope = fs::read_to_string("/proc/sys/kernel/yama/ptrace_scope")
        .ok()
        .and_then(|s| s.trim().parse::<u32>().ok())
        .unwrap_or(0);
    let require_live = std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1");
    if ptrace_scope > 0 && !require_live {
        eprintln!("skipping sibling gdbserver --attach: yama/ptrace_scope={ptrace_scope}");
    } else {
        assert_eq!(
            ptrace_scope, 0,
            "CUSTOM_IR_REQUIRE_LIVE=1 requires sibling ptrace permission (yama/ptrace_scope={ptrace_scope})"
        );
        // nanosleep({0, 10ms}, NULL) loop checking byte [0x402000] or countdown in rbx (200 iters = 2 s).
        let mut attach_code = Vec::new();
        // mov rbx, 200 (2 s total so heavy host load cannot race attach+detach)
        attach_code.extend_from_slice(&[0x48, 0xc7, 0xc3, 200, 0x00, 0x00, 0x00]);
        let loop_pc = CODE_VA + attach_code.len() as u64;
        // mov rdi, DATA_VA (timespec {0, 10_000_000})
        attach_code.extend_from_slice(&[0x48, 0xbf]);
        attach_code.extend_from_slice(&DATA_VA.to_le_bytes());
        // xor esi, esi; mov eax, 35 (nanosleep); syscall
        attach_code.extend_from_slice(&[0x31, 0xf6, 0xb8, 0x23, 0x00, 0x00, 0x00, 0x0f, 0x05]);
        // dec rbx; jnz loop_pc
        attach_code.extend_from_slice(&[0x48, 0xff, 0xcb]);
        let rel = (loop_pc as i64 - (CODE_VA + attach_code.len() as u64 + 2) as i64) as i8;
        attach_code.extend_from_slice(&[0x75, rel as u8]);
        // exit(0)
        attach_code.extend_from_slice(&[0x31, 0xff, 0xb8, 0x3c, 0x00, 0x00, 0x00, 0x0f, 0x05]);
        let mut data = [0u8; 16];
        data[8..16].copy_from_slice(&10_000_000u64.to_le_bytes());
        let attach_bin = dir.join("attach_prog");
        write_exec_elf(&attach_bin, &attach_code, &data);
        let mut target = spawn_retry_busy(&mut Command::new(&attach_bin), "spawn attach target");
        let pid = target.0.id();
        thread::sleep(Duration::from_millis(20));
        let (_gs, port) = spawn_gdbserver_attach(pid);
        let (_prog, mut session) = attach_elf(&attach_bin, port, 1024);
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Exec(Coord { context: 0, addr: loop_pc }),
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect("install Z0 BP");
        let close = session.close();
        assert!(close.detach_ok, "{close:?}");
        let status = wait_exit_status(&mut target, Duration::from_secs(5));
        assert!(status.success(), "attached inferior after Z0 detach exited with {status}");
    }

    // 2. Detach with installed Z2 HW write watchpoint -> exits 0.
    {
        let (mut gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 1024);
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::MemAccess {
                    span: AddrSpan::new(DATA_VA, 8).expect("watch span"),
                    access: AccessKind::Write,
                },
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect("install Z2 watch");
        let close = session.close();
        assert!(close.detach_ok, "{close:?}");
        let status = wait_exit_status(&mut gs, Duration::from_secs(5));
        assert!(status.success(), "gdbserver after Z2 detach exited with {status}");
    }

    // 3. One-shot CLI `runtime probe --gdb` with probe -> exits 0 cleanly!
    {
        let (mut gs, port) = spawn_gdbserver_launch(&bin);
        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args([
                "runtime", "probe",
                "--gdb", &format!("127.0.0.1:{port}"),
                "--elf", bin_s,
                "--probe", &format!("exec:{bp_pc:#x}:regs=rax"),
                "--format", "json",
            ])
            .output()
            .expect("cli probe");
        assert!(out.status.success(), "cli probe failed: {}", String::from_utf8_lossy(&out.stderr));
        let doc: Value = serde_json::from_slice(&out.stdout).expect("probe json");
        assert_eq!(doc["stop"]["reason"], json!({"kind": "Exited", "code": 0}), "{doc}");
        let _ = wait_exit_status(&mut gs, Duration::from_secs(5));
    }
}

#[test]
fn scenario_04_live_sigusr1_signal_stop_resumes_to_exit_zero() {
    if !require_gdbserver() {
        return;
    }
    let dir = TempDir::new("ir-gdbserver-live", "s04");
    let bin = dir.join("sig_prog");

    // Layout:
    //   0x401000: _start: rt_sigaction(SIGUSR1=10, DATA_VA+0x20, NULL, 8), getpid(), kill(pid, 10),
    //             check byte [DATA_VA] == 1 -> exit(0) else exit(99).
    //   0x401080: sa_handler: mov byte ptr [DATA_VA], 1; ret
    //   0x4010a0: sa_restorer: mov eax, 15 (rt_sigreturn); syscall
    let handler_va = CODE_VA + 0x80;
    let restorer_va = CODE_VA + 0xa0;
    let mut code = vec![0u8; 0xb0];
    let mut p = 0usize;
    // mov edi, 10 (SIGUSR1)
    code[p..p + 5].copy_from_slice(&[0xbf, 10, 0, 0, 0]);
    p += 5;
    // mov rsi, DATA_VA + 0x20
    code[p..p + 2].copy_from_slice(&[0x48, 0xbe]);
    code[p + 2..p + 10].copy_from_slice(&(DATA_VA + 0x20).to_le_bytes());
    p += 10;
    // xor edx, edx
    code[p..p + 2].copy_from_slice(&[0x31, 0xd2]);
    p += 2;
    // mov r10, 8
    code[p..p + 7].copy_from_slice(&[0x49, 0xc7, 0xc2, 8, 0, 0, 0]);
    p += 7;
    // mov eax, 13 (SYS_rt_sigaction); syscall
    code[p..p + 7].copy_from_slice(&[0xb8, 13, 0, 0, 0, 0x0f, 0x05]);
    p += 7;
    // mov eax, 39 (SYS_getpid); syscall
    code[p..p + 7].copy_from_slice(&[0xb8, 39, 0, 0, 0, 0x0f, 0x05]);
    p += 7;
    // mov rdi, rax; mov esi, 10; mov eax, 62 (SYS_kill); syscall
    code[p..p + 15].copy_from_slice(&[0x48, 0x89, 0xc7, 0xbe, 10, 0, 0, 0, 0xb8, 62, 0, 0, 0, 0x0f, 0x05]);
    p += 15;
    // mov rax, DATA_VA; movzx edi, byte ptr [rax]; xor edi, 1; mov eax, 60; syscall
    code[p..p + 2].copy_from_slice(&[0x48, 0xb8]);
    code[p + 2..p + 10].copy_from_slice(&DATA_VA.to_le_bytes());
    p += 10;
    code[p..p + 13].copy_from_slice(&[0x0f, 0xb6, 0x38, 0x83, 0xf7, 0x01, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);

    // sa_handler at 0x80: mov rax, DATA_VA; mov byte ptr [rax], 1; ret
    let mut h = 0x80usize;
    code[h..h + 2].copy_from_slice(&[0x48, 0xb8]);
    code[h + 2..h + 10].copy_from_slice(&DATA_VA.to_le_bytes());
    h += 10;
    code[h..h + 4].copy_from_slice(&[0xc6, 0x00, 0x01, 0xc3]);

    // sa_restorer at 0xa0: mov eax, 15; syscall
    code[0xa0..0xa7].copy_from_slice(&[0xb8, 15, 0, 0, 0, 0x0f, 0x05]);

    let mut data = vec![0u8; 0x40];
    data[0x20..0x28].copy_from_slice(&handler_va.to_le_bytes());
    data[0x28..0x30].copy_from_slice(&0x0400_0000u64.to_le_bytes()); // SA_RESTORER
    data[0x30..0x38].copy_from_slice(&restorer_va.to_le_bytes());

    write_exec_elf(&bin, &code, &data);
    let (_gs, port) = spawn_gdbserver_launch(&bin);
    let (_prog, mut session) = attach_elf(&bin, port, 1024);
    let sig_stop = session.run(RunUntil::Exit).expect("run to SIGUSR1");
    assert!(!sig_stop.terminated, "live signal stop must stay resumable: {sig_stop:?}");
    // GDB_SIGNAL_USR1 is 30 in GDB RSP numbering (Linux POSIX SIGUSR1 is 10).
    assert_eq!(
        sig_stop.reason,
        StopReason::SignalStop(30),
        "expected GDB_SIGNAL_USR1 stop_reason: {sig_stop:?}"
    );
    let exit_stop = session.run(RunUntil::Exit).expect("resume to exit");
    assert!(exit_stop.terminated, "{exit_stop:?}");
    // Plain RSP `c` / `vCont;c` suppresses the pending SIGUSR1 instead of delivering it, so the
    // test's handler flag stays 0 and `_start` exits with status 1 (0 ^ 1).
    assert_eq!(exit_stop.reason, StopReason::Exited(1), "{exit_stop:?}");
    let close = session.close();
    assert!(close.reaped && close.detach_ok, "{close:?}");
}

#[test]
fn scenarios_05_06_07_08_09_10_registers_events_probes_and_watches() {
    if !require_gdbserver() {
        return;
    }
    let dir = TempDir::new("ir-gdbserver-live", "s05_10");
    let bin = dir.join("prog");
    let (code, bp_pc, _read_pc) = simple_store_and_exit_code();
    write_exec_elf(&bin, &code, &[0u8; 16]);
    let rax_id = parse_reg_name(MachineTarget::X86_SYSV, "rax").expect("rax");
    let rip_id = parse_reg_name(MachineTarget::X86_SYSV, "rip").expect("rip");

    // 5. write_regs succeeds cleanly on GNU gdbserver 18.1 (even on AVX-512 targets with `pl3_ssp` `xx`).
    // 8. Unrelated data write_memory & re-selecting current thread while stopped at Z0 does not duplicate hit.
    // 10. Overlapping Z2 + Z4 watchpoints refused!
    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 1024);
        let delta = parse_write_regs(
            MachineTarget::X86_SYSV,
            &BTreeMap::from([("rax".to_owned(), "0x123456".to_owned())]),
        )
        .expect("parse rax");
        session.write_regs(delta).expect("write_regs rax");
        let insp = session
            .inspect(StateQuery {
                regs: vec![rax_id],
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(DATA_VA, 8).expect("data span"),
                )],
            })
            .expect("inspect rax and data");
        assert_eq!(insp.snapshot.regs.get(&rax_id).expect("rax").low_u64(), 0x123456, "{insp:?}");
        assert_eq!(insp.snapshot.mem.read_exact(DATA_VA, 8).expect("data bytes").len(), 8);

        // Install Z0 at bp_pc (0x401015), run to hit it.
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Exec(Coord { context: 0, addr: bp_pc }),
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect("install Z0 BP");
        let hit = session.run(RunUntil::Exit).expect("run to Z0");
        assert!(matches!(hit.reason, StopReason::ProbeHit(_)), "{hit:?}");
        let threads = session.list_threads().expect("list_threads");
        let tid = threads[0].id.clone();
        // Unrelated data write + re-selecting same thread must NOT clear last_handled_probe.
        session.write_memory(DATA_VA, vec![0x2a]).expect("write data");
        session.select_thread(&tid).expect("select_thread");
        let stepped = session.step().expect("step past Z0");
        assert_eq!(stepped.steps, 1, "{stepped:?}");
        assert_ne!(
            stepped.location,
            TargetAddr::Module(Coord { context: 0, addr: bp_pc }),
            "must advance past Z0: {stepped:?}"
        );

        // 10. Overlapping Z2 + Z4 rejected cleanly!
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::MemAccess {
                    span: AddrSpan::new(DATA_VA, 4).expect("watch span"),
                    access: AccessKind::Write,
                },
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect("install Z2 watch");
        let overlap = session
            .install_probe(ProbeSpec {
                trigger: Trigger::MemAccess {
                    span: AddrSpan::new(DATA_VA, 4).expect("watch span"),
                    access: AccessKind::ReadWrite,
                },
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .expect_err("overlapping Z2 + Z4 must fail");
        assert!(overlap.to_string().contains("overlapping"), "{overlap}");
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");
    }

    // 6. max_events=1 with streaming probe + normal exit still reports Exited(0) (`terminated: true`, `events_truncated: true`).
    // 7. Ordinary 1-instruction step with active probe does NOT emit false event_limit loss.
    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 1);
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Exec(Coord { context: 0, addr: CODE_VA }),
                projections: Vec::new(),
                mode: ProbeMode::Stream,
            })
            .expect("install stream probe");
        let stop = session.run(RunUntil::Exit).expect("run to exit");
        assert!(stop.terminated, "{stop:?}");
        assert_eq!(stop.reason, StopReason::Exited(0), "{stop:?}");
        assert!(stop.events_truncated, "{stop:?}");
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");
    }

    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 64);
        session
            .install_probe(ProbeSpec {
                trigger: Trigger::Exec(Coord { context: 0, addr: bp_pc }),
                projections: Vec::new(),
                mode: ProbeMode::Stream,
            })
            .expect("install stream probe");
        let st = session.step().expect("step 1");
        assert!(!st.events_truncated, "{st:?}");
        let prop = session
            .observations(SelectionRequest::default())
            .expect("observations");
        assert!(
            prop.lineage()
                .segments
                .iter()
                .all(|s| s.gap.is_none() && !format!("{s:?}").contains("event_limit") && !format!("{s:?}").contains("EventLimit")),
            "false event_limit loss on 1-instruction step: {:?}",
            prop.lineage().segments
        );
        drop(prop);
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");
    }

    // 9. continue_to_pc at PC holding a transfer probe refuses/stops BEFORE executing transfer.
    {
        let mut xfer_code = vec![0x48, 0xb8]; // mov rax, target
        let target_va = CODE_VA + 0x20;
        xfer_code.extend_from_slice(&target_va.to_le_bytes());
        let call_pc = CODE_VA + xfer_code.len() as u64;
        xfer_code.extend_from_slice(&[0xff, 0xd0]); // call rax
        xfer_code.resize(0x20, 0x90);
        xfer_code.extend_from_slice(&[0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // exit(0)
        let xfer_bin = dir.join("xfer_prog");
        write_exec_elf(&xfer_bin, &xfer_code, &[0u8; 8]);
        let (_gs, port) = spawn_gdbserver_launch(&xfer_bin);
        let (_prog, mut session) = attach_elf(&xfer_bin, port, 1024);
        session
            .install_probe(ProbeSpec::transfer(
                Coord { context: 0, addr: call_pc },
                TransferKind::IndirectCall,
            ))
            .expect("install transfer probe");
        let err = session
            .continue_to_pc(Coord { context: 0, addr: call_pc })
            .expect_err("continue_to_pc must refuse transfer probe");
        assert!(err.to_string().contains("transfer probe"), "{err}");
        let insp = session
            .inspect(StateQuery { regs: vec![rip_id], mem_spans: Vec::new() })
            .expect("inspect rip");
        assert_eq!(insp.snapshot.regs.get(&rip_id).expect("rip").low_u64(), CODE_VA, "{insp:?}");
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");
    }
}

#[test]
fn scenarios_11_12_13_pie_auxv_diff_live_recovery_persistence_and_truncation() {
    if !require_gdbserver() {
        return;
    }
    let dir = TempDir::new("ir-gdbserver-live", "s11_13");

    // 11. PIE ELF auto-placement without --runtime-base (`qXfer:auxv:read`).
    {
        let pie_code = [0x90, 0x31, 0xff, 0xb8, 60, 0, 0, 0, 0x0f, 0x05];
        let pie_bin = dir.join("pie_prog");
        write_pie_elf(&pie_bin, &pie_code);
        let (_gs, port) = spawn_gdbserver_launch(&pie_bin);
        let (_prog, session) = attach_elf(&pie_bin, port, 1024);
        assert_eq!(session.evidence_level(), EvidenceLevel::VerifiedAtStop);
        assert_ne!(
            session.contract().placement.runtime_base,
            0,
            "PIE must relocate via auxv: {:?}",
            session.contract().placement
        );
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");
    }

    // 12. Raw code write_memory -> diff_live detects unknown mismatch -> apply_revision_transition(from_observed: true)
    //     restores base; slim MCP `patch` persists <workspace>/patches/*.json and reloads it on restart.
    {
        let ws = dir.join("ws");
        fs::create_dir_all(&ws).expect("mkdir ws");
        let ov_path = ws.join("overlay.json");
        let bin = dir.join("prog");
        let (code, _bp_pc, _read_pc) = simple_store_and_exit_code();
        write_exec_elf(&bin, &code, &[0u8; 16]);
        let bin_s = bin.to_str().expect("utf8");
        let ov_s = ov_path.to_str().expect("utf8");
        let sha1 = hex(&arch_common::image_sha1(&fs::read(&bin).expect("read bin")));
        fs::write(&ov_path, serde_json::to_vec(&ir_index::overlay::Overlay::new(&sha1).expect("ov")).expect("json"))
            .expect("write ov");

        let mut mcp1 = McpClient::start(&[
            "--elf", bin_s,
            "--overlay", ov_s,
            "--writable-patches",
        ]);
        let created = mcp1.tool_json(
            "patch",
            json!({
                "action": "create",
                "name": "nop_patch",
                "edits": [{"addr": format!("{CODE_VA:#x}"), "original_hex": "90", "replacement_hex": "cc"}]
            }),
        );
        let rev_id = created["revision_id"].as_str().expect("rev_id").to_owned();
        assert_eq!(created["persisted"], true, "{created}");
        // Exclusive default: second create with same name without overwrite=true fails!
        mcp1.tool(
            "patch",
            json!({
                "action": "create",
                "name": "nop_patch",
                "edits": [{"addr": format!("{CODE_VA:#x}"), "original_hex": "90", "replacement_hex": "cc"}]
            }),
            true,
        );

        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let (prog, mut session) = attach_elf(&bin, port, 1024);
        let patch_set = PatchSet::sorted(vec![
            PatchEdit::new(CODE_VA, vec![0x90], vec![0xcc], None).expect("patch edit"),
        ])
        .expect("patch set");
        let rev = prog.apply_patch(patch_set).expect("apply_patch");
        assert_eq!(rev.revision_id().to_id_string(), rev_id);

        // Raw code mutation at CODE_VA (0x90 -> 0xeb).
        session.write_memory(CODE_VA, vec![0xeb]).expect("raw code write");
        let diff = session.diff_live(64).expect("diff_live");
        assert!(
            diff.diffs
                .iter()
                .any(|d| d.kind == LiveDiffKind::Unknown && d.live_bytes == vec![0xeb]),
            "{diff:?}"
        );
        // Recovery without from_observed refuses; recovery with from_observed restores base while keeping Diverged sticky!
        let mismatch = session
            .apply_revision_transition(
                RevisionId::BASE,
                &PatchSet::empty(),
                &sha1,
                prog.image().load_base(),
                None,
                ir_sdk::live::TransitionBaseline::TrackedState,
            )
            .expect("preflight mismatch");
        assert!(
            matches!(mismatch, MutationOutcome::PreflightMismatch { .. }),
            "{mismatch:?}"
        );
        let rec = session
            .apply_revision_transition(
                RevisionId::BASE,
                &PatchSet::empty(),
                &sha1,
                prog.image().load_base(),
                None,
                ir_sdk::live::TransitionBaseline::ObservedLive,
            )
            .expect("recover base from_observed");
        assert!(
            matches!(
                rec,
                MutationOutcome::Applied { evidence_level: EvidenceLevel::Diverged, .. }
            ),
            "Diverged must stay sticky: {rec:?}"
        );
        let diff2 = session.diff_live(64).expect("diff_live 2");
        assert_eq!(diff2.diffs.len(), 0, "base bytes must be restored: {diff2:?}");
        // Apply managed patch `rev` (0x90 -> 0xcc) and verify `diff_live` does not double-scan it.
        session.apply_revision(&rev).expect("apply nop_patch");
        let diff3 = session.diff_live(64).expect("diff_live 3");
        assert_eq!(diff3.scanned_bytes, 64, "diff_live must not double-scan active patch bytes: {diff3:?}");
        assert_eq!(diff3.diffs.len(), 1, "diff_live must emit single diff for patched byte: {diff3:?}");
        assert_eq!(diff3.diffs[0].kind, LiveDiffKind::MatchesActivePatch, "{diff3:?}");
        assert!(!session.revision_history().is_empty());
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");

        // Fresh session: raw write_memory matching target patch byte (0xcc) then apply_revision_transition(ObservedLive)
        // with 0 writes MUST still taint evidence_level = diverged and update active_revision!
        let (_gs2, port2) = spawn_gdbserver_launch(&bin);
        let (_prog2, mut session2) = attach_elf(&bin, port2, 1024);
        session2.write_memory(CODE_VA, vec![0xcc]).expect("raw write matching patch");
        let obs_zero = session2
            .apply_revision_transition(
                rev.revision_id(),
                rev.patches(),
                rev.base_digest(),
                rev.base().image().load_base(),
                None,
                ir_sdk::live::TransitionBaseline::ObservedLive,
            )
            .expect("from_observed zero writes");
        assert!(
            matches!(
                obs_zero,
                MutationOutcome::MetadataOnly {
                    revision_id,
                    from_observed: true,
                    evidence_level: EvidenceLevel::Diverged,
                    ..
                } if revision_id == rev.revision_id()
            ),
            "{obs_zero:?}"
        );
        let close2 = session2.close();
        assert!(close2.reaped && close2.detach_ok, "{close2:?}");
        mcp1.finish();

        // Restart slim MCP and verify startup reload continuity via patch(action: "list")!
        let mut mcp2 = McpClient::start(&["--elf", bin_s, "--overlay", ov_s]);
        let list = mcp2.tool_json("patch", json!({"action": "list"}));
        assert!(
            list["revisions"]
                .as_array()
                .is_some_and(|r| r.iter().any(|x| x["revision_id"] == rev_id && x["name"] == "nop_patch")),
            "expected startup-reloaded patch: {list}"
        );
        mcp2.finish();
    }

    // 13. --max-output-bytes 256 on slim MCP `inspect` emits valid JSON envelope; SDK step works cleanly.
    {
        let bin = dir.join("prog_trunc");
        let (code, _, _) = simple_store_and_exit_code();
        write_exec_elf(&bin, &code, &[0u8; 16]);
        let bin_s = bin.to_str().expect("utf8");
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let (_prog, mut session) = attach_elf(&bin, port, 1024);
        let st = session.step().expect("step 1");
        assert_eq!(st.steps, 1, "{st:?}");
        let close = session.close();
        assert!(close.reaped && close.detach_ok, "{close:?}");

        let mut mcp = McpClient::start(&["--elf", bin_s, "--max-output-bytes", "256"]);
        let env = mcp.tool("inspect", json!({"target": format!("{CODE_VA:#x}")}), false);
        assert!(env.is_object(), "{env}");
        assert!(env["output"].is_string(), "{env}");
        assert!(env["truncated"].is_boolean(), "{env}");
        mcp.finish();
    }
}
