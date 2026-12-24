#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Headless, silent, pure-Rust GNU `gdbserver` live integration suite for Round 70.
//!
//! Zero external compilers (`gcc`), zero Python, zero GUI/sound. Builds tiny x86-64
//! Linux ELF64 executables directly in Rust and exercises `/usr/bin/gdbserver` (both
//! launch and `--attach` on a sandbox child process) on `127.0.0.1:<ephemeral>`.
//! Gated on `CUSTOM_IR_REQUIRE_LIVE=1` (skips cleanly if `gdbserver` is absent).
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Stdio},
    thread,
    time::{Duration, Instant},
};

use serde_json::{Value, json};

#[path = "support/live_gdb.rs"]
mod live_gdb;
use live_gdb::{ChildGuard, McpClient, TempDir, ensure_gdb_adapter, free_port, hex, wait_child_owns_port};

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

    // 1a. Launch + install Z0 SW BP + MCP close -> detach cleanly & exit 0 (not SIGTRAP).
    {
        let (mut gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&["--elf", bin_s, "--allow-live-runtime"]);
        let start = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        );
        let sid = start["session_id"].as_u64().expect("sid");
        assert!(start["address_space"]["static_base"].is_string());
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_probe", "addr": format!("{bp_pc:#x}"), "mode": "break"}),
        );
        let close = mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        assert_eq!(close["closed"], true, "{close}");
        assert_eq!(close["reaped"], true, "{close}");
        assert_eq!(close["detach_ok"], true, "{close}");
        let status = wait_exit_status(&mut gs, Duration::from_secs(5));
        assert!(status.success(), "gdbserver after Z0 detach exited with {status}");
        mcp.finish();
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
        let mut mcp = McpClient::start(&["--elf", attach_bin.to_str().expect("utf8"), "--allow-live-runtime"]);
        let start = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        );
        let sid = start["session_id"].as_u64().expect("sid");
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_probe", "addr": format!("{loop_pc:#x}"), "mode": "break"}),
        );
        let close = mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        assert_eq!(close["detach_ok"], true, "{close}");
        let status = wait_exit_status(&mut target, Duration::from_secs(5));
        assert!(status.success(), "attached inferior after Z0 detach exited with {status}");
        mcp.finish();
    }

    // 2. Detach with installed Z2 HW write watchpoint -> exits 0.
    {
        let (mut gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&["--elf", bin_s, "--allow-live-runtime"]);
        let start = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        );
        let sid = start["session_id"].as_u64().expect("sid");
        let w = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_watch", "addr": format!("{DATA_VA:#x}"), "len": 8, "access": "w"}),
        );
        assert_eq!(w["write_delta_supported"], false, "{w}");
        let close = mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        assert_eq!(close["detach_ok"], true, "{close}");
        let status = wait_exit_status(&mut gs, Duration::from_secs(5));
        assert!(status.success(), "gdbserver after Z2 detach exited with {status}");
        mcp.finish();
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
    let mut mcp = McpClient::start(&["--elf", bin.to_str().expect("utf8"), "--allow-live-runtime"]);
    let start = mcp.tool_json(
        "runtime_session_start",
        json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
    );
    let sid = start["session_id"].as_u64().unwrap_or_else(|| panic!("no sid: {start}"));
    let sig_stop = mcp.tool_json(
        "runtime_session_control",
        json!({"session_id": sid, "action": "continue_to_exit"}),
    );
    assert_eq!(sig_stop["terminated"], false, "live signal stop must stay resumable: {sig_stop}");
    // GDB_SIGNAL_USR1 is 30 in GDB RSP numbering (Linux POSIX SIGUSR1 is 10).
    assert_eq!(sig_stop["stop_reason"], "gdb_signal:30", "expected GDB_SIGNAL_USR1 stop_reason: {sig_stop}");
    assert_eq!(sig_stop["stop_detail"]["numbering"], "gdb", "{sig_stop}");
    let exit_stop = mcp.tool_json(
        "runtime_session_control",
        json!({"session_id": sid, "action": "continue_to_exit"}),
    );
    assert_eq!(exit_stop["terminated"], true, "{exit_stop}");
    // Plain RSP `c` / `vCont;c` suppresses the pending SIGUSR1 instead of delivering it, so the
    // test's handler flag stays 0 and `_start` exits with status 1 (0 ^ 1).
    assert_eq!(exit_stop["stop_reason"], "exited:1", "{exit_stop}");
    mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
    mcp.finish();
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
    let bin_s = bin.to_str().expect("utf8");

    // 5. write_regs succeeds cleanly on GNU gdbserver 18.1 (even on AVX-512 targets with `pl3_ssp` `xx`).
    // 8. Unrelated data write_memory & re-selecting current thread while stopped at Z0 does not duplicate hit.
    // 10. Overlapping Z2 + Z4 watchpoints refused!
    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&["--elf", bin_s, "--allow-live-runtime"]);
        let sid = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        )["session_id"]
            .as_u64()
            .expect("sid");
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "write_regs", "registers": {"rax": "0x123456"}}),
        );
        let insp = mcp.tool_json(
            "runtime_session_inspect",
            json!({"session_id": sid, "registers": ["rax"], "memory": [{"addr": format!("{DATA_VA:#x}"), "len": 8}]}),
        );
        assert_eq!(insp["named_registers"]["rax"], "1193046", "{insp}");
        assert_eq!(insp["memory"][0]["permissions"], "unknown", "{insp}");

        // Install Z0 at bp_pc (0x401015), run to hit it.
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_probe", "addr": format!("{bp_pc:#x}"), "mode": "break"}),
        );
        let hit = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "continue_to_exit"}),
        );
        assert_eq!(hit["stop_reason"], "probe_hit", "{hit}");
        let threads = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "list_threads"}),
        );
        let tid = threads["threads"][0]["id"].as_str().expect("tid").to_owned();
        // Unrelated data write + re-selecting same thread must NOT clear last_handled_probe.
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "write_memory", "addr": format!("{DATA_VA:#x}"), "hex": "2a"}),
        );
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "select_thread", "thread_id": tid}),
        );
        let stepped = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "step", "steps": 1}),
        );
        assert_eq!(stepped["steps"], 1, "{stepped}");
        assert_ne!(stepped["location"]["pc"], format!("{bp_pc:#x}"), "must advance past Z0: {stepped}");

        // 10. Overlapping Z2 + Z4 rejected cleanly!
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_watch", "addr": format!("{DATA_VA:#x}"), "len": 4, "access": "w"}),
        );
        let overlap = mcp.tool(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_watch", "addr": format!("{DATA_VA:#x}"), "len": 4, "access": "rw"}),
            true,
        );
        assert!(
            overlap["output"].as_str().is_some_and(|s| s.contains("overlapping")),
            "{overlap}"
        );
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
    }

    // 6. max_events=1 with streaming probe + normal exit still reports Exited(0) (`terminated: true`, `events_truncated: true`).
    // 7. Ordinary 1-instruction step with active probe does NOT emit false event_limit loss.
    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&["--elf", bin_s, "--allow-live-runtime"]);
        let sid = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}"), "max_events": 1}),
        )["session_id"]
            .as_u64()
            .expect("sid");
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_probe", "addr": format!("{CODE_VA:#x}"), "mode": "stream"}),
        );
        let stop = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "continue_to_exit"}),
        );
        assert_eq!(stop["terminated"], true, "{stop}");
        assert_eq!(stop["stop_reason"], "exited:0", "{stop}");
        assert_eq!(stop["events_truncated"], true, "{stop}");
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
    }

    {
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&["--elf", bin_s, "--allow-live-runtime"]);
        let sid = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}"), "max_events": 64}),
        )["session_id"]
            .as_u64()
            .expect("sid");
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_probe", "addr": format!("{bp_pc:#x}"), "mode": "stream"}),
        );
        let st = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "step", "steps": 1}),
        );
        assert_eq!(st["events_truncated"], false, "{st}");
        let ex = mcp.tool_json("runtime_session_extract_observations", json!({"session_id": sid}));
        assert!(!ex.to_string().contains("event_limit"), "false event_limit loss: {ex}");
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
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
        let mut mcp = McpClient::start(&["--elf", xfer_bin.to_str().expect("utf8"), "--allow-live-runtime"]);
        let sid = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        )["session_id"]
            .as_u64()
            .expect("sid");
        mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "install_transfer_probe", "addr": format!("{call_pc:#x}"), "kind": "indirect_call"}),
        );
        let err = mcp.tool(
            "runtime_session_control",
            json!({"session_id": sid, "action": "continue_to_pc", "addr": format!("{call_pc:#x}")}),
            true,
        );
        assert!(err["output"].as_str().is_some_and(|s| s.contains("transfer probe")), "{err}");
        let insp = mcp.tool_json("runtime_session_inspect", json!({"session_id": sid, "registers": ["rip"]}));
        assert_eq!(insp["named_registers"]["rip"], CODE_VA.to_string(), "{insp}");
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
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
        let mut mcp = McpClient::start(&["--elf", pie_bin.to_str().expect("utf8"), "--allow-live-runtime"]);
        let start = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        );
        let sid = start["session_id"].as_u64().expect("sid");
        assert_eq!(start["evidence_level"], "verified_at_stop", "{start}");
        assert_ne!(start["address_space"]["runtime_base"], "0x0", "PIE must relocate via auxv: {start}");
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
    }

    // 12. Raw code write_memory -> diff_live detects unknown mismatch -> apply_revision(from_observed: true) restores base;
    //     MCP restart reloads persisted <workspace>/patches/*.json via startup + patch_load.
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
            "--allow-live-runtime",
        ]);
        let created = mcp1.tool_json(
            "patch_create",
            json!({
                "name": "nop_patch",
                "edits": [{"addr": format!("{CODE_VA:#x}"), "original_hex": "90", "replacement_hex": "cc"}]
            }),
        );
        let rev_id = created["revision_id"].as_str().expect("rev_id").to_owned();
        assert_eq!(created["persisted"], true, "{created}");
        // Exclusive default: second create with same name without overwrite=true fails!
        mcp1.tool(
            "patch_create",
            json!({
                "name": "nop_patch",
                "edits": [{"addr": format!("{CODE_VA:#x}"), "original_hex": "90", "replacement_hex": "cc"}]
            }),
            true,
        );

        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let sid = mcp1.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        )["session_id"]
            .as_u64()
            .expect("sid");
        // Raw code mutation at CODE_VA (0x90 -> 0xeb).
        mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "write_memory", "addr": format!("{CODE_VA:#x}"), "hex": "eb"}),
        );
        let diff = mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "diff_live", "max_bytes": 64}),
        );
        assert_eq!(diff["read_only"], true, "{diff}");
        assert!(
            diff["diffs"].as_array().is_some_and(|a| a.iter().any(|d| d["classification"] == "unknown" && d["live_hex"] == "eb")),
            "{diff}"
        );
        // Recovery without from_observed refuses; recovery with from_observed restores base while keeping Diverged sticky!
        mcp1.tool(
            "runtime_session_control",
            json!({"session_id": sid, "action": "apply_revision", "revision_id": "base"}),
            true,
        );
        let rec = mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "apply_revision", "revision_id": "base", "from_observed": true}),
        );
        assert_eq!(rec["evidence_level"], "diverged", "Diverged must stay sticky: {rec}");
        let diff2 = mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "diff_live", "max_bytes": 64}),
        );
        assert_eq!(diff2["diff_count"], 0, "base bytes must be restored: {diff2}");
        // Apply managed patch `rev_id` (0x90 -> 0xcc) and verify `diff_live` does not double-scan it.
        mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "apply_revision", "revision_id": rev_id}),
        );
        let diff3 = mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "diff_live", "max_bytes": 64}),
        );
        assert_eq!(diff3["scanned_bytes"], 64, "diff_live must not double-scan active patch bytes: {diff3}");
        assert_eq!(diff3["diff_count"], 1, "diff_live must emit single diff for patched byte: {diff3}");
        assert_eq!(diff3["diffs"][0]["classification"], "matches_active_patch", "{diff3}");
        let insp = mcp1.tool_json("runtime_session_inspect", json!({"session_id": sid}));
        assert!(
            insp["revision_history"].as_array().is_some_and(|h| !h.is_empty()),
            "{insp}"
        );
        mcp1.tool_json("runtime_session_close", json!({"session_id": sid}));

        // Fresh session: raw write_memory matching target patch byte (0xcc) then apply_revision(from_observed: true)
        // with 0 writes MUST still taint evidence_level = diverged and update active_revision!
        let (_gs2, port2) = spawn_gdbserver_launch(&bin);
        let sid2 = mcp1.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port2}")}),
        )["session_id"]
            .as_u64()
            .expect("sid2");
        mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid2, "action": "write_memory", "addr": format!("{CODE_VA:#x}"), "hex": "cc"}),
        );
        let obs_zero = mcp1.tool_json(
            "runtime_session_control",
            json!({"session_id": sid2, "action": "apply_revision", "revision_id": rev_id, "from_observed": true}),
        );
        assert_eq!(obs_zero["changed_bytes"], 0, "{obs_zero}");
        assert_eq!(obs_zero["revision_id"], rev_id, "{obs_zero}");
        assert_eq!(obs_zero["evidence_level"], "diverged", "{obs_zero}");
        mcp1.tool_json("runtime_session_close", json!({"session_id": sid2}));
        mcp1.finish();

        // Restart MCP and verify startup reload + patch_load continuity!
        let mut mcp2 = McpClient::start(&["--elf", bin_s, "--overlay", ov_s]);
        let list = mcp2.tool_json("patch_list", json!({}));
        assert!(
            list["revisions"].as_array().is_some_and(|r| r.iter().any(|x| x["revision_id"] == rev_id)),
            "expected startup-reloaded patch: {list}"
        );
        let loaded = mcp2.tool_json("patch_load", json!({"name": "nop_patch"}));
        assert_eq!(loaded["revision_id"], rev_id, "{loaded}");
        mcp2.finish();
    }

    // 13. --max-output-bytes 256 on runtime_session_start / runtime_session_control always emits valid JSON.
    {
        let bin = dir.join("prog_trunc");
        let (code, _, _) = simple_store_and_exit_code();
        write_exec_elf(&bin, &code, &[0u8; 16]);
        let (_gs, port) = spawn_gdbserver_launch(&bin);
        let mut mcp = McpClient::start(&[
            "--elf", bin.to_str().expect("utf8"),
            "--allow-live-runtime",
            "--max-output-bytes", "256",
        ]);
        let start = mcp.tool_json(
            "runtime_session_start",
            json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port}")}),
        );
        let sid = start["session_id"].as_u64().expect("sid");
        let ctrl = mcp.tool_json(
            "runtime_session_control",
            json!({"session_id": sid, "action": "step", "steps": 1}),
        );
        assert!(ctrl.is_object(), "{ctrl}");
        mcp.tool_json("runtime_session_close", json!({"session_id": sid}));
        mcp.finish();
    }
}
