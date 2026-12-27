//! Example 08: Pure-Rust live patch attestation over Linux `ptrace` and GDB RSP.
//!
//! Builds a tiny x86-64 Linux ELF64 executable in memory (zero external compiler),
//! validates a non-empty [`PatchSet`] into a [`Revision<Elf64>`], runs Linux
//! `diff_exec` against lifted IR when `ir-linux-adapter` is available, attaches a
//! pure-Rust mock GDB RSP server via [`Session<Elf64, Gdb>`], applies the patch,
//! verifies patched byte readback, reverts back to base bytes, verifies restored
//! readback, and confirms that [`Session::observations`] permanently returns
//! [`EvidenceError::CodeGenerationMutated`] even after byte-for-byte revert.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 08_live_patch_attestation
//! ```

#![forbid(unsafe_code)]

#[cfg(feature = "live")]
mod app {
use std::{
    collections::BTreeMap,
    fs,
    io::{Read, Write},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::Duration,
};

use ir_image::{PatchEdit, PatchSet};
use ir_protocol::{AddrSpan, MemSpanQuery, StateQuery};
use ir_runtime::{engines::DifferentialReport, journal::BranchId};
use ir_sdk::{
    live::{
        EvidenceError, Gdb, GdbAttachConfig, GdbClosePolicy, GdbTargetSpec, LinuxDiffConfig,
        MutationOutcome, SelectionRequest, Session,
        linux::linux_diff_exec,
        process::{GDB_ADAPTER, GDB_ADAPTER_ENV, locate_linux_adapter, locate_named},
    },
    prelude::*,
};

const CODE_VA: u64 = 0x401000;
const HELPER_VA: u64 = 0x401020;
pub const PATCH_VA: u64 = 0x401022;
const DATA_VA: u64 = 0x402000;
pub const ORIG_PATCH_BYTES: [u8; 3] = [0x83, 0xc0, 0x29]; // add eax, 41
pub const NEW_PATCH_BYTES: [u8; 3] = [0x83, 0xc0, 0x06]; // add eax, 6
const X86_CANONICAL_REG_BYTES: usize = 17 * 8 + 7 * 4;

static DIR_NONCE: AtomicU64 = AtomicU64::new(1);

/// Exclusive `0o700` RAII temporary directory (no predictable `remove_dir_all`).
pub struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    /// Create a fresh owner-only temporary directory under `std::env::temp_dir()`.
    pub fn new(tag: &str) -> Result<Self> {
        #[cfg(unix)]
        use std::os::unix::fs::DirBuilderExt;

        let base = std::env::temp_dir();
        for _ in 0..32 {
            let nonce = DIR_NONCE.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let candidate = base.join(format!(
                "ir-sdk-ex08-{tag}-{}-{nonce}-{nanos}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(&candidate) {
                Ok(()) => return Ok(Self { path: candidate }),
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => {
                    return Err(SdkError::io(candidate.display().to_string(), err));
                }
            }
        }
        Err(SdkError::analysis("failed to allocate exclusive temp directory"))
    }

    /// Borrow the directory path.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Summary verified by `crates/ir-sdk/tests/live_sessions.rs`.
#[derive(Debug, Eq, PartialEq)]
pub struct ScenarioSummary {
    /// Whether live Linux `diff_exec` ran against `ir-linux-adapter`.
    pub linux_diff_ran: bool,
    /// Whether live Linux `diff_exec` reported `ExactMatch` on `helper`.
    pub linux_diff_exact_match: bool,
    /// Whether live GDB RSP mock session ran against `ir-gdb-adapter`.
    pub gdb_session_ran: bool,
    /// Patched bytes observed immediately after `apply_revision(&rev)`.
    pub patched_readback_ok: bool,
    /// Base bytes observed immediately after `revert_to_base()`.
    pub reverted_readback_ok: bool,
    /// Whether `observations(default)` returned `EvidenceError::CodeGenerationMutated`.
    pub mutated_after_revert_rejected: bool,
    /// Whether even selecting the pre-mutation root branch stayed permanently rejected.
    pub root_branch_also_rejected: bool,
    /// Monotonic code generation observed after apply + revert.
    pub final_code_generation: u64,
}

fn push_phdr(
    buf: &mut [u8],
    idx: usize,
    p_type: u32,
    p_flags: u32,
    off: u64,
    vaddr: u64,
    size: u64,
) {
    let base = 64 + idx * 56;
    buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
    buf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
    buf[base + 8..base + 16].copy_from_slice(&off.to_le_bytes());
    buf[base + 16..base + 24].copy_from_slice(&vaddr.to_le_bytes());
    buf[base + 24..base + 32].copy_from_slice(&vaddr.to_le_bytes());
    buf[base + 32..base + 40].copy_from_slice(&size.to_le_bytes());
    buf[base + 40..base + 48].copy_from_slice(&size.to_le_bytes());
    buf[base + 48..base + 56].copy_from_slice(&0x1000u64.to_le_bytes());
}

struct ShdrSpec {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    entsize: u64,
}

fn push_shdr(buf: &mut [u8], table_off: usize, idx: usize, spec: ShdrSpec) {
    let base = table_off + idx * 64;
    buf[base..base + 4].copy_from_slice(&spec.name.to_le_bytes());
    buf[base + 4..base + 8].copy_from_slice(&spec.kind.to_le_bytes());
    buf[base + 8..base + 16].copy_from_slice(&spec.flags.to_le_bytes());
    buf[base + 16..base + 24].copy_from_slice(&spec.addr.to_le_bytes());
    buf[base + 24..base + 32].copy_from_slice(&spec.offset.to_le_bytes());
    buf[base + 32..base + 40].copy_from_slice(&spec.size.to_le_bytes());
    buf[base + 40..base + 44].copy_from_slice(&spec.link.to_le_bytes());
    buf[base + 44..base + 48].copy_from_slice(&spec.info.to_le_bytes());
    buf[base + 48..base + 56].copy_from_slice(&1u64.to_le_bytes());
    buf[base + 56..base + 64].copy_from_slice(&spec.entsize.to_le_bytes());
}

/// Construct a minimal x86-64 static `ET_EXEC` ELF containing `_start` and `helper`.
pub fn build_tiny_elf() -> Vec<u8> {
    let mut buf = vec![0u8; 0x3000];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&CODE_VA.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[40..48].copy_from_slice(&0x2200u64.to_le_bytes()); // e_shoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum
    buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    buf[60..62].copy_from_slice(&5u16.to_le_bytes()); // e_shnum
    buf[62..64].copy_from_slice(&3u16.to_le_bytes()); // e_shstrndx
    // Map file offset 0..0x2000 at 0x400000 so e_phoff (64) is covered by PT_LOAD.
    push_phdr(&mut buf, 0, 1, 5, 0x0, 0x400000, 0x2000); // PT_LOAD PF_R|PF_X
    push_phdr(&mut buf, 1, 1, 6, 0x2000, DATA_VA, 0x1000); // PT_LOAD PF_R|PF_W

    // _start @ 0x401000: mov edi, 1; call helper (0x401020); mov edi, eax; mov eax, 60; syscall
    let start_code = [
        0xbf, 0x01, 0x00, 0x00, 0x00, // mov edi, 1
        0xe8, 0x16, 0x00, 0x00, 0x00, // call 0x401020
        0x89, 0xc7, // mov edi, eax
        0xb8, 0x3c, 0x00, 0x00, 0x00, // mov eax, 60
        0x0f, 0x05, // syscall
    ];
    buf[0x1000..0x1000 + start_code.len()].copy_from_slice(&start_code);

    // helper @ 0x401020: mov eax, edi; add eax, 41; ret
    let helper_code = [
        0x89, 0xf8, // mov eax, edi
        0x83, 0xc0, 0x29, // add eax, 41
        0xc3, // ret
    ];
    buf[0x1020..0x1020 + helper_code.len()].copy_from_slice(&helper_code);

    // Minimal .symtab / .strtab / .shstrtab / .text so `helper` is an authenticated boundary.
    let sym_off = 0x2100usize + 24; // symbol 1 (after STN_UNDEF)
    buf[sym_off..sym_off + 4].copy_from_slice(&1u32.to_le_bytes()); // st_name = "helper"
    buf[sym_off + 4] = 0x12; // STB_GLOBAL | STT_FUNC
    buf[sym_off + 6..sym_off + 8].copy_from_slice(&4u16.to_le_bytes()); // st_shndx = .text
    buf[sym_off + 8..sym_off + 16].copy_from_slice(&HELPER_VA.to_le_bytes()); // st_value
    buf[sym_off + 16..sym_off + 24].copy_from_slice(&6u64.to_le_bytes()); // st_size
    let strtab = b"\0helper\0";
    buf[0x2140..0x2140 + strtab.len()].copy_from_slice(strtab);
    let shstrtab = b"\0.symtab\0.strtab\0.shstrtab\0.text\0";
    buf[0x2160..0x2160 + shstrtab.len()].copy_from_slice(shstrtab);
    push_shdr(&mut buf, 0x2200, 1, ShdrSpec { name: 1, kind: 2, flags: 0, addr: 0, offset: 0x2100, size: 48, link: 2, info: 1, entsize: 24 });
    push_shdr(&mut buf, 0x2200, 2, ShdrSpec { name: 9, kind: 3, flags: 0, addr: 0, offset: 0x2140, size: strtab.len() as u64, link: 0, info: 0, entsize: 0 });
    push_shdr(&mut buf, 0x2200, 3, ShdrSpec { name: 17, kind: 3, flags: 0, addr: 0, offset: 0x2160, size: shstrtab.len() as u64, link: 0, info: 0, entsize: 0 });
    push_shdr(&mut buf, 0x2200, 4, ShdrSpec { name: 27, kind: 1, flags: 6, addr: CODE_VA, offset: 0x1000, size: 0x1000, link: 0, info: 0, entsize: 0 });
    buf
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn hex_decode(text: &str) -> Option<Vec<u8>> {
    if !text.len().is_multiple_of(2) {
        return None;
    }
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = (pair[0] as char).to_digit(16)? as u8;
        let lo = (pair[1] as char).to_digit(16)? as u8;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

fn checksum(payload: &[u8]) -> u8 {
    payload.iter().fold(0u8, |acc, &b| acc.wrapping_add(b))
}

fn frame_packet(payload: &[u8]) -> Vec<u8> {
    let sum = checksum(payload);
    let mut frame = Vec::with_capacity(payload.len() + 4);
    frame.push(b'$');
    frame.extend_from_slice(payload);
    frame.push(b'#');
    frame.extend_from_slice(format!("{sum:02x}").as_bytes());
    frame
}

struct MockStubState {
    mem: BTreeMap<u64, u8>,
    regs: Vec<u8>,
    no_ack: bool,
}

fn read_byte_interruptible(
    stream: &mut TcpStream,
    stop: &std::sync::atomic::AtomicBool,
) -> Option<u8> {
    let mut b = [0u8; 1];
    loop {
        if stop.load(Ordering::Acquire) {
            return None;
        }
        match stream.read(&mut b) {
            Ok(0) => return None,
            Ok(_) => return Some(b[0]),
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::WouldBlock
                        | std::io::ErrorKind::TimedOut
                        | std::io::ErrorKind::Interrupted
                ) => {}
            Err(_) => return None,
        }
    }
}

fn read_rsp_packet(
    stream: &mut TcpStream,
    state: &Arc<Mutex<MockStubState>>,
    stop: &std::sync::atomic::AtomicBool,
) -> Option<Vec<u8>> {
    loop {
        if read_byte_interruptible(stream, stop)? == b'$' {
            break;
        }
    }
    let mut payload = Vec::new();
    loop {
        let ch = read_byte_interruptible(stream, stop)?;
        if ch == b'#' {
            break;
        }
        payload.push(ch);
    }
    let c0 = read_byte_interruptible(stream, stop)?;
    let c1 = read_byte_interruptible(stream, stop)?;
    let csum = [c0, c1];
    let no_ack = state.lock().ok()?.no_ack;
    if !no_ack {
        let got = u8::from_str_radix(std::str::from_utf8(&csum).ok()?, 16).ok()?;
        let ack = if got == checksum(&payload) { b"+" } else { b"-" };
        let _ = stream.write_all(ack);
        let _ = stream.flush();
    }
    Some(payload)
}

fn handle_rsp_cmd(cmd: &str, state: &Arc<Mutex<MockStubState>>) -> String {
    let Ok(mut st) = state.lock() else {
        return "E01".into();
    };
    if cmd.starts_with("qSupported") {
        return "PacketSize=400;swbreak+;QStartNoAckMode+".into();
    }
    if cmd == "QStartNoAckMode" {
        st.no_ack = true;
        return "OK".into();
    }
    if cmd == "vCont?" || cmd == "qOffsets" || cmd == "qsThreadInfo" {
        return if cmd == "qsThreadInfo" { "l".into() } else { String::new() };
    }
    if cmd == "qfThreadInfo" {
        return "m1".into();
    }
    if cmd.starts_with("Hg") || cmd.starts_with("Hc") {
        return "OK".into();
    }
    if cmd == "?" {
        return "T05thread:1;".into();
    }
    if cmd == "g" {
        return hex_encode(&st.regs);
    }
    if let Some(hex) = cmd.strip_prefix('G') {
        if let Some(bytes) = hex_decode(hex) {
            st.regs = bytes;
            return "OK".into();
        }
        return "E01".into();
    }
    if let Some(rest) = cmd.strip_prefix('m') {
        let Some((addr_s, len_s)) = rest.split_once(',') else {
            return "E01".into();
        };
        let (Ok(addr), Ok(len)) = (u64::from_str_radix(addr_s, 16), usize::from_str_radix(len_s, 16))
        else {
            return "E01".into();
        };
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let Some(&b) = st.mem.get(&(addr.wrapping_add(i as u64))) else {
                return "E0e".into();
            };
            out.push(b);
        }
        return hex_encode(&out);
    }
    if let Some(rest) = cmd.strip_prefix('M') {
        let Some((header, hex)) = rest.split_once(':') else {
            return "E01".into();
        };
        let Some((addr_s, len_s)) = header.split_once(',') else {
            return "E01".into();
        };
        let (Ok(addr), Ok(len), Some(bytes)) = (
            u64::from_str_radix(addr_s, 16),
            usize::from_str_radix(len_s, 16),
            hex_decode(hex),
        ) else {
            return "E01".into();
        };
        if bytes.len() != len {
            return "E01".into();
        }
        for (i, b) in bytes.into_iter().enumerate() {
            st.mem.insert(addr.wrapping_add(i as u64), b);
        }
        return "OK".into();
    }
    if cmd.starts_with('X') {
        // Reject binary memory write so adapter cleanly falls back to hex `M` packets.
        return String::new();
    }
    if cmd.starts_with("Z0,") || cmd.starts_with("z0,") {
        return "OK".into();
    }
    String::new()
}

pub struct MockGdbServer {
    endpoint: String,
    stop: Arc<std::sync::atomic::AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockGdbServer {
    pub fn endpoint(&self) -> &str {
        &self.endpoint
    }

    pub fn stop(mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

impl Drop for MockGdbServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

pub fn spawn_mock_gdb_server(elf_bytes: &[u8]) -> Result<MockGdbServer> {
    let mut mem = BTreeMap::new();
    for (off, &b) in elf_bytes[0x0..0x2000].iter().enumerate() {
        mem.insert(0x400000 + off as u64, b);
    }
    for (off, &b) in elf_bytes[0x2000..0x3000].iter().enumerate() {
        mem.insert(DATA_VA + off as u64, b);
    }
    let mut regs = vec![0u8; X86_CANONICAL_REG_BYTES];
    regs[16 * 8..17 * 8].copy_from_slice(&CODE_VA.to_le_bytes()); // RIP = _start
    let state = Arc::new(Mutex::new(MockStubState {
        mem,
        regs,
        no_ack: false,
    }));
    let listener = TcpListener::bind("127.0.0.1:0")
        .map_err(|e| SdkError::io("mock gdb bind", e))?;
    listener
        .set_nonblocking(true)
        .map_err(|e| SdkError::io("mock gdb set_nonblocking", e))?;
    let endpoint = listener
        .local_addr()
        .map_err(|e| SdkError::io("mock gdb local_addr", e))?
        .to_string();
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_worker = Arc::clone(&stop);
    let handle = thread::spawn(move || {
        let mut stream = loop {
            if stop_worker.load(Ordering::Acquire) {
                return;
            }
            match listener.accept() {
                Ok((stream, _)) => break stream,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5));
                }
                Err(_) => return,
            }
        };
        let _ = stream.set_nonblocking(false);
        let _ = stream.set_read_timeout(Some(Duration::from_millis(50)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        while !stop_worker.load(Ordering::Acquire)
            && let Some(pkt) = read_rsp_packet(&mut stream, &state, &stop_worker)
        {
            let cmd = String::from_utf8_lossy(&pkt).into_owned();
            if cmd == "D" || cmd == "k" {
                if cmd == "D" {
                    let frame = frame_packet(b"OK");
                    let _ = stream.write_all(&frame);
                    let _ = stream.flush();
                }
                break;
            }
            let reply = handle_rsp_cmd(&cmd, &state);
            let frame = frame_packet(reply.as_bytes());
            if stream.write_all(&frame).is_err() || stream.flush().is_err() {
                break;
            }
        }
    });
    Ok(MockGdbServer {
        endpoint,
        stop,
        handle: Some(handle),
    })
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

/// Run the full live patch attestation scenario inside `work_dir`.
pub fn run_scenario(work_dir: &Path) -> Result<ScenarioSummary> {
    let elf_bytes = build_tiny_elf();
    let elf_path = work_dir.join("tiny_patch_demo.elf");
    fs::write(&elf_path, &elf_bytes).map_err(|e| SdkError::io(elf_path.display().to_string(), e))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&elf_path)
            .map_err(|e| SdkError::io(elf_path.display().to_string(), e))?
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&elf_path, perms)
            .map_err(|e| SdkError::io(elf_path.display().to_string(), e))?;
    }

    let program = Program::<Elf64>::from_elf_bytes(elf_bytes.clone())?;
    let edit = PatchEdit::new(
        PATCH_VA,
        ORIG_PATCH_BYTES.to_vec(),
        NEW_PATCH_BYTES.to_vec(),
        Some("change-addend".to_owned()),
    )?;
    let patch_set = PatchSet::from_edits(vec![edit])?;
    let rev = program.apply_patch(patch_set)?;

    // 1. Live Linux ptrace diff-exec on `helper` when adapter is present (or required).
    let linux_adapter = locate_linux_adapter(None);
    let mut linux_diff_ran = false;
    let mut linux_diff_exact_match = false;
    match linux_adapter {
        Ok(adapter_path) => {
            let outcome = linux_diff_exec(
                &program,
                &elf_path,
                &LinuxDiffConfig {
                    entry_offset: HELPER_VA,
                    adapter: Some(adapter_path),
                    forward_stderr: false,
                    ..LinuxDiffConfig::default()
                },
            )?;
            linux_diff_ran = true;
            linux_diff_exact_match = matches!(outcome.report, DifferentialReport::ExactMatch { .. });
            if !linux_diff_exact_match {
                return Err(SdkError::analysis(format!(
                    "expected ExactMatch from linux_diff_exec, got {:?}",
                    outcome.report
                )));
            }
        }
        Err(err) if require_live() => {
            return Err(SdkError::analysis(format!(
                "CUSTOM_IR_REQUIRE_LIVE=1 requires ir-linux-adapter: {err}"
            )));
        }
        Err(_) => {}
    }

    // 2. Live GDB RSP mock server patch -> readback -> revert -> readback -> permanent refusal.
    let gdb_adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, None);
    match gdb_adapter {
        Ok(adapter_path) => {
            let server = spawn_mock_gdb_server(&elf_bytes)?;
            let spec = GdbTargetSpec::from_elf(&program, elf_path)?;
            let mut cfg = GdbAttachConfig::new(server.endpoint().to_owned());
            cfg.adapter = Some(adapter_path);
            cfg.on_close = GdbClosePolicy::Detach;
            cfg.loopback_only = true;
            let mut session = Session::<Elf64, Gdb>::attach_gdb(&program, &spec, &cfg)?;

            // Apply patch revision (`0x83, 0xc0` unchanged -> only 1 byte `0x29 -> 0x06` written).
            let applied = session.apply_revision(&rev)?;
            if !matches!(applied, MutationOutcome::Applied { changed_bytes: 1, .. }) {
                return Err(SdkError::analysis(format!(
                    "expected Applied(1 byte), got {applied:?}"
                )));
            }
            if session.effective_digest() != rev.effective_digest() {
                return Err(SdkError::analysis(format!(
                    "effective_digest mismatch after apply_revision: expected {}, got {}",
                    rev.effective_digest(),
                    session.effective_digest()
                )));
            }
            let patched_span = AddrSpan::new(PATCH_VA, 3)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            let after_patch = session.inspect(
                StateQuery {
                    regs: Vec::new(),
                    mem_spans: vec![MemSpanQuery::Absolute(patched_span)],
                },
                false,
            )?;
            let patched_bytes = after_patch
                .snapshot
                .mem
                .read_exact(PATCH_VA, 3)
                .map_err(|e| SdkError::analysis(format!("missing patched bytes at {e:?}")))?;
            let patched_readback_ok = patched_bytes == NEW_PATCH_BYTES;

            // Revert byte-for-byte back to unmodified base image bytes.
            let reverted = session.revert_to_base()?;
            if !matches!(reverted, MutationOutcome::Applied { changed_bytes: 1, .. }) {
                return Err(SdkError::analysis(format!(
                    "expected revert Applied(1 byte), got {reverted:?}"
                )));
            }
            if session.effective_digest() != program.digest() {
                return Err(SdkError::analysis(format!(
                    "effective_digest mismatch after revert_to_base: expected {}, got {}",
                    program.digest(),
                    session.effective_digest()
                )));
            }
            let after_revert = session.inspect(
                StateQuery {
                    regs: Vec::new(),
                    mem_spans: vec![MemSpanQuery::Absolute(patched_span)],
                },
                false,
            )?;
            let reverted_bytes = after_revert
                .snapshot
                .mem
                .read_exact(PATCH_VA, 3)
                .map_err(|e| SdkError::analysis(format!("missing reverted bytes at {e:?}")))?;
            let reverted_readback_ok = reverted_bytes == ORIG_PATCH_BYTES;

            // Observation extraction must remain permanently refused even after byte-for-byte revert.
            let default_err = session.observations(SelectionRequest::default()).err();
            let mutated_after_revert_rejected =
                matches!(default_err, Some(EvidenceError::CodeGenerationMutated(_)));
            let root_err = session
                .observations(SelectionRequest {
                    branch: Some(BranchId::FIRST),
                    ..SelectionRequest::default()
                })
                .err();
            let root_branch_also_rejected =
                matches!(root_err, Some(EvidenceError::CodeGenerationMutated(_)));
            let final_code_generation = session.code_generation().0;

            let closed = session.close();
            server.stop();
            if !closed.reaped || !closed.detach_ok {
                return Err(SdkError::analysis(format!(
                    "GDB session cleanup failed: {closed:?}"
                )));
            }
            Ok(ScenarioSummary {
                linux_diff_ran,
                linux_diff_exact_match,
                gdb_session_ran: true,
                patched_readback_ok,
                reverted_readback_ok,
                mutated_after_revert_rejected,
                root_branch_also_rejected,
                final_code_generation,
            })
        }
        Err(err) if require_live() => Err(SdkError::analysis(format!(
            "CUSTOM_IR_REQUIRE_LIVE=1 requires ir-gdb-adapter: {err}"
        ))),
        Err(_) => Ok(ScenarioSummary {
            linux_diff_ran,
            linux_diff_exact_match,
            gdb_session_ran: false,
            patched_readback_ok: false,
            reverted_readback_ok: false,
            mutated_after_revert_rejected: false,
            root_branch_also_rejected: false,
            final_code_generation: 0,
        }),
    }
}

pub fn main() -> Result<()> {
    let dir = PrivateTempDir::new("main")?;
    let summary = run_scenario(dir.path())?;
    println!("{summary:#?}");
    if summary.gdb_session_ran {
        assert!(summary.patched_readback_ok);
        assert!(summary.reverted_readback_ok);
        assert!(summary.mutated_after_revert_rejected);
        assert!(summary.root_branch_also_rejected);
        assert!(summary.final_code_generation >= 2);
    }
    Ok(())
}
}

#[cfg(feature = "live")]
#[allow(unused_imports)]
pub use app::{
    MockGdbServer, NEW_PATCH_BYTES, ORIG_PATCH_BYTES, PATCH_VA, PrivateTempDir, ScenarioSummary,
    build_tiny_elf, run_scenario, spawn_mock_gdb_server,
};

#[cfg(feature = "live")]
fn main() -> ir_sdk::Result<()> {
    app::main()
}

#[cfg(not(feature = "live"))]
fn main() {
    eprintln!("enable the `live` feature to run example 08_live_patch_attestation");
}
