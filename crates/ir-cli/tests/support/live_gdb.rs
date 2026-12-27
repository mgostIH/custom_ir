//! Shared headless test helpers for live GDB / QEMU / GNU gdbserver tests.
#![allow(dead_code)]

use std::{
    collections::BTreeSet,
    fs,
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Child, Command},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(prefix: &str, tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "{prefix}-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }

    pub fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub struct ChildGuard(pub Child);

impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[path = "mcp_client.rs"]
mod mcp_client;
#[allow(unused_imports, reason = "shared test helper re-exported for MCP-using integration tests")]
pub use mcp_client::McpClient;

pub fn free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0")
        .expect("bind")
        .local_addr()
        .expect("local_addr")
        .port()
}

pub fn child_socket_inodes(pid: u32) -> BTreeSet<String> {
    let mut inodes = BTreeSet::new();
    let Ok(entries) = fs::read_dir(format!("/proc/{pid}/fd")) else {
        return inodes;
    };
    for entry in entries.flatten() {
        if let Ok(target) = fs::read_link(entry.path())
            && let Some(s) = target.to_str()
            && let Some(rest) = s.strip_prefix("socket:[")
            && let Some(inode) = rest.strip_suffix(']')
        {
            inodes.insert(inode.to_owned());
        }
    }
    inodes
}

pub fn proc_tcp_owns_port(path: &str, port: u16, inodes: &BTreeSet<String>) -> bool {
    let Ok(text) = fs::read_to_string(path) else {
        return false;
    };
    let port_suffix = format!(":{port:04X}");
    for line in text.lines().skip(1) {
        let cols: Vec<&str> = line.split_whitespace().collect();
        if cols.len() >= 10
            && cols[1].ends_with(&port_suffix)
            && cols[3] == "0A"
            && inodes.contains(cols[9])
        {
            return true;
        }
    }
    false
}

pub fn wait_child_owns_port(guard: &mut ChildGuard, port: u16, label: &str) -> Result<(), String> {
    let pid = guard.0.id();
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        if let Ok(Some(status)) = guard.0.try_wait() {
            return Err(format!("{label} exited early ({status}) on port {port}"));
        }
        let inodes = child_socket_inodes(pid);
        if !inodes.is_empty()
            && (proc_tcp_owns_port("/proc/net/tcp", port, &inodes)
                || proc_tcp_owns_port("/proc/net/tcp6", port, &inodes))
        {
            return Ok(());
        }
        if Instant::now() >= deadline {
            return Err(format!("{label} pid {pid} did not own LISTEN port {port} within 5s"));
        }
        thread::sleep(Duration::from_millis(10));
    }
}

pub fn ensure_gdb_adapter() -> bool {
    if let Some(path) = std::env::var_os("CUSTOM_IR_GDB_ADAPTER") {
        return PathBuf::from(path).is_file();
    }
    let bin = Path::new(env!("CARGO_BIN_EXE_custom-ir"));
    let profile_dir = bin.parent().expect("bin dir");
    let sibling = profile_dir.join("ir-gdb-adapter");
    if sibling.is_file() {
        return true;
    }
    let mut cmd = Command::new(env!("CARGO"));
    cmd.args(["build", "--locked", "--offline", "-p", "ir-gdb-adapter"]);
    if let Some(target_dir) = profile_dir.parent() {
        cmd.arg("--target-dir").arg(target_dir);
    }
    if profile_dir.ends_with("release") {
        cmd.arg("--release");
    }
    cmd.status().is_ok_and(|s| s.success()) && sibling.is_file()
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}
