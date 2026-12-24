//! Shared headless test helpers for live GDB / QEMU / GNU gdbserver tests.
#![allow(dead_code)]

use std::{
    collections::BTreeSet,
    fs,
    io::{BufRead, BufReader, Write},
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use serde_json::{Value, json};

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

pub struct McpClient {
    pub child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    finished: bool,
}

impl McpClient {
    pub fn start(args: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .arg("mcp")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("spawn custom-ir mcp");
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().expect("stdout"));
        Self { child, input, output, finished: false }
    }

    pub fn request(&mut self, method: &str, params: Value) -> Value {
        let msg = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": method,
            "params": params
        });
        let input = self.input.as_mut().expect("stdin");
        writeln!(input, "{msg}").expect("write");
        input.flush().expect("flush");
        let mut line = String::new();
        assert_ne!(self.output.read_line(&mut line).expect("read"), 0, "unexpected EOF");
        serde_json::from_str(&line).expect("json-rpc")
    }

    pub fn tool_raw(&mut self, name: &str, arguments: Value) -> Value {
        self.request("tools/call", json!({"name": name, "arguments": arguments}))
    }

    pub fn tool(&mut self, name: &str, arguments: Value, expect_err: bool) -> Value {
        let resp = self.tool_raw(name, arguments);
        assert_eq!(resp["result"]["isError"], expect_err, "{name}: {resp}");
        serde_json::from_str(resp["result"]["content"][0]["text"].as_str().expect("text")).expect("payload")
    }

    pub fn tool_json(&mut self, name: &str, arguments: Value) -> Value {
        let env = self.tool(name, arguments, false);
        serde_json::from_str(env["output"].as_str().unwrap_or_else(|| panic!("{name}: missing output string: {env}")))
            .unwrap_or_else(|e| panic!("{name}: invalid JSON output ({e}): {env}"))
    }

    pub fn finish(mut self) {
        self.finished = true;
        drop(self.input.take());
        let status = self.child.wait().expect("wait mcp");
        assert!(status.success(), "mcp exited with {status}");
    }
}

impl Drop for McpClient {
    fn drop(&mut self) {
        if !self.finished {
            drop(self.input.take());
            let deadline = Instant::now() + Duration::from_secs(2);
            while Instant::now() < deadline {
                if self.child.try_wait().ok().flatten().is_some() {
                    return;
                }
                thread::sleep(Duration::from_millis(20));
            }
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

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
