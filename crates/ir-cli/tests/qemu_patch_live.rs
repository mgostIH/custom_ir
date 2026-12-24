#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! End-to-end live Stage A<->B test: real `qemu-x86_64 -g` paired with
//! `custom-ir mcp --elf ... --allow-live-runtime` exercising `patch_create`,
//! `apply_revision`, memory readback, patched execution, revert to `base`,
//! diverged-session metadata suppression, and observation-extraction refusal.
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ir-cli-qemu-patch-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }
    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct ChildGuard(Child);
impl Drop for ChildGuard {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct McpClient {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    finished: bool,
}
impl McpClient {
    fn start(args: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .arg("mcp")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn custom-ir mcp");
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().expect("stdout"));
        Self { child, input, output, finished: false }
    }
    fn tool(&mut self, name: &str, arguments: Value, expect_err: bool) -> Value {
        let msg = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments}
        });
        let input = self.input.as_mut().expect("stdin");
        writeln!(input, "{msg}").expect("write");
        input.flush().expect("flush");
        let mut line = String::new();
        assert_ne!(self.output.read_line(&mut line).expect("read"), 0, "unexpected EOF");
        let resp: Value = serde_json::from_str(&line).expect("json-rpc");
        assert_eq!(resp["result"]["isError"], expect_err, "{name}: {resp}");
        serde_json::from_str(resp["result"]["content"][0]["text"].as_str().expect("text")).expect("payload")
    }
    fn finish(mut self) {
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

fn free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0")
        .expect("bind")
        .local_addr()
        .expect("local_addr")
        .port()
}

fn child_socket_inodes(pid: u32) -> std::collections::BTreeSet<String> {
    let mut inodes = std::collections::BTreeSet::new();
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

fn proc_tcp_owns_port(path: &str, port: u16, inodes: &std::collections::BTreeSet<String>) -> bool {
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

fn spawn_qemu_listening(bin: &Path) -> (ChildGuard, u16) {
    let mut last_err = String::new();
    for _ in 0..5 {
        let port = free_port();
        let mut guard = ChildGuard(
            Command::new("/usr/bin/qemu-x86_64")
                .args(["-g", &port.to_string()])
                .arg(bin)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn qemu-x86_64"),
        );
        let pid = guard.0.id();
        let deadline = Instant::now() + Duration::from_secs(5);
        let ready = loop {
            if let Ok(Some(status)) = guard.0.try_wait() {
                last_err = format!("qemu-x86_64 exited early ({status}) on port {port}");
                break false;
            }
            let inodes = child_socket_inodes(pid);
            if !inodes.is_empty()
                && (proc_tcp_owns_port("/proc/net/tcp", port, &inodes)
                    || proc_tcp_owns_port("/proc/net/tcp6", port, &inodes))
            {
                break true;
            }
            if Instant::now() >= deadline {
                last_err = format!("qemu-x86_64 pid {pid} did not own LISTEN port {port} within 5s");
                break false;
            }
            thread::sleep(Duration::from_millis(10));
        };
        if ready {
            return (guard, port);
        }
        drop(guard);
    }
    panic!("failed starting qemu-x86_64 with owned GDB listener: {last_err}");
}

fn ensure_gdb_adapter() -> bool {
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

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn live_qemu_x86_64_apply_revision_readback_exec_and_revert() {
    if !Path::new("/usr/bin/qemu-x86_64").is_file() || !Path::new("/usr/bin/cc").is_file() {
        assert!(
            !std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1"),
            "CUSTOM_IR_REQUIRE_LIVE=1 requires qemu-x86_64 and cc"
        );
        eprintln!("skipping live_qemu_x86_64_apply_revision_readback_exec_and_revert: tools missing");
        return;
    }
    assert!(ensure_gdb_adapter(), "failed building ir-gdb-adapter");

    let dir = TempDir::new("x86");
    let src = dir.join("prog.c");
    let bin = dir.join("prog");
    let idx = dir.join("prog.index");
    fs::write(
        &src,
        "__attribute__((noinline)) int answer(void) { return 41; }\nint main(void) { return answer() - 41; }\n",
    )
    .expect("write src");
    let status = Command::new("/usr/bin/cc")
        .args(["-no-pie", "-O0", "-g0"])
        .arg(&src)
        .arg("-o")
        .arg(&bin)
        .status()
        .expect("cc");
    assert!(status.success(), "cc failed");

    let orig_elf = fs::read(&bin).expect("read elf");
    let orig_sha1 = arch_common::image_sha1(&orig_elf);
    let parsed = object::File::parse(&*orig_elf).expect("parse elf");
    let entry = parsed.entry();
    let answer_sym = parsed
        .symbols()
        .find(|s| s.name() == Ok("answer"))
        .expect("answer sym");
    let answer_va = answer_sym.address();
    let answer_sz = answer_sym.size().max(16) as usize;
    let parsed_elf = ir_image::elf::Executable::load(&orig_elf, None).expect("load elf");
    let answer_off = parsed_elf
        .mappings()
        .iter()
        .find_map(|m| {
            let start = m.guest.pc;
            let end = start + m.len;
            (answer_va >= start && answer_va + answer_sz as u64 <= end)
                .then(|| (m.file_offset + (answer_va - start)) as usize)
        })
        .expect("answer file offset");
    let answer_bytes = &orig_elf[answer_off..answer_off + answer_sz];
    // Locate `mov $0x29, %eax` (`b8 29 00 00 00`) inside `answer`.
    let imm_rel = answer_bytes
        .windows(5)
        .position(|w| w == [0xb8, 0x29, 0x00, 0x00, 0x00])
        .expect("expected mov $0x29, %eax in answer");
    let patch_va = answer_va + imm_rel as u64;

    // Build a matching base index so we can prove metadata is suppressed once diverged.
    let idx_out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--elf"])
        .arg(&bin)
        .args(["--index-all", "--index-out"])
        .arg(&idx)
        .output()
        .expect("build index");
    assert!(idx_out.status.success(), "{}", String::from_utf8_lossy(&idx_out.stderr));

    let elf_s = bin.to_str().expect("utf8");
    let idx_s = idx.to_str().expect("utf8");
    let mut mcp = McpClient::start(&["--elf", elf_s, "--index", idx_s, "--allow-live-runtime"]);

    let created_raw = mcp.tool(
        "patch_create",
        json!({
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": "b829000000",
                "replacement_hex": "b82a000000",
                "label": "answer_42"
            }]
        }),
        false,
    );
    let created: Value = serde_json::from_str(created_raw["output"].as_str().expect("out")).expect("created");
    let rev_id = created["revision_id"].as_str().expect("rev_id").to_owned();

    // Session 1: attach to live qemu-x86_64, apply revision, read back, revert to base,
    // verify extraction refusal and diverged close metadata suppression.
    let (_guard1, port1) = spawn_qemu_listening(&bin);

    let start1_raw = mcp.tool(
        "runtime_session_start",
        json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port1}")}),
        false,
    );
    let start1: Value = serde_json::from_str(start1_raw["output"].as_str().expect("out")).expect("start1");
    let sid1 = start1["session_id"].as_u64().expect("sid1");
    assert_eq!(start1["code_generation"], 0);

    let _ = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid1, "action": "continue_to_pc", "addr": format!("{entry:#x}")}),
        false,
    );
    let app_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid1, "action": "apply_revision", "revision_id": rev_id}),
        false,
    );
    assert!(app_raw["metadata"].is_null(), "apply_revision must suppress base metadata: {app_raw}");
    let applied: Value = serde_json::from_str(app_raw["output"].as_str().expect("out")).expect("applied");
    assert_eq!(applied["changed_bytes"], 1, "{applied}");
    assert_eq!(applied["code_generation"], 1, "{applied}");
    assert_eq!(applied["evidence_level"], "diverged", "{applied}");

    let insp1_raw = mcp.tool(
        "runtime_session_inspect",
        json!({"session_id": sid1, "memory": [format!("{patch_va:#x}:5")]}),
        false,
    );
    assert!(insp1_raw["metadata"].is_null(), "diverged inspect must suppress metadata: {insp1_raw}");
    let insp1: Value = serde_json::from_str(insp1_raw["output"].as_str().expect("out")).expect("insp1");
    let mem_patched = insp1["memory"][0]["hex"].as_str().expect("hex");
    assert_eq!(mem_patched, hex(&[0xb8, 0x2a, 0x00, 0x00, 0x00]), "{insp1}");

    let rev_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid1, "action": "apply_revision", "revision_id": "base"}),
        false,
    );
    assert!(rev_raw["metadata"].is_null(), "post-revert apply_revision must suppress metadata: {rev_raw}");
    let reverted: Value = serde_json::from_str(rev_raw["output"].as_str().expect("out")).expect("reverted");
    assert_eq!(reverted["changed_bytes"], 1, "{reverted}");
    assert_eq!(reverted["code_generation"], 2, "{reverted}");
    assert_eq!(reverted["evidence_level"], "diverged", "{reverted}");
    assert_eq!(reverted["revision_id"], "base", "{reverted}");

    let insp2_raw = mcp.tool(
        "runtime_session_inspect",
        json!({"session_id": sid1, "memory": [format!("{patch_va:#x}:5")]}),
        false,
    );
    assert!(insp2_raw["metadata"].is_null(), "post-revert diverged inspect must suppress metadata");
    let insp2: Value = serde_json::from_str(insp2_raw["output"].as_str().expect("out")).expect("insp2");
    assert_eq!(insp2["memory"][0]["hex"].as_str(), Some("b829000000"), "{insp2}");

    let refused = mcp.tool(
        "runtime_session_extract_observations",
        json!({"session_id": sid1}),
        true,
    );
    assert!(refused["metadata"].is_null(), "diverged extract must suppress metadata: {refused}");
    let ref_msg = refused["output"].as_str().expect("err");
    assert!(ref_msg.contains("MutatedLineage") || ref_msg.contains("apply_revision") || ref_msg.contains("diverged") || ref_msg.contains("Diverged"), "{ref_msg}");

    let closed1 = mcp.tool("runtime_session_close", json!({"session_id": sid1}), false);
    assert!(closed1["metadata"].is_null(), "diverged close must suppress base index metadata: {closed1}");

    // Session 2: apply revision and run to exit — live patched guest must return exit code 1 (42 - 41).
    let (_guard2, port2) = spawn_qemu_listening(&bin);

    let start2_raw = mcp.tool(
        "runtime_session_start",
        json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port2}")}),
        false,
    );
    let start2: Value = serde_json::from_str(start2_raw["output"].as_str().expect("out")).expect("start2");
    let sid2 = start2["session_id"].as_u64().expect("sid2");
    let _ = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid2, "action": "continue_to_pc", "addr": format!("{entry:#x}")}),
        false,
    );
    let _ = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid2, "action": "apply_revision", "revision_id": rev_id}),
        false,
    );
    let exited_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid2, "action": "continue_to_exit"}),
        false,
    );
    assert!(exited_raw["metadata"].is_null(), "diverged continue_to_exit must suppress metadata: {exited_raw}");
    let exited: Value = serde_json::from_str(exited_raw["output"].as_str().expect("out")).expect("exited");
    assert_eq!(exited["stop_reason"], "exited:1", "{exited}");
    assert_eq!(exited["stop_detail"]["kind"], "Exited", "{exited}");
    assert_eq!(exited["stop_detail"]["code"], 1, "expected exit code 1 from patched answer(): {exited}");
    assert_eq!(exited["evidence_level"], "diverged", "{exited}");
    let closed2 = mcp.tool("runtime_session_close", json!({"session_id": sid2}), false);
    assert!(closed2["metadata"].is_null(), "session 2 diverged close must suppress base index metadata");

    // Session 3: data-only GDB RAM write keeps code_generation == 0 but isolates mutation lineage
    // so observation extraction is refused.
    let (_guard3, port3) = spawn_qemu_listening(&bin);
    let start3_raw = mcp.tool(
        "runtime_session_start",
        json!({"backend": "gdb", "gdb_endpoint": format!("127.0.0.1:{port3}")}),
        false,
    );
    let start3: Value = serde_json::from_str(start3_raw["output"].as_str().expect("out")).expect("start3");
    let sid3 = start3["session_id"].as_u64().expect("sid3");
    let _ = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid3, "action": "continue_to_pc", "addr": format!("{entry:#x}")}),
        false,
    );
    let insp3_raw = mcp.tool(
        "runtime_session_inspect",
        json!({"session_id": sid3, "registers": ["rsp"]}),
        false,
    );
    let insp3: Value = serde_json::from_str(insp3_raw["output"].as_str().expect("out")).expect("insp3");
    let rsp_str = insp3["registers"]["r4"].as_str().expect("rsp (r4)");
    let rsp_val = if let Some(h) = rsp_str.strip_prefix("0x").or_else(|| rsp_str.strip_prefix("0X")) {
        u64::from_str_radix(h, 16).expect("rsp hex")
    } else {
        rsp_str.parse::<u64>().expect("rsp dec")
    };
    let dm_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid3, "action": "write_memory", "addr": format!("{:#x}", rsp_val - 64), "hex": "deadbeef"}),
        false,
    );
    let dm: Value = serde_json::from_str(dm_raw["output"].as_str().expect("out")).expect("dm");
    assert_eq!(dm["mutation_scope"], "data_only", "{dm}");
    assert_eq!(dm["code_generation"], 0, "{dm}");
    let refused_data = mcp.tool(
        "runtime_session_extract_observations",
        json!({"session_id": sid3}),
        true,
    );
    let ref_data_msg = refused_data["output"].as_str().expect("err");
    assert!(
        ref_data_msg.contains("MutatedLineage") || ref_data_msg.contains("mutat"),
        "data-only GDB write must block observation extraction: {ref_data_msg}"
    );
    let _ = mcp.tool("runtime_session_close", json!({"session_id": sid3}), false);

    mcp.finish();
    assert_eq!(arch_common::image_sha1(&fs::read(&bin).expect("re-read elf")), orig_sha1, "input ELF must stay byte-identical");
}
