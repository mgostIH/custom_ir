#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![allow(clippy::unwrap_used, reason = "integration test assertions")]
//! Round 71 Phase B regression suite (`A4`, `C5`, `E1`, `E2`, `E3`, and R70 deferred UX):
//! - `--version` / `-V` and `--help` / `-h` in non-first option positions (respecting `--`)
//! - Magic-byte loader hints (ELF32, PE32, unsupported machine, .NET/CLR, Mach-O, WASM, cross-format)
//! - `"ELF image has no entry point"` and missing adapter `CUSTOM_IR_*_ADAPTER` diagnostics
//! - `inspect --around-pc` L1-folded interior PC zero-stdout-on-error
//! - R70 MCP UX fixes (`runtime_session_start` truncation alignment, `slice_function` dual target/selector,
//!   `patch_list` workspace `name` & `patch_inspect` `short_id`, overlap watchpoint clean message)
//! - Mismatched GBA ROM/ELF/index refusal in `runtime` CLI
//! - Concurrent overlay+hypotheses coherence in `challenge` (`E1`) and `workspace refresh` QIDX validation (`E2`)
//! - Deep-function `--jobs 1` vs `--jobs 4` bit-identical V34 output (`A4` 8 MiB worker stacks).

use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

use serde_json::{Value, json};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(prefix: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "ir-r71b-{prefix}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_ok(out: Output) -> String {
    assert!(
        out.status.success(),
        "command failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn compile_c(dir: &Path, name: &str, src: &str, extra_flags: &[&str]) -> PathBuf {
    let c_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(format!("{name}.elf"));
    fs::write(&c_path, src).expect("write c source");
    let mut cmd = Command::new("gcc");
    cmd.args(["-O1", "-no-pie"]).args(extra_flags).arg(&c_path).arg("-o").arg(&bin_path);
    check_ok(cmd.output().expect("gcc"));
    bin_path
}

#[test]
fn cli_version_and_flexible_help_positioning() {
    for flag in ["--version", "-V"] {
        let out = check_ok(Command::new(CLI).arg(flag).output().expect("version"));
        assert!(out.contains("custom-ir "), "expected version banner, got {out:?}");
        assert!(out.contains("IRPB v8"), "expected IRPB v8, got {out:?}");
        assert!(out.contains("schema V34"), "expected schema V34, got {out:?}");
        assert!(out.contains("qidx v15"), "expected qidx v15, got {out:?}");
    }

    // --help / -h in non-first option positions across commands.
    for args in [
        &["inspect", "--elf", "nonexistent.elf", "--help"][..],
        &["inspect", "--format", "pseudo", "-h"][..],
        &["eval", "--format", "json", "--help"][..],
        &["runtime", "plan", "--help"][..],
        &["runtime", "probe", "--format", "json", "-h"][..],
        &["workspace", "refresh", "--help"][..],
        &["patch", "list", "--help"][..],
    ] {
        let out = Command::new(CLI).args(args).output().expect("help");
        assert!(
            out.status.success(),
            "expected help success for {args:?}, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("Usage:") || stdout.contains("custom-ir"),
            "expected usage text for {args:?}, got {stdout:?}"
        );
    }

    // Unknown verify option must exit nonzero (2) even though diagnostic says "; try --help"!
    let bad_verify = Command::new(CLI)
        .args(["verify", "--bogus-unknown-flag"])
        .output()
        .expect("verify --bogus");
    assert_eq!(
        bad_verify.status.code(),
        Some(2),
        "verify --bogus must fail with exit 2, got {:?}: stdout={} stderr={}",
        bad_verify.status.code(),
        String::from_utf8_lossy(&bad_verify.stdout),
        String::from_utf8_lossy(&bad_verify.stderr)
    );

    // `verify --format json --help` must emit ONLY help text (no JSON error object) and exit 0.
    let json_help = Command::new(CLI)
        .args(["verify", "--format", "json", "--help"])
        .output()
        .expect("verify --format json --help");
    let json_help_out = String::from_utf8_lossy(&json_help.stdout);
    assert!(json_help.status.success(), "expected exit 0, got {:?}", json_help.status.code());
    assert!(!json_help_out.contains("\"verdict\":\"error\""), "leaked error JSON: {json_help_out}");
    assert!(json_help_out.contains("Usage:") || json_help_out.contains("custom-ir"), "missing help: {json_help_out}");

    // `--` stops option parsing so `--help` after `--` is forwarded as a guest arg (not CLI help!).
    let dir = TempDir::new("help-dashdash");
    let elf = compile_c(dir.path(), "guest", "int main(int argc, char **argv) { return argc > 1 && argv[1][0] == '-' ? 0 : 1; }\n", &[]);
    let out = Command::new(CLI)
        .args(["runtime", "probe", "--elf"])
        .arg(&elf)
        .args(["--", "--help"])
        .output()
        .expect("runtime probe -- --help");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !stdout.starts_with("Usage: custom-ir runtime"),
        "`-- --help` must not hijack guest args for CLI help: stdout={stdout}"
    );
}

#[test]
fn magic_byte_loader_hints_entry_point_and_missing_adapter_diagnostics() {
    let dir = TempDir::new("magic");

    // 1. Mach-O, WASM, ELF32, unsupported ELF machine, PE passed to --elf.
    let macho = dir.path().join("app.macho");
    fs::write(&macho, [0xcf, 0xfa, 0xed, 0xfe, 0, 0, 0, 0]).unwrap();
    let wasm = dir.path().join("app.wasm");
    fs::write(&wasm, [0x00, 0x61, 0x73, 0x6d, 1, 0, 0, 0]).unwrap();
    let mut elf32 = vec![0u8; 64];
    elf32[0..4].copy_from_slice(b"\x7fELF");
    elf32[4] = 1; // ELFCLASS32
    elf32[5] = 1;
    let elf32_path = dir.path().join("app32.elf");
    fs::write(&elf32_path, &elf32).unwrap();
    let mut arm64_elf = vec![0u8; 64];
    arm64_elf[0..4].copy_from_slice(b"\x7fELF");
    arm64_elf[4] = 2; // ELFCLASS64
    arm64_elf[5] = 1; // ELFDATA2LSB
    arm64_elf[6] = 1; // EV_CURRENT
    arm64_elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    arm64_elf[18..20].copy_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
    arm64_elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    arm64_elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    let arm64_path = dir.path().join("arm64.elf");
    fs::write(&arm64_path, &arm64_elf).unwrap();
    let pe_magic = dir.path().join("app.exe");
    fs::write(&pe_magic, b"MZ\x90\x00\x03\x00\x00\x00").unwrap();

    for (flag, path, expected) in [
        ("--elf", &macho, "Mach-O"),
        ("--elf", &wasm, "WebAssembly"),
        ("--elf", &elf32_path, "32-bit ELF"),
        ("--elf", &arm64_path, "EM_AARCH64"),
        ("--elf", &pe_magic, "--pe"),
        ("--pe", &macho, "Mach-O"),
        ("--pe", &wasm, "WebAssembly"),
        ("--pe", &elf32_path, "--elf"),
    ] {
        let out = Command::new(CLI)
            .args(["inspect", flag])
            .arg(path)
            .output()
            .expect("magic probe");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{flag} {path:?} must fail");
        assert!(
            stderr.contains(expected),
            "{flag} {path:?}: expected hint {expected:?} in stderr={stderr}"
        );
    }

    // 2. Minimal PE32 and .NET/CLR PE32+ diagnostics.
    let make_pe = |machine: u16, opt_magic: u16, clr_rva: u32| -> Vec<u8> {
        let mut pe = vec![0u8; 0x400];
        pe[0..2].copy_from_slice(b"MZ");
        pe[0x3c..0x40].copy_from_slice(&0x80u32.to_le_bytes());
        pe[0x80..0x84].copy_from_slice(b"PE\0\0");
        pe[0x84..0x86].copy_from_slice(&machine.to_le_bytes());
        pe[0x86..0x88].copy_from_slice(&1u16.to_le_bytes()); // NumberOfSections
        pe[0x94..0x96].copy_from_slice(&0xf0u16.to_le_bytes()); // SizeOfOptionalHeader
        pe[0x96..0x98].copy_from_slice(&0x0002u16.to_le_bytes()); // IMAGE_FILE_EXECUTABLE_IMAGE
        let opt = 0x98;
        pe[opt..opt + 2].copy_from_slice(&opt_magic.to_le_bytes());
        pe[opt + 24..opt + 32].copy_from_slice(&0x1_4000_0000u64.to_le_bytes()); // ImageBase
        pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes()); // SectionAlignment
        pe[opt + 36..opt + 40].copy_from_slice(&0x0200u32.to_le_bytes()); // FileAlignment
        pe[opt + 56..opt + 60].copy_from_slice(&0x3000u32.to_le_bytes()); // SizeOfImage
        pe[opt + 60..opt + 64].copy_from_slice(&0x0200u32.to_le_bytes()); // SizeOfHeaders
        // Minimal 1-section header at 0x188 (.text @ RVA 0x1000, size 0x200, raw @ 0x200)
        let sec = 0x188;
        pe[sec..sec + 5].copy_from_slice(b".text");
        pe[sec + 8..sec + 12].copy_from_slice(&0x200u32.to_le_bytes()); // VirtualSize
        pe[sec + 12..sec + 16].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
        pe[sec + 16..sec + 20].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfRawData
        pe[sec + 20..sec + 24].copy_from_slice(&0x200u32.to_le_bytes()); // PointerToRawData
        pe[sec + 36..sec + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // CODE|EXECUTE|READ
        if opt_magic == 0x20b && clr_rva != 0 {
            // PE32+ NumberOfRvaAndSizes @ opt+108, DataDirectory[14] (CLR) @ opt+112 + 14*8 = opt+224
            pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
            pe[opt + 224..opt + 228].copy_from_slice(&clr_rva.to_le_bytes());
            pe[opt + 228..opt + 232].copy_from_slice(&0x48u32.to_le_bytes());
        }
        pe
    };
    let pe32 = dir.path().join("x86.exe");
    fs::write(&pe32, make_pe(0x014c, 0x010b, 0)).unwrap();
    let pe_clr = dir.path().join("managed.exe");
    fs::write(&pe_clr, make_pe(0x8664, 0x020b, 0x2008)).unwrap();
    let pe_arm64 = dir.path().join("arm64.exe");
    fs::write(&pe_arm64, make_pe(0xaa64, 0x020b, 0)).unwrap();

    for (path, expected) in [
        (&pe32, "32-bit"),
        (&pe_clr, ".NET/CLR"),
        (&pe_arm64, "ARM64"),
    ] {
        let out = Command::new(CLI).args(["inspect", "--pe"]).arg(path).output().expect("pe magic");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "--pe {path:?} must fail");
        assert!(stderr.contains(expected), "--pe {path:?}: expected {expected:?}, got {stderr}");
    }

    // 3. ELF with e_entry == 0 reports "ELF image has no entry point" (not "PE image...").
    let mut no_entry = vec![0u8; 0x2000];
    no_entry[0..4].copy_from_slice(b"\x7fELF");
    no_entry[4] = 2;
    no_entry[5] = 1;
    no_entry[6] = 1;
    no_entry[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC with e_entry == 0
    no_entry[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    no_entry[20..24].copy_from_slice(&1u32.to_le_bytes());
    no_entry[32..40].copy_from_slice(&64u64.to_le_bytes());
    no_entry[52..54].copy_from_slice(&64u16.to_le_bytes());
    no_entry[54..56].copy_from_slice(&56u16.to_le_bytes());
    no_entry[56..58].copy_from_slice(&1u16.to_le_bytes());
    let ph = 64;
    no_entry[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    no_entry[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R|PF_X
    no_entry[ph + 8..ph + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[ph + 16..ph + 24].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[ph + 24..ph + 32].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[ph + 32..ph + 40].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[ph + 40..ph + 48].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    no_entry[0x1000] = 0xc3;
    let no_entry_path = dir.path().join("libempty.so");
    fs::write(&no_entry_path, &no_entry).unwrap();
    let out = Command::new(CLI)
        .args(["inspect", "--elf"])
        .arg(&no_entry_path)
        .output()
        .expect("no entry elf");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        stderr.contains("ELF image has no entry point"),
        "expected ELF entry diagnostic, got {stderr}"
    );
    assert!(!stderr.contains("PE image has no entry point"), "stale PE wording leaked: {stderr}");

    // 4. Missing adapter error names CUSTOM_IR_PTRACE_ADAPTER.
    let tiny = compile_c(dir.path(), "tiny_adapt", "int main(void) { return 0; }\n", &[]);
    let out = Command::new(CLI)
        .args(["runtime", "probe", "--elf"])
        .arg(&tiny)
        .args(["--adapter", "/nonexistent/ir-linux-adapter"])
        .output()
        .expect("missing adapter");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        stderr.contains("CUSTOM_IR_PTRACE_ADAPTER"),
        "expected CUSTOM_IR_PTRACE_ADAPTER hint, got {stderr}"
    );
}

#[test]
fn inspect_around_pc_error_emits_zero_stdout_and_r70_mcp_ux_fixes_hold() {
    let dir = TempDir::new("r70-ux");
    let elf = compile_c(
        dir.path(),
        "fold",
        "__attribute__((noinline)) int f(int x) { int y = x + 3; int z = y + 5; return z ^ 1; }\nint main(void) { return f(1); }\n",
        &[],
    );

    // 1. `inspect --format pseudo --around-pc <unmatched>` must emit ZERO bytes to stdout on error!
    let out = Command::new(CLI)
        .args(["inspect", "--elf"])
        .arg(&elf)
        .args(["--symbol", "f", "--format", "pseudo", "--around-pc", "0xdeadbeef"])
        .output()
        .expect("around-pc error");
    assert!(!out.status.success(), "unmatched --around-pc must fail");
    assert!(
        out.stdout.is_empty(),
        "failed inspect --around-pc leaked stdout: {:?}",
        String::from_utf8_lossy(&out.stdout)
    );

    // 2. MCP R70 UX checks:
    //    - slice_function / specialize_function with both target & selector
    //    - patch_list includes `name`, patch_inspect accepts 8+ hex `short_id`
    //    - runtime_session_start at --max-output-bytes 256 aligns inner & outer `truncated`
    let idx = dir.path().join("fold.index");
    check_ok(
        Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--index-out"])
            .arg(&idx)
            .output()
            .expect("index fold"),
    );
    let f_json: Value = serde_json::from_str(&check_ok(
        Command::new(CLI)
            .args(["query"])
            .arg(&idx)
            .args(["--function", "f", "--format", "json"])
            .output()
            .expect("query f"),
    ))
    .expect("parse f json");
    let f_pc_num = f_json["function"]["entry"][1].as_u64().expect("f entry pc");
    let f_pc = format!("{f_pc_num:#x}");
    let ws_dir = dir.path().join("ws");
    fs::create_dir_all(&ws_dir).unwrap();
    let elf_sha1 = {
        let bytes = fs::read(&elf).unwrap();
        let d = arch_common::image_sha1(&bytes);
        d.iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    check_ok(
        Command::new(CLI)
            .args(["workspace", "refresh", "--dir"])
            .arg(&ws_dir)
            .args(["--index"])
            .arg(&idx)
            .args(["--image-sha1", &elf_sha1])
            .output()
            .expect("ws refresh"),
    );

    struct McpClient {
        child: Child,
        stdin: ChildStdin,
        stdout: BufReader<ChildStdout>,
        next_id: u64,
    }
    impl McpClient {
        fn start(args: &[&str]) -> Self {
            let mut child = Command::new(CLI)
                .arg("mcp")
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn mcp");
            let stdin = child.stdin.take().unwrap();
            let stdout = BufReader::new(child.stdout.take().unwrap());
            let mut c = Self { child, stdin, stdout, next_id: 1 };
            let _ = c.call(
                "initialize",
                json!({
                    "protocolVersion": "2025-11-25",
                    "capabilities": {},
                    "clientInfo": {"name": "r71-test", "version": "1.0"}
                }),
            );
            c
        }
        fn call(&mut self, method: &str, params: Value) -> Value {
            let id = self.next_id;
            self.next_id += 1;
            let req = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
            writeln!(self.stdin, "{req}").expect("write mcp");
            self.stdin.flush().expect("flush mcp");
            let mut line = String::new();
            let n = self.stdout.read_line(&mut line).expect("read mcp");
            if n == 0 {
                let mut err = String::new();
                if let Some(mut se) = self.child.stderr.take() {
                    let _ = std::io::Read::read_to_string(&mut se, &mut err);
                }
                panic!("mcp closed stdout unexpectedly; stderr={err}");
            }
            serde_json::from_str(&line).expect("parse mcp json")
        }
        fn tool(&mut self, name: &str, arguments: Value) -> Value {
            self.call("tools/call", json!({"name": name, "arguments": arguments}))
        }
        fn finish(mut self) {
            drop(self.stdin);
            let _ = self.child.wait();
        }
    }

    let elf_s = elf.to_str().unwrap();
    let idx_s = idx.to_str().unwrap();
    let ws_s = ws_dir.to_str().unwrap();
    fs::write(
        ws_dir.join("manifest.json"),
        json!({"version": 1, "sha1": elf_sha1, "isa": "x86", "abi": "sysv", "load_base": 0}).to_string(),
    )
    .expect("write manifest");
    let elf_bytes = fs::read(&elf).unwrap();
    let exe = ir_image::elf::Executable::load(&elf_bytes, None).expect("load elf");
    let f_off = exe
        .mappings()
        .iter()
        .find_map(|m| {
            let s = m.guest.pc;
            let e = s + m.len;
            (f_pc_num >= s && f_pc_num < e).then(|| (m.file_offset + (f_pc_num - s)) as usize)
        })
        .expect("f file offset");
    let orig_hex = format!("{:02x}", elf_bytes[f_off]);
    let mut mcp = McpClient::start(&["--elf", elf_s, "--index", idx_s, "--project", ws_s, "--writable-patches"]);

    // Dual target + selector wording.
    for (tool, args) in [
        ("slice_function", json!({"target": "f", "selector": "f", "direction": "backward", "seed": "return"})),
        ("specialize_function", json!({"target": "f", "selector": "f", "regs": {"rdi": 1}})),
    ] {
        let resp = mcp.tool(tool, args);
        let msg = resp["error"]["message"].as_str().unwrap_or("");
        assert!(
            msg.contains("pass either 'target' or 'selector', not both"),
            "{tool}: expected crisp target/selector error, got {resp}"
        );
    }

    // Named patch -> patch_list includes `name`, patch_inspect accepts 8-char `short_id`.
    let applied = mcp.tool(
        "patch_apply_inline",
        json!({
            "name": "r71_nop",
            "edits": [{
                "addr": f_pc,
                "original_hex": orig_hex,
                "replacement_hex": "90"
            }]
        }),
    );
    let parse_tool_json = |resp: &Value| -> Value {
        let env_text = resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or_else(|| panic!("content text missing in {resp}"));
        let env: Value = serde_json::from_str(env_text)
            .unwrap_or_else(|e| panic!("envelope json ({e}): {env_text}"));
        let out_text = env["output"]
            .as_str()
            .unwrap_or_else(|| panic!("output missing in {env}"));
        serde_json::from_str(out_text)
            .unwrap_or_else(|e| panic!("inner json ({e}): {out_text}"))
    };
    let applied_json = parse_tool_json(&applied);
    let full_id = applied_json["revision_id"]
        .as_str()
        .unwrap_or_else(|| panic!("revision_id missing in {applied_json} (full={applied})"))
        .to_owned();
    let short_id = applied_json["short_id"].as_str().unwrap_or(&full_id[..8]).to_owned();
    assert!(short_id.len() >= 8);

    let listed = mcp.tool("patch_list", json!({}));
    let list_json = parse_tool_json(&listed);
    let named_entry = list_json["revisions"]
        .as_array()
        .expect("revisions array")
        .iter()
        .find(|r| r["revision_id"].as_str() == Some(full_id.as_str()))
        .expect("applied revision in patch_list");
    assert_eq!(named_entry["name"].as_str(), Some("r71_nop"), "patch_list must include name: {list_json}");

    let inspected = mcp.tool("patch_inspect", json!({"revision_id": short_id}));
    assert_ne!(inspected["result"]["isError"], json!(true), "patch_inspect must accept short_id: {inspected}");
    mcp.finish();

    // runtime_session_start at --max-output-bytes 256: inner & outer `truncated` must agree!
    let mut mcp_small = McpClient::start(&[
        "--elf",
        elf_s,
        "--allow-live-runtime",
        "--max-output-bytes",
        "256",
    ]);
    let started = mcp_small.tool("runtime_session_start", json!({}));
    assert_ne!(started["result"]["isError"], json!(true), "runtime_session_start failed: {started}");
    let env_text = started["result"]["content"][0]["text"].as_str().expect("env text");
    let env: Value = serde_json::from_str(env_text).expect("env json");
    let outer_trunc = env["truncated"].as_bool().expect("outer truncated bool");
    let inner_text = env["output"].as_str().expect("inner output");
    let inner: Value = serde_json::from_str(inner_text).expect("inner json");
    let inner_trunc = inner.get("truncated").and_then(Value::as_bool).unwrap_or(false);
    assert_eq!(
        inner_trunc, outer_trunc,
        "inner and outer `truncated` must agree at --max-output-bytes 256: {started}"
    );
    mcp_small.finish();
}

#[test]
fn gba_runtime_rejects_mismatched_rom_elf_and_index() {
    let dir = TempDir::new("gba-mismatch");
    let make_gba_rom = |seed: u8| -> Vec<u8> {
        let mut rom = vec![0u8; 0x200];
        rom[0..4].copy_from_slice(&0xea00_002eu32.to_le_bytes());
        rom[0xb2] = 0x96;
        rom[0xa0..0xac].copy_from_slice(b"R71_MISMATCH");
        rom[0xc0] = seed;
        let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
        rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
        rom
    };
    let rom_a = dir.path().join("a.gba");
    let rom_b = dir.path().join("b.gba");
    fs::write(&rom_a, make_gba_rom(0x11)).unwrap();
    fs::write(&rom_b, make_gba_rom(0x22)).unwrap();

    // Build an x86-64 ELF index, then try passing it to `runtime probe --rom a.gba --index x86.index`.
    let elf = compile_c(dir.path(), "x86", "int main(void) { return 0; }\n", &[]);
    let idx = dir.path().join("x86.index");
    check_ok(
        Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--index-out"])
            .arg(&idx)
            .output()
            .expect("build x86 index"),
    );

    let out = Command::new(CLI)
        .args(["runtime", "probe", "--rom"])
        .arg(&rom_a)
        .args(["--index"])
        .arg(&idx)
        .output()
        .expect("mismatched gba index");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "x86 index with --rom must be rejected");
    assert!(
        stderr.contains("GBA") || stderr.contains("ISA") || stderr.contains("SHA-1") || stderr.contains("mismatch"),
        "expected GBA index identity error, got {stderr}"
    );

    // Passing x86 ELF as --elf alongside --rom must fail GBA ROM/ELF validation.
    let out_elf = Command::new(CLI)
        .args(["runtime", "probe", "--rom"])
        .arg(&rom_a)
        .args(["--elf"])
        .arg(&elf)
        .output()
        .expect("mismatched gba elf");
    assert!(!out_elf.status.success(), "mismatched ELF with --rom must be rejected");
}

#[test]
fn workspace_refresh_and_challenge_coherence_and_deep_jobs_parity() {
    let dir = TempDir::new("ws-e1-e2-a4");
    // Generate a deep linear chain of expressions to exercise worker thread stacks (A4)
    // and check --jobs 1 == --jobs 4 bit-identical V34 output.
    let mut c_src = String::from("__attribute__((noinline)) unsigned deep_fn(unsigned x) {\n  unsigned a = x;\n");
    for i in 1..=200 {
        c_src.push_str(&format!("  a = (a ^ {i}u) + ((a << 1) | (a >> 31));\n"));
    }
    c_src.push_str("  return a;\n}\nint main(void) { return (int)deep_fn(7); }\n");
    let elf = compile_c(dir.path(), "deep", &c_src, &[]);

    let idx_j1 = dir.path().join("j1.index");
    let idx_j4 = dir.path().join("j4.index");
    check_ok(
        Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--jobs", "1", "--index-out"])
            .arg(&idx_j1)
            .output()
            .expect("index j1"),
    );
    check_ok(
        Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--jobs", "4", "--index-out"])
            .arg(&idx_j4)
            .output()
            .expect("index j4"),
    );
    assert_eq!(
        fs::read(&idx_j1).unwrap(),
        fs::read(&idx_j4).unwrap(),
        "deep function --jobs 1 and --jobs 4 V34 archives must be bit-identical"
    );

    // E2: Workspace refresh validates QIDX from immutable snapshot buffer cleanly.
    let ws = dir.path().join("ws");
    fs::create_dir_all(&ws).unwrap();
    let qidx = dir.path().join("j1.qidx");
    check_ok(
        Command::new(CLI)
            .args(["query"])
            .arg(&idx_j1)
            .args(["--write-query-cache"])
            .arg(&qidx)
            .output()
            .expect("write qidx"),
    );
    let elf_sha1 = {
        let bytes = fs::read(&elf).unwrap();
        let d = arch_common::image_sha1(&bytes);
        d.iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    let refreshed = check_ok(
        Command::new(CLI)
            .args(["workspace", "refresh", "--dir"])
            .arg(&ws)
            .args(["--index"])
            .arg(&idx_j1)
            .args(["--qidx"])
            .arg(&qidx)
            .args(["--image-sha1", &elf_sha1])
            .output()
            .expect("ws refresh"),
    );
    assert!(!refreshed.is_empty());

    // E1: Write an overlay + observed hypothesis and invoke `custom-ir challenge --overlay ...`
    // to exercise the shared-read transaction (`read_overlay_and_hypotheses`).
    let overlay_path = ws.join("overlay.json");
    let deep_pc_out = check_ok(
        Command::new(CLI)
            .args(["query"])
            .arg(&idx_j1)
            .args(["--function", "deep_fn", "--format", "json"])
            .output()
            .expect("query deep_fn"),
    );
    let deep_json: Value = serde_json::from_str(&deep_pc_out).expect("parse deep_fn json");
    let entry_pc = deep_json["function"]["entry"][1].as_u64().expect("deep_fn entry pc");
    check_ok(
        Command::new(CLI)
            .args(["overlay", "init", "--output"])
            .arg(&overlay_path)
            .args(["--elf"])
            .arg(&elf)
            .output()
            .expect("overlay init"),
    );
    check_ok(
        Command::new(CLI)
            .args([
                "workspace",
                "assumption",
                "add",
                "--overlay",
            ])
            .arg(&overlay_path)
            .args([
                "--id",
                "h1",
                "--statement",
                "rdi >= 0",
                "--entry",
                &format!("{entry_pc:#x}"),
                "--provenance",
                "observed_hypothesis",
                "--image-sha1",
                &elf_sha1,
                "--base",
                "0x0",
            ])
            .output()
            .expect("add observed hypothesis"),
    );
    let hyp_line = serde_json::json!({
        "format_version": 1,
        "id": "h1",
        "entry": format!("{entry_pc:#x}"),
        "kind": "reg-range",
        "claim": { "reg": "rdi", "min": 0, "max": "18446744073709551615" },
        "provenance": "observed-hypothesis"
    });
    fs::write(ws.join("hypotheses.jsonl"), format!("{hyp_line}\n")).expect("write hypotheses.jsonl");
    let chall = Command::new(CLI)
        .args(["challenge", "--elf"])
        .arg(&elf)
        .args([
            "--symbol",
            "deep_fn",
            "--overlay",
        ])
        .arg(&overlay_path)
        .args(["--id", "h1"])
        .output()
        .expect("challenge with overlay");
    let chall_out = String::from_utf8_lossy(&chall.stdout);
    let chall_err = String::from_utf8_lossy(&chall.stderr);
    assert!(
        chall_err.is_empty()
            && chall_out.contains("\"id\":\"h1\"")
            && chall_out.contains("\"kind\":\"overlay\""),
        "challenge --overlay unexpected output ({:?}): stdout={chall_out} stderr={chall_err}",
        chall.status.code(),
    );
    let status = check_ok(
        Command::new(CLI)
            .args(["workspace", "status", "--dir"])
            .arg(&ws)
            .output()
            .expect("ws status"),
    );
    assert!(
        status.contains("\"qidx_sha256\"") && status.contains("\"qidx_version\": 15"),
        "unexpected ws status: {status}"
    );
}
