#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![allow(clippy::unwrap_used, reason = "integration test assertions")]
//! Round 76 pre-alpha hardening regressions:
//! D1 (patch > st_size into NOP padding across inspect/eval/compare/check),
//! D3/D5/D6/D7/D19a (MCP schema slim <= 55 KB + runtime validation),
//! D4 (0777 staging cleanup), D8/D9 (compare hints), D10/D19e (eval ymm/eax/rflags),
//! D12 (query --index / --unmodeled), D16 (proof bogus / help help),
//! disasm --symbol & --include-l0 reg names, standalone compare --ram/--observe ram,
//! export-lean CLI + MCP parity.

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use serde_json::{Value, json};

#[path = "support/mcp_client.rs"]
mod mcp_client;
use mcp_client::McpClient;

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "r76-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&p).expect("create tempdir");
        Self(p)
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

fn compile_elf(dir: &Path, name: &str, asm_src: &str) -> PathBuf {
    let asm = dir.join(format!("{name}.s"));
    let obj = dir.join(format!("{name}.o"));
    let elf = dir.join(format!("{name}.elf"));
    fs::write(&asm, asm_src).expect("write asm");
    let st = Command::new("cc")
        .args(["-c", "-x", "assembler", asm.to_str().unwrap(), "-o", obj.to_str().unwrap()])
        .status()
        .expect("cc assemble");
    assert!(st.success(), "assemble {name} failed");
    let st = Command::new("cc")
        .args(["-nostdlib", "-no-pie", "-Wl,-e,main_entry", obj.to_str().unwrap(), "-o", elf.to_str().unwrap()])
        .status()
        .expect("cc link");
    assert!(st.success(), "link {name} failed");
    elf
}

fn run(args: &[&str]) -> Output {
    Command::new(CLI).args(args).output().expect("run custom-ir")
}

fn hex_enc(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn find_sym(elf_bytes: &[u8], name: &str) -> (u64, u64, usize) {
    let exe = ir_image::elf::Executable::load(elf_bytes, None).expect("load elf");
    let (&addr, &(_, size)) = exe
        .functions
        .iter()
        .find(|(_, (n, _))| n == name)
        .unwrap_or_else(|| panic!("missing symbol {name}"));
    let off = exe
        .file_offset_of(arch_common::coord::StaticVa(addr.pc))
        .expect("file offset")
        .get() as usize;
    (addr.pc, size, off)
}

#[test]
fn d1_patch_extending_into_nop_padding_works_across_all_commands() {
    let dir = TempDir::new("d1");
    // 7-byte function `add eax, edi; mov eax, edi; ...` followed by 9 NOP bytes before next_fn.
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl short_fn
.type short_fn, @function
short_fn:
    movl %edi, %eax
    addl $1, %eax
    ret
.size short_fn, .-short_fn
    nop
    nop
    nop
    nop
    nop
    nop
    nop
    nop
    nop
.globl next_fn
.type next_fn, @function
next_fn:
    movl $42, %eax
    ret
.size next_fn, .-next_fn
"#;
    let elf = compile_elf(dir.path(), "d1", src);
    let elf_bytes = fs::read(&elf).unwrap();
    let (addr, size, off) = find_sym(&elf_bytes, "short_fn");
    assert!(size <= 8, "expected short_fn <= 8B, got {size}");
    // Replace 9 bytes (extending into trailing NOP padding): `lea eax, [rdi + 2]; mov ecx, eax; mov eax, ecx; ret`
    let repl: [u8; 9] = [0x8d, 0x47, 0x02, 0x89, 0xc1, 0x89, 0xc8, 0xc3, 0x90];
    let orig = &elf_bytes[off..off + repl.len()];
    let patch_path = dir.path().join("ext.json");
    let elf_s = elf.to_str().unwrap();
    let patch_s = patch_path.to_str().unwrap();
    let p_init = run(&["patch", "init", "--file", patch_s, "--elf", elf_s]);
    assert!(p_init.status.success(), "patch init failed: {}", String::from_utf8_lossy(&p_init.stderr));
    let p_add = run(&[
        "patch", "add", "--file", patch_s, "--elf", elf_s,
        "--addr", &format!("{addr:#x}"),
        "--original", &hex_enc(orig),
        "--replacement", &hex_enc(&repl),
        "--label", "extend_into_nops",
    ]);
    assert!(p_add.status.success(), "patch add failed: {}", String::from_utf8_lossy(&p_add.stderr));

    let insp = run(&["inspect", "--elf", elf_s, "--patch", patch_s, "--symbol", "short_fn", "--root-only", "--format", "pseudo"]);
    assert!(insp.status.success(), "inspect failed: {}", String::from_utf8_lossy(&insp.stderr));

    let ev = run(&["eval", "--elf", elf_s, "--patch", patch_s, "--entry", "short_fn", "--reg", "rdi=5"]);
    assert!(ev.status.success(), "eval failed: {}", String::from_utf8_lossy(&ev.stderr));
    let ev_out = String::from_utf8_lossy(&ev.stdout);
    assert!(ev_out.contains("0x7") || ev_out.contains("= 7"), "expected 7 in eval output: {ev_out}");

    let cmp = run(&[
        "compare", "--base-vs-patch", "--elf", elf_s, "--patch", patch_s,
        "--symbol", "short_fn", "--check-callee-saved", "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(cmp.status.code(), Some(1), "expected Divergent (rc=1), got {:?}: {}", cmp.status.code(), String::from_utf8_lossy(&cmp.stdout));
    let cmp_doc: Value = serde_json::from_slice(&cmp.stdout).expect("cmp json");
    assert_eq!(cmp_doc["verdict"], "Divergent", "{cmp_doc}");

    let chk = run(&["check", "--elf", elf_s, "--patch", patch_s, "--symbol", "short_fn", "--reach", "return"]);
    assert_eq!(chk.status.code(), Some(0), "check failed: {}", String::from_utf8_lossy(&chk.stderr));
}

#[test]
fn d3_d4_d10_d12_d16_d19_and_disasm_symbol_regressions() {
    let dir = TempDir::new("misc");
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl add_ymm
.type add_ymm, @function
add_ymm:
    vmovdqu %ymm0, %ymm1
    vpaddd %ymm1, %ymm1, %ymm0
    ret
.size add_ymm, .-add_ymm
.globl has_cpuid
.type has_cpuid, @function
has_cpuid:
    push %rbx
    cpuid
    pop %rbx
    ret
.size has_cpuid, .-has_cpuid
"#;
    let elf = compile_elf(dir.path(), "misc", src);
    let elf_s = elf.to_str().unwrap();

    // D3: tools/list compact JSON <= 58 KB (55 KB pre-R85 + concolic_explore and 4 GBA session fields)
    let mut mcp = McpClient::start(&["--elf", elf_s, "--allow-live-runtime"]);
    let list = mcp.request("tools/list", json!({}));
    let compact = serde_json::to_string(&list["result"]).unwrap();
    assert!(
        compact.len() <= 58_000,
        "MCP tools/list exceeded 58 KB budget: {} bytes",
        compact.len()
    );
    let tools = list["result"]["tools"].as_array().unwrap();
    let ctrl = tools.iter().find(|t| t["name"] == "runtime_session_control").unwrap();
    assert!(ctrl["inputSchema"]["allOf"].as_array().unwrap().iter().any(|r| {
        r["if"]["properties"]["action"]["const"] == "install_watch"
            && r["then"]["not"]["required"] == json!(["mode"])
    }), "D5: install_watch must forbid mode in schema");
    let patch_in = tools.iter().find(|t| t["name"] == "patch_apply_inline").unwrap();
    assert!(patch_in["description"].as_str().unwrap().contains("disjoint"), "D6: {patch_in}");
    let diff_exec = tools.iter().find(|t| t["name"] == "runtime_diff_exec").unwrap();
    assert!(diff_exec["inputSchema"]["properties"]["mem_span"]["description"].is_string(), "D7");
    assert!(diff_exec["inputSchema"]["properties"]["mem_abs"]["description"].is_string(), "D7");

    // disasm_around_pc via MCP --symbol + --include-l0 architectural reg names
    let d_mcp = mcp.tool("disasm_around_pc", json!({"symbol": "add_ymm", "include_l0": true, "format": "json"}), false);
    let d_json: Value = serde_json::from_str(d_mcp["output"].as_str().unwrap()).unwrap();
    let l0_joined = d_json["instructions"][0]["l0_ops"].as_array().unwrap()
        .iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(l0_joined.contains("xmm0") || l0_joined.contains("ymm0h"), "expected arch reg names in L0: {l0_joined}");
    mcp.finish();

    // D19a: --max-output-bytes 0 rejected
    let bad_mcp = run(&["mcp", "--max-output-bytes", "0"]);
    assert!(!bad_mcp.status.success());
    assert!(String::from_utf8_lossy(&bad_mcp.stderr).contains("positive"));

    // D4: --index-out in 0777 non-sticky dir leaves no .ir.stage.* dir behind
    let open_dir = dir.path().join("open777");
    fs::create_dir(&open_dir).unwrap();
    fs::set_permissions(&open_dir, fs::Permissions::from_mode(0o777)).unwrap();
    let idx_path = open_dir.join("misc.index");
    let idx_s = idx_path.to_str().unwrap();
    let idx_out = run(&["inspect", "--elf", elf_s, "--index-all", "--index-out", idx_s]);
    assert!(idx_out.status.success(), "index failed: {}", String::from_utf8_lossy(&idx_out.stderr));
    let leaked: Vec<_> = fs::read_dir(&open_dir).unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.starts_with(".ir.stage."))
        .collect();
    assert!(leaked.is_empty(), "D4 leaked staging dirs in 0777: {leaked:?}");

    // D12: query --index PATH --unmodeled --format json
    let q_unm = run(&["query", "--index", idx_s, "--unmodeled", "--format", "json"]);
    assert!(q_unm.status.success(), "query --unmodeled failed: {}", String::from_utf8_lossy(&q_unm.stderr));
    let q_doc: Value = serde_json::from_slice(&q_unm.stdout).unwrap();
    assert!(q_doc["functions"].as_array().unwrap().iter().any(|f| f["name"] == "has_cpuid"), "{q_doc}");

    // D10 & D19e: eval --reg ymm0=..., eax hint, and order-independent rflags/zf conflict
    let ev_ymm = run(&["eval", "--elf", elf_s, "--entry", "add_ymm", "--reg", "ymm0=0x0000000000000001000000000000000200000000000000030000000000000004"]);
    assert!(ev_ymm.status.success(), "eval ymm0 failed: {}", String::from_utf8_lossy(&ev_ymm.stderr));
    let ev_eax = run(&["eval", "--elf", elf_s, "--entry", "main_entry", "--reg", "eax=1"]);
    assert!(!ev_eax.status.success());
    assert!(String::from_utf8_lossy(&ev_eax.stderr).contains("rax"), "{}", String::from_utf8_lossy(&ev_eax.stderr));
    let cf1 = run(&["eval", "--elf", elf_s, "--entry", "main_entry", "--reg", "rflags=0x202", "--reg", "zf=1"]);
    let cf2 = run(&["eval", "--elf", elf_s, "--entry", "main_entry", "--reg", "zf=1", "--reg", "rflags=0x202"]);
    assert!(!cf1.status.success() && !cf2.status.success());
    assert!(String::from_utf8_lossy(&cf1.stderr).contains("conflicts"), "{}", String::from_utf8_lossy(&cf1.stderr));
    assert!(String::from_utf8_lossy(&cf2.stderr).contains("conflicts"), "{}", String::from_utf8_lossy(&cf2.stderr));

    // D16: proof bogus validates subcommand before --input; help help exits 0
    let pb = run(&["proof", "bogus"]);
    assert_eq!(pb.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&pb.stderr).contains("unknown proof subcommand"));
    let hh = run(&["help", "help"]);
    assert_eq!(hh.status.code(), Some(0));

    // disasm --symbol CLI
    let ds = run(&["disasm", "--elf", elf_s, "--symbol", "add_ymm", "--include-l0"]);
    assert!(ds.status.success(), "disasm --symbol failed: {}", String::from_utf8_lossy(&ds.stderr));
}

#[test]
fn standalone_compare_ram_and_export_lean_cli_mcp_parity() {
    let dir = TempDir::new("ram_lean");
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl xor_add_scalar
.type xor_add_scalar, @function
xor_add_scalar:
    xor %ecx, %ecx
.Lloop:
    movl (%rsi, %rcx, 4), %eax
    xorl %edx, %eax
    addl %edx, %eax
    movl %eax, (%rdi, %rcx, 4)
    inc %rcx
    cmp $8, %rcx
    jne .Lloop
    ret
.size xor_add_scalar, .-xor_add_scalar

.globl xor_add_avx2
.type xor_add_avx2, @function
xor_add_avx2:
    vmovd %edx, %xmm0
    vpbroadcastd %xmm0, %ymm0
    vmovdqu (%rsi), %ymm1
    vpxor %ymm0, %ymm1, %ymm1
    vpaddd %ymm0, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size xor_add_avx2, .-xor_add_avx2

.globl xor_add_buggy
.type xor_add_buggy, @function
xor_add_buggy:
    vmovd %edx, %xmm0
    vpbroadcastd %xmm0, %ymm0
    vmovdqu (%rsi), %ymm1
    vpxor %ymm0, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size xor_add_buggy, .-xor_add_buggy
"#;
    let elf = compile_elf(dir.path(), "ram", src);
    let elf_s = elf.to_str().unwrap();

    // Standalone compare --ram/--init-reg --observe ram: scalar == AVX2 (EXIT 0)
    let ok_cmp = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "xor_add_scalar",
        "--right-elf", elf_s, "--right-symbol", "xor_add_avx2",
        "--init-reg", "rdi:0x100000", "--init-reg", "rsi:0x200000",
        "--ram", "0x100000:32", "--ram", "0x200000:32",
        "--observe", "ram", "--format", "json",
    ]);
    assert_eq!(ok_cmp.status.code(), Some(0), "expected Equivalent: stdout={} stderr={}",
        String::from_utf8_lossy(&ok_cmp.stdout), String::from_utf8_lossy(&ok_cmp.stderr));
    let doc: Value = serde_json::from_slice(&ok_cmp.stdout).unwrap();
    assert_eq!(doc["verdict"], "Equivalent");
    assert_eq!(doc["scope"], "machine_pinned_ram");
    assert_eq!(doc["trust"], "Conditional");

    // Buggy variant -> EXIT 1 with ReplayedCounterexample
    let bad_cmp = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "xor_add_scalar",
        "--right-elf", elf_s, "--right-symbol", "xor_add_buggy",
        "--init-reg", "rdi:0x100000", "--init-reg", "rsi:0x200000",
        "--ram", "0x100000:32", "--ram", "0x200000:32",
        "--observe", "ram", "--format", "json",
    ]);
    assert_eq!(bad_cmp.status.code(), Some(1), "expected Divergent: stdout={} stderr={}",
        String::from_utf8_lossy(&bad_cmp.stdout), String::from_utf8_lossy(&bad_cmp.stderr));
    let bad_doc: Value = serde_json::from_slice(&bad_cmp.stdout).unwrap();
    assert_eq!(bad_doc["failure_kind"], "ReplayedCounterexample");

    // Phase 76.4: export-lean CLI + MCP parity (dual + --with-semantics + --out)
    let out_lean = dir.path().join("pair.lean");
    let exp = run(&[
        "export-lean",
        "--elf", elf_s, "--symbol", "xor_add_scalar", "--name", "scalarFn",
        "--right-symbol", "xor_add_avx2", "--right-name", "avx2Fn",
        "--with-semantics", "--out", out_lean.to_str().unwrap(),
    ]);
    assert!(exp.status.success(), "export-lean failed: {}", String::from_utf8_lossy(&exp.stderr));
    let cli_lean = fs::read_to_string(&out_lean).unwrap();
    assert!(cli_lean.contains("def scalarFn : Function") && cli_lean.contains("def avx2Fn : Function"));
    assert!(cli_lean.contains("def runFunction"));

    let mut mcp = McpClient::start(&["--elf", elf_s]);
    let m_exp = mcp.tool(
        "export_lean",
        json!({
            "symbol": "xor_add_scalar",
            "name": "scalarFn",
            "right_symbol": "xor_add_avx2",
            "right_name": "avx2Fn",
            "with_semantics": true
        }),
        false,
    );
    assert_eq!(m_exp["output"].as_str().unwrap(), cli_lean, "export-lean CLI vs MCP parity mismatch");
    mcp.finish();

    // Optional live Lean kernel check if `lean` is installed on PATH.
    if Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let chk = Command::new("lean").arg(&out_lean).output().expect("run lean");
        assert!(chk.status.success(), "lean rejected exported file: {}", String::from_utf8_lossy(&chk.stderr));
    }
}

#[test]
fn standalone_compare_ram_errata_and_export_lean_safety() {
    let dir = TempDir::new("ram_errata");
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl one_byte_ok
.type one_byte_ok, @function
one_byte_ok:
    movl (%rsi), %eax
    movl %eax, (%rdi)
    xor %eax, %eax
    ret
.size one_byte_ok, .-one_byte_ok

.globl one_byte_bad
.type one_byte_bad, @function
one_byte_bad:
    movl (%rsi), %eax
    xorl $0x01000000, %eax
    movl %eax, (%rdi)
    xor %eax, %eax
    ret
.size one_byte_bad, .-one_byte_bad

.globl copy_fwd_scalar
.type copy_fwd_scalar, @function
copy_fwd_scalar:
    xor %ecx, %ecx
.Lcf:
    movzbl (%rsi, %rcx, 1), %eax
    movb %al, (%rdi, %rcx, 1)
    inc %rcx
    cmp $8, %rcx
    jne .Lcf
    xor %eax, %eax
    ret
.size copy_fwd_scalar, .-copy_fwd_scalar

.globl copy_qword
.type copy_qword, @function
copy_qword:
    movq (%rsi), %rax
    movq %rax, (%rdi)
    xor %eax, %eax
    ret
.size copy_qword, .-copy_qword
"#;
    let elf = compile_elf(dir.path(), "errata", src);
    let elf_s = elf.to_str().unwrap();

    // (b) Same return reg (rax=0) + 1 wrong output byte -> Divergent exit 1 with replay.
    let one_bad = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "one_byte_ok",
        "--right-elf", elf_s, "--right-symbol", "one_byte_bad",
        "--init-reg", "rdi:0x100000", "--init-reg", "rsi:0x200000",
        "--ram", "0x100000:4", "--ram", "0x200000:4",
        "--observe", "ram", "--format", "json",
    ]);
    assert_eq!(one_bad.status.code(), Some(1), "{}", String::from_utf8_lossy(&one_bad.stderr));
    let one_doc: Value = serde_json::from_slice(&one_bad.stdout).unwrap();
    assert_eq!(one_doc["failure_kind"], "ReplayedCounterexample", "{one_doc}");
    assert_eq!(one_doc["contract"]["observed_registers"], json!([]));

    // (c) Overlapping src/dst pointers inside one span must NOT be assumed disjoint.
    let ov = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "copy_fwd_scalar",
        "--right-elf", elf_s, "--right-symbol", "copy_qword",
        "--init-reg", "rsi:0x100000", "--init-reg", "rdi:0x100004",
        "--ram", "0x100000:12",
        "--observe", "ram", "--format", "json",
    ]);
    assert_eq!(ov.status.code(), Some(1), "overlapping pointers must diverge: stdout={} stderr={}",
        String::from_utf8_lossy(&ov.stdout), String::from_utf8_lossy(&ov.stderr));
    let ov_doc: Value = serde_json::from_slice(&ov.stdout).unwrap();
    assert_eq!(ov_doc["failure_kind"], "ReplayedCounterexample", "{ov_doc}");

    // (d) Empty, duplicate, overlapping, and conflicting premises rejected (never vacuously Equivalent).
    let (code_addr, _, _) = find_sym(&fs::read(&elf).unwrap(), "one_byte_ok");
    let code_span = format!("{code_addr:#x}:16");
    for (bad_args, expect_code, expect_msg) in [
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--ram", "0x100000:0"][..], 2, "must be in"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--init-reg", "rdi:1", "--init-reg", "rdi:2"][..], 2, "duplicate --init-reg"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--ram", "0x100000:16", "--ram", "0x100008:16"][..], 2, "overlaps another --ram"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--init-reg", "rdi:0x100000", "--observe", "ram"][..], 2, "requires at least one --ram"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--ram", "0x100000:4", "--canonical-inputs"][..], 2, "--canonical-inputs"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--init-reg", "rdi:0x100000", "--init-reg", "rsi:0x200000", "--ram", &code_span][..], 2, "overlaps left immutable span"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--ram", "0x100000:4", "--assume-default-mxcsr", "--init-reg", "mxcsr:0"][..], 2, "conflicts with --assume-default-mxcsr"),
        (&["compare", "--left-elf", elf_s, "--left-symbol", "one_byte_ok", "--right-elf", elf_s, "--right-symbol", "one_byte_ok", "--ram", "0x100000:4", "--assume-default-mxcsr"][..], 2, "requires an explicit --init-reg mxcsr"),
        (&["export-lean", "--elf", elf_s, "--symbol", "one_byte_ok", "--out", elf_s][..], 1, "refusing to overwrite"),
        (&["export-lean", "--elf", elf_s, "--symbol", "one_byte_ok", "--name", "dup", "--right-symbol", "one_byte_bad", "--right-name", "dup"][..], 1, "duplicate Lean definition name"),
    ] {
        let r = run(bad_args);
        let stderr = String::from_utf8_lossy(&r.stderr);
        assert_eq!(r.status.code(), Some(expect_code), "bad exit for {bad_args:?}: stdout={} stderr={stderr}",
            String::from_utf8_lossy(&r.stdout));
        assert!(stderr.contains(expect_msg), "expected {expect_msg:?} for {bad_args:?}, got stderr={stderr}");
    }
}

#[test]
fn qa_fixes_compare_ram_unsimplified_read_regs_and_0777_stage_cleanup() {
    use std::os::unix::fs::PermissionsExt;

    let dir = TempDir::new("qa_fixes");
    let src = r#"
.text
.globl vpxor_zero
.type vpxor_zero, @function
vpxor_zero:
    vpxor %ymm1, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size vpxor_zero, .-vpxor_zero

.globl scalar_zero
.type scalar_zero, @function
scalar_zero:
    xor %eax, %eax
    mov %rax, (%rdi)
    mov %rax, 8(%rdi)
    mov %rax, 16(%rdi)
    mov %rax, 24(%rdi)
    ret
.size scalar_zero, .-scalar_zero

.globl vpcmpeqd_ones
.type vpcmpeqd_ones, @function
vpcmpeqd_ones:
    vpcmpeqd %ymm1, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size vpcmpeqd_ones, .-vpcmpeqd_ones

.globl scalar_ones
.type scalar_ones, @function
scalar_ones:
    mov $-1, %rax
    mov %rax, (%rdi)
    mov %rax, 8(%rdi)
    mov %rax, 16(%rdi)
    mov %rax, 24(%rdi)
    ret
.size scalar_ones, .-scalar_ones

.globl store_ymm0
.type store_ymm0, @function
store_ymm0:
    vmovdqu %ymm0, (%rdi)
    ret
.size store_ymm0, .-store_ymm0

.globl xor_r10_zero
.type xor_r10_zero, @function
xor_r10_zero:
    xor %r10d, %r10d
    mov %r10, (%rdi)
    mov %r10, 8(%rdi)
    mov %r10, 16(%rdi)
    mov %r10, 24(%rdi)
    ret
.size xor_r10_zero, .-xor_r10_zero
"#;
    let elf = compile_elf(dir.path(), "simd_idioms", src);
    let elf_s = elf.to_str().unwrap();

    for (left, right) in [
        ("vpxor_zero", "scalar_zero"),
        ("vpcmpeqd_ones", "scalar_ones"),
        ("xor_r10_zero", "scalar_zero"),
    ] {
        let out = run(&[
            "compare",
            "--left-elf", elf_s, "--left-symbol", left,
            "--right-elf", elf_s, "--right-symbol", right,
            "--init-reg", "rdi:0x500000",
            "--init-reg", "mxcsr:0x1f80",
            "--ram", "0x500000:32",
            "--observe", "ram",
            "--assume-default-mxcsr",
            "--format", "json",
        ]);
        assert_eq!(out.status.code(), Some(0), "{left} vs {right}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(doc["verdict"], "Equivalent", "{left} vs {right}: {doc}");
    }

    // Unconstrained ymm0 must diverge from zeroed ymm1 with a replayed witness.
    let div = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "store_ymm0",
        "--right-elf", elf_s, "--right-symbol", "vpxor_zero",
        "--init-reg", "rdi:0x500000",
        "--init-reg", "mxcsr:0x1f80",
        "--ram", "0x500000:32",
        "--observe", "ram",
        "--assume-default-mxcsr",
        "--format", "json",
    ]);
    assert_eq!(div.status.code(), Some(1), "store_ymm0 vs vpxor_zero: stdout={} stderr={}",
        String::from_utf8_lossy(&div.stdout), String::from_utf8_lossy(&div.stderr));
    let div_doc: Value = serde_json::from_slice(&div.stdout).unwrap();
    assert_eq!(div_doc["failure_kind"], "ReplayedCounterexample", "{div_doc}");

    // Non-sticky 0777 dir must leave zero `.stage.*` dirs after patch init and IR export.
    let open_dir = dir.path().join("world_open");
    fs::create_dir(&open_dir).unwrap();
    fs::set_permissions(&open_dir, fs::Permissions::from_mode(0o777)).unwrap();
    let patch_path = open_dir.join("p.json");
    let p_init = run(&[
        "patch", "init",
        "--file", patch_path.to_str().unwrap(),
        "--elf", elf_s,
    ]);
    assert_eq!(p_init.status.code(), Some(0), "patch init: stderr={}", String::from_utf8_lossy(&p_init.stderr));
    let ir_path = open_dir.join("scalar_zero.ir");
    let exp = run(&[
        "elf", elf_s,
        "--symbol", "scalar_zero",
        "--export-ir", ir_path.to_str().unwrap(),
    ]);
    assert_eq!(exp.status.code(), Some(0), "export-ir: stderr={}", String::from_utf8_lossy(&exp.stderr));
    let leftovers: Vec<String> = fs::read_dir(&open_dir)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.contains(".stage."))
        .collect();
    assert!(leftovers.is_empty(), "leftover stage dirs in non-sticky 0777 dir: {leftovers:?}");
}
