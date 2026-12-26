#![allow(clippy::unwrap_used)]

use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

use serde_json::{Value, json};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let dir = std::env::temp_dir().join(format!(
            "custom_ir_r79_{tag}_{}_{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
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

fn compile_elf(dir: &Path, name: &str, asm_src: &str) -> PathBuf {
    let s = dir.join(format!("{name}.s"));
    let elf = dir.join(format!("{name}.elf"));
    fs::write(&s, asm_src).expect("write asm");
    let st = Command::new("cc")
        .args(["-nostdlib", "-no-pie", "-e", "target_fn"])
        .arg(&s)
        .arg("-o")
        .arg(&elf)
        .status()
        .expect("cc");
    assert!(st.success(), "cc failed for {name}");
    elf
}

fn run(args: &[&str]) -> Output {
    Command::new(CLI).args(args).output().expect("run custom-ir")
}

#[test]
fn managed_index_stage_does_not_overwrite_final_outputs_on_publish_or_failure() {
    let dir = TempDir::new("managed_stage");
    let src = r#"
.text
.globl target_fn
.type target_fn, @function
target_fn:
    xorl %eax, %eax
    ret
.size target_fn, .-target_fn
"#;
    let elf = compile_elf(dir.path(), "tiny", src);
    let managed = dir.path().join("ws");
    fs::create_dir(&managed).unwrap();
    let idx = managed.join("image.index.gz");
    let prof = managed.join("profile.json");
    let sentinel_idx = b"ORIGINAL_INDEX_BYTES";
    let sentinel_prof = b"ORIGINAL_PROFILE_BYTES";
    fs::write(&idx, sentinel_idx).unwrap();
    fs::write(&prof, sentinel_prof).unwrap();
    // Put a directory at workspace.build.json so `stage_and_publish_archive` fails after staging succeeds.
    fs::create_dir(managed.join("workspace.build.json")).unwrap();

    let fail = run(&[
        "elf",
        elf.to_str().unwrap(),
        "--index-all",
        "--index-out",
        idx.to_str().unwrap(),
        "--profile-out",
        prof.to_str().unwrap(),
    ]);
    assert!(!fail.status.success(), "directory at workspace.build.json must fail managed publish");
    assert_eq!(fs::read(&idx).unwrap(), sentinel_idx, "managed failure overwrote preexisting index");
    assert_eq!(fs::read(&prof).unwrap(), sentinel_prof, "managed failure overwrote preexisting profile");
    let leftovers: Vec<_> = fs::read_dir(&managed)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.starts_with(".stage-"))
        .collect();
    assert!(leftovers.is_empty(), "leftover stage files after failure: {leftovers:?}");

    // Reserved workspace file (including case-distinct spelling) as --profile-out must be rejected.
    for reserved_name in ["workspace.build.json", "WORKSPACE.BUILD.JSON"] {
        let res_prof = managed.join(reserved_name);
        let bad_prof = run(&[
            "elf",
            elf.to_str().unwrap(),
            "--index-all",
            "--index-out",
            idx.to_str().unwrap(),
            "--profile-out",
            res_prof.to_str().unwrap(),
        ]);
        assert!(!bad_prof.status.success(), "reserved {reserved_name} as --profile-out must fail");
        assert!(
            String::from_utf8_lossy(&bad_prof.stderr).contains("reserved"),
            "expected reserved error for {reserved_name}, got: {}",
            String::from_utf8_lossy(&bad_prof.stderr)
        );
    }

    // Replace with valid accepted_premises.json marker; managed publish must now succeed.
    fs::remove_dir(managed.join("workspace.build.json")).unwrap();
    fs::write(
        managed.join("accepted_premises.json"),
        b"{\"format_version\":1,\"premises\":[]}\n",
    )
    .unwrap();
    let ok = run(&[
        "elf",
        elf.to_str().unwrap(),
        "--index-all",
        "--index-out",
        idx.to_str().unwrap(),
        "--profile-out",
        prof.to_str().unwrap(),
    ]);
    assert!(
        ok.status.success(),
        "managed publish failed: stdout={} stderr={}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );
    assert_ne!(fs::read(&idx).unwrap(), sentinel_idx, "index was not updated");
    assert_ne!(fs::read(&prof).unwrap(), sentinel_prof, "profile was not updated");
    assert!(
        String::from_utf8_lossy(&ok.stdout).contains(&idx.display().to_string()),
        "publish stdout should name final index path, got: {}",
        String::from_utf8_lossy(&ok.stdout)
    );
    let leftovers_ok: Vec<_> = fs::read_dir(&managed)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.starts_with(".stage-"))
        .collect();
    assert!(leftovers_ok.is_empty(), "leftover stage files after success: {leftovers_ok:?}");

    // --profile-out must reject absent PROJECT/facts and paths inside declared receipt_package.
    let proj = dir.path().join("proj");
    let receipts_dir = proj.join("receipts");
    fs::create_dir_all(&receipts_dir).unwrap();
    let sha_out = Command::new("sha1sum").arg(&elf).output().unwrap();
    assert!(sha_out.status.success());
    let elf_sha1 = String::from_utf8_lossy(&sha_out.stdout)
        .split_whitespace()
        .next()
        .unwrap()
        .to_owned();
    let manifest = json!({
        "version": 1,
        "sha1": elf_sha1,
        "isa": "x86",
        "abi": "sysv",
        "load_base": 0,
        "receipt_package": {"format": "custom-ir-receipts-v5", "path": "receipts"},
    });
    fs::write(proj.join("manifest.json"), serde_json::to_vec(&manifest).unwrap()).unwrap();
    for bad_target in [proj.join("facts"), proj.join("FACTS"), receipts_dir.join("profile.json")] {
        let res = run(&[
            "elf",
            elf.to_str().unwrap(),
            "--project",
            proj.to_str().unwrap(),
            "--index-all",
            "--index-out",
            idx.to_str().unwrap(),
            "--profile-out",
            bad_target.to_str().unwrap(),
        ]);
        assert!(!res.status.success(), "--profile-out must reject {}", bad_target.display());
        assert!(!bad_target.exists(), "--profile-out created {}", bad_target.display());
        assert!(
            String::from_utf8_lossy(&res.stderr).contains("project input metadata"),
            "expected project metadata rejection for {}, got: {}",
            bad_target.display(),
            String::from_utf8_lossy(&res.stderr)
        );
    }

    // Case-distinct absent index and profile paths must also be rejected up front.
    let ci_res = run(&[
        "elf",
        elf.to_str().unwrap(),
        "--index-all",
        "--index-out",
        managed.join("new.index").to_str().unwrap(),
        "--profile-out",
        managed.join("NEW.INDEX").to_str().unwrap(),
    ]);
    assert!(!ci_res.status.success(), "case-colliding index/profile paths must fail");
    assert!(
        String::from_utf8_lossy(&ci_res.stderr).contains("different output paths"),
        "expected distinct-path rejection, got: {}",
        String::from_utf8_lossy(&ci_res.stderr)
    );
}

#[test]
fn d14_rejects_unmapped_nonzero_implicit_elf_entry_without_breaking_explicit_or_index() {
    let dir = TempDir::new("d14");
    let src = r#"
.text
.globl target_fn
.type target_fn, @function
target_fn:
    xorl %eax, %eax
    ret
.size target_fn, .-target_fn
"#;
    let elf = compile_elf(dir.path(), "good", src);
    let bad_elf = dir.path().join("bad_entry.elf");
    let mut bytes = fs::read(&elf).unwrap();
    bytes[24..32].copy_from_slice(&0xdead_beef_u64.to_le_bytes());
    fs::write(&bad_elf, bytes).unwrap();
    let bad_s = bad_elf.to_str().unwrap();

    let implicit = run(&["elf", bad_s, "--format", "brief"]);
    assert!(!implicit.status.success(), "unmapped nonzero implicit e_entry must fail");
    let stderr = String::from_utf8_lossy(&implicit.stderr);
    assert!(stderr.contains("0xdeadbeef"), "expected e_entry in error: {stderr}");
    assert!(
        stderr.contains("--symbol") && stderr.contains("--entry") && stderr.contains("--index-all"),
        "expected actionable flags in error: {stderr}"
    );

    let by_sym = run(&["elf", bad_s, "--symbol", "target_fn", "--format", "brief"]);
    assert!(by_sym.status.success(), "explicit --symbol failed: {}", String::from_utf8_lossy(&by_sym.stderr));

    let idx = dir.path().join("bad.index.gz");
    let indexed = run(&["elf", bad_s, "--index-all", "--index-out", idx.to_str().unwrap()]);
    assert!(indexed.status.success(), "--index-all failed: {}", String::from_utf8_lossy(&indexed.stderr));
}

#[test]
fn mcp_schema_matches_handlers_for_compare_proof_and_provenance() {
    let dir = TempDir::new("mcp_schema");
    let src = r#"
.text
.globl target_fn
.type target_fn, @function
target_fn:
    ret
.size target_fn, .-target_fn
"#;
    let elf = compile_elf(dir.path(), "tiny", src);
    let ov = dir.path().join("ov.json");
    let init = run(&["overlay", "init", "--elf", elf.to_str().unwrap(), "--output", ov.to_str().unwrap()]);
    assert!(init.status.success(), "overlay init failed: {}", String::from_utf8_lossy(&init.stderr));
    let payload = [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "protocolVersion": "2025-11-25",
            "capabilities": {},
            "clientInfo": {"name": "r79", "version": "1"}
        }}),
        json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}}),
    ]
    .iter()
    .map(|v| format!("{v}\n"))
    .collect::<String>();

    let list_tools = |args: &[&str]| -> Value {
        let mut child = Command::new(CLI)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn mcp");
        child.stdin.take().unwrap().write_all(payload.as_bytes()).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "mcp failed: {}", String::from_utf8_lossy(&output.stderr));
        let lines: Vec<&str> = std::str::from_utf8(&output.stdout).unwrap().lines().collect();
        assert_eq!(lines.len(), 2);
        serde_json::from_str(lines[1]).unwrap()
    };

    // 55 KB pre-R85 + concolic_explore and 4 GBA session fields (56.8 KB actual).
    let elf_live = list_tools(&["mcp", "--elf", elf.to_str().unwrap(), "--allow-live-runtime"]);
    let result_bytes = serde_json::to_vec(&elf_live["result"]).unwrap().len();
    assert!(result_bytes <= 58_000, "elf+live tools/list exceeded 58000B: {result_bytes}");

    let writable = list_tools(&[
        "mcp", "--elf", elf.to_str().unwrap(), "--overlay", ov.to_str().unwrap(),
        "--writable-overlay", "--allow-live-runtime",
    ]);
    let tools = writable["result"]["tools"].as_array().unwrap();
    let find = |name: &str| tools.iter().find(|t| t["name"] == name).unwrap_or_else(|| panic!("missing tool {name}"));

    let cmp_props = find("compare_functions")["inputSchema"]["properties"].as_object().unwrap();
    for removed in ["axioms", "left_axioms", "right_axioms"] {
        assert!(!cmp_props.contains_key(removed), "compare_functions still advertises {removed}");
    }
    let proof_props = find("proof_compare")["inputSchema"]["properties"]["options"]["properties"].as_object().unwrap();
    for removed in ["ram", "init_reg"] {
        assert!(!proof_props.contains_key(removed), "proof_compare options still advertises {removed}");
    }
    let prov_enum = find("assumption_add")["inputSchema"]["properties"]["provenance"]["enum"].as_array().unwrap();
    assert!(prov_enum.iter().any(|v| v == "observed-hypothesis"), "missing observed-hypothesis: {prov_enum:?}");
    assert!(!prov_enum.iter().any(|v| v == "observed_hypothesis"), "stale observed_hypothesis: {prov_enum:?}");

    // Handlers must also reject the removed CLI-only fields with -32602.
    let call_reqs = [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "r79", "version": "1"}
        }}),
        json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {
            "name": "compare_functions",
            "arguments": {"left_ir": "fn @a() -> () { entry: ret }", "right_ir": "fn @b() -> () { entry: ret }", "axioms": "x.json"}
        }}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {
            "name": "proof_compare",
            "arguments": {"left": {"symbol": "target_fn"}, "right": {"symbol": "target_fn"}, "options": {"ram": ["0x100000:4"]}}
        }}),
        json!({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {
            "name": "proof_compare",
            "arguments": {"left": {"symbol": "target_fn"}, "right": {"symbol": "target_fn"}, "options": {"init_reg": ["rdi:0x100000"]}}
        }}),
    ]
    .iter()
    .map(|v| format!("{v}\n"))
    .collect::<String>();
    let mut call_child = Command::new(CLI)
        .args(["mcp", "--elf", elf.to_str().unwrap(), "--allow-live-runtime"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn mcp calls");
    call_child.stdin.take().unwrap().write_all(call_reqs.as_bytes()).unwrap();
    let call_out = call_child.wait_with_output().unwrap();
    assert!(call_out.status.success());
    let call_lines: Vec<Value> = std::str::from_utf8(&call_out.stdout)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(call_lines.len(), 4);
    for resp in &call_lines[1..] {
        assert_eq!(resp["error"]["code"], -32602, "expected -32602, got {resp}");
    }
}

#[test]
fn cli_rejects_flag_as_value_unprefixed_compare_and_trace_import_alias() {
    let dir = TempDir::new("cli_edges");
    let src = r#"
.text
.globl target_fn
.type target_fn, @function
target_fn:
    ret
.size target_fn, .-target_fn
"#;
    let elf = compile_elf(dir.path(), "tiny", src);
    let elf_s = elf.to_str().unwrap();

    // 1. export-lean must not consume `--with-semantics` as the missing `--out` path.
    let exp = Command::new(CLI)
        .current_dir(dir.path())
        .args(["export-lean", "--elf", elf_s, "--symbol", "target_fn", "--out", "--with-semantics"])
        .output()
        .unwrap();
    assert!(!exp.status.success(), "export-lean must reject flag as --out value");
    assert!(!dir.path().join("--with-semantics").exists(), "export-lean created file named --with-semantics");

    // 2. compare must reject unused unprefixed selectors in two-sided mode.
    let cmp = run(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "target_fn",
        "--right-elf", elf_s, "--right-symbol", "target_fn",
        "--symbol", "unused_target",
    ]);
    assert!(!cmp.status.success(), "two-sided compare must reject unprefixed --symbol");
    assert!(
        String::from_utf8_lossy(&cmp.stderr).contains("unprefixed"),
        "expected unprefixed error, got: {}",
        String::from_utf8_lossy(&cmp.stderr)
    );

    // 3. trace import must refuse --output aliasing --input or --elf (directly or via symlink).
    let raw = dir.path().join("raw.jsonl");
    let sentinel = b"{\"site\":\"0x401000\",\"target\":\"0x401000\",\"count\":1}\n";
    fs::write(&raw, sentinel).unwrap();
    let sym = dir.path().join("alias.json");
    std::os::unix::fs::symlink(&raw, &sym).unwrap();
    for out_path in [&raw, &sym, &elf] {
        let imp = run(&[
            "trace", "import",
            "--elf", elf_s,
            "--input", raw.to_str().unwrap(),
            "--output", out_path.to_str().unwrap(),
        ]);
        assert!(!imp.status.success(), "trace import must reject aliasing output {}", out_path.display());
        assert!(
            String::from_utf8_lossy(&imp.stderr).contains("alias"),
            "expected alias error for {}, got: {}",
            out_path.display(),
            String::from_utf8_lossy(&imp.stderr)
        );
    }
    assert_eq!(fs::read(&raw).unwrap(), sentinel, "input trace was modified");
}
