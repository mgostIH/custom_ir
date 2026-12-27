//! Portable CLI/MCP tests and external-ELF stress tests for `custom-ir concolic`.
//!
//! External benchmark tests read `CUSTOM_IR_BENCHMARKS_DIR`. When
//! `CUSTOM_IR_REQUIRE_LIVE=1` is set and the directory is missing, they fail
//! loudly; otherwise they skip cleanly.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::{Value, json};

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
}

fn run_json(args: &[&str]) -> Value {
    let output = bin().args(args).output().expect("spawn custom-ir");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "custom-ir {args:?} failed ({:?})\nstdout: {stdout}\nstderr: {stderr}",
        output.status
    );
    serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON from {args:?}: {e}\nstdout: {stdout}"))
}

fn benchmarks_dir() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var("CUSTOM_IR_BENCHMARKS_DIR")
        && !dir.is_empty()
    {
        let path = PathBuf::from(dir);
        if path.is_dir() {
            return Some(path);
        }
        panic!(
            "CUSTOM_IR_BENCHMARKS_DIR={} does not exist or is not a directory",
            path.display()
        );
    }
    if std::env::var("CUSTOM_IR_REQUIRE_LIVE").as_deref() == Ok("1") {
        panic!("CUSTOM_IR_REQUIRE_LIVE=1 requires CUSTOM_IR_BENCHMARKS_DIR to be set");
    }
    eprintln!("skipping concolic_benchmarks: CUSTOM_IR_BENCHMARKS_DIR unset");
    None
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        #[cfg(unix)]
        use std::os::unix::fs::{DirBuilderExt, MetadataExt};

        let dir = std::env::temp_dir().join(format!(
            "custom_ir_concolic_{tag}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        let builder = &mut std::fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        builder.create(&dir).expect("create concolic test directory");
        let guard = Self(dir);
        #[cfg(unix)]
        assert_eq!(guard.0.metadata().expect("scratch directory metadata").mode() & 0o777, 0o700);
        guard
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn eval_reg_args(report: &Value) -> Vec<String> {
    let mut args = Vec::new();
    if let Some(regs) = report["winner"]["inputs"]["registers"].as_object() {
        for (name, val) in regs {
            let val = val.as_str().expect("reg value string");
            args.push("--reg".to_owned());
            args.push(format!("{name}={val}"));
        }
    }
    if let Some(mem) = report["winner"]["inputs"]["memory"].as_object() {
        let mut entries: Vec<(u64, u8)> = mem
            .iter()
            .map(|(addr, hex)| {
                let a = u64::from_str_radix(addr.trim_start_matches("0x"), 16).expect("addr");
                let b = u8::from_str_radix(hex.as_str().expect("byte"), 16).expect("hex");
                (a, b)
            })
            .collect();
        entries.sort_unstable_by_key(|&(a, _)| a);
        if !entries.is_empty() {
            let start = entries[0].0;
            let mut hex = String::with_capacity(entries.len() * 2);
            for (i, &(a, b)) in entries.iter().enumerate() {
                assert_eq!(a, start + i as u64, "expected contiguous witness RAM");
                hex.push_str(&format!("{b:02x}"));
            }
            args.push("--mem".to_owned());
            args.push(format!("{start:#x}={hex}"));
        }
    }
    args
}

fn replay_eval(elf: &Path, symbol: &str, extra_regs: &[&str], report: &Value) -> Value {
    let elf_s = elf.to_str().expect("utf8 path");
    let mut args = vec![
        "eval".to_owned(),
        "--elf".to_owned(),
        elf_s.to_owned(),
        "--symbol".to_owned(),
        symbol.to_owned(),
        "--format".to_owned(),
        "json".to_owned(),
    ];
    for &reg in extra_regs {
        args.push("--reg".to_owned());
        args.push(reg.to_owned());
    }
    args.extend(eval_reg_args(report));
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    run_json(&refs)
}

fn print_row(label: &str, report: &Value) {
    let s = &report["solver"];
    eprintln!(
        "[{label}] verdict={} runs={} fail={} br={}/{} ind={} traps={} ticks={} gates={} elapsed={:.2}ms",
        report["verdict"].as_str().unwrap_or("?"),
        report["runs"],
        report["failures_count"],
        report["branches_covered"],
        report["root_branch_outcomes"],
        report["indirect_targets"].as_array().map_or(0, Vec::len),
        report["traps"].as_array().map_or(0, Vec::len),
        s["ticks"],
        s["gates"],
        report["elapsed_ms"].as_f64().unwrap_or(0.0),
    );
}

#[test]
fn portable_cli_standalone_ir_and_budget_clipping() {
    let tmp = TempDirGuard::new("standalone");
    let ir_path = tmp.join("standalone.ir");
    std::fs::write(
        &ir_path,
        "fn @find_trap(%x: bv32) -> bv32 {
        entry:
            %ok: bv1 = eq %x, 0xdeadbeef:bv32
            br_if %ok, bad, good
        bad:
            trap[5]
            trap_exit[5]
        good:
            ret 0:bv32
    }\n",
    )
    .expect("write ir");
    let ir_s = ir_path.to_str().expect("utf8 path");
    let report = run_json(&[
        "concolic", "--ir", ir_s, "--sink", "trap", "--format", "json",
    ]);
    assert_eq!(report["verdict"], "reached", "{report}");
    assert_eq!(report["winner"]["inputs"]["params"][0], "0xdeadbeef");

    let mul_path = tmp.join("standalone_mul.ir");
    std::fs::write(
        &mul_path,
        "fn @mul_clip(%x: bv32, %y: bv32) -> bv32 {
        entry:
            %p: bv32 = mul %x, %y
            %ok: bv1 = eq %p, 0x17f1a123:bv32
            br_if %ok, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
    }\n",
    )
    .expect("write mul ir");
    let mul_s = mul_path.to_str().expect("utf8 path");
    let clipped = run_json(&[
        "concolic",
        "--ir",
        mul_s,
        "--reach",
        "bb1",
        "--max-ticks",
        "2",
        "--max-gates",
        "16",
        "--format",
        "json",
    ]);
    assert_eq!(clipped["verdict"], "unknown", "{clipped}");
    assert!(clipped["solver"]["clipped_queries"].as_u64().unwrap_or(0) > 0, "{clipped}");

    // Parameter seeding via --reg p0=... works on standalone IR.
    let seeded = run_json(&[
        "concolic",
        "--ir",
        ir_s,
        "--reg",
        "p0=0xdeadbeef",
        "--sink",
        "trap",
        "--format",
        "json",
    ]);
    assert_eq!(seeded["verdict"], "reached", "{seeded}");
    assert_eq!(seeded["runs"], 1, "{seeded}");

    // Bounds & overflow hardening regressions (must fail with exact diagnostics, no panic or OOM).
    for (label, extra, expected) in [
        ("sym_ram len 0", vec!["--sym-ram", "0x1000:0"], "must be 1..="),
        ("sym_ram oversized", vec!["--sym-ram", "0x1000:5000"], "must be 1..="),
        ("sym_ram u64::MAX len 1", vec!["--sym-ram", "0xffffffffffffffff:1"], "overflows address space"),
        ("sym_ram u64::MAX len 2", vec!["--sym-ram", "0xffffffffffffffff:2"], "overflows address space"),
        ("mem u64::MAX len 2", vec!["--mem", "0xffffffffffffffff=aabb"], "overflows address space"),
        ("p+0 rejected", vec!["--reg", "p+0=1"], "invalid standalone register ID"),
        ("overlapping --mem rejected", vec!["--mem", "0x100=0102", "--mem", "0x101=03"], "overlapping --mem regions"),
        ("overlapping --sym-ram rejected", vec!["--sym-ram", "0x100:2", "--sym-ram", "0x101:2"], "overlapping --sym-ram regions"),
        ("overlapping --mem inside --sym-ram rejected", vec!["--sym-ram", "0x100:2", "--mem", "0x100=0102", "--mem", "0x101=03"], "overlapping --mem regions"),
    ] {
        let mut args = vec!["concolic", "--ir", ir_s];
        args.extend(extra);
        let out = bin().args(&args).output().expect("spawn custom-ir");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "{label} unexpectedly succeeded: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            stderr.contains(expected),
            "{label} stderr missing {expected:?}: {stderr}"
        );
    }

    // Fixed --mem bytes outside --sym-ram must NOT be mutated by the solver to reach a branch.
    let fixed_mem_path = tmp.join("fixed_mem.ir");
    std::fs::write(
        &fixed_mem_path,
        "fn @fixed_mem() -> bv8 {
        entry:
            %b: bv8 = read_mem[bv8, le, align=1] 0x100:bv64
            %ok: bv1 = eq %b, 1:bv8
            br_if %ok, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }\n",
    )
    .expect("write fixed_mem ir");
    let fixed_mem_s = fixed_mem_path.to_str().expect("utf8 path");
    let fixed_rep = run_json(&[
        "concolic",
        "--ir",
        fixed_mem_s,
        "--mem",
        "0x100=00",
        "--reach",
        "bb1",
        "--format",
        "json",
    ]);
    assert_eq!(fixed_rep["verdict"], "not_reached", "{fixed_rep}");
    assert_eq!(fixed_rep["runs"], 1, "{fixed_rep}");

    // Adjacent --sym-ram (0x100:1) and fixed --mem (0x101=ab) allow bv16 loads without mutating 0x101.
    let adj_mem_path = tmp.join("adj_mem.ir");
    std::fs::write(
        &adj_mem_path,
        "fn @adj_mem() -> bv16 {
        entry:
            %w: bv16 = read_mem[bv16, le, align=1] 0x100:bv64
            %ok: bv1 = eq %w, 0xab42:bv16
            br_if %ok, hit, miss
        hit:
            ret %w
        miss:
            ret 0:bv16
    }\n",
    )
    .expect("write adj_mem ir");
    let adj_mem_s = adj_mem_path.to_str().expect("utf8 path");
    let adj_rep = run_json(&[
        "concolic",
        "--ir",
        adj_mem_s,
        "--sym-ram",
        "0x100:1",
        "--mem",
        "0x101=ab",
        "--reach",
        "bb1",
        "--format",
        "json",
    ]);
    assert_eq!(adj_rep["verdict"], "reached", "{adj_rep}");
    assert_eq!(adj_rep["winner"]["inputs"]["memory"]["0x100"], "42", "{adj_rep}");
    assert!(
        adj_rep["winner"]["inputs"]["memory"]["0x101"].is_null(),
        "fixed byte 0x101 must not enter symbolic witness memory: {adj_rep}"
    );

    // Standalone architectural registers (--sym-reg / --reg) preserve declared width (bv32).
    let reg_path = tmp.join("standalone_reg.ir");
    std::fs::write(
        &reg_path,
        "fn @reg_target() -> bv32 {
        entry:
            %x: bv32 = read_reg[2, bv32]
            %k: bv32 = read_reg[3, bv32]
            %sum: bv32 = add %x, %k
            %ok: bv1 = eq %sum, 0x1005:bv32
            br_if %ok, hit, miss
        hit:
            ret %sum
        miss:
            ret 0:bv32
    }\n",
    )
    .expect("write reg ir");
    let reg_s = reg_path.to_str().expect("utf8 path");
    let reg_rep = run_json(&[
        "concolic",
        "--ir",
        reg_s,
        "--sym-reg",
        "r2",
        "--reg",
        "r3=5",
        "--reach",
        "bb1",
        "--format",
        "json",
    ]);
    assert_eq!(reg_rep["verdict"], "reached", "{reg_rep}");
    assert_eq!(reg_rep["winner"]["inputs"]["registers"]["r2"], "0x1000", "{reg_rep}");

    // Shared-join coverage pruning must report `unknown` with `coverage_pruned` instead of false `not_reached`.
    let prune_path = tmp.join("prune_join.ir");
    std::fs::write(
        &prune_path,
        "fn @join_prune(%a: bv1, %b: bv1) -> bv8 {
        entry:
            br_if %a, left, right
        left:
            jump join
        right:
            jump join
        join:
            br_if %b, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }\n",
    )
    .expect("write prune ir");
    let prune_s = prune_path.to_str().expect("utf8 path");
    let prune_rep = run_json(&[
        "concolic",
        "--ir",
        prune_s,
        "--sink",
        "trap",
        "--format",
        "json",
    ]);
    assert_eq!(prune_rep["verdict"], "unknown", "{prune_rep}");
    assert!(
        prune_rep["incomplete_reasons"]
            .as_array()
            .expect("incomplete_reasons")
            .iter()
            .any(|v| v == "coverage_pruned"),
        "{prune_rep}"
    );
}

#[test]
fn portable_mcp_hides_concolic_explore_and_cli_covers_ir_validation() {
    let mut child = bin()
        .args(["mcp"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn mcp");
    {
        let stdin = child.stdin.as_mut().expect("stdin");
        writeln!(stdin, "{}", json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})).expect("write req");
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{
                "name":"concolic_explore",
                "arguments":{
                    "ir":"fn @t(%x: bv16) -> bv16 { entry:\n %m: bv1 = eq %x, 0x4242:bv16\n br_if %m, bad, ok\n bad:\n trap[7]\n trap_exit[7]\n ok:\n ret 0:bv16\n }",
                    "sink":"trap",
                    "format":"json"
                }
            }})
        )
        .expect("write req");
    }
    let output = child.wait_with_output().expect("wait mcp");
    assert!(output.status.success(), "mcp failed: {:?}", output.status);
    let lines: Vec<Value> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("rpc json"))
        .collect();
    assert_eq!(lines.len(), 2);
    let tools = lines[0]["result"]["tools"].as_array().expect("tools list");
    assert!(!tools.iter().any(|t| t["name"] == "concolic_explore"), "{tools:?}");
    assert_eq!(lines[1]["error"]["code"], -32602, "{}", lines[1]);
    assert_eq!(lines[1]["error"]["message"], "unknown tool", "{}", lines[1]);

    // Cover standalone IR reach (0x4242), >64 regs rejection, and reach+sink rejection via CLI concolic --ir.
    let tmp = TempDirGuard::new("ir_validation");
    let trap_ir = tmp.join("trap.ir");
    std::fs::write(
        &trap_ir,
        "fn @t(%x: bv16) -> bv16 { entry:\n %m: bv1 = eq %x, 0x4242:bv16\n br_if %m, bad, ok\n bad:\n trap[7]\n trap_exit[7]\n ok:\n ret 0:bv16\n }\n",
    )
    .expect("write trap ir");
    let trap_ir_s = trap_ir.to_str().expect("utf8 path");
    let payload = run_json(&["concolic", "--ir", trap_ir_s, "--sink", "trap", "--format", "json"]);
    assert_eq!(payload["verdict"], "reached", "{payload}");
    assert_eq!(payload["winner"]["inputs"]["params"][0], "0x4242", "{payload}");

    let trivial_ir = tmp.join("trivial.ir");
    std::fs::write(&trivial_ir, "fn @t() -> () { entry:\n ret\n }\n").expect("write trivial ir");
    let trivial_ir_s = trivial_ir.to_str().expect("utf8 path");

    let mut reg_args = vec!["concolic".to_owned(), "--ir".to_owned(), trivial_ir_s.to_owned()];
    for i in 0..65 {
        reg_args.push("--reg".to_owned());
        reg_args.push(format!("r{i}=0"));
    }
    let too_many = bin().args(&reg_args).output().expect("spawn concolic >64 regs");
    assert!(!too_many.status.success(), "expected >64 regs rejected");
    let too_many_err = String::from_utf8_lossy(&too_many.stderr);
    assert!(too_many_err.contains("at most 64 register bindings"), "{too_many_err}");

    let conflict = bin()
        .args(["concolic", "--ir", trivial_ir_s, "--reach", "bb0", "--sink", "trap"])
        .output()
        .expect("spawn concolic reach+sink");
    assert!(!conflict.status.success(), "expected reach+sink rejected");
    let conflict_err = String::from_utf8_lossy(&conflict.stderr);
    assert!(conflict_err.contains("not both"), "{conflict_err}");
}

#[test]
fn live_concolic_easy_benchmarks_and_seed_roundtrip() {
    let Some(base) = benchmarks_dir() else { return };
    let elf = base.join("concolic/bin/concolic_easy.elf");
    let elf_s = elf.to_str().expect("utf8 path");

    // magic_and_bounds: reach 0x4011ec (returns 0x100 + idx) and emit-seed round-trip on retained L1 PC 0x4011e3.
    let magic_reach = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
        "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
        "--reach", "0x4011ec", "--format", "json",
    ]);
    print_row("easy::magic_and_bounds reach", &magic_reach);
    assert_eq!(magic_reach["verdict"], "reached", "{magic_reach}");
    assert_eq!(magic_reach["failures_count"], 0, "{magic_reach}");
    let eval_magic = replay_eval(&elf, "magic_and_bounds", &[], &magic_reach);
    assert_eq!(eval_magic["verdict"]["kind"], "Returned");
    assert_eq!(eval_magic["final_regs"]["rax"], "0x100");

    let tmp = TempDirGuard::new("seeds");
    let seed_magic = tmp.join("magic_seed.json");
    let seed_magic_s = seed_magic.to_str().expect("utf8 path");
    let magic_seed_rep = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
        "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
        "--reach", "0x4011e3", "--emit-seed", seed_magic_s, "--format", "json",
    ]);
    assert_eq!(magic_seed_rep["verdict"], "reached", "{magic_seed_rep}");
    let seed_replay = run_json(&["eval", "--elf", elf_s, "--seed", seed_magic_s, "--format", "json"]);
    assert_eq!(seed_replay["verdict"], "reached", "{seed_replay}");
    assert_eq!(seed_replay["replayed"], true, "{seed_replay}");

    // --emit-seed must fail closed (and leave no file) for --include-initial-data and non-retained L1 PCs.
    let bad_seed = tmp.join("bad_seed.json");
    let bad_seed_s = bad_seed.to_str().expect("utf8 path");
    let out = bin()
        .args([
            "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
            "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
            "--reach", "0x4011e3", "--include-initial-data", "--emit-seed", bad_seed_s,
        ])
        .output()
        .expect("spawn bad seed initial data");
    assert!(!out.status.success());
    assert!(!bad_seed.exists(), "refused seed should not exist");

    let out = bin()
        .args([
            "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
            "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
            "--reach", "0x4011ec", "--emit-seed", bad_seed_s,
        ])
        .output()
        .expect("spawn bad seed non-retained");
    assert!(!out.status.success());
    assert!(!bad_seed.exists(), "unverified seed should not exist");

    let out = bin()
        .args([
            "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
            "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
            "--reach", "bb0", "--emit-seed", bad_seed_s,
        ])
        .output()
        .expect("spawn bad seed bb0");
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("guest PC target"),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!bad_seed.exists(), "bbN seed should not exist");

    // magic_and_bounds: ud2 trap (idx == 0x2a).
    let magic_trap = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "magic_and_bounds",
        "--sym-reg", "rdi", "--sym-reg", "rsi", "--sym-reg", "rdx",
        "--sink", "trap", "--format", "json",
    ]);
    print_row("easy::magic_and_bounds trap", &magic_trap);
    assert_eq!(magic_trap["verdict"], "reached", "{magic_trap}");
    assert_eq!(magic_trap["winner"]["trap_pc"], "0x401020");
    assert_eq!(magic_trap["winner"]["inputs"]["registers"]["rdx"], "0x2a");
    let eval_trap = replay_eval(&elf, "magic_and_bounds", &[], &magic_trap);
    assert_eq!(eval_trap["verdict"]["kind"], "Trapped");

    // buf_validator: symbolic RAM -> 0x7777, emit-seed round-trip on retained L1 PC 0x401271, and ud2 trap.
    let buf_reach = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "buf_validator",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--reach", "0x401277", "--format", "json",
    ]);
    print_row("easy::buf_validator reach", &buf_reach);
    assert_eq!(buf_reach["verdict"], "reached", "{buf_reach}");
    assert_eq!(buf_reach["failures_count"], 0, "{buf_reach}");
    let eval_buf = replay_eval(&elf, "buf_validator", &["rdi=0x200000"], &buf_reach);
    assert_eq!(eval_buf["verdict"]["kind"], "Returned");
    assert_eq!(eval_buf["final_regs"]["rax"], "0x7777");

    let seed_buf = tmp.join("buf_seed.json");
    let seed_buf_s = seed_buf.to_str().expect("utf8 path");
    let buf_seed_rep = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "buf_validator",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--reach", "0x401271", "--emit-seed", seed_buf_s, "--format", "json",
    ]);
    assert_eq!(buf_seed_rep["verdict"], "reached", "{buf_seed_rep}");
    let buf_seed_replay = run_json(&["eval", "--elf", elf_s, "--seed", seed_buf_s, "--format", "json"]);
    assert_eq!(buf_seed_replay["verdict"], "reached", "{buf_seed_replay}");
    assert_eq!(buf_seed_replay["replayed"], true, "{buf_seed_replay}");

    let buf_trap = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "buf_validator",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--sink", "trap", "--format", "json",
    ]);
    print_row("easy::buf_validator trap", &buf_trap);
    assert_eq!(buf_trap["verdict"], "reached", "{buf_trap}");
    assert_eq!(buf_trap["winner"]["trap_pc"], "0x401022");
    let eval_buf_trap = replay_eval(&elf, "buf_validator", &["rdi=0x200000"], &buf_trap);
    assert_eq!(eval_buf_trap["verdict"]["kind"], "Trapped");

    // dispatch_cmd: all 7 jump-table targets + default return path.
    let dispatch = run_json(&[
        "concolic", "--elf", elf_s, "--symbol", "dispatch_cmd",
        "--sym-reg", "rdi", "--reg", "rsi=0x10",
        "--max-runs", "16", "--indirect-targets", "16", "--format", "json",
    ]);
    print_row("easy::dispatch_cmd", &dispatch);
    assert_eq!(dispatch["failures_count"], 0, "{dispatch}");
    assert_eq!(dispatch["indirect_complete"], true, "{dispatch}");
    assert_eq!(dispatch["runs"], 8, "{dispatch}");
    let targets: std::collections::BTreeSet<&str> = dispatch["indirect_targets"]
        .as_array()
        .expect("indirect")
        .iter()
        .map(|v| v["target"].as_str().expect("target"))
        .collect();
    for expected in [
        "0x4012c8", "0x4012d0", "0x4012e0", "0x4012e8", "0x4012f0", "0x401300", "0x401308",
    ] {
        assert!(targets.contains(expected), "missing {expected} in {targets:?}");
    }
}

#[test]
fn live_concolic_medium_and_hard_and_bonus_benchmarks() {
    let Some(base) = benchmarks_dir() else { return };

    // concolic_medium.elf: parse_packet -> mix_tag / decode_payload -> checksum_loop.
    let med = base.join("concolic/bin/concolic_medium.elf");
    let med_s = med.to_str().expect("utf8 path");
    let parse_reach = run_json(&[
        "concolic", "--elf", med_s, "--symbol", "parse_packet",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--reg", "rsi=8", "--sym-reg", "rdx", "--inline-depth", "2",
        "--reach", "0x401252", "--format", "json",
    ]);
    print_row("med::parse_packet reach", &parse_reach);
    assert_eq!(parse_reach["verdict"], "reached", "{parse_reach}");
    assert_eq!(parse_reach["failures_count"], 0, "{parse_reach}");
    let eval_parse = replay_eval(&med, "parse_packet", &["rdi=0x200000", "rsi=8"], &parse_reach);
    assert_eq!(eval_parse["verdict"]["kind"], "Returned");
    assert_eq!(eval_parse["final_regs"]["rax"], "0x20a7");

    let parse_trap = run_json(&[
        "concolic", "--elf", med_s, "--symbol", "parse_packet",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--reg", "rsi=8", "--sym-reg", "rdx", "--inline-depth", "2",
        "--sink", "trap", "--format", "json",
    ]);
    print_row("med::parse_packet trap", &parse_trap);
    assert_eq!(parse_trap["verdict"], "reached", "{parse_trap}");
    assert_eq!(parse_trap["winner"]["trap_pc"], "0x401020");
    let eval_parse_trap = replay_eval(&med, "parse_packet", &["rdi=0x200000", "rsi=8"], &parse_trap);
    assert_eq!(eval_parse_trap["verdict"]["kind"], "Trapped");

    // concolic_hard.elf: crc32c_gate, crc32c_framed_packet, state_vm_dispatch.
    let hard = base.join("concolic/bin/concolic_hard.elf");
    let hard_s = hard.to_str().expect("utf8 path");
    let crc_reach = run_json(&[
        "concolic", "--elf", hard_s, "--symbol", "crc32c_gate",
        "--sym-reg", "rdi", "--sym-reg", "rsi",
        "--reach", "0x401270", "--format", "json",
    ]);
    print_row("hard::crc32c_gate reach", &crc_reach);
    assert_eq!(crc_reach["verdict"], "reached", "{crc_reach}");
    let eval_crc = replay_eval(&hard, "crc32c_gate", &[], &crc_reach);
    assert_eq!(eval_crc["verdict"]["kind"], "Returned");
    assert_eq!(eval_crc["final_regs"]["rax"], "0x9001");
    assert_eq!(eval_crc["final_regs"]["rdi"], "0xf3ed4b20");

    let crc_trap = run_json(&[
        "concolic", "--elf", hard_s, "--symbol", "crc32c_gate",
        "--sym-reg", "rdi", "--sym-reg", "rsi",
        "--sink", "trap", "--format", "json",
    ]);
    print_row("hard::crc32c_gate trap", &crc_trap);
    assert_eq!(crc_trap["verdict"], "reached", "{crc_trap}");
    assert_eq!(crc_trap["winner"]["trap_pc"], "0x401020");
    let eval_crc_trap = replay_eval(&hard, "crc32c_gate", &[], &crc_trap);
    assert_eq!(eval_crc_trap["verdict"]["kind"], "Trapped");
    assert_eq!(eval_crc_trap["final_regs"]["rdi"], "0xedcb5678");

    let framed = run_json(&[
        "concolic", "--elf", hard_s, "--symbol", "crc32c_framed_packet",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:8",
        "--reach", "0x4012da", "--format", "json",
    ]);
    print_row("hard::crc32c_framed_packet", &framed);
    assert_eq!(framed["verdict"], "reached", "{framed}");
    assert_eq!(framed["failures_count"], 0, "{framed}");
    let eval_framed = replay_eval(&hard, "crc32c_framed_packet", &["rdi=0x200000"], &framed);
    assert_eq!(eval_framed["verdict"]["kind"], "Returned", "{eval_framed}");

    let vm = run_json(&[
        "concolic", "--elf", hard_s, "--symbol", "state_vm_dispatch",
        "--sym-reg", "rdi", "--reg", "rsi=10", "--reg", "rdx=5",
        "--max-runs", "16", "--indirect-targets", "16", "--format", "json",
    ]);
    print_row("hard::state_vm_dispatch", &vm);
    assert_eq!(vm["failures_count"], 0, "{vm}");
    assert_eq!(vm["indirect_complete"], true, "{vm}");
    let vm_targets: std::collections::BTreeSet<&str> = vm["indirect_targets"]
        .as_array()
        .expect("vm indirect")
        .iter()
        .map(|v| v["target"].as_str().expect("target"))
        .collect();
    assert_eq!(
        vm_targets,
        std::collections::BTreeSet::from(["0x401210", "0x401220", "0x401230", "0x401240"])
    );
    assert!(
        vm["undefined_flags_reads"].as_u64().unwrap_or(0) > 0,
        "{vm}"
    );
    assert!(
        vm["incomplete_reasons"]
            .as_array()
            .expect("incomplete_reasons")
            .iter()
            .any(|v| v == "x86_undefined_flags_fixed_zero"),
        "{vm}"
    );

    // Bonus: obf_easy.elf and c_sys_easy.elf.
    let obf = base.join("bin/obf_easy.elf");
    let obf_s = obf.to_str().expect("utf8 path");
    let opaque = run_json(&[
        "concolic", "--elf", obf_s, "--symbol", "opaque_parity_branch",
        "--sym-reg", "rdi", "--reg", "rsi=0", "--max-runs", "16", "--format", "json",
    ]);
    print_row("bonus::obf_easy::opaque_parity_branch", &opaque);
    assert_eq!(opaque["failures_count"], 0, "{opaque}");
    assert_eq!(opaque["solver"]["unsat"], 1, "{opaque}");

    let csys = base.join("bin/c_sys_easy.elf");
    let csys_s = csys.to_str().expect("utf8 path");
    let tlv = run_json(&[
        "concolic", "--elf", csys_s, "--symbol", "tlv_feed_byte",
        "--reg", "rdi=0x200000", "--sym-ram", "0x200000:16", "--sym-reg", "rsi",
        "--include-initial-data", "--max-runs", "16", "--format", "json",
    ]);
    print_row("bonus::c_sys_easy::tlv_feed_byte", &tlv);
    assert_eq!(tlv["failures_count"], 0, "{tlv}");
    assert_eq!(tlv["undefined_flags_reads"], 0, "{tlv}");
    assert!(tlv["runs"].as_u64().unwrap_or(0) > 1, "{tlv}");
    assert!(tlv["branches_covered"].as_u64().unwrap_or(0) > 1, "{tlv}");
    assert!(
        tlv["indirect_targets"].as_array().map_or(0, Vec::len) > 1,
        "{tlv}"
    );

    // Under `--include-initial-data`, the global state at 0x403008 is concrete 0,
    // so `step_global_fsm` takes its state-0 jump-table exit to `g_st_idle` (0x4011e0).
    let fsm = run_json(&[
        "concolic", "--elf", csys_s, "--symbol", "step_global_fsm",
        "--sym-reg", "rdi", "--include-initial-data", "--max-runs", "16", "--format", "json",
    ]);
    print_row("bonus::c_sys_easy::step_global_fsm", &fsm);
    assert_eq!(fsm["failures_count"], 0, "{fsm}");
    assert!(fsm["branches_covered"].as_u64().unwrap_or(0) >= 4, "{fsm}");
    assert!(
        fsm["indirect_targets"]
            .as_array()
            .expect("fsm indirect_targets")
            .iter()
            .any(|t| t["target"] == "0x4011e0"),
        "{fsm}"
    );
}
