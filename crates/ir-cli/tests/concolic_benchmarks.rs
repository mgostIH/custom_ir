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
    None
}

fn temp_seed_path(tag: &str) -> PathBuf {
    let unique = format!(
        "custom_ir_concolic_{tag}_{}_{}.json",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    );
    std::env::temp_dir().join(unique)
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
    let ir_path = temp_seed_path("standalone_ir").with_extension("ir");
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

    let mul_path = temp_seed_path("standalone_mul").with_extension("ir");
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

    // Bounds & overflow hardening regressions (must fail cleanly without panic or OOM).
    for (label, extra) in [
        ("sym_ram len 0", vec!["--sym-ram", "0x1000:0"]),
        ("sym_ram oversized", vec!["--sym-ram", "0x1000:5000"]),
        ("sym_ram u64::MAX len 1", vec!["--sym-ram", "0xffffffffffffffff:1"]),
        ("sym_ram u64::MAX len 2", vec!["--sym-ram", "0xffffffffffffffff:2"]),
        ("mem u64::MAX len 2", vec!["--mem", "0xffffffffffffffff=aabb"]),
    ] {
        let mut args = vec!["concolic", "--ir", ir_s];
        args.extend(extra);
        let out = bin().args(&args).output().expect("spawn custom-ir");
        assert!(
            !out.status.success(),
            "{label} unexpectedly succeeded: {}",
            String::from_utf8_lossy(&out.stdout)
        );
    }

    // Oversized --mem (> 1 MiB across valid argv chunks) and too many --mem regions (> 256).
    let chunk_hex = "aa".repeat(32 * 1024);
    let mut huge_mem = vec!["concolic".to_owned(), "--ir".to_owned(), ir_s.to_owned()];
    for i in 0..33u64 {
        huge_mem.push("--mem".to_owned());
        huge_mem.push(format!("{:#x}={chunk_hex}", 0x10_0000 + i * 32 * 1024));
    }
    let out = bin().args(&huge_mem).output().expect("spawn huge mem");
    assert!(!out.status.success(), "oversized --mem unexpectedly succeeded");

    let mut many_mem = vec!["concolic".to_owned(), "--ir".to_owned(), ir_s.to_owned()];
    for i in 0..257u64 {
        many_mem.push("--mem".to_owned());
        many_mem.push(format!("{:#x}=aa", 0x1000 + i));
    }
    let out = bin().args(&many_mem).output().expect("spawn many mem");
    assert!(!out.status.success(), "too many --mem regions unexpectedly succeeded");

    let _ = std::fs::remove_file(&ir_path);
    let _ = std::fs::remove_file(&mul_path);
}

#[test]
fn portable_mcp_concolic_explore_lists_and_runs() {
    let requests = [
        json!({"jsonrpc":"2.0","id":1,"method":"tools/list"}),
        json!({"jsonrpc":"2.0","id":2,"method":"tools/call","params":{
            "name":"concolic_explore",
            "arguments":{
                "ir":"fn @t(%x: bv16) -> bv16 { entry:\n %m: bv1 = eq %x, 0x4242:bv16\n br_if %m, bad, ok\n bad:\n trap[7]\n trap_exit[7]\n ok:\n ret 0:bv16\n }",
                "sink":"trap",
                "format":"json"
            }
        }}),
        json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{
            "name":"concolic_explore",
            "arguments":{"entry":"foo"}
        }}),
    ];
    let mut child = bin()
        .args(["mcp"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn mcp");
    {
        let stdin = child.stdin.as_mut().expect("stdin");
        for req in &requests {
            writeln!(stdin, "{req}").expect("write req");
        }
    }
    let output = child.wait_with_output().expect("wait mcp");
    assert!(output.status.success(), "mcp failed: {:?}", output.status);
    let lines: Vec<Value> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).expect("rpc json"))
        .collect();
    assert_eq!(lines.len(), 3);
    let tools = lines[0]["result"]["tools"].as_array().expect("tools list");
    assert!(tools.iter().any(|t| t["name"] == "concolic_explore"));

    let call = &lines[1]["result"];
    assert_eq!(call["isError"], false, "{call}");
    let envelope: Value = serde_json::from_str(call["content"][0]["text"].as_str().expect("text"))
        .expect("envelope");
    let payload: Value = serde_json::from_str(envelope["output"].as_str().expect("output"))
        .expect("payload");
    assert_eq!(payload["verdict"], "reached", "{payload}");
    assert_eq!(payload["winner"]["inputs"]["params"][0], "0x4242");

    assert_eq!(lines[2]["result"]["isError"], true);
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

    let seed_magic = temp_seed_path("magic_seed");
    let _ = std::fs::remove_file(&seed_magic);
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
    let _ = std::fs::remove_file(&seed_magic);

    // --emit-seed must fail closed (and leave no file) for --include-initial-data and non-retained L1 PCs.
    let bad_seed = temp_seed_path("bad_seed");
    let _ = std::fs::remove_file(&bad_seed);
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

    let seed_buf = temp_seed_path("buf_seed");
    let _ = std::fs::remove_file(&seed_buf);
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
    let _ = std::fs::remove_file(&seed_buf);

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

    let fsm = run_json(&[
        "concolic", "--elf", csys_s, "--symbol", "step_global_fsm",
        "--sym-reg", "rdi", "--include-initial-data", "--max-runs", "16", "--format", "json",
    ]);
    print_row("bonus::c_sys_easy::step_global_fsm", &fsm);
    assert_eq!(fsm["failures_count"], 0, "{fsm}");
}
