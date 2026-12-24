#![cfg(unix)]
//! Headless real Emerald (`ir-mgba-adapter`) regression tests gated on `POKEEMERALD_DIR`.
//! Zero guest source files are read; only binary symbols from `pokeemerald.elf`
//! and runtime execution via `ir-mgba-adapter` / `custom-ir mcp --real` are used.
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::OnceLock,
    thread,
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_protocol::{
    AddrSpan, Bits, ImageContract, ImageDigest, MemSpanQuery, MutableMachine, ObservableMachine,
    Placement, RegId, ReturnGoal, ReversibleMachine, RunUntil, RuntimeError, StateDelta,
    StateQuery, StopReason, Width, transport::TransportMachine,
};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_EWRAM_BASE: u64 = 0x0200_0000;
const GBA_IWRAM_BASE: u64 = 0x0300_0000;

struct ChildGuard(Option<Child>);
impl ChildGuard {
    fn new(child: Child) -> Self {
        Self(Some(child))
    }
    fn wait_success(&mut self) {
        let mut child = self.0.take().expect("child already waited");
        let status = child.wait().expect("wait child");
        assert!(status.success(), "adapter exited {status}");
    }
}
impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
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

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

fn locate_emerald_and_adapter() -> Option<(PathBuf, PathBuf, PathBuf)> {
    static PROBED: OnceLock<Option<(PathBuf, PathBuf, PathBuf)>> = OnceLock::new();
    PROBED
        .get_or_init(|| {
            let strict = require_live();
            let Some(dir_os) = std::env::var_os("POKEEMERALD_DIR") else {
                if strict {
                    panic!("CUSTOM_IR_REQUIRE_LIVE=1 requires POKEEMERALD_DIR to be set");
                }
                return None;
            };
            let dir = PathBuf::from(dir_os);
            let rom = dir.join("pokeemerald.gba");
            let elf = dir.join("pokeemerald.elf");
            if !rom.is_file() || !elf.is_file() {
                panic!(
                    "POKEEMERALD_DIR is set but missing pokeemerald.gba/.elf in {}",
                    dir.display()
                );
            }
            let bin = Path::new(env!("CARGO_BIN_EXE_custom-ir"));
            let adapter = std::env::var_os("CUSTOM_IR_MGBA_ADAPTER")
                .map(PathBuf::from)
                .unwrap_or_else(|| bin.parent().expect("bin dir").join("ir-mgba-adapter"));
            if !adapter.is_file() {
                panic!(
                    "POKEEMERALD_DIR is set but ir-mgba-adapter is not built at {}",
                    adapter.display()
                );
            }
            // Single shared probe using a unique tiny temp ROM (avoids parallel races and loading 16 MB).
            let probe_rom = std::env::temp_dir().join(format!("ir-emerald-probe-{}.gba", std::process::id()));
            let _ = fs::write(&probe_rom, [0u8; 0x200]);
            let probe = Command::new(&adapter)
                .args(["--rom", probe_rom.to_str().expect("utf8"), "--max-steps", "1"])
                .stdin(Stdio::null())
                .output();
            let _ = fs::remove_file(&probe_rom);
            match probe {
                Ok(out) => {
                    let stderr = String::from_utf8_lossy(&out.stderr);
                    if stderr.contains("without libmgba")
                        || stderr.contains("mGBA support is not compiled")
                        || stderr.contains("not available")
                    {
                        panic!(
                            "POKEEMERALD_DIR is set but {} lacks libmgba support: {stderr}",
                            adapter.display()
                        );
                    }
                }
                Err(e) => panic!("failed probing ir-mgba-adapter at {}: {e}", adapter.display()),
            }
            Some((dir, rom, adapter))
        })
        .clone()
}

fn elf_sym(elf_bytes: &[u8], name: &str) -> u64 {
    let parsed = object::File::parse(elf_bytes).expect("parse pokeemerald.elf");
    let addr = parsed
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("missing symbol {name}"))
        .address();
    addr & !1
}

#[test]
fn emerald_headless_mcp_oracles_and_wram_mutation_isolation() {
    let Some((dir, rom, _adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let elf_path = dir.join("pokeemerald.elf");
    let rom_sha1_before = arch_common::image_sha1(&fs::read(&rom).expect("read rom"));
    let elf_bytes = fs::read(&elf_path).expect("read elf");
    let elf_sha1_before = arch_common::image_sha1(&elf_bytes);

    let sym_read_keys = elf_sym(&elf_bytes, "ReadKeys");
    let sym_random = elf_sym(&elf_bytes, "Random");
    let sym_seed_rng = elf_sym(&elf_bytes, "SeedRng");
    let sym_gmain = elf_sym(&elf_bytes, "gMain");

    let mut mcp = McpClient::start(&[
        "--real",
        "--checkout",
        dir.to_str().expect("utf8"),
        "--allow-live-runtime",
    ]);

    // 1. Boot to frame 285 and exercise ReadKeys positive/negative key oracles.
    let start_raw = mcp.tool(
        "runtime_session_start",
        json!({"backend": "gba", "boot_frames": 285, "max_steps": 500000, "timeout_ms": 30000}),
        false,
    );
    let started: Value = serde_json::from_str(start_raw["output"].as_str().expect("out")).expect("start");
    let sid = started["session_id"].as_u64().expect("sid");
    assert_eq!(started["backend"], "gba");

    let hit_keys_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid, "action": "continue_to_pc", "addr": format!("{sym_read_keys:#x}"), "context": 1}),
        false,
    );
    let hit_keys: Value = serde_json::from_str(hit_keys_raw["output"].as_str().expect("out")).expect("hit");
    assert_eq!(hit_keys["stop_reason"], "probe_hit", "{hit_keys}");

    let cp_raw = mcp.tool("runtime_session_control", json!({"session_id": sid, "action": "checkpoint"}), false);
    let cp_id = serde_json::from_str::<Value>(cp_raw["output"].as_str().expect("out"))
        .expect("cp")["checkpoint_id"]
        .as_u64()
        .expect("cp_id");

    let run_read_keys = |mcp: &mut McpClient, mask: &str| -> String {
        mcp.tool("runtime_session_control", json!({"session_id": sid, "action": "restore", "checkpoint_id": cp_id}), false);
        mcp.tool("runtime_session_control", json!({"session_id": sid, "action": "set_keys", "mask": mask}), false);
        let ret_raw = mcp.tool("runtime_session_control", json!({"session_id": sid, "action": "continue_to_return"}), false);
        let ret: Value = serde_json::from_str(ret_raw["output"].as_str().expect("out")).expect("ret");
        assert_eq!(ret["stop_reason"], "returned", "ReadKeys return with mask {mask}: {ret}");
        let insp_raw = mcp.tool(
            "runtime_session_inspect",
            json!({"session_id": sid, "memory": [format!("{sym_gmain:#x}:64")]}),
            false,
        );
        let insp: Value = serde_json::from_str(insp_raw["output"].as_str().expect("out")).expect("insp");
        insp["memory"][0]["hex"].as_str().expect("gMain hex").to_owned()
    };

    let none_a = run_read_keys(&mut mcp, "0x0000");
    let none_b = run_read_keys(&mut mcp, "0x0000");
    assert_eq!(none_a, none_b, "identical key input must replay identically");
    let pressed_a = run_read_keys(&mut mcp, "0x0001");
    assert_ne!(none_a, pressed_a, "pressing A must change gMain key state after ReadKeys");

    // 2. ROM write must stay refused.
    mcp.tool("runtime_session_control", json!({"session_id": sid, "action": "restore", "checkpoint_id": cp_id}), false);
    let rom_err = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid, "action": "write_memory", "addr": format!("{GBA_ROM_BASE:#x}"), "hex": "00"}),
        true,
    );
    assert!(rom_err["output"].as_str().expect("err").to_ascii_lowercase().contains("read-only")
        || rom_err["output"].as_str().expect("err").to_ascii_lowercase().contains("readonly"),
        "expected read-only ROM refusal: {rom_err}");

    // 3. WRAM mutation isolation must refuse Trace v2 / observation promotion.
    let wm_raw = mcp.tool(
        "runtime_session_control",
        json!({"session_id": sid, "action": "write_memory", "addr": format!("{GBA_EWRAM_BASE:#x}"), "hex": "deadbeef"}),
        false,
    );
    let wm: Value = serde_json::from_str(wm_raw["output"].as_str().expect("out")).expect("wm");
    assert_eq!(wm["mutation_scope"], "data_only", "{wm}");
    let after_wm_raw = mcp.tool(
        "runtime_session_inspect",
        json!({"session_id": sid, "memory": [format!("{GBA_EWRAM_BASE:#x}:4")]}),
        false,
    );
    let after_wm: Value = serde_json::from_str(after_wm_raw["output"].as_str().expect("out")).expect("insp");
    assert_eq!(after_wm["memory"][0]["hex"].as_str(), Some("deadbeef"), "{after_wm}");
    let refused = mcp.tool(
        "runtime_session_extract_observations",
        json!({"session_id": sid}),
        true,
    );
    let ref_msg = refused["output"].as_str().expect("err");
    assert!(
        ref_msg.contains("Mutated") || ref_msg.contains("mutat") || ref_msg.contains("Mutation"),
        "WRAM mutation must block unpatched observation extraction: {ref_msg}"
    );
    mcp.tool("runtime_session_close", json!({"session_id": sid}), false);

    // 4. SeedRng / Random positive & negative determinism oracles (fast 1-frame boot).
    let rng_start_raw = mcp.tool(
        "runtime_session_start",
        json!({"backend": "gba", "boot_frames": 1, "max_steps": 500000, "timeout_ms": 30000}),
        false,
    );
    let rng_sid = serde_json::from_str::<Value>(rng_start_raw["output"].as_str().expect("out"))
        .expect("rng start")["session_id"]
        .as_u64()
        .expect("rng sid");
    let rng_cp = serde_json::from_str::<Value>(
        mcp.tool("runtime_session_control", json!({"session_id": rng_sid, "action": "checkpoint"}), false)["output"]
            .as_str()
            .expect("out"),
    )
    .expect("rng cp")["checkpoint_id"]
        .as_u64()
        .expect("rng cp id");

    let call_seed_then_random = |mcp: &mut McpClient, seed_hex: &str| -> String {
        mcp.tool("runtime_session_control", json!({"session_id": rng_sid, "action": "restore", "checkpoint_id": rng_cp}), false);
        // Disable REG_IME (0x04000208) so a pending VBlank/HBlank IRQ doesn't preempt the isolated call.
        mcp.tool("runtime_session_control", json!({"session_id": rng_sid, "action": "write_memory", "addr": "0x04000208", "hex": "0000"}), false);
        mcp.tool(
            "runtime_session_control",
            json!({
                "session_id": rng_sid,
                "action": "write_regs",
                "registers": {
                    "r0": seed_hex,
                    "sp": "0x03007f00",
                    "lr": "0x09fffff1",
                    "t": "0x1",
                    "pc": format!("{sym_seed_rng:#x}")
                }
            }),
            false,
        );
        let sret: Value = serde_json::from_str(
            mcp.tool("runtime_session_control", json!({"session_id": rng_sid, "action": "continue_to_return"}), false)["output"]
                .as_str()
                .expect("out"),
        )
        .expect("seed ret");
        assert_eq!(sret["stop_reason"], "returned", "SeedRng return: {sret}");
        mcp.tool(
            "runtime_session_control",
            json!({
                "session_id": rng_sid,
                "action": "write_regs",
                "registers": {
                    "sp": "0x03007f00",
                    "lr": "0x09fffff1",
                    "t": "0x1",
                    "pc": format!("{sym_random:#x}")
                }
            }),
            false,
        );
        let rret: Value = serde_json::from_str(
            mcp.tool("runtime_session_control", json!({"session_id": rng_sid, "action": "continue_to_return"}), false)["output"]
                .as_str()
                .expect("out"),
        )
        .expect("random ret");
        assert_eq!(rret["stop_reason"], "returned", "Random return: {rret}");
        let insp: Value = serde_json::from_str(
            mcp.tool("runtime_session_inspect", json!({"session_id": rng_sid, "registers": ["r0"]}), false)["output"]
                .as_str()
                .expect("out"),
        )
        .expect("insp");
        insp["registers"]["r0"].as_str().expect("r0").to_owned()
    };

    let rand_a1 = call_seed_then_random(&mut mcp, "0x12345678");
    let rand_a2 = call_seed_then_random(&mut mcp, "0x12345678");
    assert_eq!(rand_a1, rand_a2, "same SeedRng seed must yield identical Random()");
    let rand_b = call_seed_then_random(&mut mcp, "0x87654321");
    assert_ne!(rand_a1, rand_b, "different SeedRng seeds must diverge Random()");

    // 5. Native-vs-lifted differential agreement + divergence on real Emerald Random().
    let sym_rng_val = elf_sym(&elf_bytes, "gRngValue");
    let sym_rand_count = elf_sym(&elf_bytes, "sRandCount");
    let eval_random = |rng_le_hex: &str, count_le_hex: &str| -> u64 {
        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args([
                "eval", "--real", "--checkout", dir.to_str().expect("utf8"),
                "--symbol", "Random",
                "--mem", &format!("{sym_rng_val:#x}={rng_le_hex}"),
                "--mem", &format!("{sym_rand_count:#x}={count_le_hex}"),
                "--format", "json",
            ])
            .output()
            .expect("eval Random");
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let doc: Value = serde_json::from_slice(&out.stdout).expect("eval json");
        assert_eq!(doc["verdict"]["kind"], "Returned", "{doc}");
        let r0 = doc["final_regs"]["r0"].as_str().expect("r0");
        u64::from_str_radix(r0.trim_start_matches("0x"), 16).expect("r0 hex")
    };
    let parse_u64_auto = |s: &str| -> u64 {
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            u64::from_str_radix(hex, 16).expect("hex")
        } else {
            s.parse::<u64>().expect("dec")
        }
    };
    let native_a1 = parse_u64_auto(&rand_a1);
    let native_b = parse_u64_auto(&rand_b);
    // Read sRandCount after SeedRng -> Random (Random increments sRandCount by 1).
    let cnt_hex = serde_json::from_str::<Value>(
        mcp.tool(
            "runtime_session_inspect",
            json!({"session_id": rng_sid, "memory": [format!("{sym_rand_count:#x}:4")]}),
            false,
        )["output"]
            .as_str()
            .expect("out"),
    )
    .expect("cnt")["memory"][0]["hex"]
        .as_str()
        .expect("cnt hex")
        .to_owned();
    let cnt_bytes = (0..4)
        .map(|i| u8::from_str_radix(&cnt_hex[i * 2..i * 2 + 2], 16).expect("byte"))
        .collect::<Vec<_>>();
    let pre_cnt = u32::from_le_bytes(cnt_bytes.try_into().expect("4 bytes")).wrapping_sub(1);
    let pre_cnt_hex = pre_cnt.to_le_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>();
    // SeedRng masks/stores the low 16-bit seed (`0x5678`, `0x4321`) into gRngValue.
    let lifted_a = eval_random("78560000", &pre_cnt_hex);
    let lifted_b = eval_random("21430000", &pre_cnt_hex);
    assert_eq!(lifted_a, native_a1, "lifted Random(0x5678) must match native mGBA");
    assert_eq!(lifted_b, native_b, "lifted Random(0x4321) must match native mGBA");
    assert_ne!(lifted_a, native_b, "mismatched seed must diverge lifted vs native");

    mcp.tool("runtime_session_close", json!({"session_id": rng_sid}), false);
    mcp.finish();

    assert_eq!(arch_common::image_sha1(&fs::read(&rom).expect("re-read rom")), rom_sha1_before);
    assert_eq!(arch_common::image_sha1(&fs::read(&elf_path).expect("re-read elf")), elf_sha1_before);
}

#[test]
fn emerald_headless_irpb_scheduled_keys_and_rom_immutability() {
    let Some((dir, rom, adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let rom_bytes = fs::read(&rom).expect("read rom");
    let rom_sha1 = arch_common::image_sha1(&rom_bytes);
    let elf_bytes = fs::read(dir.join("pokeemerald.elf")).expect("read elf");
    let sym_gmain = elf_sym(&elf_bytes, "gMain");
    let sym_read_keys = elf_sym(&elf_bytes, "ReadKeys");

    let run_with_keys = |keys: Option<&str>| -> Vec<u8> {
        let mut cmd = Command::new(&adapter);
        cmd.args(["--rom", rom.to_str().expect("utf8"), "--boot-frames", "285", "--max-steps", "500000"]);
        if let Some(k) = keys {
            cmd.args(["--keys", k]);
        }
        let child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("spawn ir-mgba-adapter");
        let mut child_guard = ChildGuard::new(child);
        let child_ref = child_guard.0.as_mut().expect("child");
        let stdout = BufReader::new(child_ref.stdout.take().expect("stdout"));
        let stdin = BufWriter::new(child_ref.stdin.take().expect("stdin"));
        let contract = ImageContract {
            target: MachineTarget::GBA,
            sha1: ImageDigest(rom_sha1),
            placement: Placement {
                static_base: GBA_ROM_BASE,
                runtime_base: GBA_ROM_BASE,
                mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_bytes.len() as u64).expect("span")],
            },
        };
        let mut wire = TransportMachine::connect(stdout, stdin, &contract)
            .expect("connect irpb v8");

        let bp = wire
            .install(ir_protocol::ProbeSpec {
                trigger: ir_protocol::Trigger::Exec(ir_protocol::Coord { context: 1, addr: sym_read_keys }),
                projections: vec![],
                mode: ir_protocol::ProbeMode::Break,
            })
            .expect("bp ReadKeys");
        assert_eq!(wire.run(RunUntil::Trigger(bp)).expect("hit ReadKeys").reason, StopReason::ProbeHit(bp));
        wire.remove(bp).expect("rm bp");
        assert!(matches!(
            wire.run(RunUntil::Return(ReturnGoal::Abi)).expect("return").reason,
            StopReason::Returned(_)
        ));
        let snap = wire
            .snapshot(&StateQuery {
                regs: vec![RegId(0)],
                mem_spans: vec![MemSpanQuery::Absolute(AddrSpan::new(sym_gmain, 64).expect("gMain span"))],
            })
            .expect("snap");
        // Verify ROM stays strictly read-only even directly over IRPB v8.
        assert!(matches!(
            wire.apply(&StateDelta {
                mem: vec![(GBA_ROM_BASE, vec![0x00])],
                ..StateDelta::default()
            }),
            Err(RuntimeError::ReadOnlyMemory(_))
        ));
        // Checkpoint + IWRAM mutation + restore works on real Emerald too.
        let cp = wire.checkpoint().expect("cp");
        let iwram_delta = StateDelta {
            regs: BTreeMap::from([(RegId(0), Bits::from_u64(Width::B32, 0x1357_2468))]),
            mem: vec![(GBA_IWRAM_BASE, 0xfeed_faceu32.to_le_bytes().to_vec())],
            inputs: BTreeMap::new(),
        };
        wire.apply(&iwram_delta)
            .expect("iwram mutate");
        // Verify Trace v2 journal exporters refuse unpatched export after a data-only WRAM mutation
        // on an attested journal. Emerald's RTC GPIO mutates ROM-mapped header registers during boot,
        // so mGBA truthfully downgrades whole-ROM interval attestation to VerifiedAtStop (R71 C5).
        let att = wire.attestation();
        assert_eq!(att.evidence_level, ir_protocol::EvidenceLevel::VerifiedAtStop, "{att:?}");
        let mut journal = ir_runtime::EventJournal::new_with_attestation(
            ir_runtime::journal::SessionId::new(1).expect("sid"),
            contract.clone(),
            vec![],
            att,
        )
        .expect("journal");
        let mut_cursor = journal.apply(iwram_delta).expect("record data-only mutation");
        let err_all = ir_workbench::trace_export::to_ir_trace_v2_with_report(&journal)
            .expect_err("Trace v2 export must refuse mutated journal");
        assert!(err_all.to_string().contains("journal contains live mutation branch(es)"), "{err_all}");
        let err_branch = ir_workbench::trace_export::to_ir_trace_v2_branch_with_report(&journal, mut_cursor.branch)
            .expect_err("Trace v2 branch export must refuse mutated lineage");
        assert!(err_branch.to_string().contains("selected lineage includes mutated branch"), "{err_branch}");
        wire.restore(cp).expect("restore");
        wire.release_checkpoint(cp).expect("release");
        drop(wire);
        child_guard.wait_success();
        snap.mem.read_exact(sym_gmain, 64).expect("gMain bytes")
    };

    let unpressed = run_with_keys(None);
    let pressed = run_with_keys(Some("285-286:A"));
    assert_ne!(unpressed, pressed, "scheduled key press at frame 285-286 must alter gMain state after ReadKeys");
    assert_eq!(arch_common::image_sha1(&fs::read(&rom).expect("re-read rom")), rom_sha1);
}

#[test]
fn emerald_headless_cli_diverge_and_diff_exec() {
    let Some((dir, _rom, adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let dir_s = dir.to_str().expect("utf8");
    let adapter_s = adapter.to_str().expect("utf8");

    // 1. CLI `runtime diverge --real`: identical keys -> no divergence; A vs none -> divergence.
    let same = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args([
            "runtime", "diverge", "--real", dir_s,
            "--boot-frames", "285", "--max-steps", "500000",
            "--watch", "gMain:64:w",
            "--keys-a", "0x0000", "--keys-b", "0x0000",
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("runtime diverge same");
    assert!(same.status.success(), "{}", String::from_utf8_lossy(&same.stderr));
    let same_doc: Value = serde_json::from_slice(&same.stdout).expect("diverge same json");
    assert_eq!(same_doc["status"], "Inconclusive", "{same_doc}");
    assert_eq!(same_doc["truncated"], "step_limit", "{same_doc}");
    assert_eq!(same_doc["steps"], 500_000, "{same_doc}");

    let diff = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args([
            "runtime", "diverge", "--real", dir_s,
            "--boot-frames", "285", "--max-steps", "500000",
            "--watch", "gMain:64:w",
            "--keys-a", "0x0000", "--keys-b", "0x0001",
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("runtime diverge diff");
    let diff_doc: Value = serde_json::from_slice(&diff.stdout).expect("diverge diff json");
    assert!(diff.status.success(), "stderr={} doc={diff_doc}", String::from_utf8_lossy(&diff.stderr));
    assert_eq!(diff_doc["status"], "Divergence", "stderr={} doc={diff_doc}", String::from_utf8_lossy(&diff.stderr));
    assert_eq!(diff_doc["kind"], "write_delta", "{diff_doc}");
    assert!(
        diff_doc["symbol"].as_str().is_some_and(|s| s.starts_with("ReadKeys")),
        "expected divergence inside ReadKeys: {diff_doc}"
    );

    // 2. CLI `runtime diff-exec --real` on Random -> native mGBA matches lifted ir-eval.
    let elf_bytes = fs::read(dir.join("pokeemerald.elf")).expect("read elf");
    let sym_rng_val = elf_sym(&elf_bytes, "gRngValue");
    let sym_rand_count = elf_sym(&elf_bytes, "sRandCount");
    let de = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args([
            "runtime", "diff-exec", "--real", dir_s,
            "--symbol", "Random", "--force-entry",
            "--boot-frames", "1", "--max-steps", "500000",
            "--mem-abs", &format!("{sym_rng_val:#x}:4"),
            "--mem-abs", &format!("{sym_rand_count:#x}:4"),
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("runtime diff-exec Random");
    let de_doc: Value = serde_json::from_slice(&de.stdout).expect("diff-exec json");
    assert!(de.status.success(), "stderr={} doc={de_doc}", String::from_utf8_lossy(&de.stderr));
    assert_eq!(de_doc["status"], "ExactMatch", "{de_doc}");
}
