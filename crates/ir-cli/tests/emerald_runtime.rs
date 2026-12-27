#![cfg(unix)]
//! Headless real Emerald (`ir-mgba-adapter`) regression tests gated on `POKEEMERALD_DIR`.
//! Zero guest source files are read; only binary symbols from `pokeemerald.elf`
//! and runtime execution via `ir-mgba-adapter` / `ir_sdk::live::Session<Gba, Mgba>` are used.
use std::{
    collections::BTreeMap,
    fs,
    io::{BufReader, BufWriter},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::OnceLock,
};

use arch_common::MachineTarget;
use ir_protocol::{
    AddrSpan, Bits, Coord, EvidenceLevel, ImageContract, ImageDigest, MemSpanQuery,
    MutableMachine, ObservableMachine, Placement, RegId, ReturnGoal, ReversibleMachine, RunUntil,
    RuntimeError, StateDelta, StateQuery, StopReason, Width, transport::TransportMachine,
};
use ir_sdk::{
    live::{
        EvidenceError, Mgba, MgbaLaunchConfig, MutationScopeKind, SelectionRequest, Session,
        parse_reg_name, parse_write_regs,
    },
    program::Program,
    target::Gba,
};
use object::{Object, ObjectSymbol};
use serde_json::Value;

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
    let Some((dir, rom, adapter)) = locate_emerald_and_adapter() else {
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

    let prog = Program::<Gba>::open_gba(&rom, Some(&elf_path)).expect("open gba");

    // 1. Boot to frame 285 and exercise ReadKeys positive/negative key oracles.
    let cfg = MgbaLaunchConfig {
        boot_frames: 285,
        max_steps: 500_000,
        timeout_ms: 30_000,
        adapter: Some(adapter.clone()),
        ..MgbaLaunchConfig::default()
    };
    let mut session = Session::<Gba, Mgba>::launch_mgba(&prog, &rom, &cfg).expect("launch mgba");
    assert_eq!(session.backend_name(), "gba");

    let hit_keys = session
        .continue_to_pc(Coord { context: 1, addr: sym_read_keys })
        .expect("continue to ReadKeys");
    assert!(matches!(hit_keys.reason, StopReason::ProbeHit(_)), "{hit_keys:?}");

    let cp_id = session.checkpoint().expect("checkpoint");

    let run_read_keys = |session: &mut Session<Gba, Mgba>, mask: u64| -> Vec<u8> {
        session.restore(cp_id).expect("restore");
        session.set_keys(mask).expect("set_keys");
        let ret = session
            .run(RunUntil::Return(ReturnGoal::Abi))
            .expect("return ReadKeys");
        assert!(
            matches!(ret.reason, StopReason::Returned(_)),
            "ReadKeys return with mask {mask:#x}: {ret:?}"
        );
        let insp = session
            .inspect(
                StateQuery {
                    regs: Vec::new(),
                    mem_spans: vec![MemSpanQuery::Absolute(
                        AddrSpan::new(sym_gmain, 64).expect("gMain"),
                    )],
                },
                false,
            )
            .expect("inspect gMain");
        insp.snapshot.mem.read_exact(sym_gmain, 64).expect("gMain bytes")
    };

    let none_a = run_read_keys(&mut session, 0x0000);
    let none_b = run_read_keys(&mut session, 0x0000);
    assert_eq!(none_a, none_b, "identical key input must replay identically");
    let pressed_a = run_read_keys(&mut session, 0x0001);
    assert_ne!(none_a, pressed_a, "pressing A must change gMain key state after ReadKeys");

    // 2. ROM write must stay refused.
    session.restore(cp_id).expect("restore");
    let rom_err = session
        .write_memory(GBA_ROM_BASE, vec![0x00])
        .expect_err("ROM write must stay refused");
    let rom_msg = rom_err.to_string().to_ascii_lowercase();
    assert!(
        rom_msg.contains("read-only") || rom_msg.contains("readonly"),
        "expected read-only ROM refusal: {rom_err}"
    );

    // 3. WRAM mutation isolation must refuse observation extraction.
    let wm = session
        .write_memory(GBA_EWRAM_BASE, vec![0xde, 0xad, 0xbe, 0xef])
        .expect("ewram write");
    assert_eq!(wm.mutation_scope, MutationScopeKind::DataOnly, "{wm:?}");
    let after_wm = session
        .inspect(
            StateQuery {
                regs: Vec::new(),
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(GBA_EWRAM_BASE, 4).expect("ewram"),
                )],
            },
            false,
        )
        .expect("inspect ewram");
    assert_eq!(
        after_wm.snapshot.mem.read_exact(GBA_EWRAM_BASE, 4).expect("ewram bytes"),
        vec![0xde, 0xad, 0xbe, 0xef]
    );
    let refused = session
        .observations(SelectionRequest::default())
        .err()
        .expect("WRAM mutation must block observation extraction");
    assert!(
        matches!(
            refused,
            EvidenceError::MutatedLineage
                | EvidenceError::UnverifiedEvidence(EvidenceLevel::Diverged)
                | EvidenceError::CodeGenerationMutated(_)
        ),
        "WRAM mutation must block unpatched observation extraction: {refused:?}"
    );
    let closed = session.close();
    assert!(closed.reaped && closed.detach_ok, "{closed:?}");

    // 4. SeedRng / Random positive & negative determinism oracles (fast 1-frame boot).
    let rng_cfg = MgbaLaunchConfig {
        boot_frames: 1,
        max_steps: 500_000,
        timeout_ms: 30_000,
        adapter: Some(adapter),
        ..MgbaLaunchConfig::default()
    };
    let mut rng_session = Session::<Gba, Mgba>::launch_mgba(&prog, &rom, &rng_cfg).expect("launch rng mgba");
    let rng_cp = rng_session.checkpoint().expect("rng checkpoint");
    let r0_id = parse_reg_name(MachineTarget::GBA, "r0").expect("r0");

    let call_seed_then_random = |session: &mut Session<Gba, Mgba>, seed_hex: &str| -> u64 {
        session.restore(rng_cp).expect("restore rng cp");
        // Disable REG_IME (0x04000208) so a pending VBlank/HBlank IRQ doesn't preempt the isolated call.
        session
            .write_memory(0x0400_0208, vec![0x00, 0x00])
            .expect("disable REG_IME");
        let seed_regs = parse_write_regs(
            MachineTarget::GBA,
            &BTreeMap::from([
                ("r0".to_owned(), seed_hex.to_owned()),
                ("sp".to_owned(), "0x03007f00".to_owned()),
                ("lr".to_owned(), "0x09fffff1".to_owned()),
                ("t".to_owned(), "0x1".to_owned()),
                ("pc".to_owned(), format!("{sym_seed_rng:#x}")),
            ]),
        )
        .expect("parse SeedRng regs");
        session.write_regs(seed_regs).expect("write SeedRng regs");
        let sret = session
            .run(RunUntil::Return(ReturnGoal::Abi))
            .expect("SeedRng return");
        assert!(matches!(sret.reason, StopReason::Returned(_)), "SeedRng return: {sret:?}");
        let rand_regs = parse_write_regs(
            MachineTarget::GBA,
            &BTreeMap::from([
                ("sp".to_owned(), "0x03007f00".to_owned()),
                ("lr".to_owned(), "0x09fffff1".to_owned()),
                ("t".to_owned(), "0x1".to_owned()),
                ("pc".to_owned(), format!("{sym_random:#x}")),
            ]),
        )
        .expect("parse Random regs");
        session.write_regs(rand_regs).expect("write Random regs");
        let rret = session
            .run(RunUntil::Return(ReturnGoal::Abi))
            .expect("Random return");
        assert!(matches!(rret.reason, StopReason::Returned(_)), "Random return: {rret:?}");
        let insp = session
            .inspect(StateQuery { regs: vec![r0_id], mem_spans: Vec::new() }, false)
            .expect("inspect r0");
        insp.snapshot.regs.get(&r0_id).expect("r0").low_u64()
    };

    let native_a1 = call_seed_then_random(&mut rng_session, "0x12345678");
    let native_a2 = call_seed_then_random(&mut rng_session, "0x12345678");
    assert_eq!(native_a1, native_a2, "same SeedRng seed must yield identical Random()");
    let native_b = call_seed_then_random(&mut rng_session, "0x87654321");
    assert_ne!(native_a1, native_b, "different SeedRng seeds must diverge Random()");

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
    // Read sRandCount after SeedRng -> Random (Random increments sRandCount by 1).
    let cnt_insp = rng_session
        .inspect(
            StateQuery {
                regs: Vec::new(),
                mem_spans: vec![MemSpanQuery::Absolute(
                    AddrSpan::new(sym_rand_count, 4).expect("sRandCount"),
                )],
            },
            false,
        )
        .expect("inspect sRandCount");
    let cnt_bytes = cnt_insp
        .snapshot
        .mem
        .read_exact(sym_rand_count, 4)
        .expect("sRandCount bytes");
    let pre_cnt = u32::from_le_bytes(cnt_bytes.try_into().expect("4 bytes")).wrapping_sub(1);
    let pre_cnt_hex = pre_cnt.to_le_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>();
    // SeedRng masks/stores the low 16-bit seed (`0x5678`, `0x4321`) into gRngValue.
    let lifted_a = eval_random("78560000", &pre_cnt_hex);
    let lifted_b = eval_random("21430000", &pre_cnt_hex);
    assert_eq!(lifted_a, native_a1, "lifted Random(0x5678) must match native mGBA");
    assert_eq!(lifted_b, native_b, "lifted Random(0x4321) must match native mGBA");
    assert_ne!(lifted_a, native_b, "mismatched seed must diverge lifted vs native");

    let rng_closed = rng_session.close();
    assert!(rng_closed.reaped && rng_closed.detach_ok, "{rng_closed:?}");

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
