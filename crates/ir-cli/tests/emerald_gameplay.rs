#![cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
//! Real headless multi-frame Pokémon Emerald gameplay replay suite.
//! Gated on `POKEEMERALD_DIR` (strictly required when `CUSTOM_IR_REQUIRE_LIVE=1`).
//! Zero guest source files are read; symbols are discovered from `pokeemerald.elf` only.

use std::{
    fs,
    io::{BufReader, BufWriter},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering},
    },
};

use arch_common::MachineTarget;
use ir_protocol::{
    AddrSpan, ImageContract, ImageDigest, MemSpanQuery, ObservableMachine, Placement, RegId,
    StateQuery, transport::TransportMachine,
};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_EWRAM_BASE: u64 = 0x0200_0000;
const GBA_EWRAM_SIZE: u64 = 0x0004_0000;
const GBA_IWRAM_BASE: u64 = 0x0300_0000;
const GBA_IWRAM_SIZE: u64 = 0x0000_8000;
static NONCE: AtomicU64 = AtomicU64::new(1);

#[path = "support/mcp_client.rs"]
mod mcp_client;
use mcp_client::McpClient;

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "ir_emerald_gameplay_{tag}_{}_{}",
            std::process::id(),
            NONCE.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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
                eprintln!("skipping emerald_gameplay: POKEEMERALD_DIR unset");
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
            let bin = Path::new(CLI);
            let adapter = std::env::var_os("CUSTOM_IR_MGBA_ADAPTER")
                .map(PathBuf::from)
                .unwrap_or_else(|| bin.parent().expect("bin dir").join("ir-mgba-adapter"));
            if !adapter.is_file() {
                panic!(
                    "POKEEMERALD_DIR is set but ir-mgba-adapter is missing at {}",
                    adapter.display()
                );
            }
            let probe_rom = std::env::temp_dir().join(format!(
                "ir-emerald-gp-probe-{}.gba",
                std::process::id()
            ));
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
                Err(e) => panic!("failed probing {}: {e}", adapter.display()),
            }
            Some((dir, rom, adapter))
        })
        .clone()
}

fn elf_sym_ram_unique(elf_bytes: &[u8], name: &str) -> (u64, u64) {
    let parsed = object::File::parse(elf_bytes).expect("parse pokeemerald.elf");
    let mut matches: Vec<(u64, u64)> = Vec::new();
    for s in parsed.symbols() {
        let addr = s.address();
        let size = s.size();
        let in_ram = addr.checked_add(size).is_some_and(|end| {
            (addr >= GBA_EWRAM_BASE && end <= GBA_EWRAM_BASE + GBA_EWRAM_SIZE)
                || (addr >= GBA_IWRAM_BASE && end <= GBA_IWRAM_BASE + GBA_IWRAM_SIZE)
        });
        if s.is_definition() && s.name() == Ok(name) && in_ram {
            let entry = (addr, size);
            if !matches.contains(&entry) {
                matches.push(entry);
            }
        }
    }
    assert_eq!(
        matches.len(),
        1,
        "expected exactly one RAM definition for {name}, found {matches:?}"
    );
    matches[0]
}

fn state_sha1_excluding_rtc(
    regs: &[(u16, u64)],
    iwram: &[u8],
    ewram: &[u8],
    rtc_off: usize,
    rtc_len: usize,
) -> [u8; 20] {
    // mGBA advances cartridge RTC from host wall-clock time because ir-mgba-adapter
    // does not yet pin an emulated RTC epoch. Zero only `sRtc` (`0x03000dc0`, 12 B)
    // while hashing all 21 CPU regs, remaining (32 KiB - 12 B) IWRAM, and first 16 KiB EWRAM.
    let mut masked_iwram = iwram.to_vec();
    masked_iwram[rtc_off..rtc_off + rtc_len].fill(0);
    state_sha1(regs, &masked_iwram, ewram)
}

fn write_gameplay_keys_file(path: &Path) {
    fs::write(
        path,
        "# Headless Emerald multi-frame gameplay input schedule\n\
         \n\
         200-220:Start  # skip intro / start\n\
         260-270:A      # advance title screen\n\
         320-335:A, 340-350:B\n\
         380-395:Down   # menu navigation\n\
         420-435:A      # confirm menu entry\n",
    )
    .expect("write gameplay.keys");
}

struct BootSnapshot {
    regs: Vec<(u16, u64)>,
    gmain: Vec<u8>,
    iwram: Vec<u8>,
    ewram: Vec<u8>,
}

fn snapshot_state_detail(
    adapter: &Path,
    rom: &Path,
    contract: &ImageContract,
    boot_frames: u32,
    keys_file: Option<&Path>,
    sym_gmain: u64,
) -> BootSnapshot {
    let mut cmd = Command::new(adapter);
    cmd.arg("--rom")
        .arg(rom)
        .args(["--boot-frames", &boot_frames.to_string(), "--max-steps", "500000"]);
    if let Some(kf) = keys_file {
        cmd.arg("--keys-file").arg(kf);
    }
    let child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn ir-mgba-adapter");
    let mut guard = ChildGuard::new(child);
    let child_ref = guard.0.as_mut().expect("child");
    let stdout = BufReader::new(child_ref.stdout.take().expect("stdout"));
    let stdin = BufWriter::new(child_ref.stdin.take().expect("stdin"));
    let mut wire = TransportMachine::connect(stdout, stdin, contract).expect("connect irpb v8");
    let regs: Vec<RegId> = (0u16..=20).map(RegId).collect();
    let snap = wire
        .snapshot(&StateQuery {
            regs,
            mem_spans: vec![
                MemSpanQuery::Absolute(AddrSpan::new(GBA_IWRAM_BASE, GBA_IWRAM_SIZE).expect("iwram")),
                MemSpanQuery::Absolute(AddrSpan::new(GBA_EWRAM_BASE, 0x4000).expect("ewram head")),
                MemSpanQuery::Absolute(AddrSpan::new(sym_gmain, 128).expect("gMain")),
            ],
        })
        .expect("snapshot booted state");
    let reg_vec: Vec<(u16, u64)> = snap.regs.iter().map(|(r, v)| (r.0, v.low_u64())).collect();
    let gmain = snap.mem.read_exact(sym_gmain, 128).expect("gMain bytes");
    let iwram = snap.mem.read_exact(GBA_IWRAM_BASE, GBA_IWRAM_SIZE).expect("iwram bytes");
    let ewram = snap.mem.read_exact(GBA_EWRAM_BASE, 0x4000).expect("ewram bytes");
    drop(wire);
    guard.wait_success();
    BootSnapshot { regs: reg_vec, gmain, iwram, ewram }
}

fn state_sha1(regs: &[(u16, u64)], iwram: &[u8], ewram: &[u8]) -> [u8; 20] {
    let mut digest_input = Vec::new();
    for &(r, v) in regs {
        digest_input.extend_from_slice(&r.to_le_bytes());
        digest_input.extend_from_slice(&v.to_le_bytes());
    }
    digest_input.extend_from_slice(iwram);
    digest_input.extend_from_slice(ewram);
    arch_common::image_sha1(&digest_input)
}

#[test]
fn emerald_multiframe_keys_file_replay_is_deterministic_and_alters_state() {
    let Some((dir, rom, adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let tmp = TempDirGuard::new("replay");
    let keys_path = tmp.path().join("emerald.keys");
    write_gameplay_keys_file(&keys_path);

    let rom_bytes = fs::read(&rom).expect("read rom");
    let rom_sha1 = arch_common::image_sha1(&rom_bytes);
    let elf_bytes = fs::read(dir.join("pokeemerald.elf")).expect("read elf");
    let (sym_gmain, _) = elf_sym_ram_unique(&elf_bytes, "gMain");
    let (sym_srtc, srtc_size) = elf_sym_ram_unique(&elf_bytes, "sRtc");
    assert_eq!(srtc_size, 12, "expected 12-byte sRtc buffer, got {srtc_size}");
    assert!(
        sym_srtc >= GBA_IWRAM_BASE && sym_srtc + srtc_size <= GBA_IWRAM_BASE + GBA_IWRAM_SIZE,
        "sRtc ({sym_srtc:#x}+{srtc_size}) must lie within IWRAM"
    );
    let rtc_off = usize::try_from(sym_srtc - GBA_IWRAM_BASE).expect("sRtc offset");
    let rtc_len = usize::try_from(srtc_size).expect("sRtc length");
    let contract = ImageContract {
        target: MachineTarget::GBA,
        sha1: ImageDigest(rom_sha1),
        placement: Placement {
            static_base: GBA_ROM_BASE,
            runtime_base: GBA_ROM_BASE,
            mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_bytes.len() as u64).expect("span")],
        },
    };

    let snap_a = snapshot_state_detail(&adapter, &rom, &contract, 450, Some(&keys_path), sym_gmain);
    let snap_b = snapshot_state_detail(&adapter, &rom, &contract, 450, Some(&keys_path), sym_gmain);
    let snap_idle = snapshot_state_detail(&adapter, &rom, &contract, 450, None, sym_gmain);

    let hash_a = state_sha1_excluding_rtc(&snap_a.regs, &snap_a.iwram, &snap_a.ewram, rtc_off, rtc_len);
    let hash_b = state_sha1_excluding_rtc(&snap_b.regs, &snap_b.iwram, &snap_b.ewram, rtc_off, rtc_len);
    let hash_idle = state_sha1_excluding_rtc(&snap_idle.regs, &snap_idle.iwram, &snap_idle.ewram, rtc_off, rtc_len);
    let rtc_bytes_diff = snap_a.iwram[rtc_off..rtc_off + rtc_len] != snap_b.iwram[rtc_off..rtc_off + rtc_len];
    eprintln!(
        "emerald 450-frame replay (21 regs + (32KiB-{rtc_len}B) IWRAM + 16KiB EWRAM): regs_eq={} gmain_eq={} non_rtc_sha1_eq={} rtc_wallclock_changed={rtc_bytes_diff}",
        snap_a.regs == snap_b.regs,
        snap_a.gmain == snap_b.gmain,
        hash_a == hash_b,
    );

    assert_eq!(snap_a.regs, snap_b.regs, "CPU registers must match across repeated 450-frame --keys-file replays");
    assert_eq!(snap_a.gmain, snap_b.gmain, "gMain bytes must match across repeated replays");
    assert_eq!(
        hash_a, hash_b,
        "repeated --keys-file replay over 450 frames must be deterministic outside wall-clock sRtc"
    );
    assert_ne!(
        hash_a, hash_idle,
        "450-frame --keys-file gameplay input must diverge from idle boot state"
    );
    assert_ne!(snap_a.gmain, snap_idle.gmain, "gMain bytes must reflect --keys-file inputs");
    let gmain_a = snap_a.gmain;

    // Verify `runtime session` starts cleanly with `keys_file` and matches CLI/adapter replay.
    let mut mcp = McpClient::start(&[
        "--real",
        "--checkout",
        dir.to_str().expect("utf8"),
        "--allow-live-runtime",
    ]);
    let start_raw = mcp.tool(
        "runtime_session_start",
        json!({
            "backend": "gba",
            "boot_frames": 450,
            "keys_file": keys_path.to_str().expect("utf8"),
            "max_steps": 500000,
            "timeout_ms": 30000
        }),
        false,
    );
    let started: Value = serde_json::from_str(start_raw["output"].as_str().expect("out")).expect("start json");
    let sid = started["session_id"].as_u64().expect("session_id");
    assert_eq!(started["backend"], "gba");
    assert_eq!(started["gba_scope"]["boot_frames"], 450);
    assert_eq!(started["gba_scope"]["savestate_bound"], false);

    let insp_raw = mcp.tool(
        "runtime_session_inspect",
        json!({"session_id": sid, "memory": [format!("{sym_gmain:#x}:128")]}),
        false,
    );
    let insp: Value = serde_json::from_str(insp_raw["output"].as_str().expect("out")).expect("insp json");
    let expected_hex: String = gmain_a.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        insp["memory"][0]["hex"].as_str(),
        Some(expected_hex.as_str()),
        "runtime_session_start with keys_file must match direct adapter replay"
    );
    mcp.tool("runtime_session_close", json!({"session_id": sid}), false);

    // Session negative controls.
    let err_both = mcp.tool(
        "runtime_session_start",
        json!({
            "backend": "gba",
            "keys": "0:A",
            "keys_file": keys_path.to_str().expect("utf8")
        }),
        true,
    );
    assert!(err_both["output"].as_str().expect("err").contains("not both"), "{err_both}");

    for empty_keys in ["", "   "] {
        let err_empty = mcp.tool(
            "runtime_session_start",
            json!({
                "backend": "gba",
                "keys": empty_keys
            }),
            true,
        );
        assert!(
            err_empty["output"].as_str().expect("err").contains("non-empty"),
            "{err_empty}"
        );
    }

    let err_state = mcp.tool(
        "runtime_session_start",
        json!({
            "backend": "gba",
            "state_path": tmp.path().join("missing.ss1").to_str().expect("utf8")
        }),
        true,
    );
    assert!(err_state["output"].as_str().expect("err").contains("state_path"), "{err_state}");

    let err_save = mcp.tool(
        "runtime_session_start",
        json!({
            "backend": "gba",
            "save_path": tmp.path().join("missing.sav").to_str().expect("utf8")
        }),
        true,
    );
    assert!(err_save["output"].as_str().expect("err").contains("save_path"), "{err_save}");

    let sym_link = tmp.path().join("link.keys");
    std::os::unix::fs::symlink(&keys_path, &sym_link).expect("symlink keys");
    let err_sym = mcp.tool(
        "runtime_session_start",
        json!({
            "backend": "gba",
            "keys_file": sym_link.to_str().expect("utf8")
        }),
        true,
    );
    assert!(err_sym["output"].as_str().expect("err").contains("symlink"), "{err_sym}");

    mcp.finish();
    assert_eq!(arch_common::image_sha1(&fs::read(&rom).expect("re-read rom")), rom_sha1);
}

#[test]
fn emerald_gameplay_trace_export_audit_and_mid_gameplay_diff_exec() {
    let Some((dir, _rom, adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let dir_s = dir.to_str().expect("utf8");
    let adapter_s = adapter.to_str().expect("utf8");
    let tmp = TempDirGuard::new("trace_diff");
    let keys_path = tmp.path().join("emerald.keys");
    write_gameplay_keys_file(&keys_path);
    let keys_s = keys_path.to_str().expect("utf8");

    // 1. Build Emerald index and audit live gameplay trace v2.
    let index_path = tmp.path().join("emerald.index");
    let idx_out = Command::new(CLI)
        .args([
            "inspect", "--real", "--checkout", dir_s,
            "--index-all", "--max-functions", "64",
            "--index-out", index_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("build emerald index");
    assert!(idx_out.status.success(), "{}", String::from_utf8_lossy(&idx_out.stderr));

    let trace_path = tmp.path().join("emerald_gameplay.trace.json");
    let probe_out = Command::new(CLI)
        .args([
            "runtime", "probe", "--real", dir_s,
            "--boot-frames", "450", "--keys-file", keys_s,
            "--index", index_path.to_str().expect("utf8"),
            "--plan-all", "--max-steps", "500000",
            "--trace-out", trace_path.to_str().expect("utf8"),
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("runtime probe --keys-file");
    assert!(
        probe_out.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&probe_out.stdout),
        String::from_utf8_lossy(&probe_out.stderr)
    );
    let probe_doc: Value = serde_json::from_slice(&probe_out.stdout).expect("probe json");
    assert!(probe_doc["event_count"].as_u64().unwrap_or(0) > 0, "expected real gameplay events: {probe_doc}");

    let audit_out = Command::new(CLI)
        .args([
            "trace-audit",
            index_path.to_str().expect("utf8"),
            trace_path.to_str().expect("utf8"),
            "--format", "json",
        ])
        .output()
        .expect("trace-audit");
    assert!(
        audit_out.status.success(),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&audit_out.stdout),
        String::from_utf8_lossy(&audit_out.stderr)
    );
    let audit_doc: Value = serde_json::from_slice(&audit_out.stdout).expect("audit json");
    assert_eq!(audit_doc["status"], "ok", "{audit_doc}");
    assert_eq!(audit_doc["counts"]["discrepancies"], 0, "{audit_doc}");
    assert_eq!(audit_doc["counts"]["ambiguous"], 0, "{audit_doc}");
    let matched_or_witnessed = audit_doc["counts"]["matched_closed"].as_u64().unwrap_or(0)
        + audit_doc["counts"]["matched_corroborated"].as_u64().unwrap_or(0)
        + audit_doc["counts"]["newly_witnessed_open"].as_u64().unwrap_or(0);
    assert!(
        matched_or_witnessed > 0,
        "expected trace-audit to match or witness at least one transfer edge: {audit_doc}"
    );

    // 2. Mid-gameplay diff-exec on real Emerald helper functions discovered from ELF symbols only.
    let elf_bytes = fs::read(dir.join("pokeemerald.elf")).expect("read elf");
    let (sym_rng_val, _) = elf_sym_ram_unique(&elf_bytes, "gRngValue");
    let (sym_rand_count, _) = elf_sym_ram_unique(&elf_bytes, "sRandCount");
    let de_rand = Command::new(CLI)
        .args([
            "runtime", "diff-exec", "--real", dir_s,
            "--symbol", "Random", "--force-entry",
            "--boot-frames", "450", "--keys-file", keys_s,
            "--max-steps", "500000",
            "--mem-abs", &format!("{sym_rng_val:#x}:4"),
            "--mem-abs", &format!("{sym_rand_count:#x}:4"),
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("diff-exec Random mid-gameplay");
    let de_rand_doc: Value = serde_json::from_slice(&de_rand.stdout).expect("diff-exec json");
    assert!(
        de_rand.status.success(),
        "stderr={} doc={de_rand_doc}",
        String::from_utf8_lossy(&de_rand.stderr)
    );
    assert_eq!(de_rand_doc["status"], "ExactMatch", "{de_rand_doc}");

    // Also verify `runtime diff-exec` on `SeedRng` mid-gameplay (filter RAM-resident `sUnknown`,
    // since the ELF also has a separate ROM symbol with the same local name).
    let (sym_unknown, _) = elf_sym_ram_unique(&elf_bytes, "sUnknown");
    let de_seed = Command::new(CLI)
        .args([
            "runtime", "diff-exec", "--real", dir_s,
            "--symbol", "SeedRng", "--force-entry",
            "--reg", "r0=0x1357",
            "--boot-frames", "450", "--keys-file", keys_s,
            "--max-steps", "500000",
            "--mem-abs", &format!("{sym_rng_val:#x}:4"),
            "--mem-abs", &format!("{sym_unknown:#x}:1"),
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("diff-exec SeedRng mid-gameplay");
    let de_seed_doc: Value = serde_json::from_slice(&de_seed.stdout).expect("diff-exec SeedRng json");
    assert!(
        de_seed.status.success(),
        "stderr={} doc={de_seed_doc}",
        String::from_utf8_lossy(&de_seed.stderr)
    );
    assert_eq!(de_seed_doc["status"], "ExactMatch", "{de_seed_doc}");

    // 3. Verify `runtime diverge --real --keys-file` forwards cleanly.
    let div_out = Command::new(CLI)
        .args([
            "runtime", "diverge", "--real", dir_s,
            "--boot-frames", "285", "--keys-file", keys_s,
            "--max-steps", "500000",
            "--watch", "gMain:64:w",
            "--keys-a", "0x0000", "--keys-b", "0x0001",
            "--adapter", adapter_s, "--format", "json",
        ])
        .output()
        .expect("diverge --keys-file");
    let div_doc: Value = serde_json::from_slice(&div_out.stdout).expect("diverge json");
    assert!(div_out.status.success(), "stderr={} doc={div_doc}", String::from_utf8_lossy(&div_out.stderr));
    assert_eq!(div_doc["status"], "Divergence", "{div_doc}");
}

#[test]
fn emerald_keys_file_and_state_negative_controls_fail_closed() {
    let Some((dir, _rom, adapter)) = locate_emerald_and_adapter() else {
        return;
    };
    let dir_s = dir.to_str().expect("utf8");
    let adapter_s = adapter.to_str().expect("utf8");
    let tmp = TempDirGuard::new("neg");

    let valid = tmp.path().join("valid.keys");
    write_gameplay_keys_file(&valid);
    let malformed = tmp.path().join("malformed.keys");
    fs::write(&malformed, "10-20\n").expect("write malformed");
    let inverted = tmp.path().join("inverted.keys");
    fs::write(&inverted, "50-10:Start\n").expect("write inverted");
    let unknown_btn = tmp.path().join("unknown_btn.keys");
    fs::write(&unknown_btn, "10:Turbo\n").expect("write unknown_btn");
    let symlink_keys = tmp.path().join("link.keys");
    std::os::unix::fs::symlink(&valid, &symlink_keys).expect("symlink");
    let missing_state = tmp.path().join("missing.ss1");
    let dummy_elf = tmp.path().join("dummy.elf");
    fs::write(&dummy_elf, b"").expect("write dummy elf");

    let run_probe = |extra: &[&str]| {
        Command::new(CLI)
            .args(["runtime", "probe", "--real", dir_s, "--adapter", adapter_s, "--max-steps", "100"])
            .args(extra)
            .output()
            .expect("run negative control")
    };

    for (label, extra, needle) in [
        ("malformed", vec!["--keys-file", malformed.to_str().expect("utf8")], "line 1"),
        ("inverted", vec!["--keys-file", inverted.to_str().expect("utf8")], "inverted"),
        ("unknown_btn", vec!["--keys-file", unknown_btn.to_str().expect("utf8")], "Turbo"),
        ("both", vec!["--keys", "0:A", "--keys-file", valid.to_str().expect("utf8")], "not both"),
        ("missing_state", vec!["--state", missing_state.to_str().expect("utf8")], "--state"),
        ("symlink", vec!["--keys-file", symlink_keys.to_str().expect("utf8")], "symlink"),
    ] {
        let out = run_probe(&extra);
        assert!(!out.status.success(), "{label}: expected non-zero exit");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "{label}: expected {needle:?} in stderr: {stderr}");
    }

    // GBA-only flags must all be rejected cleanly on Linux ELF backend.
    for (flag, val) in [
        ("--save", valid.to_str().expect("utf8")),
        ("--state", valid.to_str().expect("utf8")),
        ("--keys", "0:A"),
        ("--keys-file", valid.to_str().expect("utf8")),
    ] {
        let linux_out = Command::new(CLI)
            .args([
                "runtime", "probe",
                "--elf", dummy_elf.to_str().expect("utf8"),
                flag, val,
            ])
            .output()
            .expect("linux gba-only flag rejection");
        assert!(!linux_out.status.success(), "linux {flag} must fail closed");
        let linux_err = String::from_utf8_lossy(&linux_out.stderr);
        assert!(linux_err.contains("GBA"), "unexpected linux rejection for {flag}: {linux_err}");
    }
}
