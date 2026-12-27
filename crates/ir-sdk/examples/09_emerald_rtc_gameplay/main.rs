//! Example 09: GBA checked RTC epochs, exclusive key sources, and live Emerald replay.
//!
//! Validates [`RtcEpoch`] bounds (`946_684_800..=4_030_862_011`), mutually
//! exclusive [`KeysSource`] (`Inline` vs `File`), distinct [`GbaSaveRamInput`]
//! and [`GbaStateInput`] handles, and pinned-RTC `TZ=UTC0` / `TZDIR=/dev/null`
//! isolation on a portable synthetic GBA ROM fixture in default CI.
//!
//! When `POKEEMERALD_DIR` and `MGBA_BUILD_DIR` (or `CUSTOM_IR_REQUIRE_LIVE=1`)
//! are set, also runs real headless `ir-mgba-adapter` Emerald gameplay replay
//! verifying byte-for-byte repeatable unmasked 32 KiB IWRAM + 16 KiB EWRAM +
//! 21 CPU register determinism across identical runs and divergence on idle
//! input or a different RTC epoch. Zero guest source files are read.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 09_emerald_rtc_gameplay
//! ```

#![forbid(unsafe_code)]

#[cfg(feature = "live")]
mod app {
use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use ir_image::AdmissionPolicy;
use ir_protocol::{AddrSpan, ImageDigest, MemSpanQuery, RegId, StateQuery};
use ir_sdk::{
    live::{
        GbaSaveRamInput, GbaStateInput, GdbTargetSpec, KeysSource, MGBA_ADAPTER, MGBA_ADAPTER_ENV,
        Mgba, MgbaLaunchConfig, RTC_EPOCH_MAX, RTC_EPOCH_MIN, RtcEpoch, Session,
        mgba::{adapter_command, parse_gba_key_mask},
        process::locate_named,
    },
    prelude::*,
};

const GBA_IWRAM_BASE: u64 = 0x0300_0000;
const GBA_IWRAM_SIZE: u64 = 0x0000_8000;
const GBA_EWRAM_BASE: u64 = 0x0200_0000;
const GBA_EWRAM_HEAD: u64 = 0x0000_4000;
const SAMPLE_RTC_EPOCH: i64 = 1_710_053_999;
const ALT_RTC_EPOCH: i64 = 946_684_800;
const REPLAY_FRAMES: u32 = 450;
const REPLAY_MAX_STEPS: u64 = 500_000;

static DIR_NONCE: AtomicU64 = AtomicU64::new(1);

/// Exclusive `0o700` RAII temporary directory (no predictable `remove_dir_all`).
pub struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    /// Create a fresh owner-only temporary directory under `std::env::temp_dir()`.
    pub fn new(tag: &str) -> Result<Self> {
        #[cfg(unix)]
        use std::os::unix::fs::DirBuilderExt;

        let base = std::env::temp_dir();
        for _ in 0..32 {
            let nonce = DIR_NONCE.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let candidate = base.join(format!(
                "ir-sdk-ex09-{tag}-{}-{nonce}-{nanos}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(&candidate) {
                Ok(()) => return Ok(Self { path: candidate }),
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => {
                    return Err(SdkError::io(candidate.display().to_string(), err));
                }
            }
        }
        Err(SdkError::analysis("failed to allocate exclusive temp directory"))
    }

    /// Borrow the directory path.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Summary verified by `crates/ir-sdk/tests/live_sessions.rs`.
#[derive(Debug, Eq, PartialEq)]
pub struct ScenarioSummary {
    /// Whether `< RTC_EPOCH_MIN` and `> RTC_EPOCH_MAX` were rejected.
    pub invalid_epochs_rejected: bool,
    /// Whether boundary and mid-range valid epochs succeeded.
    pub valid_epochs_accepted: bool,
    /// Whether `adapter_command` pinned `TZ=UTC0` and `TZDIR=/dev/null` only for RTC runs.
    pub rtc_env_isolated: bool,
    /// Whether inline and file `KeysSource` validation behaved cleanly.
    pub keys_source_ok: bool,
    /// Whether `GbaSaveRamInput` and `GbaStateInput` distinct wrappers validated regular files.
    pub state_inputs_ok: bool,
    /// Whether synthetic GBA ROM GDB target specs excluded the GPIO/RTC MMIO window.
    pub gpio_window_excluded: bool,
    /// Whether live Emerald mGBA replay ran.
    pub live_emerald_ran: bool,
    /// Whether two identical live Emerald replays matched byte-for-byte (32 KiB IWRAM + 16 KiB EWRAM + 21 regs).
    pub live_deterministic: bool,
    /// Whether omitting gameplay keys diverged from the scripted run.
    pub live_idle_diverged: bool,
    /// Whether changing only `RtcEpoch` diverged from the baseline epoch run.
    pub live_epoch_diverged: bool,
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

fn build_synthetic_gba_rom() -> Vec<u8> {
    let mut rom = vec![0u8; 0x200];
    // Minimal ARM branch-to-self entry (`b .`).
    rom[0..4].copy_from_slice(&0xeaff_fffe_u32.to_le_bytes());
    rom
}

fn write_gameplay_keys(path: &Path) -> Result<()> {
    fs::write(
        path,
        "# Headless Emerald multi-frame gameplay input schedule\n\
         200-220:Start\n\
         260-270:A\n\
         320-335:A, 340-350:B\n\
         380-395:Down\n\
         420-435:A\n",
    )
    .map_err(|e| SdkError::io(path.display().to_string(), e))
}

fn snapshot_emerald_state(
    program: &Program<Gba>,
    rom_path: &Path,
    adapter: &Path,
    epoch: RtcEpoch,
    keys: Option<KeysSource>,
) -> Result<ImageDigest> {
    let cfg = MgbaLaunchConfig {
        boot_frames: REPLAY_FRAMES,
        rtc_epoch: Some(epoch),
        keys,
        max_steps: REPLAY_MAX_STEPS,
        timeout_ms: 30_000,
        adapter: Some(adapter.to_path_buf()),
        forward_stderr: false,
        ..MgbaLaunchConfig::default()
    };
    let mut session = Session::<Gba, Mgba>::launch_mgba(program, rom_path, &cfg)?;
    let regs: Vec<RegId> = (0u16..=20).map(RegId).collect();
    let iwram_span =
        AddrSpan::new(GBA_IWRAM_BASE, GBA_IWRAM_SIZE).map_err(|e| SdkError::analysis(e.to_string()))?;
    let ewram_span =
        AddrSpan::new(GBA_EWRAM_BASE, GBA_EWRAM_HEAD).map_err(|e| SdkError::analysis(e.to_string()))?;
    let snap = session.inspect(
        StateQuery {
            regs,
            mem_spans: vec![
                MemSpanQuery::Absolute(iwram_span),
                MemSpanQuery::Absolute(ewram_span),
            ],
        },
        false,
    )?;
    let iwram = snap
        .snapshot
        .mem
        .read_exact(GBA_IWRAM_BASE, GBA_IWRAM_SIZE)
        .map_err(|e| SdkError::analysis(format!("missing IWRAM span {e:?}")))?;
    let ewram = snap
        .snapshot
        .mem
        .read_exact(GBA_EWRAM_BASE, GBA_EWRAM_HEAD)
        .map_err(|e| SdkError::analysis(format!("missing EWRAM span {e:?}")))?;
    let closed = session.close();
    if !closed.reaped || !closed.detach_ok {
        return Err(SdkError::analysis(format!(
            "mGBA session cleanup failed: {closed:?}"
        )));
    }
    if snap.snapshot.regs.len() != 21 || iwram.len() != 32 * 1024 || ewram.len() != 16 * 1024 {
        return Err(SdkError::analysis("unexpected Emerald snapshot dimensions"));
    }
    let mut input = Vec::with_capacity(21 * 10 + iwram.len() + ewram.len());
    for (r, v) in &snap.snapshot.regs {
        input.extend_from_slice(&r.0.to_le_bytes());
        input.extend_from_slice(&v.low_u64().to_le_bytes());
    }
    input.extend_from_slice(&iwram);
    input.extend_from_slice(&ewram);
    Ok(ImageDigest(arch_common::image_sha1(&input)))
}

/// Run the portable GBA contract checks and (when configured) live Emerald replay.
pub fn run_scenario(work_dir: &Path) -> Result<ScenarioSummary> {
    // 1. Checked RTC epoch bounds.
    let invalid_epochs_rejected = RtcEpoch::new(RTC_EPOCH_MIN - 1).is_err()
        && RtcEpoch::new(RTC_EPOCH_MAX + 1).is_err();
    let valid_min = RtcEpoch::new(RTC_EPOCH_MIN)?;
    let valid_sample = RtcEpoch::new(SAMPLE_RTC_EPOCH)?;
    let valid_max = RtcEpoch::new(RTC_EPOCH_MAX)?;
    let valid_epochs_accepted = valid_min.get() == 946_684_800
        && valid_sample.get() == SAMPLE_RTC_EPOCH
        && valid_max.get() == 4_030_862_011;

    // 2. Pinned-RTC command environment discipline.
    let pinned_cmd = adapter_command(Path::new("ir-mgba-adapter"), Path::new("cart.gba"), Some(valid_sample));
    let unpinned_cmd = adapter_command(Path::new("ir-mgba-adapter"), Path::new("cart.gba"), None);
    let expected_tzdir = cfg!(unix).then_some(OsStr::new("/dev/null"));
    let rtc_env_isolated = pinned_cmd
        .get_envs()
        .any(|(k, v)| k == "TZ" && v == Some(OsStr::new("UTC0")))
        && pinned_cmd
            .get_envs()
            .any(|(k, v)| k == "TZDIR" && v == expected_tzdir)
        && !unpinned_cmd
            .get_envs()
            .any(|(k, _)| k == "TZ" || k == "TZDIR");

    // 3. Mutually exclusive KeysSource + distinct Save RAM vs Save State input types.
    let keys_path = work_dir.join("emerald.keys");
    write_gameplay_keys(&keys_path)?;
    let inline_keys = KeysSource::Inline("10:Start,20-24:A+B".to_owned());
    let file_keys = KeysSource::File(keys_path.clone());
    inline_keys.validate()?;
    file_keys.validate()?;
    let keys_source_ok = parse_gba_key_mask("A+Start")? == ((1 << 0) | (1 << 3))
        && KeysSource::Inline("   ".to_owned()).validate().is_err();

    let save_path = work_dir.join("sample.sav");
    let state_path = work_dir.join("sample.ss1");
    fs::write(&save_path, [0u8; 64]).map_err(|e| SdkError::io(save_path.display().to_string(), e))?;
    fs::write(&state_path, [0u8; 64]).map_err(|e| SdkError::io(state_path.display().to_string(), e))?;
    let save_in = GbaSaveRamInput::new(save_path)?;
    let state_in = GbaStateInput::new(state_path)?;
    let state_inputs_ok = save_in.as_path() != state_in.as_path();

    // 4. Synthetic GBA ROM admission and GPIO/RTC MMIO window exclusion.
    let synth_rom = build_synthetic_gba_rom();
    let synth_program =
        Program::<Gba>::from_gba_bytes(synth_rom, None, AdmissionPolicy::AllowRawCartridge)?;
    let synth_spec = GdbTargetSpec::from_gba(&synth_program, work_dir.join("synth.gba"))?;
    let gpio_window_excluded = synth_spec.exec_spans.iter().all(|s| {
        let end = s.static_va.saturating_add(s.len);
        end <= gba_image::HEADER_END || s.static_va >= gba_image::FOLDABLE_START
    });

    // 5. Optional (or required under CUSTOM_IR_REQUIRE_LIVE=1) live Emerald replay.
    let emerald_dir = std::env::var_os("POKEEMERALD_DIR").map(PathBuf::from);
    let mgba_build_dir = std::env::var_os("MGBA_BUILD_DIR");
    let (live_emerald_ran, live_deterministic, live_idle_diverged, live_epoch_diverged) =
        match (emerald_dir, mgba_build_dir.is_some()) {
            (Some(dir), true) => {
                let rom_path = dir.join("pokeemerald.gba");
                if !rom_path.is_file() {
                    return Err(SdkError::invalid_argument(format!(
                        "POKEEMERALD_DIR missing pokeemerald.gba: {}",
                        rom_path.display()
                    )));
                }
                let adapter = locate_named(MGBA_ADAPTER, MGBA_ADAPTER_ENV, None)?;
                let program = Program::<Gba>::open_gba(&rom_path, None)?;
                let hash_a = snapshot_emerald_state(
                    &program,
                    &rom_path,
                    &adapter,
                    valid_sample,
                    Some(KeysSource::File(keys_path.clone())),
                )?;
                let hash_b = snapshot_emerald_state(
                    &program,
                    &rom_path,
                    &adapter,
                    valid_sample,
                    Some(KeysSource::File(keys_path.clone())),
                )?;
                let hash_idle =
                    snapshot_emerald_state(&program, &rom_path, &adapter, valid_sample, None)?;
                let hash_alt_epoch = snapshot_emerald_state(
                    &program,
                    &rom_path,
                    &adapter,
                    RtcEpoch::new(ALT_RTC_EPOCH)?,
                    Some(KeysSource::File(keys_path)),
                )?;
                (
                    true,
                    hash_a == hash_b,
                    hash_a != hash_idle,
                    hash_a != hash_alt_epoch,
                )
            }
            _ if require_live() => {
                return Err(SdkError::analysis(
                    "CUSTOM_IR_REQUIRE_LIVE=1 requires both POKEEMERALD_DIR and MGBA_BUILD_DIR",
                ));
            }
            _ => (false, false, false, false),
        };

    Ok(ScenarioSummary {
        invalid_epochs_rejected,
        valid_epochs_accepted,
        rtc_env_isolated,
        keys_source_ok,
        state_inputs_ok,
        gpio_window_excluded,
        live_emerald_ran,
        live_deterministic,
        live_idle_diverged,
        live_epoch_diverged,
    })
}

pub fn main() -> Result<()> {
    let dir = PrivateTempDir::new("main")?;
    let summary = run_scenario(dir.path())?;
    println!("{summary:#?}");
    assert!(summary.invalid_epochs_rejected);
    assert!(summary.valid_epochs_accepted);
    assert!(summary.rtc_env_isolated);
    assert!(summary.keys_source_ok);
    assert!(summary.state_inputs_ok);
    assert!(summary.gpio_window_excluded);
    if summary.live_emerald_ran {
        assert!(summary.live_deterministic);
        assert!(summary.live_idle_diverged);
        assert!(summary.live_epoch_diverged);
    }
    Ok(())
}
}

#[cfg(feature = "live")]
#[allow(unused_imports)]
pub use app::{PrivateTempDir, ScenarioSummary, run_scenario};

#[cfg(feature = "live")]
fn main() -> ir_sdk::Result<()> {
    app::main()
}

#[cfg(not(feature = "live"))]
fn main() {
    eprintln!("enable the `live` feature to run example 09_emerald_rtc_gameplay");
}
