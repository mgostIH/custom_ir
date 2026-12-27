//! Headless mGBA / Game Boy Advance runtime orchestration (`ir-mgba-adapter`).
//!
//! # GBA-Only Types & Honest State Separation
//!
//! - [`RtcEpoch`] validates UTC Unix seconds in
//!   [`RTC_EPOCH_RANGE`] (`946_684_800..=4_030_862_011`), matching `MgbaConfig`
//!   so every `u32` frame stays inside `2000..=2099`.
//! - [`KeysSource`] enforces at compile time that callers supply either an
//!   inline key schedule OR a keys file, never both.
//! - Three distinct state concepts are kept strictly separate:
//!   1. [`GbaSaveRamInput`]: private battery/flash save RAM copy loaded on boot
//!      (never written back).
//!   2. [`GbaStateInput`]: input emulator save-state file restored after loading
//!      save RAM. `IRPB v8` exposes no save-state export RPC.
//!   3. In-session reversible checkpoints ([`CheckpointId`]) created via
//!      [`Session::checkpoint`], restored via [`Session::restore`], and released
//!      via [`Session::release_checkpoint`].
//! - [`adapter_command`] sets `TZ=UTC0` and (on Unix) `TZDIR=/dev/null` only for
//!   pinned-RTC launches, cooperating with `ir-mgba-adapter`'s single-hop
//!   `AT_SECURE` `IR_MGBA_RTC_REEXEC=1` safeguard.
//!
//! When the `gba-replay` Cargo feature is enabled, this module also exposes
//! verified trace replay (`gba-replay`) and Emerald button-branch solving
//! (`emerald-save`).

use std::{
    collections::BTreeMap,
    ops::RangeInclusive,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_image::PatchSet;
use ir_protocol::{
    AddrSpan, ImageContract, ImageDigest, PRIMARY_INPUT_PORT, Placement, StateDelta,
};
use ir_runtime::journal::{BranchId, Sequence};
use serde::{Deserialize, Serialize};

#[cfg(unix)]
use super::process::{AdapterProcess, MGBA_ADAPTER, MGBA_ADAPTER_ENV, locate_named};
use super::{
    process::validate_no_symlink_regular_file,
    session::{
        MAX_STEPS, Mgba, Session, admit_program_copy, build_session, is_fatal_transport_error,
    },
};
use crate::{
    error::{Result, SdkError},
    program::Program,
    target::Gba,
};

/// Minimum valid pinned RTC UTC Unix timestamp (`2000-01-01T00:00:00Z`).
pub const RTC_EPOCH_MIN: i64 = 946_684_800;
/// Maximum valid pinned RTC UTC Unix timestamp reserving every `u32` frame inside `2000..=2099`.
pub const RTC_EPOCH_MAX: i64 = 4_102_444_799 - u32::MAX as i64 / 60;
const _: () = assert!(RTC_EPOCH_MAX == 4_030_862_011);

/// Inclusive range of valid pinned RTC epochs (`946_684_800..=4_030_862_011`).
pub const RTC_EPOCH_RANGE: RangeInclusive<i64> = RTC_EPOCH_MIN..=RTC_EPOCH_MAX;

/// Maximum accepted GBA battery/flash save RAM input file size (1 MiB).
pub const MAX_GBA_SAVE_BYTES: usize = 1024 * 1024;
/// Maximum accepted GBA emulator input save-state file size (16 MiB).
pub const MAX_GBA_STATE_BYTES: usize = 16 * 1024 * 1024;
/// Maximum accepted GBA key schedule file size (4 MiB).
pub const MAX_GBA_KEYS_FILE_BYTES: usize = 4 * 1024 * 1024;
/// Maximum boot frames accepted by interactive mGBA sessions (30 minutes at 60 fps).
pub const MAX_GBA_BOOT_FRAMES: u32 = 108_000;
/// Default execution step limit for mGBA runs.
pub const DEFAULT_GBA_STEPS: u64 = 200_000;
/// Default per-operation timeout (milliseconds) for mGBA sessions.
pub const DEFAULT_GBA_TIMEOUT_MS: u64 = 15_000;
/// Maximum per-operation timeout (milliseconds) for mGBA sessions.
pub const MAX_GBA_TIMEOUT_MS: u64 = 60_000;

const GBA_ROM_BASE: u64 = 0x0800_0000;

/// Validated pinned UTC Unix timestamp for GBA GPIO RTC emulation.
///
/// Only constructible inside [`RTC_EPOCH_RANGE`] (`946_684_800..=4_030_862_011`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RtcEpoch(i64);

impl RtcEpoch {
    /// Validate `epoch` against [`RTC_EPOCH_RANGE`].
    pub fn new(epoch: i64) -> Result<Self> {
        if !RTC_EPOCH_RANGE.contains(&epoch) {
            return Err(SdkError::invalid_argument(format!(
                "rtc_epoch must be in {RTC_EPOCH_RANGE:?}"
            )));
        }
        Ok(Self(epoch))
    }

    /// Return the validated UTC Unix timestamp in seconds.
    pub const fn get(self) -> i64 {
        self.0
    }
}

impl TryFrom<i64> for RtcEpoch {
    type Error = SdkError;

    fn try_from(value: i64) -> Result<Self> {
        Self::new(value)
    }
}

/// Mutually exclusive source for scheduled GBA button inputs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KeysSource {
    /// Inline button mask or frame schedule (for example `"10:Start,20-24:A+B"`).
    Inline(String),
    /// Path to a regular UTF-8 key-schedule file (no symlinks, up to 4 MiB).
    File(PathBuf),
}

impl KeysSource {
    /// Validate basic non-empty, NUL-free constraints before spawning `ir-mgba-adapter`.
    pub fn validate(&self) -> Result<()> {
        self.validate_with_label("keys", "--keys-file")
    }

    /// Like [`Self::validate`], using caller-supplied diagnostic field labels.
    pub fn validate_with_label(&self, inline_label: &str, file_label: &str) -> Result<()> {
        match self {
            Self::Inline(spec) => {
                if spec.trim().is_empty() || spec.contains('\0') {
                    return Err(SdkError::invalid_argument(format!(
                        "{inline_label} must be non-empty and contain no NUL bytes"
                    )));
                }
                Ok(())
            }
            Self::File(path) => {
                let s = path.as_os_str();
                if s.is_empty() || s.to_string_lossy().contains('\0') {
                    return Err(SdkError::invalid_argument(format!(
                        "{file_label} must be non-empty and contain no NUL bytes"
                    )));
                }
                validate_no_symlink_regular_file(path, MAX_GBA_KEYS_FILE_BYTES, file_label)
            }
        }
    }
}

/// Path to a private GBA battery/flash save RAM input file (up to 1 MiB).
///
/// Distinct from [`GbaStateInput`] (emulator save-state input) and in-session
/// reversible checkpoints. `ir-mgba-adapter` loads a private copy and never
/// writes back to this file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GbaSaveRamInput(PathBuf);

impl GbaSaveRamInput {
    /// Validate and wrap a save RAM input file path.
    pub fn new(path: PathBuf) -> Result<Self> {
        Self::new_with_label(path, "--save")
    }

    /// Like [`Self::new`], using a caller-supplied diagnostic field label.
    pub fn new_with_label(path: PathBuf, label: &str) -> Result<Self> {
        if path.as_os_str().is_empty() || path.to_string_lossy().contains('\0') {
            return Err(SdkError::invalid_argument(format!(
                "{label} must be non-empty and contain no NUL bytes"
            )));
        }
        validate_no_symlink_regular_file(&path, MAX_GBA_SAVE_BYTES, label)?;
        Ok(Self(path))
    }

    /// Borrow the underlying path.
    pub fn path(&self) -> &Path {
        &self.0
    }

    /// Borrow the underlying path.
    pub fn as_path(&self) -> &Path {
        &self.0
    }
}

/// Path to an input GBA emulator save-state file (up to 16 MiB).
///
/// Distinct from [`GbaSaveRamInput`] and in-session reversible checkpoints.
/// Restored after loading any save RAM input. Note that `IRPB v8` does not
/// implement a save-state export RPC.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GbaStateInput(PathBuf);

impl GbaStateInput {
    /// Validate and wrap an input emulator save-state file path.
    pub fn new(path: PathBuf) -> Result<Self> {
        Self::new_with_label(path, "--state")
    }

    /// Like [`Self::new`], using a caller-supplied diagnostic field label.
    pub fn new_with_label(path: PathBuf, label: &str) -> Result<Self> {
        if path.as_os_str().is_empty() || path.to_string_lossy().contains('\0') {
            return Err(SdkError::invalid_argument(format!(
                "{label} must be non-empty and contain no NUL bytes"
            )));
        }
        validate_no_symlink_regular_file(&path, MAX_GBA_STATE_BYTES, label)?;
        Ok(Self(path))
    }

    /// Borrow the underlying path.
    pub fn path(&self) -> &Path {
        &self.0
    }

    /// Borrow the underlying path.
    pub fn as_path(&self) -> &Path {
        &self.0
    }
}

/// Launch options exclusive to GBA / headless mGBA sessions.
#[derive(Clone, Debug)]
pub struct MgbaLaunchConfig {
    /// Frames advanced before serving requests (`0..=MAX_GBA_BOOT_FRAMES`).
    pub boot_frames: u32,
    /// Optional pinned UTC Unix epoch for Game Pak GPIO RTC emulation.
    pub rtc_epoch: Option<RtcEpoch>,
    /// Optional private battery/flash save RAM input copy (never written back).
    pub save_ram: Option<GbaSaveRamInput>,
    /// Optional input emulator save-state restored after loading save RAM.
    pub initial_state: Option<GbaStateInput>,
    /// Optional mutually exclusive inline key schedule or key-schedule file.
    pub keys: Option<KeysSource>,
    /// Maximum steps permitted per run (`1..=MAX_STEPS`).
    pub max_steps: u64,
    /// Per-operation timeout in milliseconds (`1..=MAX_GBA_TIMEOUT_MS`).
    pub timeout_ms: u64,
    /// Optional explicit path to `ir-mgba-adapter`.
    pub adapter: Option<PathBuf>,
    /// Whether to forward adapter stderr tail on close.
    pub forward_stderr: bool,
}

impl Default for MgbaLaunchConfig {
    fn default() -> Self {
        Self {
            boot_frames: 0,
            rtc_epoch: None,
            save_ram: None,
            initial_state: None,
            keys: None,
            max_steps: DEFAULT_GBA_STEPS,
            timeout_ms: DEFAULT_GBA_TIMEOUT_MS,
            adapter: None,
            forward_stderr: false,
        }
    }
}

/// Explicit replay scope metadata attached to an mGBA session.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct MgbaReplayScope {
    /// Boot frames executed before serving requests.
    pub boot_frames: u32,
    /// Pinned UTC Unix epoch seconds, if supplied.
    pub rtc_epoch: Option<i64>,
    /// Per-run step limit.
    pub max_steps: u64,
    /// Whether BIOS boot was skipped.
    pub skip_bios: bool,
    /// Whether hardware interrupts were suppressed.
    pub interrupts_suppressed: bool,
    /// Whether SWI handlers were suppressed on return.
    pub swi_suppressed_on_return: bool,
    /// Whether an input emulator save-state was loaded on boot.
    pub savestate_bound: bool,
    /// Lowercase SHA-1 digest of the booted ROM image.
    pub rom_sha1: String,
}

/// Build the `ir-mgba-adapter` command line for `rom`, isolating timezone env
/// variables only for pinned-RTC runs.
///
/// On Unix, pinned-RTC runs set `TZ=UTC0` and `TZDIR=/dev/null` so mGBA's
/// `localtime_r` conversion is deterministic while leaving unpinned runs
/// untouched. `ir-mgba-adapter` also guards against `AT_SECURE` stripping
/// `TZDIR` with a single-hop `IR_MGBA_RTC_REEXEC=1` restart check.
pub fn adapter_command(adapter: &Path, rom: &Path, rtc_epoch: Option<RtcEpoch>) -> Command {
    let mut cmd = Command::new(adapter);
    cmd.arg("--rom").arg(rom);
    if let Some(epoch) = rtc_epoch {
        cmd.env("TZ", "UTC0")
            .arg("--rtc-epoch")
            .arg(epoch.get().to_string());
        #[cfg(unix)]
        cmd.env("TZDIR", "/dev/null");
        #[cfg(not(unix))]
        cmd.env_remove("TZDIR");
    }
    cmd
}

/// Parse a GBA key mask string (`None`, `0x0..=0x3ff`, or `A+B+Start+...`).
pub fn parse_gba_key_mask(text: &str) -> Result<u64> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("none") || trimmed == "0" {
        return Ok(0);
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        let val = u64::from_str_radix(hex, 16)
            .map_err(|_| SdkError::invalid_argument(format!("invalid hex key mask `{trimmed}`")))?;
        if val & !0x3ff != 0 {
            return Err(SdkError::invalid_argument(format!(
                "GBA key mask out of range (max 0x3ff): `{trimmed}`"
            )));
        }
        return Ok(val);
    }
    let mut mask = 0u64;
    for part in trimmed.split(['+', '|']) {
        let bit = match part.trim().to_ascii_lowercase().as_str() {
            "" | "none" => 0,
            "a" => 1 << 0,
            "b" => 1 << 1,
            "select" | "sel" => 1 << 2,
            "start" => 1 << 3,
            "right" => 1 << 4,
            "left" => 1 << 5,
            "up" => 1 << 6,
            "down" => 1 << 7,
            "r" => 1 << 8,
            "l" => 1 << 9,
            other => {
                return Err(SdkError::invalid_argument(format!(
                    "unknown GBA key `{other}`; use None, a 0x mask up to 0x3ff, or join A, B, Start, Select, Up, Down, Left, Right, L and R with +"
                )));
            }
        };
        mask |= bit;
    }
    Ok(mask)
}

/// Build the `IRPB v8` contract for an admitted GBA ROM image.
pub fn build_gba_contract(program: &Program<Gba>) -> Result<ImageContract> {
    let sha1: ImageDigest = program
        .digest()
        .parse()
        .map_err(|e: ir_protocol::RuntimeError| SdkError::analysis(e.to_string()))?;
    let len = program.source_bytes().len() as u64;
    let span = AddrSpan::new(GBA_ROM_BASE, len)
        .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
    Ok(ImageContract {
        target: MachineTarget::GBA,
        sha1,
        placement: Placement {
            static_base: GBA_ROM_BASE,
            runtime_base: GBA_ROM_BASE,
            mapping_spans: vec![span],
        },
    })
}

/// Spawn and handshake a headless `ir-mgba-adapter` process using `config`.
#[cfg(unix)]
pub fn open_mgba_process(
    rom_path: &Path,
    expected: &ImageContract,
    config: &MgbaLaunchConfig,
) -> Result<(AdapterProcess, u64)> {
    if config.max_steps == 0 || config.max_steps > MAX_STEPS {
        return Err(SdkError::invalid_argument(format!(
            "max_steps must be in 1..={MAX_STEPS}"
        )));
    }
    if config.boot_frames > MAX_GBA_BOOT_FRAMES {
        return Err(SdkError::invalid_argument(format!(
            "boot_frames must be <= {MAX_GBA_BOOT_FRAMES}"
        )));
    }
    if config.timeout_ms == 0 || config.timeout_ms > MAX_GBA_TIMEOUT_MS {
        return Err(SdkError::invalid_argument(format!(
            "timeout_ms must be in 1..={MAX_GBA_TIMEOUT_MS}"
        )));
    }
    let adapter_path = locate_named(MGBA_ADAPTER, MGBA_ADAPTER_ENV, config.adapter.as_deref())?;
    let deadline = Instant::now() + Duration::from_millis(config.timeout_ms);
    let mut cmd = adapter_command(&adapter_path, rom_path, config.rtc_epoch);
    if let Some(save) = &config.save_ram {
        validate_no_symlink_regular_file(save.as_path(), MAX_GBA_SAVE_BYTES, "--save")?;
        cmd.arg("--save").arg(save.as_path());
    }
    if let Some(state) = &config.initial_state {
        validate_no_symlink_regular_file(state.as_path(), MAX_GBA_STATE_BYTES, "--state")?;
        cmd.arg("--state").arg(state.as_path());
    }
    if config.boot_frames > 0 {
        cmd.arg("--boot-frames").arg(config.boot_frames.to_string());
    }
    if let Some(keys) = &config.keys {
        keys.validate()?;
        match keys {
            KeysSource::Inline(spec) => {
                cmd.arg("--keys").arg(spec);
            }
            KeysSource::File(path) => {
                cmd.arg("--keys-file").arg(path);
            }
        }
    }
    cmd.arg("--max-steps").arg(config.max_steps.to_string());
    let mut proc = AdapterProcess::start_command(cmd, deadline, expected)
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    proc.set_forward_stderr(config.forward_stderr);
    Ok((proc, config.max_steps))
}

impl Session<Gba, Mgba> {
    /// Launch a headless mGBA session for an admitted [`Program<Gba>`].
    ///
    /// Verifies that `rom_path` on disk still matches `program.digest()` and
    /// byte length before spawning `ir-mgba-adapter`.
    pub fn launch_mgba(
        program: &Program<Gba>,
        rom_path: &Path,
        config: &MgbaLaunchConfig,
    ) -> Result<Self> {
        Self::launch_mgba_with_id(1, program, rom_path, config)
    }

    /// Launch a headless mGBA session assigning an explicit journal session ID.
    pub fn launch_mgba_with_id(
        session_id: u64,
        program: &Program<Gba>,
        rom_path: &Path,
        config: &MgbaLaunchConfig,
    ) -> Result<Self> {
        #[cfg(not(unix))]
        {
            let _ = (session_id, program, rom_path, config);
            Err(SdkError::analysis("GBA runtime requires a Unix host"))
        }
        #[cfg(unix)]
        {
            if config.max_steps == 0 || config.max_steps > MAX_STEPS {
                return Err(SdkError::invalid_argument(format!(
                    "max_steps must be in 1..={MAX_STEPS}"
                )));
            }
            if config.boot_frames > MAX_GBA_BOOT_FRAMES {
                return Err(SdkError::invalid_argument(format!(
                    "boot_frames must be <= {MAX_GBA_BOOT_FRAMES}"
                )));
            }
            let meta = std::fs::metadata(rom_path)
                .map_err(|e| SdkError::io(rom_path.display().to_string(), e))?;
            if !meta.is_file() {
                return Err(SdkError::invalid_argument("--rom requires a regular file"));
            }
            let disk_bytes = ir_core::io::read_file(rom_path, gba_image::MAX_ROM_BYTES)
                .map_err(|e| SdkError::analysis(format!("{}: {e}", rom_path.display())))?;
            if disk_bytes.is_empty() {
                return Err(SdkError::invalid_argument("ROM file is empty"));
            }
            let disk_sha1 = ImageDigest(arch_common::image_sha1(&disk_bytes)).to_string();
            if disk_bytes.len() != program.source_bytes().len() || disk_sha1 != program.digest() {
                return Err(SdkError::invalid_argument(format!(
                    "{}: ROM changed since admission; refusing to boot mismatched image",
                    rom_path.display()
                )));
            }
            let expected = build_gba_contract(program)?;
            let scope = MgbaReplayScope {
                boot_frames: config.boot_frames,
                rtc_epoch: config.rtc_epoch.map(RtcEpoch::get),
                max_steps: config.max_steps,
                skip_bios: true,
                interrupts_suppressed: false,
                swi_suppressed_on_return: true,
                savestate_bound: config.initial_state.is_some(),
                rom_sha1: program.digest().to_owned(),
            };
            let op_timeout = Duration::from_millis(config.timeout_ms);
            let admitted = admit_program_copy(program, None)?;
            let base_copy = admit_program_copy(program, None)?;
            let (proc, _) = open_mgba_process(rom_path, &expected, config)?;
            build_session(
                session_id,
                proc,
                op_timeout,
                base_copy,
                admitted,
                None,
                ir_image::RevisionId::BASE,
                PatchSet::empty(),
                Some(scope),
            )
        }
    }

    /// Set the active-high 10-bit GBA key input mask (`0x0..=0x3ff`).
    pub fn set_keys(&mut self, mask: u64) -> Result<(BranchId, Sequence)> {
        #[cfg(not(unix))]
        {
            let _ = mask;
            Err(SdkError::analysis("GBA runtime requires a Unix host"))
        }
        #[cfg(unix)]
        {
            use ir_protocol::MutableMachine;

            if mask & !0x3ff != 0 {
                return Err(SdkError::invalid_argument(
                    "GBA key mask must fit in 10 bits (0x0..=0x3ff)",
                ));
            }
            let delta = StateDelta {
                inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask)]),
                ..StateDelta::default()
            };
            self.drain(None)?;
            if let Err(e) = self.process_mut()?.machine().apply(&delta) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error setting keys: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "set_keys failed for mask {mask:#x}: {e}"
                )));
            }
            self.retain(512, None)?;
            let cursor = self.publish(|j| j.apply(delta))?;
            Ok((cursor.branch, cursor.sequence))
        }
    }
}

/// Statistics returned by verified multi-engine GBA trace replay.
#[cfg(feature = "gba-replay")]
pub use gba_replay::Stats as GbaReplayStats;

/// Solved Emerald button-input counterfactual derived via concolic execution.
#[cfg(feature = "gba-replay")]
pub use emerald_save::button::Solution as EmeraldButtonSolution;

/// Verify a captured GBA instruction trace independently across L0, canonical
/// `PreciseFaults`, fact-guided L1, audited native, and fast native engines.
#[cfg(feature = "gba-replay")]
pub fn verify_gba_trace(trace: &arch_gba::trace::Trace) -> Result<GbaReplayStats> {
    gba_replay::verify(trace).map_err(SdkError::analysis)
}

/// Solve the last direct conditional branch in a captured Emerald trace by
/// flipping one held `KEYINPUT` word.
#[cfg(feature = "gba-replay")]
pub fn solve_emerald_button_branch(
    trace: &arch_gba::trace::Trace,
) -> Result<EmeraldButtonSolution<'_>> {
    emerald_save::button::solve(trace).map_err(SdkError::analysis)
}

/// Check an independent counterfactual mGBA capture against a solved Emerald
/// button-input solution.
#[cfg(feature = "gba-replay")]
pub fn verify_emerald_button_counterfactual(
    original: &arch_gba::trace::Trace,
    actual: &arch_gba::trace::Trace,
    solution: &EmeraldButtonSolution<'_>,
) -> Result<()> {
    emerald_save::button::verify_counterfactual(original, actual, solution)
        .map_err(SdkError::analysis)
}
