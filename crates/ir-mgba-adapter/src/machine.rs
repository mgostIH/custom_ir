//! Safe-Rust `ObservableMachine` + `MutableMachine` + `ReversibleMachine`
//! implementation backed by `MgbaCore`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use ir_protocol::{
    Address, AttestationReport, Bits, ContextId, Endian, EvidenceLevel, MachineTarget, RegId,
    Width, image_sha1, AccessKind, AddrSpan, Boundary, CheckpointBudget, CheckpointId,
    CheckpointStore, Coord, Epoch, EventPayload, ImageContract, ImageDigest,
    MAX_QUEUED_EVENT_BYTES, MemoryOp, MutableMachine, ObservableMachine, PRIMARY_INPUT_PORT,
    PartialState, Placement, ProbeId, ProbeMode, ProbeSpec, ProjectionFailure, ProtocolError,
    ReturnGoal, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery,
    StopReason, StopReport, TargetAddr, TransferKind, Trigger, WriteDelta,
};

use crate::decode::classify_instruction;
pub use crate::ffi::supports_pinned_rtc;
use crate::ffi::{
    MAX_WATCH_EVENTS, MAX_WATCHES, MgbaCore, ROM_MUT_BYTES, ROM_MUT_GPIO, RawCpuState,
    RawWatchEvent, RawWatchSpec, STEP_IRQ, STEP_POST_IRQ, STEP_SWI,
};

pub const GBA_ROM_BASE: u32 = 0x0800_0000;
pub const GBA_EWRAM_BASE: u32 = 0x0200_0000;
pub const GBA_EWRAM_SIZE: u32 = 0x0004_0000;
pub const GBA_IWRAM_BASE: u32 = 0x0300_0000;
pub const GBA_IWRAM_SIZE: u32 = 0x0000_8000;
pub const GBA_IO_BASE: u32 = 0x0400_0000;
pub const GBA_IO_SIZE: u32 = 0x0000_0400;
pub const GBA_PAL_BASE: u32 = 0x0500_0000;
pub const GBA_PAL_SIZE: u32 = 0x0000_0400;
pub const GBA_VRAM_BASE: u32 = 0x0600_0000;
pub const GBA_VRAM_SIZE: u32 = 0x0001_8000;
pub const GBA_OAM_BASE: u32 = 0x0700_0000;
pub const GBA_OAM_SIZE: u32 = 0x0000_0400;
pub const GBA_BIOS_BASE: u32 = 0x0000_0000;
pub const GBA_BIOS_SIZE: u32 = 0x0000_4000;
pub const GBA_KEY_MASK: u64 = 0x03ff;

const DEFAULT_MAX_STEPS: u64 = 2_000_000;

mod dynamic;
use dynamic::Observations;

#[derive(Clone, Debug)]
pub struct KeyEvent {
    pub start_frame: u32,
    pub end_frame: u32,
    pub keys: u32,
}

/// Parse a GBA key mask like `A+Start`, `B`, `None`, or `0x0009`.
pub fn parse_key_mask(text: &str) -> Result<u32, String> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("none") || trimmed == "0" {
        return Ok(0);
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        let val = u32::from_str_radix(hex, 16).map_err(|_| format!("invalid hex key mask `{trimmed}`"))?;
        if val & !0x3ff != 0 {
            return Err(format!("GBA key mask out of range (max 0x3ff): `{trimmed}`"));
        }
        return Ok(val);
    }
    let mut mask = 0u32;
    for part in trimmed.split(['+', '|']) {
        let name = part.trim().to_ascii_lowercase();
        let bit = match name.as_str() {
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
            _ => return Err(format!("unknown GBA key `{part}`")),
        };
        mask |= bit;
    }
    Ok(mask)
}

/// Parse a frame key schedule like `60:Start,120-125:A,200:Start+A` or bare `A+Start` (all frames).
pub fn parse_key_schedule(spec: &str) -> Result<Vec<KeyEvent>, String> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut events = Vec::new();
    for entry in trimmed.split(',') {
        let entry = entry.trim();
        if entry.is_empty() {
            continue;
        }
        if let Some((frame_part, key_part)) = entry.split_once(':') {
            let keys = parse_key_mask(key_part)?;
            let (start_frame, end_frame) = if let Some((lo, hi)) = frame_part.split_once('-') {
                let s = lo.trim().parse::<u32>().map_err(|_| format!("invalid start frame `{lo}`"))?;
                let e = hi.trim().parse::<u32>().map_err(|_| format!("invalid end frame `{hi}`"))?;
                if e < s {
                    return Err(format!("key schedule range {s}-{e} is inverted"));
                }
                (s, e)
            } else {
                let f = frame_part.trim().parse::<u32>().map_err(|_| format!("invalid frame `{frame_part}`"))?;
                (f, f)
            };
            events.push(KeyEvent { start_frame, end_frame, keys });
        } else {
            let keys = parse_key_mask(entry)?;
            events.push(KeyEvent { start_frame: 0, end_frame: u32::MAX, keys });
        }
    }
    Ok(events)
}

pub const MAX_KEY_SCHEDULE_FILE_BYTES: usize = 4 * 1024 * 1024;

/// Parse a frame key schedule from a bounded regular UTF-8 file (rejecting symlinks).
///
/// Supports `#` comments (full-line and inline), blank lines, and comma- or
/// newline-separated `FRAME[-END]:MASK` entries via [`parse_key_schedule`].
pub fn parse_key_schedule_file(path: &Path) -> Result<Vec<KeyEvent>, String> {
    let bytes = read_bounded_regular_file(path, MAX_KEY_SCHEDULE_FILE_BYTES, "key schedule")
        .map_err(|e| e.to_string())?;
    let text = std::str::from_utf8(&bytes)
        .map_err(|e| format!("{}: key schedule file must be valid UTF-8: {e}", path.display()))?;
    let mut events = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        let body = line.split('#').next().unwrap_or("").trim();
        if body.is_empty() {
            continue;
        }
        let line_no = idx + 1;
        let parsed = parse_key_schedule(body)
            .map_err(|e| format!("{}: line {line_no}: {e}", path.display()))?;
        events.extend(parsed);
    }
    Ok(events)
}

/// Disjoint, sorted, coalesced frame intervals with non-zero GBA key masks
/// for `O(1)` amortized sequential frame lookup (and `O(log n)` after rewind).
#[derive(Clone, Debug, Default)]
pub struct CompiledKeySchedule {
    intervals: Vec<KeyEvent>,
}

impl CompiledKeySchedule {
    pub fn compile(schedule: &[KeyEvent]) -> Self {
        let mut edges: Vec<(u64, u16, bool)> = Vec::with_capacity(schedule.len().saturating_mul(2));
        for ev in schedule {
            let mask = (ev.keys & 0x3ff) as u16;
            if mask == 0 || ev.end_frame < ev.start_frame {
                continue;
            }
            edges.push((u64::from(ev.start_frame), mask, true));
            edges.push((u64::from(ev.end_frame) + 1, mask, false));
        }
        if edges.is_empty() {
            return Self::default();
        }
        edges.sort_unstable_by_key(|&(frame, _, _)| frame);

        let mut intervals: Vec<KeyEvent> = Vec::new();
        let mut counts = [0u32; 10];
        let mut active_mask = 0u32;
        let mut cur_frame = 0u64;
        let mut idx = 0usize;
        while idx < edges.len() {
            let frame = edges[idx].0;
            if active_mask != 0 && cur_frame < frame {
                let start = cur_frame as u32;
                let end = (frame - 1) as u32;
                if let Some(last) = intervals.last_mut()
                    && last.keys == active_mask
                    && u64::from(last.end_frame) + 1 == cur_frame
                {
                    last.end_frame = end;
                } else {
                    intervals.push(KeyEvent { start_frame: start, end_frame: end, keys: active_mask });
                }
            }
            while idx < edges.len() && edges[idx].0 == frame {
                let (_, mask, is_add) = edges[idx];
                for (bit, count) in counts.iter_mut().enumerate() {
                    if (mask & (1 << bit)) != 0 {
                        if is_add {
                            *count += 1;
                            active_mask |= 1 << bit;
                        } else {
                            *count -= 1;
                            if *count == 0 {
                                active_mask &= !(1 << bit);
                            }
                        }
                    }
                }
                idx += 1;
            }
            cur_frame = frame;
        }
        Self { intervals }
    }

    pub fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    pub fn intervals(&self) -> &[KeyEvent] {
        &self.intervals
    }

    pub fn cursor_for(&self, frame: u32) -> usize {
        self.intervals.partition_point(|iv| iv.end_frame < frame)
    }

    pub fn keys_at(&self, frame: u32, cursor: &mut usize) -> u32 {
        if *cursor > self.intervals.len()
            || (*cursor > 0 && self.intervals[*cursor - 1].end_frame >= frame)
        {
            *cursor = self.cursor_for(frame);
        }
        while *cursor < self.intervals.len() && self.intervals[*cursor].end_frame < frame {
            *cursor += 1;
        }
        if let Some(iv) = self.intervals.get(*cursor)
            && iv.start_frame <= frame
        {
            iv.keys
        } else {
            0
        }
    }
}

pub fn keys_at_frame(schedule: &[KeyEvent], frame: u32) -> u32 {
    let mut mask = 0u32;
    for ev in schedule {
        if (ev.start_frame..=ev.end_frame).contains(&frame) {
            mask |= ev.keys;
        }
    }
    mask & 0x3ff
}

#[derive(Clone, Debug)]
pub struct MgbaConfig {
    pub rom_path: PathBuf,
    pub save_path: Option<PathBuf>,
    pub state_path: Option<PathBuf>,
    pub skip_bios: bool,
    pub boot_frames: u32,
    /// UTC Unix seconds at frame zero. The cartridge sees `epoch + frame_counter / 60`.
    /// Start with `TZ=UTC0` and, on Unix, `TZDIR=/dev/null`: mGBA uses localtime_r.
    /// This is session configuration; supply it again when reopening a named state.
    pub rtc_epoch: Option<i64>,
    pub key_schedule: Vec<KeyEvent>,
    pub checkpoint_budget: CheckpointBudget,
    pub max_steps: u64,
}

impl MgbaConfig {
    /// Keep the two-digit BCD year within 2000..=2099 even at the last u32 frame.
    pub const RTC_EPOCH_RANGE: std::ops::RangeInclusive<i64> =
        946_684_800..=4_102_444_799 - u32::MAX as i64 / 60;

    /// For unprivileged processes, `/dev/null/UTC0` fails with ENOTDIR so
    /// glibc parses the POSIX rule instead of loading a zone file from its
    /// configured datadir. Secure execution (`__libc_enable_secure`) ignores TZDIR.
    pub fn has_pinned_rtc_env() -> bool {
        std::env::var_os("TZ").as_deref() == Some(std::ffi::OsStr::new("UTC0"))
            && std::env::var_os("TZDIR").as_deref() == cfg!(unix).then_some(std::ffi::OsStr::new("/dev/null"))
    }

    pub fn new(rom_path: PathBuf) -> Self {
        Self {
            rom_path,
            save_path: None,
            state_path: None,
            skip_bios: true,
            boot_frames: 0,
            rtc_epoch: None,
            key_schedule: Vec::new(),
            checkpoint_budget: CheckpointBudget {
                max_checkpoints: 32,
                max_total_bytes: 64 * 1024 * 1024,
            },
            max_steps: DEFAULT_MAX_STEPS,
        }
    }
}

struct InstalledProbe {
    id: ProbeId,
    spec: ProbeSpec,
}

#[derive(Clone, Debug)]
struct PendingThumbBl {
    prefix_coord: Coord,
    expected_bl2_pc: u32,
    expected_bl2_opcode: u16,
    pre_call_cpu: RawCpuState,
}

struct GbaCheckpoint {
    at_frame_boundary: bool,
    snapshot: Vec<u64>,
    snapshot_size: usize,
    savedata: Vec<u8>,
    keys: u32,
    keys_overridden: bool,
    last_frame: u32,
    pending_bl: BTreeMap<u8, PendingThumbBl>,
    consumed_exec_bp: Option<(Coord, Vec<ProbeId>)>,
    active_return_goal: Option<(ReturnGoal, Coord, bool)>,
}

#[derive(Clone, Copy)]
struct GbaRegion {
    start: u32,
    len: u32,
    writable: bool,
}

pub struct MgbaMachine {
    core: MgbaCore,
    observations: Option<Observations>,
    contract: ImageContract,
    rom_size: u32,
    attested_exec_bytes: u64,
    epoch: Epoch,
    next_probe_id: u64,
    probes: Vec<InstalledProbe>,
    events: Vec<RuntimeEvent>,
    event_bytes: usize,
    checkpoints: CheckpointStore<GbaCheckpoint>,
    key_schedule: Option<CompiledKeySchedule>,
    key_cursor: usize,
    keys_overridden: bool,
    last_frame: u32,
    pending_bl: BTreeMap<u8, PendingThumbBl>,
    consumed_exec_bp: Option<(Coord, Vec<ProbeId>)>,
    active_return_goal: Option<(ReturnGoal, Coord, bool)>,
    poisoned: bool,
    max_steps: u64,
}

fn gba_region_for(rom_size: u32, addr: u64, len: u64) -> Result<GbaRegion, RuntimeError> {
    let span = AddrSpan::new(addr, len)?;
    if len == 0 {
        return Ok(GbaRegion { start: 0, len: 0, writable: false });
    }
    let end = addr.checked_add(len).ok_or(RuntimeError::InvalidSpan(span))?;
    if end > u64::from(u32::MAX) + 1 {
        return Err(RuntimeError::MissingMemorySpan(span));
    }
    let regions = [
        GbaRegion { start: GBA_BIOS_BASE, len: GBA_BIOS_SIZE, writable: false },
        GbaRegion { start: GBA_EWRAM_BASE, len: GBA_EWRAM_SIZE, writable: true },
        GbaRegion { start: GBA_IWRAM_BASE, len: GBA_IWRAM_SIZE, writable: true },
        GbaRegion { start: GBA_IO_BASE, len: GBA_IO_SIZE, writable: true },
        GbaRegion { start: GBA_PAL_BASE, len: GBA_PAL_SIZE, writable: true },
        GbaRegion { start: GBA_VRAM_BASE, len: GBA_VRAM_SIZE, writable: true },
        GbaRegion { start: GBA_OAM_BASE, len: GBA_OAM_SIZE, writable: true },
        GbaRegion { start: GBA_ROM_BASE, len: rom_size, writable: false },
    ];
    for r in regions {
        let r_start = u64::from(r.start);
        let r_end = r_start + u64::from(r.len);
        if addr >= r_start && end <= r_end {
            return Ok(r);
        }
    }
    Err(RuntimeError::MissingMemorySpan(span))
}

fn cpu_to_target(placement: &Placement, cpu: &RawCpuState) -> TargetAddr {
    let context = u32::from(cpu.thumb != 0);
    let align_mask = if cpu.thumb != 0 { !1u32 } else { !3u32 };
    let pc = u64::from(cpu.gprs[15] & align_mask);
    if placement.contains_runtime_addr(pc) {
        TargetAddr::Module(Coord { context, addr: pc })
    } else {
        TargetAddr::External { context, addr: pc }
    }
}

fn read_reg_from_cpu(cpu: &RawCpuState, reg: RegId) -> Result<Bits, RuntimeError> {
    let val = match reg.0 {
        0..=14 => cpu.gprs[reg.0 as usize],
        15 => {
            let align_mask = if cpu.thumb != 0 { !1u32 } else { !3u32 };
            cpu.gprs[15] & align_mask
        }
        16 => (cpu.cpsr >> 31) & 1, // N
        17 => (cpu.cpsr >> 30) & 1, // Z
        18 => (cpu.cpsr >> 29) & 1, // C
        19 => (cpu.cpsr >> 28) & 1, // V
        20 => u32::from(cpu.thumb != 0), // T
        _ => return Err(RuntimeError::UnknownRegister(reg)),
    };
    let width = if (16..=20).contains(&reg.0) { Width::B1 } else { Width::B32 };
    Ok(Bits::from_u64(width, u64::from(val)))
}

fn apply_reg_to_cpu(cpu: &mut RawCpuState, reg: RegId, value: &Bits) -> Result<(), RuntimeError> {
    let expected = if (16..=20).contains(&reg.0) { Width::B1 } else { Width::B32 };
    if value.width() != expected {
        return Err(RuntimeError::RegisterWidth { reg, expected, actual: value.width() });
    }
    let v = value.low_u64() as u32;
    match reg.0 {
        0..=14 => cpu.gprs[reg.0 as usize] = v,
        15 => {
            let align_mask = if cpu.thumb != 0 { !1u32 } else { !3u32 };
            cpu.gprs[15] = v & align_mask;
        }
        16 => cpu.cpsr = (cpu.cpsr & !(1 << 31)) | ((v & 1) << 31),
        17 => cpu.cpsr = (cpu.cpsr & !(1 << 30)) | ((v & 1) << 30),
        18 => cpu.cpsr = (cpu.cpsr & !(1 << 29)) | ((v & 1) << 29),
        19 => cpu.cpsr = (cpu.cpsr & !(1 << 28)) | ((v & 1) << 28),
        20 => {
            let t = v & 1;
            cpu.thumb = t;
            cpu.cpsr = (cpu.cpsr & !(1 << 5)) | (t << 5);
        }
        _ => return Err(RuntimeError::UnknownRegister(reg)),
    }
    Ok(())
}

const MAX_GBA_ROM_BYTES: usize = 0x0200_0000;
const MAX_GBA_SAVE_BYTES: usize = 1024 * 1024;
pub const MAX_GBA_STATE_BYTES: usize = 16 * 1024 * 1024;

fn read_bounded_regular_file(path: &Path, limit: usize, label: &str) -> Result<Vec<u8>, RuntimeError> {
    use std::io::Read as _;
    if !cfg!(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))) {
        return Err(RuntimeError::Trace(format!(
            "{}: unsupported platform for race-free no-symlink/non-blocking {label} open",
            path.display()
        )));
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const LINUX_O_NOFOLLOW: i32 = 0o400000;
        #[cfg(target_arch = "aarch64")]
        const LINUX_O_NOFOLLOW: i32 = 0o100000;
        opts.custom_flags(0o4000 | 0o2000000 | LINUX_O_NOFOLLOW); // O_NONBLOCK | O_CLOEXEC | O_NOFOLLOW
    }
    let mut file = match opts.open(path) {
        Ok(f) => f,
        Err(e) => {
            if fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
                return Err(RuntimeError::Trace(format!(
                    "{}: refusing symlink for {label}",
                    path.display()
                )));
            }
            return Err(e.into());
        }
    };
    let meta = file.metadata()?;
    if !meta.file_type().is_file() {
        return Err(RuntimeError::Trace(format!("{}: expected a regular file", path.display())));
    }
    if meta.len() > limit as u64 {
        return Err(RuntimeError::Trace(format!(
            "{}: file exceeds {limit}-byte {label} limit",
            path.display()
        )));
    }
    let mut bytes = Vec::with_capacity(meta.len() as usize);
    (&mut file).take(limit as u64).read_to_end(&mut bytes)?;
    if bytes.len() == limit {
        match file.read_exact(&mut [0]) {
            Ok(()) => {
                return Err(RuntimeError::Trace(format!(
                    "{}: file exceeds {limit}-byte {label} limit",
                    path.display()
                )));
            }
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => {}
            Err(e) => return Err(e.into()),
        }
    }
    Ok(bytes)
}

impl MgbaMachine {
    pub fn open(config: &MgbaConfig) -> Result<Self, RuntimeError> {
        if let Some(epoch) = config.rtc_epoch {
            if !MgbaConfig::RTC_EPOCH_RANGE.contains(&epoch) {
                return Err(RuntimeError::Trace(format!("--rtc-epoch must be in {:?}", MgbaConfig::RTC_EPOCH_RANGE)));
            }
            if !MgbaConfig::has_pinned_rtc_env() {
                let dir = if cfg!(unix) { "TZDIR=/dev/null" } else { "TZDIR unset" };
                return Err(RuntimeError::Trace(format!("pinned in-process RTC requires TZ=UTC0 and {dir} at startup")));
            }
        }
        // Enforce strict race-free no-symlink/non-blocking regular-file admission on
        // ROM, save, state, and key-schedule inputs.
        let rom_bytes = read_bounded_regular_file(&config.rom_path, MAX_GBA_ROM_BYTES, "GBA ROM")?;
        if rom_bytes.is_empty() {
            return Err(RuntimeError::Trace("ROM file is empty".into()));
        }
        let save_bytes = config
            .save_path
            .as_deref()
            .map(|p| read_bounded_regular_file(p, MAX_GBA_SAVE_BYTES, "GBA save"))
            .transpose()?;
        let state_bytes = config
            .state_path
            .as_deref()
            .map(|p| {
                let bytes = read_bounded_regular_file(p, MAX_GBA_STATE_BYTES, "GBA state")?;
                if bytes.is_empty() {
                    return Err(RuntimeError::Trace(format!("{}: state file is empty", p.display())));
                }
                Ok(bytes)
            })
            .transpose()?;
        let digest = ImageDigest(image_sha1(&rom_bytes));
        let mut core = MgbaCore::open_buffer(
            &rom_bytes,
            save_bytes.as_deref(),
            state_bytes.as_deref(),
            config.skip_bios,
            config.rtc_epoch,
        )?;
        let raw_size = core.rom_size();
        if raw_size > MAX_GBA_ROM_BYTES {
            return Err(RuntimeError::Trace(format!(
                "emulator mapped ROM size {raw_size} exceeds {MAX_GBA_ROM_BYTES}-byte limit"
            )));
        }
        let rom_size = u32::try_from(raw_size.max(rom_bytes.len()))
            .map_err(|_| RuntimeError::Trace("ROM exceeds 4 GiB".into()))?;
        let placement = Placement {
            static_base: u64::from(GBA_ROM_BASE),
            runtime_base: u64::from(GBA_ROM_BASE),
            mapping_spans: vec![AddrSpan::new(u64::from(GBA_ROM_BASE), u64::from(rom_size))?],
        };
        let contract = ImageContract {
            target: MachineTarget::GBA,
            sha1: digest,
            placement,
        };

        // Preserve `Some(empty)` when a caller explicitly configures zero-mask entries
        // (e.g. `0:None`) so frame transitions still drive `set_keys(0)` and clear stale keys.
        let key_schedule = (!config.key_schedule.is_empty())
            .then(|| CompiledKeySchedule::compile(&config.key_schedule));
        let mut key_cursor = key_schedule.as_ref().map_or(0, |s| s.cursor_for(core.frame_counter()));
        let mut observations = (ir_protocol::IrpbVersion::controller_offer() == ir_protocol::IrpbVersion::V9)
            .then(|| Observations::new(&mut core, rom_size, state_bytes.is_some()));
        for _ in 0..config.boot_frames {
            let f = core.frame_counter();
            let keys = key_schedule.as_ref().map_or(0, |s| s.keys_at(f, &mut key_cursor));
            core.set_keys(keys);
            dynamic::run_frame(&mut core, observations.as_mut());
        }
        let last_frame = core.frame_counter();
        // Leave the keys configured for the current frame active after fast-forward.
        if let Some(ref sched) = key_schedule {
            let keys = sched.keys_at(last_frame, &mut key_cursor);
            core.set_keys(keys);
        }

        let attested_exec_bytes = if core.has_gpio() {
            u64::from(rom_size).saturating_sub(6)
        } else {
            u64::from(rom_size)
        };
        Ok(Self {
            core,
            observations,
            contract,
            rom_size,
            attested_exec_bytes,
            epoch: Epoch(0),
            next_probe_id: 1,
            probes: Vec::new(),
            events: Vec::new(),
            event_bytes: 0,
            checkpoints: CheckpointStore::new(config.checkpoint_budget),
            key_schedule,
            key_cursor,
            keys_overridden: false,
            last_frame,
            pending_bl: BTreeMap::new(),
            consumed_exec_bp: None,
            active_return_goal: None,
            poisoned: false,
            max_steps: config.max_steps,
        })
    }

    pub fn rom_path_digest(rom_path: &Path) -> Result<ImageDigest, RuntimeError> {
        let bytes = read_bounded_regular_file(rom_path, MAX_GBA_ROM_BYTES, "GBA ROM")?;
        Ok(ImageDigest(image_sha1(&bytes)))
    }

    pub fn frame_counter(&self) -> u32 {
        self.core.frame_counter()
    }

    pub fn run_frames(&mut self, frames: u32, schedule: &[KeyEvent]) {
        let compiled = CompiledKeySchedule::compile(schedule);
        let mut cursor = compiled.cursor_for(self.core.frame_counter());
        for _ in 0..frames {
            let f = self.core.frame_counter();
            self.core.set_keys(compiled.keys_at(f, &mut cursor));
            dynamic::run_frame(&mut self.core, self.observations.as_mut());
        }
    }

    pub fn set_keys(&mut self, keys: u32) {
        self.core.set_keys(keys & 0x3ff);
    }

    pub fn get_keys(&self) -> u32 {
        self.core.get_keys() & 0x3ff
    }

    /// Serialize the current emulator state in mGBA's named savestate format,
    /// capped at [`MAX_GBA_STATE_BYTES`].
    pub fn save_state_bytes(&mut self) -> Result<Vec<u8>, RuntimeError> {
        self.check_poisoned()?;
        self.core.save_state_named(MAX_GBA_STATE_BYTES)
    }

    fn read_checked(&self, addr: u64, len: u64) -> Result<Vec<u8>, AddrSpan> {
        let span = AddrSpan::new(addr, len).map_err(|_| AddrSpan { start: addr, len })?;
        if gba_region_for(self.rom_size, addr, len).is_err() {
            return Err(span);
        }
        let mut buf = vec![0u8; len as usize];
        self.core.read_mem(addr as u32, &mut buf).map_err(|_| span)?;
        Ok(buf)
    }

    fn read_opcode_and_next(&self, pc: u32, thumb: bool) -> (u32, Option<u16>) {
        if thumb {
            let mut b = [0u8; 4];
            if self.core.read_mem(pc & !1, &mut b).is_ok() {
                (u32::from(u16::from_le_bytes([b[0], b[1]])), Some(u16::from_le_bytes([b[2], b[3]])))
            } else {
                let mut b2 = [0u8; 2];
                let op = if self.core.read_mem(pc & !1, &mut b2).is_ok() {
                    u32::from(u16::from_le_bytes(b2))
                } else {
                    0
                };
                (op, None)
            }
        } else {
            let mut b = [0u8; 4];
            let op = if self.core.read_mem(pc & !3, &mut b).is_ok() {
                u32::from_le_bytes(b)
            } else {
                0
            };
            (op, None)
        }
    }

    fn sync_watches(&mut self) {
        let mut specs = Vec::new();
        for p in &self.probes {
            if let Trigger::MemAccess { span, access } = p.spec.trigger
                && let Ok(start) = u32::try_from(span.start)
                && let Ok(len) = u32::try_from(span.len)
            {
                let access_byte = match access {
                    AccessKind::Read => 0,
                    AccessKind::Write => 1,
                    AccessKind::ReadWrite => 2,
                };
                specs.push(RawWatchSpec { start, len, access: access_byte, pad: [0; 3] });
            }
        }
        self.core.set_watches(&specs);
    }

    fn watch_probe_ids(&self) -> Vec<ProbeId> {
        self.probes
            .iter()
            .filter(|p| matches!(p.spec.trigger, Trigger::MemAccess { .. }))
            .map(|p| p.id)
            .collect()
    }

    fn push_event(&mut self, event: RuntimeEvent) -> Result<(), RuntimeError> {
        let charge = size_of::<RuntimeEvent>().saturating_add(match &event.payload {
            EventPayload::Hit { regs, .. } | EventPayload::RegCapture { regs, .. } => regs.len() * 48,
            EventPayload::WatchHit { delta: Some(d), .. } => d.old_bytes.len() + d.new_bytes.len(),
            EventPayload::Transfer { .. }
            | EventPayload::MemAccess { .. }
            | EventPayload::WatchHit { delta: None, .. }
            | EventPayload::CallSample { .. }
            | EventPayload::VptrSample { .. }
            | EventPayload::Snapshot { .. }
            | EventPayload::Stop { .. }
            | EventPayload::ProjectionOmitted { .. }
            | EventPayload::ObjectMapped { .. } => 0,
        });
        let next = self.event_bytes.checked_add(charge).ok_or(RuntimeError::EventQueueFull)?;
        if next > MAX_QUEUED_EVENT_BYTES {
            return Err(RuntimeError::EventQueueFull);
        }
        self.event_bytes = next;
        self.events.push(event);
        Ok(())
    }

    fn check_poisoned(&self) -> Result<(), RuntimeError> {
        if self.poisoned {
            return Err(RuntimeError::RemoteIo);
        }
        Ok(())
    }

    fn sync_scheduled_keys(&mut self) {
        let frame = self.core.frame_counter();
        if frame != self.last_frame {
            self.last_frame = frame;
            if !self.keys_overridden
                && let Some(ref sched) = self.key_schedule
            {
                let keys = sched.keys_at(frame, &mut self.key_cursor);
                self.core.set_keys(keys);
            }
        }
    }

    fn emit_probe_projections(
        &mut self,
        probe: &ProbeSpec,
        probe_id: ProbeId,
        epoch: Epoch,
        location: TargetAddr,
        cpu: &RawCpuState,
        transfer_target: Option<(Coord, TargetAddr, TransferKind)>,
    ) -> Result<(), RuntimeError> {
        use ir_protocol::Projection;
        for proj in &probe.projections {
            match proj {
                Projection::Count => {
                    let coord = match location {
                        TargetAddr::Module(c) => c,
                        TargetAddr::External { context, addr } => Coord { context, addr },
                    };
                    self.push_event(RuntimeEvent {
                        epoch,
                        probe_id,
                        payload: EventPayload::Hit { coord, regs: BTreeMap::new() },
                    })?;
                }
                Projection::Regs(regs) => {
                    let mut captured = BTreeMap::new();
                    let mut missing = Vec::new();
                    for &reg in regs {
                        match read_reg_from_cpu(cpu, reg) {
                            Ok(val) => {
                                captured.insert(reg, val);
                            }
                            Err(_) => missing.push(reg),
                        }
                    }
                    if !captured.is_empty() || missing.is_empty() {
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id,
                            payload: EventPayload::RegCapture { location, regs: captured },
                        })?;
                    }
                    for reg in missing {
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id,
                            payload: EventPayload::ProjectionOmitted {
                                location,
                                failure: ProjectionFailure::MissingRegister(reg),
                            },
                        })?;
                    }
                }
                Projection::TransferTarget => {
                    if let Some((src, dst, kind)) = transfer_target {
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id,
                            payload: EventPayload::Transfer {
                                src,
                                dst,
                                kind,
                                vptr: None,
                                vptr_offset: None,
                                owner: None,
                            },
                        })?;
                    }
                }
                Projection::ReceiverVptr { .. } | Projection::MemSlice { .. } | Projection::WriteDelta => {}
            }
        }
        Ok(())
    }

    fn snapshot_with_cpu(&self, query: &StateQuery, cpu: &RawCpuState) -> Result<PartialState, RuntimeError> {
        let location = cpu_to_target(&self.contract.placement, cpu);
        let rom_size = self.rom_size;
        let core = &self.core;
        query.capture_with(
            location,
            self.epoch,
            |reg| read_reg_from_cpu(cpu, reg),
            |mem, span| {
                let region = gba_region_for(rom_size, span.start, span.len)?;
                let mut buf = vec![0u8; span.len as usize];
                core.read_mem(span.start as u32, &mut buf)?;
                mem.insert(span.start, buf, region.writable)
            },
        )
    }
}

impl ObservableMachine for MgbaMachine {
    fn irpb_version(&self) -> ir_protocol::IrpbVersion {
        ir_protocol::IrpbVersion::controller_offer()
    }

    fn drain_mappings(&mut self) -> Result<ir_protocol::MappingBatch, RuntimeError> {
        self.check_poisoned()?;
        let obs = self.observations.as_mut().ok_or(RuntimeError::InvalidProbe)?;
        obs.drain(&mut self.core, self.epoch)
    }

    fn coverage_bitmap(&mut self, window: ir_protocol::CoverageWindow) -> Result<ir_protocol::CoverageBitmap, RuntimeError> {
        self.check_poisoned()?;
        self.observations.as_ref().ok_or(RuntimeError::InvalidProbe)?.bitmap(window)
    }

    fn capture_code(&mut self, request: &ir_protocol::CodeSnapshotRequest) -> Result<ir_protocol::CodeSnapshotCapture, RuntimeError> {
        self.check_poisoned()?;
        self.observations.as_ref().ok_or(RuntimeError::InvalidProbe)?.capture(self, request)
    }

    fn contract(&self) -> &ImageContract {
        &self.contract
    }

    fn attestation(&self) -> AttestationReport {
        let flags = self.core.rom_mutated_flags();
        if (flags & ROM_MUT_BYTES) != 0 {
            return AttestationReport {
                evidence_level: EvidenceLevel::Diverged,
                code_generation: ir_protocol::CodeGeneration::INITIAL
                    .next()
                    .unwrap_or(ir_protocol::CodeGeneration::INITIAL),
                verified_bytes: 0,
                total_exec_bytes: self.attested_exec_bytes,
                detail: Some(
                    "GBA ROM backing bytes diverged (or AGBPrint mutated ROM backing); original-image attribution refused".into(),
                ),
            };
        }
        if (flags & ROM_MUT_GPIO) != 0 {
            return AttestationReport {
                evidence_level: EvidenceLevel::VerifiedAtStop,
                code_generation: ir_protocol::CodeGeneration::INITIAL,
                verified_bytes: self.attested_exec_bytes,
                total_exec_bytes: self.attested_exec_bytes,
                detail: Some(
                    "GBA cartridge GPIO MMIO window (0x080000C4..0x080000CA) active; all remaining ROM backing bytes match original image (VerifiedAtStop)".into(),
                ),
            };
        }
        AttestationReport::verified_interval(self.attested_exec_bytes)
    }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        self.check_poisoned()?;
        query.validate()?;
        let cpu = self.core.read_cpu();
        self.snapshot_with_cpu(query, &cpu)
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        self.check_poisoned()?;
        spec.validate_for_arch(MachineTarget::GBA)?;
        for proj in &spec.projections {
            if matches!(
                proj,
                ir_protocol::Projection::MemSlice { .. } | ir_protocol::Projection::ReceiverVptr { .. }
            ) {
                return Err(RuntimeError::InvalidProbe);
            }
        }
        if let Trigger::MemAccess { span, .. } = spec.trigger {
            let existing_watches = self.probes.iter().filter(|p| matches!(p.spec.trigger, Trigger::MemAccess { .. })).count();
            if existing_watches >= MAX_WATCHES {
                return Err(RuntimeError::InvalidProbe);
            }
            let start = u32::try_from(span.start).map_err(|_| RuntimeError::InvalidSpan(span))?;
            let len = u32::try_from(span.len).map_err(|_| RuntimeError::InvalidSpan(span))?;
            if u64::from(start).checked_add(u64::from(len)).is_none_or(|end| end > u64::from(u32::MAX) + 1) {
                return Err(RuntimeError::InvalidSpan(span));
            }
        }
        let id = ProbeId(self.next_probe_id);
        self.next_probe_id = self.next_probe_id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
        self.probes.push(InstalledProbe { id, spec });
        if self.probes.last().is_some_and(|p| matches!(p.spec.trigger, Trigger::MemAccess { .. })) {
            self.sync_watches();
        }
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        self.check_poisoned()?;
        let pos = self.probes.iter().position(|p| p.id == id).ok_or(RuntimeError::UnknownProbe(id))?;
        let was_watch = matches!(self.probes[pos].spec.trigger, Trigger::MemAccess { .. });
        self.probes.remove(pos);
        if was_watch {
            self.sync_watches();
        }
        Ok(())
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        self.check_poisoned()?;
        let limit = match until {
            RunUntil::Steps(n) => {
                if n > self.max_steps {
                    return Err(RuntimeError::StepBudgetExceeded { requested: n, max_steps: self.max_steps });
                }
                n
            }
            RunUntil::Trigger(id) => {
                if !self.probes.iter().any(|p| p.id == id) {
                    return Err(RuntimeError::UnknownProbe(id));
                }
                self.max_steps
            }
            RunUntil::Return(_) | RunUntil::Exit => self.max_steps,
        };

        let (return_target, is_lr_return) = if let RunUntil::Return(goal) = until {
            if let Some((saved_goal, saved_coord, saved_lr)) = self.active_return_goal
                && saved_goal == goal
            {
                (Some(saved_coord), saved_lr)
            } else {
                let target = self.contract.target;
                let cpu = self.core.read_cpu();
                let entry = Address {
                    context: ContextId(u32::from(cpu.thumb != 0)),
                    pc: read_reg_from_cpu(&cpu, ir_protocol::registers::gba::PC)?.low_u64(),
                };
                let source = goal.source(target)?;
                let coord = match source {
                    ReturnGoal::Abi => unreachable!("ABI goal expanded to entry storage"),
                    ReturnGoal::Address(at) => at,
                    ReturnGoal::Register { reg, encoding } => {
                        let raw = read_reg_from_cpu(&cpu, reg)?.low_u64();
                        encoding.decode(target, entry, raw)?.into()
                    }
                    ReturnGoal::StackSlot { sp, offset, width, endian, encoding } => {
                        let base = read_reg_from_cpu(&cpu, sp)?.low_u64();
                        let slot = base.checked_add_signed(offset).ok_or(RuntimeError::InvalidAddress(base))?;
                        let bytes = self.read_checked(slot, u64::from(width.bits() / 8))
                            .map_err(RuntimeError::MissingMemorySpan)?;
                        let raw = match endian {
                            Endian::Little => Bits::from_le_bytes(width, &bytes),
                            Endian::Big => Bits::from_be_bytes(width, &bytes),
                        };
                        encoding.decode(target, entry, raw.low_u64())?.into()
                    }
                };
                let is_lr = matches!(source, ReturnGoal::Register { .. });
                self.active_return_goal = Some((goal, coord, is_lr));
                (Some(coord), is_lr)
            }
        } else {
            self.active_return_goal = None;
            (None, false)
        };
        let watch_ids = self.watch_probe_ids();
        let mut steps = 0u64;
        loop {
            if steps >= limit {
                let cpu = self.core.read_cpu();
                let location = cpu_to_target(&self.contract.placement, &cpu);
                let reason = StopReason::StepLimit;
                let epoch = self.epoch;
                return Ok(StopReport { location, epoch, reason, steps, events_truncated: false });
            }

            self.sync_scheduled_keys();

            let before_halted = self.core.is_halted();
            let before = self.core.read_cpu();
            let before_thumb = before.thumb != 0;
            let before_pc = before.gprs[15] & if before_thumb { !1u32 } else { !3u32 };
            let before_coord = Coord { context: u32::from(before_thumb), addr: u64::from(before_pc) };
            let before_loc = cpu_to_target(&self.contract.placement, &before);
            let (opcode, next_half) = self.read_opcode_and_next(before_pc, before_thumb);
            let decoded_transfer = if before_halted {
                None
            } else {
                classify_instruction(before_thumb, opcode, next_half, before.cpsr)
            };

            let is_thumb_bl_prefix = !before_halted
                && before_thumb
                && (opcode & 0xf800) == 0xf000
                && next_half.is_some_and(|s| (s & 0xf800) == 0xf800);
            let is_taken_arm_call = !before_halted
                && !before_thumb
                && decoded_transfer.is_some_and(|t| {
                    matches!(t.kind, TransferKind::DirectCall | TransferKind::IndirectCall)
                });

            // Exec probes fire on any execution at `before_coord` (skipping only
            // probe IDs already consumed at this stop point so newly installed
            // probes at the same coord still fire); CallBoundary probes fire ONLY on
            // actually-taken calls (ARM calls here; Thumb BL calls wait until BL2 commits).
            let consumed_here: &[ProbeId] = match self.consumed_exec_bp.as_ref() {
                Some((coord, ids)) if *coord == before_coord => ids.as_slice(),
                _ => &[],
            };
            let exec_matches: Vec<(ProbeId, ProbeSpec)> = if before_halted {
                Vec::new()
            } else {
                self.probes
                    .iter()
                    .filter(|p| {
                        !consumed_here.contains(&p.id)
                            && match p.spec.trigger {
                                Trigger::Exec(at) => at == before_coord,
                                Trigger::CallBoundary(at) => at == before_coord && is_taken_arm_call,
                                Trigger::Transfer { .. } | Trigger::MemAccess { .. } => false,
                            }
                    })
                    .map(|p| (p.id, p.spec.clone()))
                    .collect()
            };
            if !exec_matches.is_empty() {
                let epoch = self.epoch.advance()?;
                let mark_len = self.events.len();
                let mark_bytes = self.event_bytes;
                let mut stop_id = None;
                let mut truncated = false;
                let mut fired_ids = Vec::with_capacity(exec_matches.len());
                for (id, spec) in exec_matches {
                    let emit_res = if spec.projections.is_empty() {
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id: id,
                            payload: EventPayload::Hit { coord: before_coord, regs: BTreeMap::new() },
                        })
                    } else {
                        self.emit_probe_projections(&spec, id, epoch, before_loc, &before, None)
                    };
                    if matches!(emit_res, Err(RuntimeError::EventQueueFull)) {
                        self.events.truncate(mark_len);
                        self.event_bytes = mark_bytes;
                        fired_ids.clear();
                        stop_id = None;
                        truncated = true;
                        break;
                    }
                    emit_res?;
                    fired_ids.push(id);
                    if (spec.mode == ProbeMode::Break && stop_id.is_none())
                        || matches!(until, RunUntil::Trigger(tid) if tid == id)
                    {
                        stop_id = Some(id);
                    }
                }
                if let Some(hit_id) = stop_id {
                    if !truncated {
                        match self.consumed_exec_bp.as_mut() {
                            Some((coord, ids)) if *coord == before_coord => ids.extend(fired_ids),
                            _ => self.consumed_exec_bp = Some((before_coord, fired_ids)),
                        }
                        if matches!(
                            self.push_event(RuntimeEvent {
                                epoch,
                                probe_id: hit_id,
                                payload: EventPayload::Stop {
                                    location: before_loc,
                                    reason: StopReason::ProbeHit(hit_id),
                                },
                            }),
                            Err(RuntimeError::EventQueueFull)
                        ) {
                            truncated = true;
                        }
                    }
                    return Ok(StopReport {
                        location: before_loc,
                        epoch,
                        reason: StopReason::ProbeHit(hit_id),
                        steps,
                        events_truncated: truncated,
                    });
                }
                if truncated {
                    return Ok(StopReport {
                        location: before_loc,
                        epoch,
                        reason: StopReason::StepLimit,
                        steps,
                        events_truncated: true,
                    });
                }
            }

            // Track two-step Thumb BL causal state keyed by ARM privilege mode
            // ONLY after exec_matches did not early-return, so pausing on an Exec
            // breakpoint at BL2 preserves pending_bl and an IRQ handler's own BL
            // never clobbers an interrupted user/system-mode BL prefix.
            let before_priv = (before.cpsr & 0x1f) as u8;
            let mut committing_bl = None;
            if !before_halted && let Some(pending) = self.pending_bl.get(&before_priv) {
                if before_thumb
                    && before_pc == pending.expected_bl2_pc
                    && (opcode as u16) == pending.expected_bl2_opcode
                {
                    committing_bl = self.pending_bl.remove(&before_priv);
                } else {
                    self.pending_bl.remove(&before_priv);
                }
            }

            // Stage Thumb BL prefix state without cloning probes (live probes are
            // queried at BL2 commit time so removed probes are never resurrected).
            let staged_bl = if is_thumb_bl_prefix {
                Some(PendingThumbBl {
                    prefix_coord: before_coord,
                    expected_bl2_pc: before_pc.wrapping_add(2),
                    expected_bl2_opcode: next_half.expect("verified BL2 suffix"),
                    pre_call_cpu: before,
                })
            } else {
                None
            };

            // Execute exactly one ARM7TDMI instruction (or advance halted timing).
            // During `RunUntil::Return`, suppress SWI/illegal handlers so inline
            // HLE SWIs (e.g. RegisterRamReset) cannot mutate RAM before we stop.
            let step_flags = self.core.step(return_target.is_some());
            if let Some(obs) = &mut self.observations {
                let retired = !before_halted && step_flags & STEP_IRQ == 0;
                obs.step(before_pc | u32::from(before_thumb), retired, self.core.frame_counter());
            }
            steps += 1;
            self.consumed_exec_bp = None;
            // Apply scheduled frame keys immediately on frame advance so bulk and
            // single-step runs observe identical key transitions at every step.
            self.sync_scheduled_keys();

            let after = self.core.read_cpu();
            let after_thumb = after.thumb != 0;
            let after_pc = after.gprs[15] & if after_thumb { !1u32 } else { !3u32 };
            let after_loc = cpu_to_target(&self.contract.placement, &after);

            // Distinguish pre-instruction IRQ preemption (instruction did NOT retire)
            // from post-instruction IRQ delivery (instruction retired before IRQ).
            let irq_preempted = (step_flags & STEP_IRQ) != 0;
            let irq_any = (step_flags & (STEP_IRQ | STEP_POST_IRQ)) != 0;
            let exc_entered = (step_flags & STEP_SWI) != 0;
            // When a post-instruction IRQ fires immediately after retirement, `after`
            // is already at the IRQ vector (0x18) with IRQ-banked SP/LR/CPSR. Use the
            // full pre-IRQ retired CPU state captured by the C shim so Transfer and
            // CallBoundary destinations and register captures report true callee state.
            let retired_cpu = if (step_flags & STEP_POST_IRQ) != 0 {
                self.core.post_inst_cpu().unwrap_or(after)
            } else {
                after
            };
            let retired_loc = cpu_to_target(&self.contract.placement, &retired_cpu);

            let mut break_id: Option<ProbeId> = None;
            let mut events_truncated = false;

            // Always drain the C watch ring BEFORE returning any stop (including
            // interrupt/exception stops) so retiring stores stay causally ordered.
            if !watch_ids.is_empty() {
                let mut probe_buf = [RawWatchEvent::default(); MAX_WATCH_EVENTS];
                let (n, dropped) = self.core.drain_watch_events(&mut probe_buf);
                if dropped > 0 {
                    // Do not publish a partial/overflowed watch ring as complete;
                    // mark truncation and stop at this safe boundary with the real StopReason.
                    events_truncated = true;
                } else if n > 0 {
                    let epoch = self.epoch.advance()?;
                    let mark_len = self.events.len();
                    let mark_bytes = self.event_bytes;
                    for ev in &probe_buf[..n] {
                        let Some(&probe_id) = watch_ids.get(ev.watch_index as usize) else { continue };
                        let Some(probe) = self.probes.iter().find(|p| p.id == probe_id) else { continue };
                        let Trigger::MemAccess { span: watched, access: filter_access } = probe.spec.trigger else { continue };
                        let mode = probe.spec.mode;
                        let width = (ev.width as usize).min(4);
                        let is_dma = ev.is_dma != 0;
                        let exact_span = u64::from(ev.addr) == watched.start && watched.len == width as u64;
                        let store_delta = (ev.is_write != 0).then(|| WriteDelta {
                            old_bytes: ev.old_bytes[..width].to_vec(),
                            new_bytes: ev.new_bytes[..width].to_vec(),
                        });
                        // DMA accesses never fabricate an issuing CPU PC: always report
                        // conservatively via `WatchHit` at the current stop location.
                        // IRPB wire codec requires `WatchHit.delta` byte length to match
                        // `watched.len`, so only attach `delta` when the access covers the
                        // exact watched span.
                        let payload = if is_dma || exact_span {
                            EventPayload::WatchHit {
                                stop_location: after_loc,
                                watched,
                                trigger: filter_access,
                                delta: store_delta.filter(|_| exact_span && filter_access.writes()),
                            }
                        } else {
                            EventPayload::MemAccess {
                                coord: before_coord,
                                addr: u64::from(ev.addr),
                                width: width as u32,
                                kind: if ev.is_write != 0 { MemoryOp::Write } else { MemoryOp::Read },
                                delta: store_delta,
                            }
                        };
                        if matches!(
                            self.push_event(RuntimeEvent { epoch, probe_id, payload }),
                            Err(RuntimeError::EventQueueFull)
                        ) {
                            self.events.truncate(mark_len);
                            self.event_bytes = mark_bytes;
                            events_truncated = true;
                            break;
                        }
                        if (mode == ProbeMode::Break || matches!(until, RunUntil::Trigger(tid) if tid == probe_id))
                            && break_id.is_none()
                        {
                            break_id = Some(probe_id);
                        }
                    }
                }
            }

            // Advance two-step Thumb BL state machine.
            if let Some(staged) = staged_bl
                && !irq_preempted
                && !exc_entered
            {
                self.pending_bl.insert(before_priv, staged);
            }
            if let Some(bl) = committing_bl {
                if irq_preempted || exc_entered {
                    // BL2 was preempted before committing; keep pending until IRQ returns.
                    self.pending_bl.insert(before_priv, bl);
                } else {
                    let call_probes: Vec<(ProbeId, ProbeSpec)> = self
                        .probes
                        .iter()
                        .filter(|p| matches!(p.spec.trigger, Trigger::CallBoundary(at) if at == bl.prefix_coord))
                        .map(|p| (p.id, p.spec.clone()))
                        .collect();
                    let transfer_probes: Vec<(ProbeId, ProbeSpec)> = self
                        .probes
                        .iter()
                        .filter(|p| {
                            matches!(
                                p.spec.trigger,
                                Trigger::Transfer { at, kind: TransferKind::DirectCall } if at == bl.prefix_coord
                            )
                        })
                        .map(|p| (p.id, p.spec.clone()))
                        .collect();
                    if !call_probes.is_empty() || !transfer_probes.is_empty() {
                    let epoch = self.epoch.advance()?;
                    let mark_len = self.events.len();
                    let mark_bytes = self.event_bytes;
                    let pre_loc = cpu_to_target(&self.contract.placement, &bl.pre_call_cpu);
                    let mut bl_truncated = false;
                    for (id, spec) in call_probes {
                        let res = if spec.projections.is_empty() {
                            self.push_event(RuntimeEvent {
                                epoch,
                                probe_id: id,
                                payload: EventPayload::Hit {
                                    coord: bl.prefix_coord,
                                    regs: BTreeMap::new(),
                                },
                            })
                        } else {
                            self.emit_probe_projections(
                                &spec,
                                id,
                                epoch,
                                pre_loc,
                                &bl.pre_call_cpu,
                                Some((bl.prefix_coord, retired_loc, TransferKind::DirectCall)),
                            )
                        };
                        if matches!(res, Err(RuntimeError::EventQueueFull)) {
                            bl_truncated = true;
                            break;
                        }
                        res?;
                        if (spec.mode == ProbeMode::Break || matches!(until, RunUntil::Trigger(tid) if tid == id))
                            && break_id.is_none()
                        {
                            break_id = Some(id);
                        }
                    }
                    if !bl_truncated {
                        for (id, spec) in transfer_probes {
                            let res = self
                                .push_event(RuntimeEvent {
                                    epoch,
                                    probe_id: id,
                                    payload: EventPayload::Transfer {
                                        src: bl.prefix_coord,
                                        dst: retired_loc,
                                        kind: TransferKind::DirectCall,
                                        vptr: None,
                                        vptr_offset: None,
                                        owner: None,
                                    },
                                })
                                .and_then(|()| {
                                    self.emit_probe_projections(&spec, id, epoch, retired_loc, &retired_cpu, None)
                                });
                            if matches!(res, Err(RuntimeError::EventQueueFull)) {
                                bl_truncated = true;
                                break;
                            }
                            res?;
                            if (spec.mode == ProbeMode::Break || matches!(until, RunUntil::Trigger(tid) if tid == id))
                                && break_id.is_none()
                            {
                                break_id = Some(id);
                            }
                        }
                    }
                    if bl_truncated {
                        self.events.truncate(mark_len);
                        self.event_bytes = mark_bytes;
                        events_truncated = true;
                    }
                    }
                }
            }

            if !is_thumb_bl_prefix
                && let Some(xfer) = decoded_transfer
                && !irq_preempted
                && !xfer.is_return
            {
                let matching: Vec<(ProbeId, ProbeSpec)> = self
                    .probes
                    .iter()
                    .filter(|p| {
                        matches!(p.spec.trigger, Trigger::Transfer { at, kind }
                            if at == before_coord && kind == xfer.kind)
                    })
                    .map(|p| (p.id, p.spec.clone()))
                    .collect();
                if !matching.is_empty() {
                    let epoch = self.epoch.advance()?;
                    let mark_len = self.events.len();
                    let mark_bytes = self.event_bytes;
                    let mut xfer_truncated = false;
                    for (id, spec) in matching {
                        let res = self
                            .push_event(RuntimeEvent {
                                epoch,
                                probe_id: id,
                                payload: EventPayload::Transfer {
                                    src: before_coord,
                                    dst: retired_loc,
                                    kind: xfer.kind,
                                    vptr: None,
                                    vptr_offset: None,
                                    owner: None,
                                },
                            })
                            .and_then(|()| {
                                self.emit_probe_projections(&spec, id, epoch, retired_loc, &retired_cpu, None)
                            });
                        if matches!(res, Err(RuntimeError::EventQueueFull)) {
                            xfer_truncated = true;
                            break;
                        }
                        res?;
                        if (spec.mode == ProbeMode::Break || matches!(until, RunUntil::Trigger(tid) if tid == id))
                            && break_id.is_none()
                        {
                            break_id = Some(id);
                        }
                    }
                    if xfer_truncated {
                        self.events.truncate(mark_len);
                        self.event_bytes = mark_bytes;
                        events_truncated = true;
                    }
                }
            }

            if return_target.is_some() && (irq_any || exc_entered) {
                let epoch = self.epoch.advance()?;
                let boundary = if irq_any {
                    Boundary::Interrupt(before_loc)
                } else {
                    Boundary::HostOp(before_coord)
                };
                let reason = StopReason::ExternalBoundary(boundary);
                if !events_truncated
                    && matches!(
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id: ProbeId(0),
                            payload: EventPayload::Stop { location: after_loc, reason },
                        }),
                        Err(RuntimeError::EventQueueFull)
                    )
                {
                    events_truncated = true;
                }
                return Ok(StopReport { location: after_loc, epoch, reason, steps, events_truncated });
            }

            if let Some(hit_id) = break_id {
                let epoch = self.epoch;
                if !events_truncated
                    && matches!(
                        self.push_event(RuntimeEvent {
                            epoch,
                            probe_id: hit_id,
                            payload: EventPayload::Stop { location: after_loc, reason: StopReason::ProbeHit(hit_id) },
                        }),
                        Err(RuntimeError::EventQueueFull)
                    )
                {
                    events_truncated = true;
                }
                return Ok(StopReport {
                    location: after_loc,
                    epoch,
                    reason: StopReason::ProbeHit(hit_id),
                    steps,
                    events_truncated,
                });
            }

            if let Some(target_coord) = return_target {
                let cur_coord = Coord { context: u32::from(after_thumb), addr: u64::from(after_pc) };
                // Match `ir_eval_machine`: accept any indirect jump (including Thumb
                // `pop {r0}; bx r0` interworking returns) while rejecting fallthrough
                // and direct calls/branches.
                let valid_return = !is_lr_return
                    || decoded_transfer.is_some_and(|t| t.kind == TransferKind::IndirectJump);
                if valid_return && !irq_preempted && cur_coord == target_coord {
                    self.active_return_goal = None;
                    let epoch = self.epoch.advance()?;
                    let reason = StopReason::Returned(after_loc);
                    if !events_truncated
                        && matches!(
                            self.push_event(RuntimeEvent {
                                epoch,
                                probe_id: ProbeId(0),
                                payload: EventPayload::Stop { location: after_loc, reason },
                            }),
                            Err(RuntimeError::EventQueueFull)
                        )
                    {
                        events_truncated = true;
                    }
                    return Ok(StopReport { location: after_loc, epoch, reason, steps, events_truncated });
                }
            }

            if events_truncated {
                let epoch = self.epoch;
                return Ok(StopReport {
                    location: after_loc,
                    epoch,
                    reason: StopReason::StepLimit,
                    steps,
                    events_truncated: true,
                });
            }
        }
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        self.event_bytes = 0;
        Ok(std::mem::take(&mut self.events))
    }
}

impl MutableMachine for MgbaMachine {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        self.check_poisoned()?;
        // Validate input ports before mutating anything.
        let mut next_keys = None;
        for (&port, &val) in &delta.inputs {
            if port != PRIMARY_INPUT_PORT {
                return Err(RuntimeError::UnsupportedInputPort(port));
            }
            if val & !GBA_KEY_MASK != 0 {
                return Err(RuntimeError::Protocol(ProtocolError::InvalidValue));
            }
            next_keys = Some(val as u32);
        }
        // Validate memory writes before mutating anything.
        for (addr, bytes) in &delta.mem {
            let span = AddrSpan::new(*addr, bytes.len() as u64)?;
            let region = gba_region_for(self.rom_size, *addr, bytes.len() as u64)?;
            if !region.writable {
                return Err(RuntimeError::ReadOnlyMemory(span));
            }
        }
        // Apply `T` mode before `PC` so a forced Thumb PC aligns to 2 bytes, not 4.
        let mut cpu = self.core.read_cpu();
        if let Some(t_val) = delta.regs.get(&ir_protocol::registers::gba::T) {
            apply_reg_to_cpu(&mut cpu, ir_protocol::registers::gba::T, t_val)?;
        }
        for (&reg, val) in &delta.regs {
            if reg != ir_protocol::registers::gba::T {
                apply_reg_to_cpu(&mut cpu, reg, val)?;
            }
        }

        self.epoch.advance()?;
        // Write validated RAM BEFORE refilling CPU PC/T pipeline so self-modifying
        // or IWRAM/EWRAM code edits are immediately visible to the fetched pipeline.
        for (addr, bytes) in &delta.mem {
            self.core.write_mem(*addr as u32, bytes)?;
        }
        if !delta.regs.is_empty() {
            self.core.write_cpu(&cpu)?;
        }
        if let Some(keys) = next_keys {
            self.keys_overridden = true;
            self.core.set_keys(keys);
        }
        if let Some(obs) = &mut self.observations {
            obs.applied(&mut self.core, delta);
        }
        // Invalidate transient step state after explicit state mutation.
        if !delta.regs.is_empty() || !delta.mem.is_empty() {
            self.pending_bl.clear();
            self.consumed_exec_bp = None;
            self.active_return_goal = None;
        }
        Ok(())
    }
}

impl ReversibleMachine for MgbaMachine {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
        self.check_poisoned()?;
        let (snapshot, snapshot_size) = self.core.save_state_aligned()?;
        let savedata = self.core.savedata_clone()?;
        let bytes = snapshot_size.saturating_add(savedata.len());
        let cp = GbaCheckpoint {
            at_frame_boundary: self.observations.as_ref().is_none_or(Observations::at_boundary),
            snapshot,
            snapshot_size,
            savedata,
            keys: self.core.get_keys(),
            keys_overridden: self.keys_overridden,
            last_frame: self.last_frame,
            pending_bl: self.pending_bl.clone(),
            consumed_exec_bp: self.consumed_exec_bp.clone(),
            active_return_goal: self.active_return_goal,
        };
        self.checkpoints.insert(cp, bytes)
    }

    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.check_poisoned()?;
        let cp = self.checkpoints.get(id)?;
        let at_frame_boundary = cp.at_frame_boundary;
        let snapshot = cp.snapshot.clone();
        let snapshot_size = cp.snapshot_size;
        let savedata = cp.savedata.clone();
        let keys = cp.keys;
        let keys_overridden = cp.keys_overridden;
        let last_frame = cp.last_frame;
        let pending_bl = cp.pending_bl.clone();
        let consumed_exec_bp = cp.consumed_exec_bp.clone();
        let active_return_goal = cp.active_return_goal;
        // Restore full hardware/CPU/RAM/VRAM/OAM/IO/savedata state WITHOUT rewinding
        // the observer's monotonic causal `Epoch` or installed probe table.
        self.core.load_state_aligned(&snapshot, snapshot_size)?;
        if let Err(err) = self.core.savedata_restore(&savedata) {
            // Core state was already loaded; poison session to prevent split-brain
            // execution with mismatched RAM and cartridge savedata.
            self.poisoned = true;
            return Err(err);
        }
        self.core.set_keys(keys);
        self.keys_overridden = keys_overridden;
        self.last_frame = last_frame;
        self.key_cursor = self.key_schedule.as_ref().map_or(0, |s| s.cursor_for(last_frame));
        self.pending_bl = pending_bl;
        self.consumed_exec_bp = consumed_exec_bp;
        self.active_return_goal = active_return_goal;
        if let Some(obs) = &mut self.observations {
            obs.restored(&mut self.core, at_frame_boundary);
        }
        // Re-sync watchpoints and clear any stale watch events from abandoned branch.
        self.sync_watches();
        let mut discard = [RawWatchEvent::default(); MAX_WATCH_EVENTS];
        let _ = self.core.drain_watch_events(&mut discard);
        Ok(())
    }

    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.checkpoints.remove(id).map(|_| ())
    }
}
