#![deny(unsafe_code)]

use std::ffi::OsString;
use std::io;
use std::path::PathBuf;
use std::process::ExitCode;

use ir_mgba_adapter::{MgbaConfig, MgbaMachine, parse_key_schedule, parse_key_schedule_file};
use ir_protocol::CheckpointBudget;
use ir_protocol::transport::{CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, ServerLimits, serve_with_limits};

const DEFAULT_MAX_CHECKPOINTS: usize = 32;
const DEFAULT_MAX_CHECKPOINT_BYTES: usize = 64 * 1024 * 1024;

const USAGE: &str = "\
Run a GBA cartridge in mGBA for an IRPB client on stdin/stdout.
Usage: ir-mgba-adapter --rom FILE [OPTIONS]
Example via the client: custom-ir runtime probe --rom game.gba --probe exec:0x08000000

  --rom FILE                 Required GBA ROM (up to 32 MiB).
  --save FILE                Load a private save copy (up to 1 MiB); no write-back.
  --state FILE               Restore an emulator state after loading the save.
  --no-skip-bios             Do not skip the BIOS. By default mGBA skips it.
  --boot-frames N            Advance N frames before serving requests (default 0).
  --rtc-epoch N              Use UTC Unix seconds N + frame_counter / 60 (integer).
                             N: 946684800..=4030862011. Overrides saved clock settings;
                             pass again when reopening a state. Default: mGBA clock.
  --keys SPEC                Hold buttons or schedule them by emulator frame.
                             Example: 10:Start,20-24:A+B. Ranges include both ends;
                             overlapping masks combine. A bare mask applies to all frames.
                             Use None, 0x0..0x3ff or join A, B, Start, Select, Up, Down,
                             Left, Right, L and R with +. Default: no schedule.
  --keys-file FILE           Read a key schedule from a regular UTF-8 file (up to 4 MiB,
                             no symlinks). Supports # comments, blank lines, and comma- or
                             newline-separated FRAME[-END]:MASK entries. Cannot be combined
                             with --keys.
  --max-checkpoints N        Limit stored checkpoints (default 32).
  --max-checkpoint-bytes N   Limit total checkpoint storage in bytes (default 67108864).
  --max-steps N              Limit steps per run, excluding boot frames (default 2000000).
  -h, --help                 Show this help.

Requires an adapter built with libmgba. The client can set inputs, modify emulated
registers and memory, and restore checkpoints. Closing the adapter discards its state.";

fn arg_utf8(arg: OsString, flag: &str) -> Result<String, String> {
    arg.into_string()
        .map_err(|_| format!("{flag} requires valid UTF-8"))
}

fn parse_args(args: impl IntoIterator<Item = OsString>) -> Result<MgbaConfig, String> {
    let mut rom_path: Option<PathBuf> = None;
    let mut save_path: Option<PathBuf> = None;
    let mut state_path: Option<PathBuf> = None;
    let mut skip_bios = true;
    let mut boot_frames = 0u32;
    let mut rtc_epoch = None;
    let mut keys_spec: Option<String> = None;
    let mut keys_file: Option<PathBuf> = None;
    let mut max_checkpoints = DEFAULT_MAX_CHECKPOINTS;
    let mut max_checkpoint_bytes = DEFAULT_MAX_CHECKPOINT_BYTES;
    let mut max_steps = 2_000_000u64;

    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        match arg.to_str() {
            Some("--rom") => {
                let val = iter.next().ok_or("missing path for --rom")?;
                rom_path = Some(PathBuf::from(val));
            }
            Some("--save") => {
                let val = iter.next().ok_or("missing path for --save")?;
                save_path = Some(PathBuf::from(val));
            }
            Some("--state") => {
                let val = iter.next().ok_or("missing path for --state")?;
                state_path = Some(PathBuf::from(val));
            }
            Some("--no-skip-bios") => skip_bios = false,
            Some("--boot-frames") => {
                let val = arg_utf8(iter.next().ok_or("missing count for --boot-frames")?, "--boot-frames")?;
                boot_frames = val.parse::<u32>().map_err(|_| format!("invalid --boot-frames `{val}`"))?;
            }
            Some("--rtc-epoch") => {
                if rtc_epoch.is_some() {
                    return Err("repeated --rtc-epoch".into());
                }
                let val = arg_utf8(iter.next().ok_or("missing --rtc-epoch")?, "--rtc-epoch")?;
                let epoch = val.parse::<i64>().map_err(|_| format!("invalid --rtc-epoch `{val}`"))?;
                if !MgbaConfig::RTC_EPOCH_RANGE.contains(&epoch) {
                    return Err(format!("--rtc-epoch must be in {:?}", MgbaConfig::RTC_EPOCH_RANGE));
                }
                rtc_epoch = Some(epoch);
            }
            Some("--keys") => {
                if keys_spec.is_some() {
                    return Err("repeated --keys".into());
                }
                let val = arg_utf8(iter.next().ok_or("missing spec for --keys")?, "--keys")?;
                keys_spec = Some(val);
            }
            Some("--keys-file") => {
                if keys_file.is_some() {
                    return Err("repeated --keys-file".into());
                }
                let val = iter.next().ok_or("missing path for --keys-file")?;
                keys_file = Some(PathBuf::from(val));
            }
            Some("--max-checkpoints") => {
                let val = arg_utf8(iter.next().ok_or("missing count for --max-checkpoints")?, "--max-checkpoints")?;
                max_checkpoints = val.parse::<usize>().map_err(|_| format!("invalid --max-checkpoints `{val}`"))?;
            }
            Some("--max-checkpoint-bytes") => {
                let val = arg_utf8(iter.next().ok_or("missing size for --max-checkpoint-bytes")?, "--max-checkpoint-bytes")?;
                max_checkpoint_bytes = val.parse::<usize>().map_err(|_| format!("invalid --max-checkpoint-bytes `{val}`"))?;
            }
            Some("--max-steps") => {
                let val = arg_utf8(iter.next().ok_or("missing count for --max-steps")?, "--max-steps")?;
                max_steps = val.parse::<u64>().map_err(|_| format!("invalid --max-steps `{val}`"))?;
            }
            Some("--help" | "-h") => {
                return Err(USAGE.into());
            }
            _ => return Err(format!("unknown argument `{}`; use ir-mgba-adapter --help for options", arg.to_string_lossy())),
        }
    }

    let key_schedule = match (keys_spec.as_deref(), keys_file.as_deref()) {
        (Some(_), Some(_)) => return Err("pass either --keys or --keys-file, not both".into()),
        (Some(val), None) => parse_key_schedule(val).map_err(|e| {
            format!("invalid --keys schedule: {e}; use a mask or FRAME[-END]:MASK entries separated by commas")
        })?,
        (None, Some(path)) => parse_key_schedule_file(path)
            .map_err(|e| format!("invalid --keys-file: {e}"))?,
        (None, None) => Vec::new(),
    };
    let rom_path = rom_path.ok_or("missing required --rom FILE")?;
    let mut cfg = MgbaConfig::new(rom_path);
    cfg.save_path = save_path;
    cfg.state_path = state_path;
    cfg.skip_bios = skip_bios;
    cfg.boot_frames = boot_frames;
    cfg.rtc_epoch = rtc_epoch;
    cfg.key_schedule = key_schedule;
    cfg.checkpoint_budget = CheckpointBudget {
        max_checkpoints,
        max_total_bytes: max_checkpoint_bytes,
    };
    cfg.max_steps = max_steps;
    Ok(cfg)
}

fn run() -> Result<(), (u8, String)> {
    let config = parse_args(std::env::args_os().skip(1)).map_err(|msg| (2u8, msg))?;
    // mGBA converts RTC seconds with localtime_r. Never mutate the process
    // environment from the library, or change the host's unpinned timezone.
    #[cfg(unix)]
    if config.rtc_epoch.is_some() && !MgbaConfig::has_pinned_rtc_env() {
        use std::os::unix::process::CommandExt;
        const REEXEC: &str = "IR_MGBA_RTC_REEXEC";
        // Secure execution can strip TZDIR on every exec.
        if std::env::var_os(REEXEC).is_some() {
            return Err((1, "cannot retain TZ=UTC0 and TZDIR=/dev/null after restart (possible secure execution)".into()));
        }
        let exe = std::env::current_exe().map_err(|e| (1, format!("cannot locate adapter: {e}")))?;
        let err = std::process::Command::new(exe)
            .args(std::env::args_os().skip(1))
            .env("TZ", "UTC0")
            .env("TZDIR", "/dev/null")
            .env(REEXEC, "1")
            .exec();
        return Err((1, format!("cannot restart adapter in UTC: {err}")));
    }
    let mut machine = MgbaMachine::open(&config).map_err(|err| (1u8, format!("cannot start mGBA with --rom {}: {err}", config.rom_path.display())))?;

    let caps = Capabilities::from_bits(
        CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE | CAP_HW_WATCHPOINT,
    )
    .expect("static capability bits are valid");
    let limits = ServerLimits { max_steps: config.max_steps };
    let stdin = io::stdin();
    let stdout = io::stdout();
    serve_with_limits(stdin.lock(), stdout.lock(), &mut machine, caps, limits)
        .map_err(|err| (1u8, format!("session ended with error: {err}")))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, msg)) => {
            eprintln!("ir-mgba-adapter: {msg}");
            ExitCode::from(code)
        }
    }
}
