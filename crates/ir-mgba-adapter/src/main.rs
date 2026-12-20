#![deny(unsafe_code)]

use std::io;
use std::path::PathBuf;

use ir_mgba_adapter::{MgbaConfig, MgbaMachine, parse_key_schedule};
use ir_protocol::CheckpointBudget;
use ir_protocol::transport::{CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities, ServerLimits, serve_with_limits};

const DEFAULT_MAX_CHECKPOINTS: usize = 32;
const DEFAULT_MAX_CHECKPOINT_BYTES: usize = 64 * 1024 * 1024;

fn parse_args(args: impl IntoIterator<Item = String>) -> Result<MgbaConfig, String> {
    let mut rom_path: Option<PathBuf> = None;
    let mut save_path: Option<PathBuf> = None;
    let mut state_path: Option<PathBuf> = None;
    let mut skip_bios = true;
    let mut boot_frames = 0u32;
    let mut key_schedule = Vec::new();
    let mut max_checkpoints = DEFAULT_MAX_CHECKPOINTS;
    let mut max_checkpoint_bytes = DEFAULT_MAX_CHECKPOINT_BYTES;
    let mut max_steps = 2_000_000u64;

    let mut iter = args.into_iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--rom" => {
                let val = iter.next().ok_or("missing path for --rom")?;
                rom_path = Some(PathBuf::from(val));
            }
            "--save" => {
                let val = iter.next().ok_or("missing path for --save")?;
                save_path = Some(PathBuf::from(val));
            }
            "--state" => {
                let val = iter.next().ok_or("missing path for --state")?;
                state_path = Some(PathBuf::from(val));
            }
            "--no-skip-bios" => skip_bios = false,
            "--boot-frames" => {
                let val = iter.next().ok_or("missing count for --boot-frames")?;
                boot_frames = val.parse::<u32>().map_err(|_| format!("invalid --boot-frames `{val}`"))?;
            }
            "--keys" => {
                let val = iter.next().ok_or("missing spec for --keys")?;
                key_schedule = parse_key_schedule(&val)?;
            }
            "--max-checkpoints" => {
                let val = iter.next().ok_or("missing count for --max-checkpoints")?;
                max_checkpoints = val.parse::<usize>().map_err(|_| format!("invalid --max-checkpoints `{val}`"))?;
            }
            "--max-checkpoint-bytes" => {
                let val = iter.next().ok_or("missing size for --max-checkpoint-bytes")?;
                max_checkpoint_bytes = val.parse::<usize>().map_err(|_| format!("invalid --max-checkpoint-bytes `{val}`"))?;
            }
            "--max-steps" => {
                let val = iter.next().ok_or("missing count for --max-steps")?;
                max_steps = val.parse::<u64>().map_err(|_| format!("invalid --max-steps `{val}`"))?;
            }
            "--help" | "-h" => {
                return Err("usage: ir-mgba-adapter --rom FILE [--save FILE] [--state FILE] [--boot-frames N] [--keys SPEC] [--no-skip-bios] [--max-checkpoints N] [--max-checkpoint-bytes N] [--max-steps N]".into());
            }
            other => return Err(format!("unknown argument `{other}`")),
        }
    }

    let rom_path = rom_path.ok_or("missing required --rom FILE")?;
    let mut cfg = MgbaConfig::new(rom_path);
    cfg.save_path = save_path;
    cfg.state_path = state_path;
    cfg.skip_bios = skip_bios;
    cfg.boot_frames = boot_frames;
    cfg.key_schedule = key_schedule;
    cfg.checkpoint_budget = CheckpointBudget {
        max_checkpoints,
        max_total_bytes: max_checkpoint_bytes,
    };
    cfg.max_steps = max_steps;
    Ok(cfg)
}

fn main() {
    let config = match parse_args(std::env::args().skip(1)) {
        Ok(cfg) => cfg,
        Err(msg) => {
            eprintln!("ir-mgba-adapter: {msg}");
            std::process::exit(2);
        }
    };

    let mut machine = match MgbaMachine::open(&config) {
        Ok(m) => m,
        Err(err) => {
            eprintln!("ir-mgba-adapter: {err}");
            std::process::exit(1);
        }
    };

    let caps = Capabilities::from_bits(
        CAP_OBSERVE | CAP_MUTATE | CAP_REVERSIBLE | CAP_HW_WATCHPOINT,
    )
    .expect("static capability bits are valid");
    let limits = ServerLimits { max_steps: config.max_steps };
    let stdin = io::stdin();
    let stdout = io::stdout();
    if let Err(err) = serve_with_limits(stdin.lock(), stdout.lock(), &mut machine, caps, limits) {
        eprintln!("ir-mgba-adapter: session ended with error: {err}");
        std::process::exit(1);
    }
}
