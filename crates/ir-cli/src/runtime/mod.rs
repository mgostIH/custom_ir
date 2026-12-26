use std::{io::Write, path::{Path, PathBuf}};

use ir_index::WorkspaceSession;
use arch_common::MachineTarget;
use ir_protocol::{RuntimeEvent, StopReport};
use ir_runtime::engines::{DifferentialReport, Divergence};
use ir_workbench::{ProbePlanOptions, plan_probes};
use serde::Deserialize;

use ir_image::elf;
use crate::{format::Format, target::{BoundTarget, ExecutionPermission, ExecutionTarget}};

#[cfg(unix)]
mod gba;
#[cfg(unix)]
mod gdb;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod live;
#[cfg(unix)]
mod process;
mod render;
#[cfg(unix)]
pub(crate) mod session;
#[cfg(not(unix))]
pub(crate) mod session {
    use serde_json::Value;
    pub(crate) use super::{CloseRequest, ExtractRequest, InspectRequest, StartRequest};
    #[derive(Default)]
    pub(crate) struct SessionManager;
    impl SessionManager {
        pub(crate) fn new() -> Self { Self }
        pub(crate) fn start(
            &mut self,
            _l: Option<crate::runtime::LiveImage<'_>>,
            _g: Option<crate::runtime::GbaLiveImage<'_>>,
            _e: Option<crate::runtime::GdbExtraImage<'_>>,
            _r: StartRequest,
            _p: Option<(ir_image::RevisionId, ir_image::PatchSet, String, u64)>,
        ) -> Result<Value, String> { Err("persistent runtime sessions require Unix".into()) }
        pub(crate) fn is_patched_or_diverged(&mut self, _id: u64) -> bool { false }
        pub(crate) fn inspect(&mut self, _r: InspectRequest) -> Result<Value, String> { Err("persistent runtime sessions require Unix".into()) }
        pub(crate) fn control_json(
            &mut self,
            _v: Value,
            _lookup: &dyn Fn(&str) -> Result<(ir_image::RevisionId, ir_image::PatchSet, String, u64), String>,
        ) -> Result<Value, String> { Err("persistent runtime sessions require Unix".into()) }
        pub(crate) fn close(&mut self, _id: u64) -> Result<Value, String> { Err("persistent runtime sessions require Unix".into()) }
        pub(crate) fn extract_observations(&mut self, _req: ExtractRequest) -> Result<Value, String> { Err("persistent runtime sessions require Unix".into()) }
    }
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StartRequest {
    #[serde(default)]
    pub backend: Option<String>,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub max_events: Option<usize>,
    #[serde(default)]
    pub max_steps: Option<u64>,
    #[serde(default)]
    pub boot_frames: Option<u32>,
    #[serde(default)]
    pub rtc_epoch: Option<i64>,
    #[serde(default)]
    pub state_path: Option<String>,
    #[serde(default)]
    pub save_path: Option<String>,
    #[serde(default)]
    pub keys: Option<String>,
    #[serde(default)]
    pub keys_file: Option<String>,
    #[serde(default)]
    pub timeout_ms: Option<u64>,
    #[serde(default)]
    pub gdb_endpoint: Option<String>,
    #[serde(default)]
    pub runtime_base: Option<String>,
    #[serde(default)]
    pub allow_unverified: bool,
    #[serde(default)]
    pub revision_id: Option<String>,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub(crate) enum MemorySpanArg {
    Text(String),
    Structured { addr: String, len: u32 },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct InspectRequest {
    pub session_id: u64,
    #[serde(default)]
    pub registers: Vec<String>,
    #[serde(default)]
    pub memory: Vec<MemorySpanArg>,
    #[serde(default)]
    pub include_objects: bool,
    #[serde(default)]
    pub include_events: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CloseRequest {
    pub session_id: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ExtractRequest {
    pub session_id: u64,
    pub label: Option<String>,
    pub branch: Option<u64>,
    pub after: Option<u64>,
    pub through: Option<u64>,
    pub snapshot_id: Option<u64>,
    pub entry: Option<crate::proof::Coordinate>,
}

pub(crate) const LIVE_SUPPORTED: bool = cfg!(all(target_os = "linux", target_arch = "x86_64"));
pub(crate) const MAX_TIMEOUT_MS: u64 = 10_000;
pub(crate) const MAX_EVENTS: usize = 4096;
pub(crate) const MAX_STEPS: u64 = 1_000_000;
pub(crate) const MAX_PROBES: usize = 256;
pub(crate) const MAX_STACK_BYTES: u32 = 65_536;
pub(crate) const MAX_CHASE_DEPTH: usize = 32;
pub(crate) const MAX_ARGUMENTS: usize = 64;
pub(crate) const MAX_ARGUMENT_BYTES: usize = 4096;
pub(crate) const MAX_SPANS: usize = 64;

// Match MgbaConfig: reserve enough of 2000..=2099 for every u32 frame.
pub(crate) const RTC_EPOCH_RANGE: std::ops::RangeInclusive<i64> =
    946_684_800..=4_102_444_799 - u32::MAX as i64 / 60;

fn validate_rtc_epoch(epoch: i64, name: &str) -> Result<i64, String> {
    if !RTC_EPOCH_RANGE.contains(&epoch) {
        return Err(format!("{name} must be in {RTC_EPOCH_RANGE:?}"));
    }
    Ok(epoch)
}

pub(super) const USAGE: &str = "\
Plan probes offline, record a run, find the first observed difference, or check a return.
Usage: custom-ir runtime plan --index INDEX [--target SEL] [--open-only]
                              [--include-global-writes] [--max-probes N]
       custom-ir runtime probe TARGET [OBSERVATIONS] [--trace-out FILE] [-- ARGS...]
       custom-ir runtime diverge TARGET [OBSERVATIONS] RUNS
       custom-ir runtime diff-exec TARGET (--symbol NAME | --entry ADDR) [CAPTURE] [-- ARGS...]
All commands: --format text|json (default text). Only plan runs without a target.
Examples:
  custom-ir runtime plan --index app.index --open-only
  custom-ir runtime probe --elf ./app --probe exec:main:regs=rdi
  custom-ir runtime diverge --elf ./app --probe exec:main:regs=rdi --run-a one --run-b one two
  custom-ir runtime diff-exec --elf ./app --symbol main

plan: List candidate probes in index coordinates, not necessarily installable instructions.
  --target SEL             Limit to one indexed function by name or address (default all).
  --open-only              Omit corroborated sites. Both modes skip exhaustive sites,
                           linkage stubs and trampoline calls.
  --include-global-writes  Fill remaining slots with watches on bounded global writes.
  --max-probes N           Limit the plan to 1..256 probes (default 256).

Live targets and RUNS for diverge (put program arguments last):
  Linux x86-64: --elf FILE launches a local program under ptrace, without a sandbox.
    Run only trusted programs. The child reads from /dev/null. Only the tail of
    its stdout and stderr is forwarded to stderr.
    Cleanup kills a still-running child. Pass args after -- for probe or diff-exec.
    For diverge use --run-a ARGS... --run-b ARGS... (two launches, one deadline).
    Each run accepts up to 64 arguments of at most 4096 bytes each.
  mGBA on Unix: --rom FILE or --real DIR loads a GBA ROM (up to 32 MiB).
    DIR supplies pokeemerald.gba and optionally pokeemerald.elf for symbols.
    For diverge use --keys-a MASK --keys-b MASK to override scheduled keys in two
    branches from the same checkpoint after boot.
  GDB on Unix: --gdb HOST:PORT (--elf FILE | --pe FILE | --n64 FILE | --rom FILE)
    Connect to a running TCP stub and resume its target. Use --gdb-b HOST:PORT
    for the second run of diverge. Start each target with its own arguments.
    ELF: x86-64, big-endian MIPS O32 or little-endian ARM/GBA. PE: x86-64.
    N64: big-endian .z64 boot payload. ROM: GBA.
  --adapter PATH overrides the backend executable. Otherwise use CUSTOM_IR_PTRACE_ADAPTER,
    CUSTOM_IR_MGBA_ADAPTER or CUSTOM_IR_GDB_ADAPTER, then look beside custom-ir.
  --timeout-ms N sets the deadline in milliseconds. Linux: 1..10000 (default 5000);
    mGBA: 1..60000 (15000); GDB: 100..60000 (10000 per operation, plus recovery time).

OBSERVATIONS for probe and diverge:
  Repeat --probe SPEC or --watch ADDR_OR_SYMBOL:LEN[:w|rw] (bytes; default writes,
  rw includes reads). Linux diverge needs at least one probe, watch or planned site.
    exec:SEL[:regs=REG,...]       Observe an instruction, e.g. a function entry.
    call:SEL[:regs=REG,...]       Observe a call instruction, not the callee entry.
    transfer:SEL[:call|jump|direct]  Record an indirect call, indirect jump or direct call.
    watch:ADDR_OR_SYMBOL:LEN[:w|rw]  Same as --watch.
  --index INDEX checks image identity and supports indexed names on Linux and GDB.
  --plan-open adds open transfer sites. --plan-all also adds corroborated sites,
    not exhaustive ones. Both need --index on Linux or mGBA. Explicit probes
    come first and count toward the limit of 256.
  --max-events N caps each Linux or GDB run at 1..4096 events (defaults 4096 and 1024).
    Both accept up to 256 probes including watches. Limits can leave a partial recording.
  --trace-out FILE (probe only) creates a new ir-trace v2 file from verified observations.
    It omits external destinations, watch hits and standalone register captures.
  Linux: SEL is a symbol or link-time hex address, optionally +OFFSET. static@HEX
    includes the analysis base. Transfer kind is decoded; append :vptr=REG+OFF to
    read a receiver pointer at that address. Up to four naturally aligned watches
    of 1, 2, 4 or 8 bytes. Image watches relocate; hits report the stopped PC.
  mGBA: SEL is a symbol or decimal/0x address (odd for Thumb, even for ARM).
    Transfer kind defaults to the decoded kind or indirect jump. Up to 32 watches.
    Text shows the first 32 events; JSON includes all recorded events.
  GDB: use a static 0x address, ELF symbol or PE export. Append :arm or :thumb to
    ARM code selectors (default ARM for numeric addresses). Transfer kind defaults
    to indirect call; specify the actual kind, as the stub single-steps without decoding.
    Use :regs=REG,... on transfers too. Add :break to stop on a probe or watch.
    Watches take runtime 0x addresses or relocated names, decimal lengths 1..65536,
    and also accept :r for reads only. Hits do not include changed bytes.

CAPTURE for diff-exec: run to the selected function, then compare live execution
  with lifted IR at return, including captured writable memory. Missing data can stop replay.
  --mem-span REG+OFF:LEN   Capture bytes relative to an entry register (offset optional).
  --mem-abs ADDR:LEN       Capture bytes at a runtime address or, on Linux, a relocated symbol.
    Repeat either option (64 explicit spans on Linux; 4 MiB total snapshot budget).
  Linux: --stack-bytes N captures N bytes below rsp (1..65536, default 4096) and
    N clamped to 8..256 above it. --chase-depth N follows 1..32 links from rdi,
    reading 64 bytes per readable node (off by default). --max-steps N limits IR
    only (1..1000000, default 100000). Compare rax, rsp, preserved general registers
    and ymm0/ymm1 when available. Check the report even on exit 0.
  mGBA: --arm or --thumb overrides the numeric entry mode. Repeat --reg REG=VALUE
    to set entry registers. --force-entry jumps there instead of waiting, sets PC
    and mode, disables interrupts and supplies a sentinel LR unless overridden.
    Compare r0..r14 and flags. Exit 0 for a match, 1 for mismatch, 2 for a boundary.
  GDB: return check only, no IR replay or memory capture. For ARM use --arm or
    --thumb. Exit 0 on return, 2 if stopped before return or on error.

mGBA options:
  --save FILE loads a private save copy (up to 1 MiB); --state FILE restores emulator
    state after loading the save. --boot-frames N advances N frames first (default 0).
  --rtc-epoch N sets UTC Unix seconds to N + frame_counter / 60 (integer division).
    N: 946684800..=4030862011. Overrides saved clock settings; supply again with
    --state. The default uses mGBA's normal clock.
  --keys SPEC schedules buttons by frame, e.g. 10:Start,20-24:A+B (inclusive).
    A bare MASK holds keys throughout. Use None, 0x0..0x3ff or names joined by +:
    A, B, Select, Start, Right, Left, Up, Down, R, L.
  --keys-file FILE reads a key schedule from a regular UTF-8 file (up to 4 MiB,
    no symlinks) with # comments, blank lines, and comma- or newline-separated
    entries. Cannot be combined with --keys.
  --max-steps N limits each run and IR replay to N steps (positive, default 200000).
    Use this instead of --max-events.

GDB options:
  --runtime-base HEX overrides automatic load address detection.
  --patch FILE.json checks against an already patched target; it does not install
    the patch. Use without --index. Each executable edit is limited to 16 KiB.
  --allow-unverified permits attachment despite remote byte mismatches or refused reads.
  --on-close detach|kill detaches by default; kill requests target termination.
    Trace export needs full verification at a live stop. Use :break or --max-events
    before exit. GDB normally checks up to 4 KiB at each end of an executable
    span. Sampled or unverified captures cannot be exported.";

#[derive(Clone, Copy)]
pub(crate) struct LiveImage<'a> {
    pub path: &'a Path,
    pub elf: &'a elf::Executable,
    pub target: ExecutionTarget<'a>,
    pub forward_stderr: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct GbaLiveImage<'a> {
    pub path: &'a Path,
    pub sha1: [u8; 20],
    pub len: u64,
    /// Optional paired ELF symbol image from `--real`, retaining checked GBA function extents.
    pub symbols: Option<&'a [u8]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum GdbExtraKind {
    Pe,
    N64,
}

#[derive(Clone, Copy)]
pub(crate) struct GdbExtraImage<'a> {
    pub path: &'a Path,
    pub kind: GdbExtraKind,
    pub sha1: [u8; 20],
    pub len: u64,
    pub base: Option<u64>,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct PlanArgs {
    pub target: Option<String>,
    pub open_only: bool,
    pub include_global_writes: bool,
    pub max_probes: Option<usize>,
}

#[derive(Default)]
pub(crate) struct ObserveArgs {
    pub plan_open: bool,
    pub plan_all: bool,
    pub probes: Vec<String>,
    pub watches: Vec<String>,
    pub max_events: Option<usize>,
    pub timeout_ms: Option<u64>,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct DivergeArgs {
    #[serde(default)] pub plan_open: bool,
    #[serde(default)] pub plan_all: bool,
    #[serde(default)] pub probes: Vec<String>,
    #[serde(default)] pub watches: Vec<String>,
    pub max_events: Option<usize>,
    pub timeout_ms: Option<u64>,
    pub run_a: Vec<String>,
    pub run_b: Vec<String>,
}

impl DivergeArgs {
    pub(crate) fn split(self) -> (ObserveArgs, Vec<String>, Vec<String>) {
        let Self { plan_open, plan_all, probes, watches, max_events, timeout_ms, run_a, run_b } = self;
        (ObserveArgs { plan_open, plan_all, probes, watches, max_events, timeout_ms }, run_a, run_b)
    }
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct ProbeArgs {
    pub plan_open: bool,
    pub plan_all: bool,
    pub probes: Vec<String>,
    pub watches: Vec<String>,
    pub max_events: Option<usize>,
    pub timeout_ms: Option<u64>,
    pub args: Vec<String>,
}

impl ProbeArgs {
    pub(crate) fn split(self) -> (ObserveArgs, Vec<String>) {
        let Self { plan_open, plan_all, probes, watches, max_events, timeout_ms, args } = self;
        (ObserveArgs { plan_open, plan_all, probes, watches, max_events, timeout_ms }, args)
    }
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct DiffArgs {
    pub symbol: Option<String>,
    pub entry: Option<String>,
    pub mem_span: Vec<String>,
    pub mem_abs: Vec<String>,
    pub stack_bytes: Option<u32>,
    pub max_steps: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub chase_depth: Option<usize>,
    pub args: Vec<String>,
}

pub(crate) struct DiffRun {
    pub arch: MachineTarget,
    pub report: DifferentialReport,
}

pub(crate) struct DivergeRun {
    pub arch: MachineTarget,
    pub divergence: Option<Divergence>,
    pub events_a: usize,
    pub events_b: usize,
    pub stop_a: StopReport,
    pub stop_b: StopReport,
    pub event_a: Option<RuntimeEvent>,
    pub event_b: Option<RuntimeEvent>,
}

pub(crate) fn write_plan(session: &mut WorkspaceSession, args: PlanArgs, format: Format, out: &mut impl Write) -> Result<(), String> {
    let max_probes = bounded(args.max_probes, MAX_PROBES, MAX_PROBES, "max_probes")?;
    let function_entry = args.target.as_deref().map(|name| {
        crate::image_bytes::validate_selector(name)?;
        session.select_entry(name, None).map(ir_workbench::coord_from_pc)
    }).transpose()?;
    let options = ProbePlanOptions {
        max_probes,
        function_entry,
        include_corroborated_sites: !args.open_only,
        include_global_writes: args.include_global_writes,
        ..ProbePlanOptions::default()
    };
    let contract = &session.header().semantic_contract;
    let profile = arch_common::TargetProfile::for_format(contract.isa.parse()?, arch_common::BinaryFormat::Raw)
        .ok_or("unsupported runtime ISA")?;
    let arch = MachineTarget::bind(profile, contract.abi.parse()?).map_err(|e| e.to_string())?;
    let index = session.report_snapshot()?;
    let specs = plan_probes(index, &options);
    render::write_plan(arch, &specs, index, &options, format, out)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) use live::{diff, diverge, probe};

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn probe(_: LiveImage<'_>, _: Option<&mut WorkspaceSession>, _: ObserveArgs, _: &[String], _: Option<&Path>) -> Result<ir_protocol::Recording, String> {
    Err("local ELF execution requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn diff(_: LiveImage<'_>, _: DiffArgs, _: Option<&Path>) -> Result<DiffRun, String> {
    Err("local ELF execution requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn diverge(_: LiveImage<'_>, _: Option<&mut WorkspaceSession>, _: ObserveArgs, _: &[String], _: &[String], _: Option<&Path>) -> Result<DivergeRun, String> {
    Err("local ELF execution requires Linux x86-64".into())
}

pub(crate) use render::{write_diff, write_divergence, write_probe};

fn bounded<T: Copy + PartialOrd + Default + std::fmt::Display>(value: Option<T>, default: T, max: T, name: &str) -> Result<T, String> {
    let value = value.unwrap_or(default);
    if value <= T::default() || value > max { return Err(format!("{name} must be in 1..={max}")); }
    Ok(value)
}

fn one<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() { return Err(format!("repeated {flag}")); }
    Ok(())
}

fn count<T: std::str::FromStr>(value: &str, flag: &str) -> Result<T, String> {
    value.parse().map_err(|_| format!("{flag} expects an integer"))
}

fn output_format(value: &str) -> Result<Format, String> {
    match value {
        "text" => Ok(Format::Text),
        "json" => Ok(Format::Json),
        _ => Err("--format expects text or json".into()),
    }
}

fn run_plan(mut args: std::iter::Peekable<impl Iterator<Item = String>>, out: &mut impl Write) -> Result<(), String> {
    let mut index = None;
    let mut options = PlanArgs::default();
    let mut format = None;
    while let Some(flag) = args.next() {
        let mut value = || args.next_if(|s| crate::image_bytes::is_value(s))
            .ok_or_else(|| format!("{flag} requires a value"));
        match flag.as_str() {
            "--index" => one(&mut index, value()?, &flag)?,
            "--target" => one(&mut options.target, value()?, &flag)?,
            "--open-only" if !options.open_only => options.open_only = true,
            "--include-global-writes" if !options.include_global_writes => options.include_global_writes = true,
            "--open-only" | "--include-global-writes" => return Err(format!("repeated {flag}")),
            "--max-probes" => one(&mut options.max_probes, count(&value()?, &flag)?, &flag)?,
            "--format" => one(&mut format, output_format(&value()?)?, &flag)?,
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    let mut session = WorkspaceSession::open(index.ok_or("runtime plan requires --index INDEX")?)?;
    write_plan(&mut session, options, format.unwrap_or_default(), out)
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<std::process::ExitCode, String> {
    use std::process::ExitCode;
    let mut args = args.into_iter().peekable();
    let command = args.next().ok_or(USAGE)?;
    if args.peek().is_some_and(|s| s == "--help" || s == "-h") {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }
    if command == "plan" {
        return run_plan(args, out).map(|()| ExitCode::SUCCESS);
    }
    let observing = matches!(command.as_str(), "probe" | "diverge");
    if !observing && command != "diff-exec" { return Err(format!("unknown runtime command {command}\n{USAGE}")); }
    let mut observe = ObserveArgs::default();
    let mut diff_args = DiffArgs::default();
    let mut path = None;
    let mut rom_path: Option<PathBuf> = None;
    let mut pe_path: Option<PathBuf> = None;
    let mut n64_path: Option<PathBuf> = None;
    let mut gdb_endpoint: Option<String> = None;
    let mut gdb_endpoint_b: Option<String> = None;
    let mut runtime_base: Option<u64> = None;
    let mut on_close: Option<String> = None;
    let mut allow_unverified = false;
    let mut real_dir: Option<PathBuf> = None;
    let mut save_path: Option<PathBuf> = None;
    let mut state_path: Option<PathBuf> = None;
    let mut boot_frames: u32 = 0;
    let mut rtc_epoch = None;
    let mut keys_spec: Option<String> = None;
    let mut keys_file: Option<PathBuf> = None;
    let mut keys_a: Option<String> = None;
    let mut keys_b: Option<String> = None;
    let mut force_arm = false;
    let mut force_thumb = false;
    let mut force_entry = false;
    let mut reg_overrides: Vec<String> = Vec::new();
    let mut adapter: Option<PathBuf> = None;
    let mut patch_path: Option<PathBuf> = None;
    let mut index = None;
    let mut format = None;
    let mut trace_out = None;
    let mut target_args = vec![];
    let mut second_args = None;
    let mut gba_max_steps: Option<u64> = None;
    let mut gba_timeout_ms: Option<u64> = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--" if command != "diverge" => {
                target_args = args.collect();
                break;
            }
            "--run-a" if command == "diverge" => {
                target_args = std::iter::from_fn(|| args.next_if(|s| s != "--run-b")).collect();
                args.next().ok_or("diverge requires --run-b after --run-a; put both argument lists last")?;
                second_args = Some(args.collect::<Vec<_>>());
                break;
            }
            "--plan-open" | "--plan-all" if observing => {
                if observe.plan_open || observe.plan_all { return Err("supply only one --plan-open or --plan-all".into()); }
                observe.plan_open = flag == "--plan-open";
                observe.plan_all = flag == "--plan-all";
                continue;
            }
            "--allow-unverified" => {
                if std::mem::replace(&mut allow_unverified, true) {
                    return Err("repeated --allow-unverified".into());
                }
                continue;
            }
            "--arm" if !observing => { force_arm = true; continue; }
            "--thumb" if !observing => { force_thumb = true; continue; }
            "--force-entry" if !observing => { force_entry = true; continue; }
            _ => {}
        }
        let mut value = || args.next_if(|s| crate::image_bytes::is_value(s)).ok_or_else(|| format!("{flag} requires a value"));
        match flag.as_str() {
            "--elf" => one(&mut path, value()?, &flag)?,
            "--pe" => one(&mut pe_path, value()?.into(), &flag)?,
            "--n64" => one(&mut n64_path, value()?.into(), &flag)?,
            "--gdb" => one(&mut gdb_endpoint, value()?, &flag)?,
            "--gdb-b" if command == "diverge" => one(&mut gdb_endpoint_b, value()?, &flag)?,
            "--runtime-base" => {
                let raw = value()?;
                let rb = ir_index::overlay::parse_address(&raw)
                    .ok_or_else(|| format!("--runtime-base expects hex address, got {raw:?}"))?;
                one(&mut runtime_base, rb, &flag)?;
            }
            "--on-close" => {
                let mode = value()?;
                if mode != "detach" && mode != "kill" {
                    return Err("--on-close expects detach or kill".into());
                }
                one(&mut on_close, mode, &flag)?;
            }
            "--rom" => one(&mut rom_path, value()?.into(), &flag)?,
            "--real" => one(&mut real_dir, value()?.into(), &flag)?,
            "--save" => one(&mut save_path, value()?.into(), &flag)?,
            "--state" => one(&mut state_path, value()?.into(), &flag)?,
            "--boot-frames" => boot_frames = count(&value()?, &flag)?,
            "--rtc-epoch" => one(&mut rtc_epoch, validate_rtc_epoch(count(&value()?, &flag)?, &flag)?, &flag)?,
            "--keys" => one(&mut keys_spec, value()?, &flag)?,
            "--keys-file" => one(&mut keys_file, value()?.into(), &flag)?,
            "--keys-a" if command == "diverge" => one(&mut keys_a, value()?, &flag)?,
            "--keys-b" if command == "diverge" => one(&mut keys_b, value()?, &flag)?,
            "--reg" if !observing => reg_overrides.push(value()?),
            "--adapter" => one(&mut adapter, value()?.into(), &flag)?,
            "--patch" => one(&mut patch_path, value()?.into(), &flag)?,
            "--format" => one(&mut format, output_format(&value()?)?, &flag)?,
            "--index" if observing => one(&mut index, value()?, &flag)?,
            "--probe" if observing => observe.probes.push(value()?),
            "--watch" if observing => observe.watches.push(value()?),
            "--trace-out" if command == "probe" => one(&mut trace_out, value()?, &flag)?,
            "--max-events" if observing => one(&mut observe.max_events, count(&value()?, &flag)?, &flag)?,
            "--timeout-ms" if observing => {
                let v: u64 = count(&value()?, &flag)?;
                gba_timeout_ms = Some(v);
                one(&mut observe.timeout_ms, v, &flag)?;
            }
            "--timeout-ms" => {
                let v: u64 = count(&value()?, &flag)?;
                gba_timeout_ms = Some(v);
                one(&mut diff_args.timeout_ms, v, &flag)?;
            }
            "--max-steps" => {
                let v: u64 = count(&value()?, &flag)?;
                gba_max_steps = Some(v);
                if !observing {
                    one(&mut diff_args.max_steps, v, &flag)?;
                }
            }
            "--symbol" if !observing => one(&mut diff_args.symbol, value()?, &flag)?,
            "--entry" if !observing => one(&mut diff_args.entry, value()?, &flag)?,
            "--mem-span" if !observing => diff_args.mem_span.push(value()?),
            "--mem-abs" if !observing => diff_args.mem_abs.push(value()?),
            "--stack-bytes" if !observing => one(&mut diff_args.stack_bytes, count(&value()?, &flag)?, &flag)?,
            "--chase-depth" if !observing => one(&mut diff_args.chase_depth, count(&value()?, &flag)?, &flag)?,
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    if rtc_epoch.is_some() && (gdb_endpoint.is_some() || (rom_path.is_none() && real_dir.is_none())) {
        return Err("--rtc-epoch applies only to local mGBA runtime targets (--rom or --real), not Linux or GDB".into());
    }
    if let Some(endpoint) = gdb_endpoint {
        #[cfg(not(unix))]
        return Err("GDB runtime requires a Unix host".into());
        #[cfg(unix)]
        {
            if real_dir.is_some()
                || save_path.is_some()
                || state_path.is_some()
                || boot_frames != 0
                || keys_spec.is_some()
                || keys_file.is_some()
                || keys_a.is_some()
                || keys_b.is_some()
                || force_entry
                || !reg_overrides.is_empty()
                || observe.plan_open
                || observe.plan_all
                || gba_max_steps.is_some()
                || !target_args.is_empty()
                || second_args.is_some()
                || !diff_args.mem_span.is_empty()
                || !diff_args.mem_abs.is_empty()
                || diff_args.stack_bytes.is_some()
                || diff_args.chase_depth.is_some()
            {
                return Err("unsupported option supplied with --gdb: omit emulator settings, program arguments, probe plans, step limits and memory capture options; see `custom-ir runtime --help`".into());
            }
            if command != "diff-exec" && (force_arm || force_thumb) {
                return Err("--arm/--thumb with --gdb apply only to diff-exec".into());
            }
            if command != "diverge" && gdb_endpoint_b.is_some() {
                return Err("--gdb-b applies only to `runtime diverge --gdb`".into());
            }
            let mut target = match (path.as_deref(), pe_path.as_deref(), n64_path.as_deref(), rom_path.as_deref()) {
                (Some(p), None, None, None) => gdb::GdbTarget::load_elf(Path::new(p))?,
                (None, Some(p), None, None) => gdb::GdbTarget::load_pe(p)?,
                (None, None, Some(p), None) => gdb::GdbTarget::load_n64(p)?,
                (None, None, None, Some(p)) => gdb::GdbTarget::load_rom(p)?,
                _ => return Err("runtime --gdb requires exactly one of --elf, --pe, --n64, or --rom".into()),
            };
            if let Some(patch_file) = patch_path.as_deref() {
                let parsed = ir_workbench::workspace::patches::read_patch_file(patch_file)?;
                let parsed_base = ir_workbench::workspace::patches::parse_hex_u64(&parsed.static_base, "static_base")?;
                let admitted = match target.format_flag {
                    "pe" => ir_image::admit(
                        ir_image::ImageSource::Pe(&target.raw_bytes),
                        ir_image::PlacementRequest::at(parsed_base),
                        ir_image::AdmissionPolicy::default(),
                    ),
                    "n64" => ir_image::admit(
                        ir_image::ImageSource::N64(target.raw_bytes.clone()),
                        ir_image::PlacementRequest::default(),
                        ir_image::AdmissionPolicy::default(),
                    ),
                    "gba" => ir_image::admit_cartridge(
                        target.raw_bytes.clone(),
                        None,
                        ir_image::PlacementRequest::default(),
                        ir_image::AdmissionPolicy::AllowRawCartridge,
                    ),
                    _ => {
                        let req = if target.elf.as_ref().is_some_and(|e| e.pie) {
                            ir_image::PlacementRequest::at(parsed_base)
                        } else {
                            ir_image::PlacementRequest::default()
                        };
                        ir_image::admit(
                            ir_image::ImageSource::Elf(&target.raw_bytes),
                            req,
                            ir_image::AdmissionPolicy::default(),
                        )
                    }
                }
                .map_err(|e| e.to_string())?;
                let rev = parsed.bind_and_apply(&admitted)?;
                target.apply_revision(&rev)?;
            }
            let gdb_args = gdb::GdbRunArgs {
                endpoint,
                runtime_base,
                timeout_ms: gba_timeout_ms,
                on_close: on_close.unwrap_or_else(|| "detach".into()),
                adapter,
                allow_unverified,
            };
            let mut index = index.map(WorkspaceSession::open).transpose()?;
            let format = format.unwrap_or(Format::Text);
            return match command.as_str() {
                "probe" => gdb::run_probe(&target, &gdb_args, index.as_mut(), observe, trace_out.as_deref(), format, out)
                    .map(|()| ExitCode::SUCCESS),
                "diverge" => {
                    let ep_b = gdb_endpoint_b.ok_or("runtime diverge --gdb requires --gdb-b HOST:PORT")?;
                    gdb::run_diverge(&target, &gdb_args, index.as_mut(), observe, &ep_b, format, out)
                        .map(|()| ExitCode::SUCCESS)
                }
                "diff-exec" => {
                    let sel = diff_args.symbol.or(diff_args.entry)
                        .ok_or("runtime diff-exec --gdb requires --symbol or --entry")?;
                    gdb::run_return_check(&target, &gdb_args, &sel, force_arm, force_thumb, format, out)
                }
                _ => Err(format!("unknown runtime command {command}")),
            };
        }
    }
    if pe_path.is_some()
        || n64_path.is_some()
        || gdb_endpoint_b.is_some()
        || runtime_base.is_some()
        || on_close.is_some()
        || allow_unverified
        || patch_path.is_some()
    {
        return Err("--pe, --n64, --gdb-b, --runtime-base, --on-close, --allow-unverified, and --patch require --gdb".into());
    }
    if rom_path.is_some() || real_dir.is_some() {
        #[cfg(not(unix))]
        return Err("GBA runtime requires a Unix host".into());
        #[cfg(unix)]
        {
            if path.is_some() {
                return Err("pass either --elf or --rom/--real, not both".into());
            }
            if keys_spec.is_some() && keys_file.is_some() {
                return Err("pass either --keys or --keys-file, not both".into());
            }
            let target = gba::GbaTarget::load(rom_path.as_deref(), real_dir.as_deref())?;
            let session_args = gba::GbaSessionArgs {
                save: save_path,
                state: state_path,
                boot_frames,
                rtc_epoch,
                keys: keys_spec,
                keys_file,
                max_steps: gba_max_steps,
                timeout_ms: gba_timeout_ms,
                adapter,
            };
            let mut index = index.map(WorkspaceSession::open).transpose()?;
            let format = format.unwrap_or(Format::Text);
            return match command.as_str() {
                "probe" => gba::run_probe(&target, &session_args, index.as_mut(), observe, trace_out.as_deref(), format, out)
                    .map(|()| ExitCode::SUCCESS),
                "diverge" => {
                    let ka = keys_a.ok_or("GBA diverge requires --keys-a MASK")?;
                    let kb = keys_b.ok_or("GBA diverge requires --keys-b MASK")?;
                    gba::run_diverge(&target, &session_args, index.as_mut(), observe, &ka, &kb, format, out)
                        .map(|()| ExitCode::SUCCESS)
                }
                "diff-exec" => gba::run_diff(
                    &target,
                    &session_args,
                    gba::GbaDiffArgs {
                        symbol: diff_args.symbol,
                        entry: diff_args.entry,
                        force_arm,
                        force_thumb,
                        force_entry,
                        mem_span: diff_args.mem_span,
                        mem_abs: diff_args.mem_abs,
                        regs: reg_overrides,
                    },
                    format,
                    out,
                ),
                _ => Err(format!("unknown runtime command {command}")),
            };
        }
    }
    if keys_spec.is_some() || keys_file.is_some() || save_path.is_some() || state_path.is_some() {
        return Err("--save, --state, --keys, and --keys-file apply only to GBA runtime targets (--rom or --real)".into());
    }
    let path = Path::new(path.as_deref().ok_or("select a live target with --elf FILE, --rom FILE, --real DIR or --gdb HOST:PORT and an image")?);
    if command == "diverge" && second_args.is_none() { return Err("Linux diverge requires --run-a ARGS... --run-b ARGS... after all options".into()); }
    if !LIVE_SUPPORTED { return Err("launching a local ELF requires Linux x86-64".into()); }
    if !std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_file() { return Err("--elf requires a regular file".into()); }
    let pinned_trace = trace_out
        .as_deref()
        .map(|out_path| {
            let mut inputs: Vec<(&str, &Path)> = vec![("--elf", path)];
            if let Some(idx) = index.as_deref() {
                inputs.push(("--index", Path::new(idx)));
            }
            ir_core::io::prepare_outputs(
                &[("--trace-out", Path::new(out_path), ir_core::io::WritePolicy::CreateNew)],
                &inputs,
            )
            .map(|mut v| v.pop().expect("one output"))
        })
        .transpose()?;
    let bytes = ir_core::io::read_file(path, ir_core::io::MAX_EXECUTABLE_BYTES)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let elf = elf::Executable::load(&bytes, None)?;
    // Selecting a live runtime subcommand is the explicit CLI opt-in.
    let target = BoundTarget::bind_precomputed(elf.profile(), elf.placement(), elf.digest.clone(), &bytes, None)
        .map_err(|e| e.to_string())?;
    let image = LiveImage { path, elf: &elf, target: target.for_execution(ExecutionPermission::opt_in()), forward_stderr: true };
    let mut index = index.map(WorkspaceSession::open).transpose()?;
    let format = format.unwrap_or(Format::Text);
    match command.as_str() {
        "probe" => {
            let report = probe(image, index.as_mut(), observe, &target_args, adapter.as_deref())?;
            if let Some(pinned) = pinned_trace {
                let text = ir_workbench::to_ir_trace_v2_json(&report).map_err(|e| format!("Linux probe finished but --trace-out was not written: {e}"))?;
                pinned.write_atomic_with(|w| writeln!(w, "{text}"))?;
            }
            write_probe(&report, &elf, format, out).map(|()| ExitCode::SUCCESS)
        }
        "diff-exec" => {
            diff_args.args = target_args;
            write_diff(&diff(image, diff_args, adapter.as_deref())?, &elf, format, out).map(|()| ExitCode::SUCCESS)
        }
        _ => {
            let second_args = second_args.expect("validated run arguments");
            let report = diverge(image, index.as_mut(), observe, &target_args, &second_args, adapter.as_deref())?;
            write_divergence(&report, &elf, format, out).map(|()| ExitCode::SUCCESS)
        }
    }
}
