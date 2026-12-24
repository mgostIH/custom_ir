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

pub(super) const USAGE: &str = "\
Usage: custom-ir runtime plan --index INDEX [--target SEL] [--open-only] [--include-global-writes]
             [--max-probes N] [--format text|json]
       custom-ir runtime probe --elf PATH [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:w|rw] ...] [--trace-out FILE]
             [--max-events N] [--timeout-ms N] [--adapter PATH] [--format text|json] [-- ARGS...]
       custom-ir runtime diff-exec --elf PATH (--symbol NAME | --entry HEX)
             [--mem-span REG+OFF:LEN ...] [--mem-abs ADDR:LEN ...] [--stack-bytes N]
             [--chase-depth N] [--max-steps N] [--timeout-ms N] [--adapter PATH] [--format text|json] [-- ARGS...]
       custom-ir runtime diverge --elf PATH [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:w|rw] ...] [--max-events N]
             [--timeout-ms N] [--adapter PATH] [--format text|json] --run-a ARGS... --run-b ARGS...
       custom-ir runtime probe (--rom FILE | --real DIR) [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR:LEN[:w|rw] ...] [--boot-frames N] [--keys SPEC]
             [--state FILE] [--save FILE] [--max-steps N] [--trace-out FILE] [--adapter PATH] [--format text|json]
       custom-ir runtime diverge (--rom FILE | --real DIR) [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR:LEN[:w|rw] ...] [--boot-frames N] [--keys SPEC]
             [--state FILE] [--save FILE] [--max-steps N] --keys-a MASK --keys-b MASK [--adapter PATH] [--format text|json]
       custom-ir runtime diff-exec (--rom FILE | --real DIR) (--symbol NAME | --entry HEX [--arm | --thumb])
             [--boot-frames N] [--keys SPEC] [--state FILE] [--save FILE] [--force-entry]
             [--reg REG=VAL ...] [--mem-span REG+OFF:LEN ...] [--mem-abs ADDR:LEN ...] [--max-steps N] [--adapter PATH] [--format text|json]
       custom-ir runtime probe --gdb HOST:PORT (--elf PATH | --pe PATH | --n64 PATH | --rom FILE)
             [--patch FILE.json] [--runtime-base HEX] [--index INDEX] [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:r|w|rw] ...]
             [--trace-out FILE] [--max-events N] [--timeout-ms N] [--on-close detach|kill]
             [--allow-unverified] [--adapter PATH] [--format text|json]
       custom-ir runtime diverge --gdb HOST:PORT --gdb-b HOST:PORT (--elf PATH | --pe PATH | --n64 PATH | --rom FILE)
             [--patch FILE.json] [--runtime-base HEX] [--index INDEX] [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:r|w|rw] ...]
             [--max-events N] [--timeout-ms N] [--on-close detach|kill] [--allow-unverified]
             [--adapter PATH] [--format text|json]
       custom-ir runtime diff-exec --gdb HOST:PORT (--elf PATH | --pe PATH | --n64 PATH | --rom FILE)
             (--symbol NAME | --entry HEX) [--patch FILE.json] [--runtime-base HEX] [--timeout-ms N]
             [--on-close detach|kill] [--allow-unverified] [--adapter PATH] [--format text|json]

Probe forms: exec:SELECTOR[:arm|thumb][:break][:regs=REG,REG],
transfer:SELECTOR[:arm|thumb][:call|jump|direct][:break],
call:SELECTOR[:arm|thumb][:break][:regs=REG,REG], and watch:ADDR_OR_SYMBOL:LEN[:r|w|rw][:break].
(On Linux/mGBA, transfer also accepts :vptr=REG+OFF; GDB rejects :vptr= and reports watchpoints
without WriteDelta. `diff-exec --gdb` runs a return-boundary check only, not lifted replay.)
Plan uses only the index and reports semantic sites in index coordinates, without running a process.
Live probes infer the machine transfer kind, including indirect tail jumps, and skip planned returns.
GDB run-to-exit downgrades to unverified on W/X because RSP cannot re-read target memory after exit;
use --max-events or a break probe when exporting Trace v2.
Use call: at a call instruction and exec: at a function entry.
Numeric ELF coordinates are link-time virtual addresses; static@HEX explicitly includes
an analysis load base. Watch addresses within the image are relocated. Hardware watch hits
report the stopped PC and watched interval, not a decoded memory operation.
Absolute memory capture uses runtime addresses or relocated ELF symbols. --chase-depth follows up to N
64-bit candidate links at offset zero from rdi, capturing 64 bytes per readable node.
Reports null, depth limit, or the unavailable candidate address. Uncaptured bytes
remain missing if the lifted execution actually reads them.
Diff compares rax, rsp, preserved general registers, and captured writable spans.
Native runs are deadline-bound; max-steps bounds the lifted side. Native single-steps
include breakpoint rearming, not instructions run by continuation. Probe summaries
report whether the event cap stopped collection before exit.";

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
    Err("live runtime requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn diff(_: LiveImage<'_>, _: DiffArgs, _: Option<&Path>) -> Result<DiffRun, String> {
    Err("live runtime requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn diverge(_: LiveImage<'_>, _: Option<&mut WorkspaceSession>, _: ObserveArgs, _: &[String], _: &[String], _: Option<&Path>) -> Result<DivergeRun, String> {
    Err("live runtime requires Linux x86-64".into())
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
    let mut session = WorkspaceSession::open(index.ok_or("runtime plan requires --index")?)?;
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
    let mut keys_spec: Option<String> = None;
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
                args.next().ok_or("diverge requires --run-b after --run-a")?;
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
            "--keys" => one(&mut keys_spec, value()?, &flag)?,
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
                return Err("unsupported option supplied with --gdb; see `custom-ir runtime --help`".into());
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
            let target = gba::GbaTarget::load(rom_path.as_deref(), real_dir.as_deref())?;
            let session_args = gba::GbaSessionArgs {
                save: save_path,
                state: state_path,
                boot_frames,
                keys: keys_spec,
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
    let path = Path::new(path.as_deref().ok_or("runtime requires --elf, --rom, or --real")?);
    if command == "diverge" && second_args.is_none() { return Err("diverge requires --run-a and --run-b".into()); }
    if !LIVE_SUPPORTED { return Err("live runtime requires Linux x86-64".into()); }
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
                let text = ir_workbench::to_ir_trace_v2_json(&report).map_err(|e| e.to_string())?;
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
