use std::{io::Write, path::{Path, PathBuf}};

use ir_index::WorkspaceSession;
use ir_runtime::{Coord, ProbeSpec, RuntimeEvent, StopReport, engines::{Divergence, ProbePlanOptions, plan_probes}};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{elf, format::Format};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod live;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod process;
mod render;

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
Usage: custom-ir runtime probe --elf PATH [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:w|rw] ...] [--trace-out FILE]
             [--max-events N] [--timeout-ms N] [--adapter PATH] [--format text|json] [-- ARGS...]
       custom-ir runtime diff-exec --elf PATH (--symbol NAME | --entry HEX)
             [--mem-span REG+OFF:LEN ...] [--mem-abs ADDR:LEN ...] [--stack-bytes N]
             [--chase-depth N] [--max-steps N] [--timeout-ms N] [--adapter PATH] [--format text|json] [-- ARGS...]
       custom-ir runtime diverge --elf PATH [--index INDEX] [--plan-open | --plan-all]
             [--probe SPEC ...] [--watch ADDR_OR_SYMBOL:LEN[:w|rw] ...] [--max-events N]
             [--timeout-ms N] [--adapter PATH] [--format text|json] --run-a ARGS... --run-b ARGS...

Probe forms: exec:SELECTOR[:regs=REG,REG], transfer:SELECTOR[:call|jump|direct][:vptr=REG+OFF],
call:SELECTOR[:regs=REG,REG], and watch:ADDR_OR_SYMBOL[+OFF]:LEN[:w|rw].
Transfer kind is inferred from the instruction when omitted.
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
pub(crate) struct LiveImage<'a> { pub path: &'a Path, pub bytes: &'a [u8], pub elf: &'a elf::Executable }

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

pub(crate) struct DivergeRun {
    pub divergence: Option<Divergence>,
    pub events_a: usize,
    pub events_b: usize,
    pub stop_a: StopReport,
    pub stop_b: StopReport,
    pub event_a: Option<RuntimeEvent>,
    pub event_b: Option<RuntimeEvent>,
}

pub(crate) fn plan(session: &mut WorkspaceSession, args: PlanArgs) -> Result<Vec<ProbeSpec>, String> {
    let max_probes = bounded(args.max_probes, MAX_PROBES, MAX_PROBES, "max_probes")?;
    let function_entry = args.target.as_deref().map(|name| {
        crate::image_bytes::validate_selector(name)?;
        session.select_entry(name, None).map(Coord::from)
    }).transpose()?;
    Ok(plan_probes(session.report_snapshot()?, &ProbePlanOptions { max_probes, function_entry,
        include_corroborated_sites: !args.open_only, include_global_writes: args.include_global_writes, ..ProbePlanOptions::default() }))
}

pub(crate) fn plan_json(plan: &[ProbeSpec], session: &WorkspaceSession) -> Value {
    let arch = match session.header().semantic_contract.isa.as_str() {
        "gba" => ir_runtime::Arch::Gba,
        "mips" => ir_runtime::Arch::MipsO32,
        _ => ir_runtime::Arch::X86_64,
    };
    json!({"probes": plan.iter().map(|p| render::probe_spec(arch, p)).collect::<Vec<_>>()})
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(crate) use live::{diff, diverge, probe};

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn probe(_: LiveImage<'_>, _: Option<&mut WorkspaceSession>, _: ObserveArgs, _: &[String], _: Option<&Path>) -> Result<ir_runtime::Recording, String> {
    Err("live runtime requires Linux x86-64".into())
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(crate) fn diff(_: LiveImage<'_>, _: DiffArgs, _: Option<&Path>) -> Result<ir_runtime::engines::DifferentialReport, String> {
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

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let command = args.next().ok_or(USAGE)?;
    if args.peek().is_some_and(|s| s == "--help" || s == "-h") { return writeln!(out, "{USAGE}").map_err(|e| e.to_string()); }
    let observing = matches!(command.as_str(), "probe" | "diverge");
    if !observing && command != "diff-exec" { return Err(format!("unknown runtime command {command}\n{USAGE}")); }
    let mut observe = ObserveArgs::default();
    let mut diff_args = DiffArgs::default();
    let mut path = None;
    let mut adapter: Option<PathBuf> = None;
    let mut index = None;
    let mut format = None;
    let mut trace_out = None;
    let mut target_args = vec![];
    let mut second_args = None;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--" if command != "diverge" => { target_args = args.collect(); break; }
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
            _ => {}
        }
        let mut value = || args.next_if(|s| crate::image_bytes::is_value(s)).ok_or_else(|| format!("{flag} requires a value"));
        match flag.as_str() {
            "--elf" => one(&mut path, value()?, &flag)?,
            "--adapter" => one(&mut adapter, value()?.into(), &flag)?,
            "--format" => {
                let format_value = match value()?.as_str() { "text" => Format::Text, "json" => Format::Json, _ => return Err("--format expects text or json".into()) };
                one(&mut format, format_value, &flag)?;
            }
            "--index" if observing => one(&mut index, value()?, &flag)?,
            "--probe" if observing => observe.probes.push(value()?),
            "--watch" if observing => observe.watches.push(value()?),
            "--trace-out" if command == "probe" => one(&mut trace_out, value()?, &flag)?,
            "--max-events" if observing => one(&mut observe.max_events, count(&value()?, &flag)?, &flag)?,
            "--timeout-ms" if observing => one(&mut observe.timeout_ms, count(&value()?, &flag)?, &flag)?,
            "--timeout-ms" => one(&mut diff_args.timeout_ms, count(&value()?, &flag)?, &flag)?,
            "--symbol" if !observing => one(&mut diff_args.symbol, value()?, &flag)?,
            "--entry" if !observing => one(&mut diff_args.entry, value()?, &flag)?,
            "--mem-span" if !observing => diff_args.mem_span.push(value()?),
            "--mem-abs" if !observing => diff_args.mem_abs.push(value()?),
            "--stack-bytes" if !observing => one(&mut diff_args.stack_bytes, count(&value()?, &flag)?, &flag)?,
            "--max-steps" if !observing => one(&mut diff_args.max_steps, count(&value()?, &flag)?, &flag)?,
            "--chase-depth" if !observing => one(&mut diff_args.chase_depth, count(&value()?, &flag)?, &flag)?,
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    let path = Path::new(path.as_deref().ok_or("runtime requires --elf")?);
    if command == "diverge" && second_args.is_none() { return Err("diverge requires --run-a and --run-b".into()); }
    if !LIVE_SUPPORTED { return Err("live runtime requires Linux x86-64".into()); }
    if !std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_file() { return Err("--elf requires a regular file".into()); }
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let elf = elf::Executable::load(&bytes, None)?;
    let image = LiveImage { path, bytes: &bytes, elf: &elf };
    let mut index = index.map(WorkspaceSession::open).transpose()?;
    let format = format.unwrap_or(Format::Text);
    match command.as_str() {
        "probe" => {
            let report = probe(image, index.as_mut(), observe, &target_args, adapter.as_deref())?;
            if let Some(path) = trace_out {
                let text = ir_runtime::to_ir_trace_v2_json(&report).map_err(|e| e.to_string())?;
                let mut file = std::fs::OpenOptions::new().create_new(true).write(true).open(&path).map_err(|e| format!("{path}: {e}"))?;
                writeln!(file, "{text}").map_err(|e| e.to_string())?;
            }
            write_probe(&report, &elf, format, out)
        }
        "diff-exec" => {
            diff_args.args = target_args;
            write_diff(&diff(image, diff_args, adapter.as_deref())?, format, out)
        }
        _ => write_divergence(&diverge(image, index.as_mut(), observe, &target_args, &second_args.expect("validated run arguments"), adapter.as_deref())?, format, out),
    }
}
