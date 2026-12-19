//! GBA runtime orchestration over the out-of-process `ir-mgba-adapter` (`IRPB v3`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use arch_common::{Lifted, Lifter, Transfer, Window, image_sha1};
use ir_core::ast::{Bits, ContextId, Operand, RegId, Term, Width};
use ir_core::provenance::Address;
use ir_index::WorkspaceSession;
use ir_runtime::engines::{
    Comparison, DiffConfig, DifferentialReport, ProbePlanOptions, StackWindow, diff_exec,
    find_branch_divergence,
};
use ir_runtime::{
    AccessKind, AddrSpan, Arch, Completeness, Coord, EventPayload, ImageContract, ImageDigest,
    IrEvalMachine, MemSpanQuery, MemoryMap, MutableMachine, ObservableMachine,
    PRIMARY_INPUT_PORT, Placement, ProbeMode, ProbeSpec, Projection, Recording, ReturnBoundary,
    RunUntil, StateDelta, StateQuery, StopReason, TargetAddr, TransferKind, Trigger,
    TruncationReason,
};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

use crate::format::Format;

use super::process::{AdapterProcess, locate_named};
use super::{MAX_PROBES, ObserveArgs, bounded};

const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;
const DEFAULT_GBA_STEPS: u64 = 200_000;
const DEFAULT_GBA_TIMEOUT_MS: u64 = 15_000;
const MAX_GBA_TIMEOUT_MS: u64 = 60_000;
const MAX_GBA_LIFT_UNITS: usize = 512;

pub(super) struct GbaTarget {
    pub rom_path: PathBuf,
    pub elf_bytes: Option<Vec<u8>>,
    pub rom_bytes: Vec<u8>,
    pub contract: ImageContract,
}

impl GbaTarget {
    pub(super) fn load(rom: Option<&Path>, real_dir: Option<&Path>) -> Result<Self, String> {
        let (rom_path, elf_path) = match (rom, real_dir) {
            (Some(r), None) => (r.to_owned(), None),
            (None, Some(dir)) => {
                let r = dir.join("pokeemerald.gba");
                let e = dir.join("pokeemerald.elf");
                (r, e.is_file().then_some(e))
            }
            (Some(_), Some(_)) => return Err("pass either --rom or --real, not both".into()),
            (None, None) => return Err("GBA runtime requires --rom FILE or --real DIR".into()),
        };
        let rom_bytes = std::fs::read(&rom_path)
            .map_err(|e| format!("{}: {e}", rom_path.display()))?;
        if rom_bytes.is_empty() {
            return Err("ROM file is empty".into());
        }
        let elf_bytes = elf_path
            .map(|p| std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display())))
            .transpose()?;
        let rom_len = (rom_bytes.len() as u64).min(GBA_MAX_ROM_BYTES);
        let contract = ImageContract {
            arch: Arch::Gba,
            sha1: ImageDigest(image_sha1(&rom_bytes)),
            placement: Placement {
                static_base: GBA_ROM_BASE,
                runtime_base: GBA_ROM_BASE,
                mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_len).map_err(|e| e.to_string())?],
            },
        };
        Ok(Self { rom_path, elf_bytes, rom_bytes, contract })
    }

    fn symbol_addr(&self, name: &str) -> Result<Coord, String> {
        let elf_bytes = self.elf_bytes.as_deref()
            .ok_or_else(|| format!("--symbol {name:?} requires --real DIR with pokeemerald.elf"))?;
        let elf = gba_image::parse_elf(elf_bytes)?;
        for sym in elf.symbols() {
            if sym.name().ok() == Some(name) && sym.is_definition() {
                let raw = sym.address();
                let mode = if (raw & 1) != 0 {
                    arch_gba::THUMB
                } else {
                    infer_sym_mode(&elf, raw)
                };
                let pc = raw & if mode == arch_gba::THUMB { !1 } else { !3 };
                return Ok(Coord { context: mode.0, addr: pc });
            }
        }
        Err(format!("symbol {name:?} not found in ELF"))
    }

    fn data_symbol_addr(&self, name: &str) -> Result<u64, String> {
        let elf_bytes = self.elf_bytes.as_deref()
            .ok_or_else(|| format!("watch symbol {name:?} requires --real DIR with pokeemerald.elf"))?;
        let elf = gba_image::parse_elf(elf_bytes)?;
        for sym in elf.symbols() {
            if sym.name().ok() == Some(name) && sym.is_definition() {
                return Ok(sym.address());
            }
        }
        Err(format!("data symbol {name:?} not found in ELF"))
    }

    fn symbol_name(&self, at: Coord) -> Option<String> {
        let elf_bytes = self.elf_bytes.as_deref()?;
        let elf = gba_image::parse_elf(elf_bytes).ok()?;
        let target_pc = at.addr;
        let mut best: Option<(u64, bool, bool, String)> = None;
        for sym in elf.symbols() {
            if !sym.is_definition() {
                continue;
            }
            let addr = sym.address() & !1;
            if addr <= target_pc
                && let Ok(name) = sym.name()
                && !name.is_empty()
                && !name.starts_with('$')
                && !name.starts_with('.')
            {
                let off = target_pc - addr;
                if off == 0 || (sym.size() > 0 && off < sym.size()) {
                    let is_global = sym.is_global();
                    let has_size = sym.size() > 0;
                    let key = (off, !is_global, !has_size);
                    if best.as_ref().is_none_or(|(po, pg, ps, _)| key < (*po, *pg, *ps)) {
                        best = Some((off, !is_global, !has_size, name.to_owned()));
                    }
                }
            }
        }
        best.map(|(off, _, _, name)| if off == 0 { name } else { format!("{name}+{off:#x}") })
    }

    fn decode_unit(&self, at: Coord) -> Option<Lifted> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_gba::THUMB {
            // Pass both halves of a Thumb BL pair so `arch-gba` resolves the direct call target.
            let first = u16::from_le_bytes([*self.rom_bytes.get(off)?, *self.rom_bytes.get(off + 1)?]);
            let second_is_suffix = off + 4 <= self.rom_bytes.len()
                && (u16::from_le_bytes([self.rom_bytes[off + 2], self.rom_bytes[off + 3]]) & 0xf800) == 0xf800;
            if (first & 0xf800) == 0xf000 && second_is_suffix { 4 } else { 2 }
        } else if ctx == arch_gba::ARM {
            4
        } else {
            return None;
        };
        let bytes = self.rom_bytes.get(off..off + len)?;
        arch_gba::Gba.lift(Window { address: Address { context: ctx, pc: at.addr }, bytes }).ok()
    }

    fn machine_transfer(&self, at: Coord) -> Option<TransferKind> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_gba::THUMB { 2 } else if ctx == arch_gba::ARM { 4 } else { return None };
        let bytes = self.rom_bytes.get(off..off + len)?;
        let src = ir_core::provenance::SourceInst {
            address: Address { context: ctx, pc: at.addr },
            bytes: Box::from(bytes),
        };
        if arch_gba::is_return_encoding(&src) {
            return None;
        }
        let unit = self.decode_unit(at)?;
        match unit.exits.transfer {
            Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
            Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
            Transfer::Jump if unit.function.blocks.iter().any(|b| {
                matches!(b.term, Term::IndirectJump { .. })
            }) => Some(TransferKind::IndirectJump),
            Transfer::Jump | Transfer::Other => None,
        }
    }
}

fn infer_sym_mode(elf: &gba_image::Elf<'_>, addr: u64) -> ContextId {
    // ELF ARM32 uses `$t` / `$a` mapping symbols to mark Thumb vs ARM regions.
    let mut best_dist = u64::MAX;
    let mut best_mode = arch_gba::THUMB;
    for sym in elf.symbols() {
        let Ok(name) = sym.name() else { continue };
        let mode = if name == "$t" || name.starts_with("$t.") {
            arch_gba::THUMB
        } else if name == "$a" || name.starts_with("$a.") {
            arch_gba::ARM
        } else {
            continue;
        };
        let saddr = sym.address();
        if saddr <= addr {
            let dist = addr - saddr;
            if dist < best_dist {
                best_dist = dist;
                best_mode = mode;
            }
        }
    }
    best_mode
}

pub(super) struct GbaSessionArgs {
    pub save: Option<PathBuf>,
    pub state: Option<PathBuf>,
    pub boot_frames: u32,
    pub keys: Option<String>,
    pub max_steps: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub adapter: Option<PathBuf>,
}

fn open_adapter(target: &GbaTarget, args: &GbaSessionArgs) -> Result<(AdapterProcess, u64), String> {
    let adapter_path = locate_named("ir-mgba-adapter", "CUSTOM_IR_MGBA_ADAPTER", args.adapter.as_deref())?;
    let max_steps = args.max_steps.unwrap_or(DEFAULT_GBA_STEPS);
    if max_steps == 0 {
        return Err("--max-steps must be positive".into());
    }
    let timeout_ms = bounded(args.timeout_ms, DEFAULT_GBA_TIMEOUT_MS, MAX_GBA_TIMEOUT_MS, "timeout_ms")?;
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);

    let mut cmd = Command::new(&adapter_path);
    cmd.arg("--rom").arg(&target.rom_path);
    if let Some(save) = &args.save {
        cmd.arg("--save").arg(save);
    }
    if let Some(state) = &args.state {
        cmd.arg("--state").arg(state);
    }
    if args.boot_frames > 0 {
        cmd.arg("--boot-frames").arg(args.boot_frames.to_string());
    }
    if let Some(keys) = &args.keys {
        cmd.arg("--keys").arg(keys);
    }
    cmd.arg("--max-steps").arg(max_steps.to_string());
    let proc = AdapterProcess::start_command(cmd, deadline, &target.contract)
        .map_err(|e| e.to_string())?;
    Ok((proc, max_steps))
}

fn parse_gba_key_mask(text: &str) -> Result<u64, String> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("none") || trimmed == "0" {
        return Ok(0);
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        let val = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex key mask `{trimmed}`"))?;
        if val & !0x3ff != 0 {
            return Err(format!("GBA key mask out of range (max 0x3ff): `{trimmed}`"));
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
            other => return Err(format!("unknown GBA key `{other}`")),
        };
        mask |= bit;
    }
    Ok(mask)
}

fn parse_gba_reg(name: &str) -> Result<RegId, String> {
    match name.trim().to_ascii_lowercase().as_str() {
        "r0" => Ok(RegId(0)),
        "r1" => Ok(RegId(1)),
        "r2" => Ok(RegId(2)),
        "r3" => Ok(RegId(3)),
        "r4" => Ok(RegId(4)),
        "r5" => Ok(RegId(5)),
        "r6" => Ok(RegId(6)),
        "r7" => Ok(RegId(7)),
        "r8" => Ok(RegId(8)),
        "r9" => Ok(RegId(9)),
        "r10" => Ok(RegId(10)),
        "r11" => Ok(RegId(11)),
        "r12" | "ip" => Ok(RegId(12)),
        "r13" | "sp" => Ok(arch_gba::SP),
        "r14" | "lr" => Ok(arch_gba::LR),
        "r15" | "pc" => Ok(arch_gba::PC),
        "n" => Ok(arch_gba::N),
        "z" => Ok(arch_gba::Z),
        "c" => Ok(arch_gba::C),
        "v" => Ok(arch_gba::V),
        "t" => Ok(arch_gba::T),
        other => Err(format!("unknown GBA register `{other}`")),
    }
}

fn parse_u64(s: &str) -> Option<u64> {
    let s = s.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        s.parse().ok()
    }
}

fn parse_coord(target: &GbaTarget, selector: &str) -> Result<Coord, String> {
    if let Some((ctx_s, addr_s)) = selector.split_once(':')
        && let Ok(ctx) = ctx_s.parse::<u32>()
        && let Some(addr) = parse_u64(addr_s)
    {
        return Ok(Coord { context: ctx, addr });
    }
    if let Some(addr) = parse_u64(selector) {
        let context = u32::from((addr & 1) != 0);
        let aligned = addr & if context == 1 { !1 } else { !3 };
        return Ok(Coord { context, addr: aligned });
    }
    target.symbol_addr(selector)
}

fn parse_watch(target: &GbaTarget, s: &str) -> Result<ProbeSpec, String> {
    let (s, access) = if let Some(rest) = s.strip_suffix(":rw") {
        (rest, AccessKind::ReadWrite)
    } else {
        (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write)
    };
    let (addr_s, len_s) = s.rsplit_once(':').ok_or_else(|| format!("expected ADDR:LEN: {s:?}"))?;
    let len = parse_u64(len_s).filter(|&n| n > 0).ok_or_else(|| format!("invalid watch length {len_s:?}"))?;
    let start = if let Some(a) = parse_u64(addr_s) {
        a
    } else {
        target.data_symbol_addr(addr_s)?
    };
    let span = AddrSpan::new(start, len).map_err(|e| e.to_string())?;
    Ok(ProbeSpec { trigger: Trigger::MemAccess { span, access }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream })
}

fn parse_probe(target: &GbaTarget, s: &str) -> Result<ProbeSpec, String> {
    let (kind, rest) = s.split_once(':').ok_or_else(|| format!("probe requires KIND:SELECTOR: {s:?}"))?;
    if kind == "watch" {
        return parse_watch(target, rest);
    }
    let (selector, regs_part) = if let Some((sel, tail)) = rest.rsplit_once(":regs=") {
        (sel, Some(tail))
    } else {
        (rest, None)
    };
    let at = parse_coord(target, selector)?;
    match kind {
        "exec" | "call" => {
            let mut projections = Vec::new();
            if let Some(regs) = regs_part {
                let parsed = regs.split(',').map(parse_gba_reg).collect::<Result<Vec<_>, _>>()?;
                projections.push(Projection::Regs(parsed));
            }
            let trigger = if kind == "call" { Trigger::CallBoundary(at) } else { Trigger::Exec(at) };
            Ok(ProbeSpec { trigger, projections, mode: ProbeMode::Stream })
        }
        "transfer" => {
            let xfer_kind = target.machine_transfer(at).unwrap_or(TransferKind::IndirectJump);
            Ok(ProbeSpec::transfer(at, xfer_kind))
        }
        other => Err(format!("unsupported GBA probe kind {other:?}")),
    }
}

fn build_gba_specs(
    target: &GbaTarget,
    index: Option<&mut WorkspaceSession>,
    observe: &ObserveArgs,
) -> Result<Vec<ProbeSpec>, String> {
    let mut specs = Vec::new();
    for p in &observe.probes {
        specs.push(parse_probe(target, p)?);
    }
    for w in &observe.watches {
        specs.push(parse_watch(target, w)?);
    }
    if observe.plan_open || observe.plan_all {
        let session = index.ok_or("probe planning requires --index")?;
        let options = ProbePlanOptions {
            include_corroborated_sites: !observe.plan_open,
            max_probes: MAX_PROBES,
            ..Default::default()
        };
        let mut sites: Vec<_> = options
            .transfer_sites(session.report_snapshot()?)
            .map(|(_, at, _)| at)
            .collect();
        sites.sort_unstable();
        sites.dedup();
        for at in sites {
            if specs.len() >= MAX_PROBES {
                break;
            }
            let Some(kind) = target.machine_transfer(at) else {
                continue;
            };
            let spec = ProbeSpec::transfer(at, kind);
            if !specs.contains(&spec) {
                specs.push(spec);
            }
        }
    }
    for s in &specs {
        s.validate_for_arch(Arch::Gba).map_err(|e| e.to_string())?;
    }
    Ok(specs)
}

pub(super) fn run_probe(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    trace_out: Option<&str>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let specs = build_gba_specs(target, index, &observe)?;
    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();
    let contract = machine.contract().clone();
    for spec in &specs {
        machine.install(spec.clone()).map_err(|e| format!("installing {:?}: {e}", spec.trigger))?;
    }
    let stop = machine.run(RunUntil::Steps(max_steps)).map_err(|e| e.to_string())?;
    let events = machine.drain_events().map_err(|e| e.to_string())?;
    let recording = Recording {
        contract,
        objects: Vec::new(),
        events,
        stop,
        completeness: if stop.reason == StopReason::StepLimit {
            Completeness::Truncated(TruncationReason::StepLimit)
        } else {
            Completeness::Complete
        },
    };
    if let Some(path) = trace_out {
        let text = ir_runtime::to_ir_trace_v2_json(&recording).map_err(|e| e.to_string())?;
        let mut file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("{path}: {e}"))?;
        writeln!(file, "{text}").map_err(|e| e.to_string())?;
    }
    write_gba_probe(&recording, target, format, out)
}

fn write_gba_probe(rec: &Recording, target: &GbaTarget, format: Format, out: &mut impl Write) -> Result<(), String> {
    if format == Format::Json {
        let events: Vec<Value> = rec.events.iter().map(|e| {
            let p = match &e.payload {
                EventPayload::Transfer { src, dst, kind, .. } => {
                    let dst_sym = match dst {
                        TargetAddr::Module(c) => target.symbol_name(*c),
                        TargetAddr::External { .. } => None,
                    };
                    json!({
                        "kind": "Transfer",
                        "src": { "context": src.context, "addr": src.addr, "symbol": target.symbol_name(*src) },
                        "dst": { "target": format!("{dst:?}"), "symbol": dst_sym },
                        "transfer_kind": format!("{kind:?}"),
                    })
                }
                EventPayload::WatchHit { stop_location, watched, trigger, delta } => json!({
                    "kind": "WatchHit",
                    "stop": format!("{stop_location:?}"),
                    "watched": { "start": watched.start, "len": watched.len },
                    "trigger": format!("{trigger:?}"),
                    "delta": delta.as_ref().map(|d| json!({ "old": d.old_bytes, "new": d.new_bytes })),
                }),
                other @ (EventPayload::Hit { .. }
                | EventPayload::RegCapture { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::CallSample { .. }
                | EventPayload::VptrSample { .. }
                | EventPayload::Snapshot { .. }
                | EventPayload::Stop { .. }
                | EventPayload::ProjectionOmitted { .. }
                | EventPayload::ObjectMapped { .. }) => json!({ "kind": format!("{other:?}") }),
            };
            json!({ "epoch": e.epoch.0, "probe_id": e.probe_id.0, "payload": p })
        }).collect();
        let obj = json!({
            "arch": "gba",
            "image_sha1": rec.contract.sha1.to_string(),
            "steps": rec.stop.steps,
            "stop_reason": format!("{:?}", rec.stop.reason),
            "event_count": rec.events.len(),
            "events": events,
        });
        serde_json::to_writer(&mut *out, &obj).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    writeln!(out, "GBA probe: {} events, {} steps, stop={:?}", rec.events.len(), rec.stop.steps, rec.stop.reason)
        .map_err(|e| e.to_string())?;
    for e in rec.events.iter().take(32) {
        match &e.payload {
            EventPayload::Transfer { src, dst, kind, .. } => {
                let sname = target.symbol_name(*src).unwrap_or_default();
                let dstr = match dst {
                    TargetAddr::Module(c) => {
                        let dname = target.symbol_name(*c).unwrap_or_default();
                        format!("{}:{:#x} ({dname})", c.context, c.addr)
                    }
                    TargetAddr::External { context, addr } => format!("ext:{context}:{addr:#x}"),
                };
                writeln!(out, "  [ep={}] {kind:?} {}:{:#x} ({sname}) -> {dstr}", e.epoch.0, src.context, src.addr)
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::WatchHit { watched, trigger, delta, .. } => {
                writeln!(out, "  [ep={}] watch {trigger:?} {:#x}+{} delta={delta:?}", e.epoch.0, watched.start, watched.len)
                    .map_err(|err| err.to_string())?;
            }
            other @ (EventPayload::Hit { .. }
            | EventPayload::RegCapture { .. }
            | EventPayload::MemAccess { .. }
            | EventPayload::CallSample { .. }
            | EventPayload::VptrSample { .. }
            | EventPayload::Snapshot { .. }
            | EventPayload::Stop { .. }
            | EventPayload::ProjectionOmitted { .. }
            | EventPayload::ObjectMapped { .. }) => {
                writeln!(out, "  [ep={}] {other:?}", e.epoch.0).map_err(|err| err.to_string())?;
            }
        }
    }
    if rec.events.len() > 32 {
        writeln!(out, "  ... ({} more events)", rec.events.len() - 32).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments, reason = "CLI command arguments")]
pub(super) fn run_diverge(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    keys_a: &str,
    keys_b: &str,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let mask_a = parse_gba_key_mask(keys_a)?;
    let mask_b = parse_gba_key_mask(keys_b)?;
    let specs = build_gba_specs(target, index, &observe)?;

    // Single in-process mGBA session + Checkpoint rewind (zero process respawn).
    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();
    for spec in &specs {
        machine.install(spec.clone()).map_err(|e| format!("installing {:?}: {e}", spec.trigger))?;
    }
    let delta_a = StateDelta {
        inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_a)]),
        ..StateDelta::default()
    };
    let delta_b = StateDelta {
        inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_b)]),
        ..StateDelta::default()
    };
    let outcome = find_branch_divergence(machine, &delta_a, &delta_b, RunUntil::Steps(max_steps))
        .map_err(|e| e.to_string())?;

    if format == Format::Json {
        let val = match outcome {
            Comparison::Equal => json!({ "status": "NoDivergence", "keys_a": mask_a, "keys_b": mask_b, "steps": max_steps }),
            Comparison::Inconclusive(reason) => json!({
                "status": "Inconclusive",
                "truncated": format!("{reason:?}"),
                "keys_a": mask_a,
                "keys_b": mask_b,
                "steps": max_steps,
            }),
            Comparison::Diverged(d) => {
                let loc_sym = match d.location {
                    TargetAddr::Module(c) => target.symbol_name(c),
                    TargetAddr::External { .. } => None,
                };
                json!({
                    "status": "Divergence",
                    "keys_a": mask_a,
                    "keys_b": mask_b,
                    "kind": format!("{:?}", d.kind),
                    "index": d.index,
                    "epoch_a": d.epoch_a.map(|e| e.0),
                    "epoch_b": d.epoch_b.map(|e| e.0),
                    "location": format!("{:?}", d.location),
                    "symbol": loc_sym,
                })
            }
        };
        serde_json::to_writer(&mut *out, &val).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }

    match outcome {
        Comparison::Equal => writeln!(out, "No divergence (keys_a={mask_a:#x} vs keys_b={mask_b:#x}, steps={max_steps})"),
        Comparison::Inconclusive(reason) => writeln!(out, "No divergence within {max_steps} steps ({reason:?}; keys_a={mask_a:#x} vs keys_b={mask_b:#x})"),
        Comparison::Diverged(d) => {
            let loc = match d.location {
                TargetAddr::Module(c) => format!("{}:{:#x} ({})", c.context, c.addr, target.symbol_name(c).unwrap_or_default()),
                TargetAddr::External { context, addr } => format!("ext:{context}:{addr:#x}"),
            };
            writeln!(out, "Divergence [{:?}] at event #{} ({loc}) ep_a={:?} ep_b={:?}", d.kind, d.index, d.epoch_a.map(|e| e.0), d.epoch_b.map(|e| e.0))
        }
    }
    .map_err(|e| e.to_string())
}

fn lift_closure(target: &GbaTarget, entry: Coord) -> BTreeMap<Coord, Lifted> {
    let mut out = BTreeMap::new();
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    queue.push_back(entry);
    seen.insert(entry);
    while let Some(coord) = queue.pop_front() {
        if out.len() >= MAX_GBA_LIFT_UNITS {
            break;
        }
        let Some(unit) = target.decode_unit(coord) else { continue };
        let mut nexts = Vec::new();
        if let Some(call) = unit.exits.direct_call() {
            nexts.push(Coord::from(call.target));
            nexts.push(Coord::from(call.resume));
        } else if let Some((_, resume)) = unit.exits.call_site() {
            nexts.push(Coord::from(resume));
        }
        for b in &unit.function.blocks {
            if let Term::IndirectJump { target: Operand::Imm(val), .. } = &b.term {
                let raw = val.low_u64();
                let ctx = if raw & 1 != 0 { 1 } else { coord.context };
                let pc = raw & if ctx == 1 { !1 } else { !3 };
                if (GBA_ROM_BASE..GBA_ROM_BASE + GBA_MAX_ROM_BYTES).contains(&pc) {
                    nexts.push(Coord { context: ctx, addr: pc });
                }
            }
        }
        out.insert(coord, unit);
        for n in nexts {
            if seen.insert(n) {
                queue.push_back(n);
            }
        }
    }
    out
}

pub(super) struct GbaDiffArgs {
    pub symbol: Option<String>,
    pub entry: Option<String>,
    pub force_arm: bool,
    pub force_thumb: bool,
    pub force_entry: bool,
    pub mem_span: Vec<String>,
    pub mem_abs: Vec<String>,
    pub regs: Vec<String>,
}

pub(super) fn run_diff(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    diff_args: GbaDiffArgs,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let entry = match (diff_args.symbol.as_deref(), diff_args.entry.as_deref()) {
        (Some(sym), None) => target.symbol_addr(sym)?,
        (None, Some(hex)) => {
            let raw = parse_u64(hex).ok_or_else(|| format!("invalid --entry {hex:?}"))?;
            let ctx = if diff_args.force_arm {
                0
            } else if diff_args.force_thumb || (raw & 1) != 0 {
                1
            } else {
                0
            };
            Coord { context: ctx, addr: raw & if ctx == 1 { !1 } else { !3 } }
        }
        _ => return Err("GBA diff-exec requires exactly one of --symbol or --entry".into()),
    };

    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();

    // Optional register overrides (--reg r0=0x10).
    let mut reg_overrides = BTreeMap::new();
    for spec in &diff_args.regs {
        let (name, val_s) = spec.split_once('=').ok_or_else(|| format!("--reg expects REG=VAL: {spec:?}"))?;
        let r = parse_gba_reg(name)?;
        let v = parse_u64(val_s).ok_or_else(|| format!("invalid register value {val_s:?}"))?;
        let width = if (16..=20).contains(&r.0) { Width::B1 } else { Width::B32 };
        reg_overrides.insert(r, Bits::from_u64(width, v));
    }

    if diff_args.force_entry {
        let mut delta = StateDelta { regs: reg_overrides, ..StateDelta::default() };
        delta.regs.insert(arch_gba::T, Bits::from_u64(Width::B1, u64::from(entry.context)));
        delta.regs.insert(arch_gba::PC, Bits::from_u64(Width::B32, entry.addr));
        machine.apply(&delta).map_err(|e| e.to_string())?;
    } else {
        // Wait naturally for mGBA to reach the requested entry point.
        let hit = machine.install(ProbeSpec {
            trigger: Trigger::Exec(entry),
            projections: vec![Projection::Count],
            mode: ProbeMode::Break,
        }).map_err(|e| e.to_string())?;
        let stop = machine.run(RunUntil::Trigger(hit)).map_err(|e| e.to_string())?;
        let _ = machine.remove(hit);
        let _ = machine.drain_events();
        if stop.reason != StopReason::ProbeHit(hit) {
            return Err(format!("target entry {}:{:#x} was not reached within {max_steps} steps (stop={:?})", entry.context, entry.addr, stop.reason));
        }
        if !reg_overrides.is_empty() {
            machine.apply(&StateDelta { regs: reg_overrides, ..StateDelta::default() }).map_err(|e| e.to_string())?;
        }
    }

    let all_regs: Vec<RegId> = (0u16..=20).map(RegId).collect();
    let mut mem_queries = Vec::new();
    for s in &diff_args.mem_span {
        let (base_off, len_s) = s.rsplit_once(':').ok_or_else(|| format!("--mem-span expects REG+OFF:LEN: {s:?}"))?;
        let len = parse_u64(len_s).and_then(|v| u32::try_from(v).ok()).filter(|&n| n > 0)
            .ok_or_else(|| format!("invalid span length {len_s:?}"))?;
        let (rname, off) = if let Some((r, o)) = base_off.split_once('+') {
            (r, parse_u64(o).ok_or_else(|| format!("invalid offset {o:?}"))? as i64)
        } else {
            (base_off, 0)
        };
        mem_queries.push(MemSpanQuery::RegRelative { reg: parse_gba_reg(rname)?, offset: off, len });
    }
    for s in &diff_args.mem_abs {
        let (addr_s, len_s) = s.rsplit_once(':').ok_or_else(|| format!("--mem-abs expects ADDR:LEN: {s:?}"))?;
        let start = parse_u64(addr_s).ok_or_else(|| format!("invalid address {addr_s:?}"))?;
        let len = parse_u64(len_s).filter(|&n| n > 0).ok_or_else(|| format!("invalid length {len_s:?}"))?;
        mem_queries.push(MemSpanQuery::Absolute(AddrSpan::new(start, len).map_err(|e| e.to_string())?));
    }

    let mut read_only_image = MemoryMap::default();
    let rom_len = (target.rom_bytes.len() as u64).min(GBA_MAX_ROM_BYTES) as usize;
    read_only_image.insert(GBA_ROM_BASE, target.rom_bytes[..rom_len].to_vec(), false).map_err(|e| e.to_string())?;

    let config = DiffConfig {
        entry_query: StateQuery { regs: all_regs.clone(), mem_spans: mem_queries },
        final_regs: (0u16..=14).chain(16u16..=20).map(RegId).collect(),
        mem_spans: Vec::new(),
        stack_window: Some(StackWindow { sp: arch_gba::SP, below: 256, above: 64 }),
        read_only_image,
    };

    let units = lift_closure(target, entry);
    let contract = target.contract.clone();
    let report = diff_exec(
        machine,
        |seed| {
            IrEvalMachine::new(contract, &units, seed)
                .map(|m| m.with_fuel(max_steps))
        },
        ReturnBoundary::LinkRegister { reg: arch_gba::LR },
        &config,
    )
    .map_err(|e| e.to_string())?;

    write_gba_diff(&report, entry, target, format, out)
}

fn write_gba_diff(
    report: &DifferentialReport,
    entry: Coord,
    target: &GbaTarget,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let sym = target.symbol_name(entry).unwrap_or_default();
    if format == Format::Json {
        let val = match report {
            DifferentialReport::ExactMatch { checked_regs, mem_bytes_checked, live_steps, ir_steps, .. } => json!({
                "status": "ExactMatch",
                "entry": { "context": entry.context, "addr": entry.addr, "symbol": sym },
                "checked_regs": checked_regs.len(),
                "mem_bytes_checked": mem_bytes_checked,
                "live_steps": live_steps,
                "ir_steps": ir_steps,
            }),
            DifferentialReport::Mismatch { reg_diffs, mem_diffs, .. } => json!({
                "status": "Mismatch",
                "entry": { "context": entry.context, "addr": entry.addr, "symbol": sym },
                "reg_diffs": reg_diffs.iter().map(|d| json!({"reg": d.reg.0, "live": d.live.to_string(), "ir": d.ir.to_string()})).collect::<Vec<_>>(),
                "mem_diffs": mem_diffs.iter().map(|d| json!({"addr": d.addr, "live": d.live, "ir": d.ir})).collect::<Vec<_>>(),
            }),
            DifferentialReport::StoppedAtBoundary { side, kind } => json!({
                "status": "StoppedAtBoundary",
                "entry": { "context": entry.context, "addr": entry.addr, "symbol": sym },
                "side": format!("{side:?}"),
                "boundary": format!("{kind:?}"),
            }),
        };
        serde_json::to_writer(&mut *out, &val).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    match report {
        DifferentialReport::ExactMatch { checked_regs, mem_bytes_checked, live_steps, ir_steps, .. } => {
            writeln!(out, "Exact match on {}:{:#x} ({sym}): {} regs, {} B RAM, {} live steps / {} IR steps",
                entry.context, entry.addr, checked_regs.len(), mem_bytes_checked, live_steps, ir_steps)
        }
        DifferentialReport::Mismatch { reg_diffs, mem_diffs, .. } => {
            writeln!(out, "Mismatch on {}:{:#x} ({sym}): {} reg diffs, {} mem diffs",
                entry.context, entry.addr, reg_diffs.len(), mem_diffs.len())
        }
        DifferentialReport::StoppedAtBoundary { side, kind } => {
            writeln!(out, "StoppedAtBoundary ({side:?}) on {}:{:#x} ({sym}): {kind:?}",
                entry.context, entry.addr)
        }
    }
    .map_err(|e| e.to_string())
}
