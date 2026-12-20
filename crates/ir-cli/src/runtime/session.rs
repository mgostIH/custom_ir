//! Persistent interactive runtime sessions for MCP (Linux `ir-linux-adapter`
//! and GBA `ir-mgba-adapter`) over unchanged `IRPB v4`.
//!
//! Every session owns its `AdapterProcess`, whose `Drop` performs graceful
//! shutdown, bounded wait, `kill()`, and `wait()` — guaranteeing zero orphan
//! child processes on close, error, timeout, or MCP server shutdown.
//!
//! Extracted dynamic facts are routed exclusively through `crate::proof::run_propose`
//! and are always stamped `UntrustedProposal` (`can_claim_closed: false`).
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

use ir_core::ast::RegId;
use ir_runtime::{
    AccessKind, AddrSpan, Arch, CheckpointId, Coord, EventPayload, ImageContract, MemSpanQuery,
    MutableMachine, ObservableMachine, PRIMARY_INPUT_PORT, Placement, ProbeId, ProbeMode,
    ProbeSpec, Projection, ReturnBoundary, ReversibleMachine, RunUntil, StateDelta, StateQuery,
    StopReason, TargetAddr, Trigger,
};
use object::{Object, ObjectSegment};
use serde::Deserialize;
use serde_json::{Value, json};

use super::{
    MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_EVENTS, MAX_STEPS, MAX_TIMEOUT_MS, bounded,
    process::{AdapterProcess, locate, locate_named},
};
use crate::runtime::LiveImage;

pub(crate) const MAX_SESSIONS: usize = 4;
const MAX_MEM_READ_BYTES: u32 = 65_536;
const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;
const DEFAULT_GBA_TIMEOUT_MS: u64 = 15_000;
const MAX_GBA_TIMEOUT_MS: u64 = 60_000;
const MAX_GBA_BOOT_FRAMES: u32 = 30_000;

fn parse_u64(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) = if let Some(h) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        (16, h)
    } else {
        (10, text)
    };
    u64::from_str_radix(digits, radix).map_err(|e| format!("invalid {what} {text:?}: {e}"))
}

fn hex_bytes(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(s, "{b:02x}").expect("writing hex");
    }
    s
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Backend {
    Linux,
    Gba,
}

impl Backend {
    fn as_str(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::Gba => "gba",
        }
    }
}

struct LiveSession {
    backend: Backend,
    process: AdapterProcess,
    poisoned: bool,
    last_location: Option<Value>,
    last_epoch: u64,
    last_snapshot: Option<Value>,
    witnessed_targets: BTreeMap<u64, BTreeSet<u64>>,
    probes: BTreeSet<u64>,
    checkpoints: BTreeSet<u64>,
}

fn target_addr_json(loc: TargetAddr) -> Value {
    match loc {
        TargetAddr::Module(c) => json!({
            "kind": "module",
            "pc": format!("{:#x}", c.addr),
            "context": c.context,
        }),
        TargetAddr::External { context, addr } => json!({
            "kind": "external",
            "pc": format!("{:#x}", addr),
            "context": context,
        }),
    }
}

fn target_pc(loc: TargetAddr) -> u64 {
    match loc {
        TargetAddr::Module(c) => c.addr,
        TargetAddr::External { addr, .. } => addr,
    }
}

    impl LiveSession {
    fn ensure_live(&self, id: u64) -> Result<(), String> {
        if self.poisoned {
            return Err(format!("runtime session {id} is poisoned or exited; close it and start a new session"));
        }
        Ok(())
    }

    fn record_events(&mut self, events: &[ir_runtime::RuntimeEvent]) -> Vec<Value> {
        let mut out = Vec::with_capacity(events.len());
        for ev in events {
            match &ev.payload {
                EventPayload::Transfer { src, dst, kind, .. } => {
                    self.witnessed_targets
                        .entry(src.addr)
                        .or_default()
                        .insert(target_pc(*dst));
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "transfer",
                        "transfer_kind": format!("{kind:?}"),
                        "from": format!("{:#x}", src.addr),
                        "to": target_addr_json(*dst),
                    }));
                }
                EventPayload::CallSample { site, callee, .. } => {
                    self.witnessed_targets
                        .entry(site.addr)
                        .or_default()
                        .insert(target_pc(*callee));
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "call_sample",
                        "site": format!("{:#x}", site.addr),
                        "callee": target_addr_json(*callee),
                    }));
                }
                EventPayload::Hit { coord, regs } => {
                    let r: BTreeMap<String, String> = regs
                        .iter()
                        .map(|(id, v)| (format!("r{}", id.0), v.to_string()))
                        .collect();
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "hit",
                        "pc": format!("{:#x}", coord.addr),
                        "regs": r,
                    }));
                }
                EventPayload::WatchHit { stop_location, watched, trigger, .. } => {
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "watch_hit",
                        "access": format!("{trigger:?}"),
                        "addr": format!("{:#x}", watched.start),
                        "len": watched.len,
                        "stop_location": target_addr_json(*stop_location),
                    }));
                }
                other => {
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "event",
                        "detail": format!("{other:?}"),
                    }));
                }
            }
        }
        out
    }

    fn witnessed_json(&self) -> Vec<Value> {
        self.witnessed_targets
            .iter()
            .map(|(site, targets)| {
                json!({
                    "site": format!("{site:#x}"),
                    "targets": targets.iter().map(|t| format!("{t:#x}")).collect::<Vec<_>>(),
                    "provenance": "Observed",
                })
            })
            .collect()
    }
}

/// Owns all active interactive runtime sessions for an MCP server lifetime.
/// Dropping `SessionManager` immediately closes and reaps every child process.
#[derive(Default)]
pub(crate) struct SessionManager {
    next_id: u64,
    sessions: BTreeMap<u64, LiveSession>,
}

impl SessionManager {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn active_count(&self) -> usize {
        self.sessions.len()
    }

    pub(crate) fn start(
        &mut self,
        linux: Option<LiveImage<'_>>,
        gba_rom: Option<&Path>,
        request: StartRequest,
    ) -> Result<Value, String> {
        if self.sessions.len() >= MAX_SESSIONS {
            return Err(format!("maximum active runtime sessions ({MAX_SESSIONS}) reached; close one first"));
        }
        let backend = match request.backend.as_deref() {
            Some("linux") => Backend::Linux,
            Some("gba") => Backend::Gba,
            None if linux.is_some() => Backend::Linux,
            None if gba_rom.is_some() => Backend::Gba,
            None => return Err("runtime_session_start requires --elf or --rom/--real with --allow-live-runtime at startup".into()),
            Some(other) => return Err(format!("unknown runtime session backend {other:?}; expected linux or gba")),
        };
        let process = match backend {
            Backend::Linux => {
                let image = linux.ok_or("Linux session requires --elf and --allow-live-runtime at startup")?;
                if request.args.len() > MAX_ARGUMENTS
                    || request.args.iter().any(|a| a.len() > MAX_ARGUMENT_BYTES || a.contains('\0'))
                {
                    return Err(format!("expected at most {MAX_ARGUMENTS} args of {MAX_ARGUMENT_BYTES} bytes without NUL"));
                }
                let max_events = bounded(request.max_events.map(|n| n as u64), 1024, MAX_EVENTS as u64, "max_events")? as usize;
                let timeout_ms = bounded(request.timeout_ms, 5000, MAX_TIMEOUT_MS, "timeout_ms")?;
                let deadline = Instant::now() + Duration::from_millis(timeout_ms);
                let adapter = locate(request.adapter.as_deref().map(Path::new))?;
                let bytes = image.target.as_analysis().bytes();
                let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
                let sha1 = image.target.as_analysis().digest().parse().map_err(|e: ir_runtime::RuntimeError| e.to_string())?;
                let spans = file
                    .segments()
                    .filter(|s| s.size() != 0)
                    .map(|s| AddrSpan::new(s.address(), s.size()))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|e| e.to_string())?;
                let expected = ImageContract {
                    arch: Arch::X86_64,
                    sha1,
                    placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: spans },
                };
                AdapterProcess::start(&adapter, image.path, &request.args, deadline, max_events, &expected)
                    .map_err(|e| e.to_string())?
            }
            Backend::Gba => {
                let rom_path = gba_rom.ok_or("GBA session requires --rom or --real with --allow-live-runtime at startup")?;
                let rom_bytes = std::fs::read(rom_path).map_err(|e| format!("{}: {e}", rom_path.display()))?;
                if rom_bytes.is_empty() {
                    return Err("ROM file is empty".into());
                }
                let rom_len = (rom_bytes.len() as u64).min(GBA_MAX_ROM_BYTES);
                let expected = ImageContract {
                    arch: Arch::Gba,
                    sha1: ir_runtime::ImageDigest(arch_common::image_sha1(&rom_bytes)),
                    placement: Placement {
                        static_base: GBA_ROM_BASE,
                        runtime_base: GBA_ROM_BASE,
                        mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_len).map_err(|e| e.to_string())?],
                    },
                };
                let max_steps = request.max_steps.unwrap_or(200_000);
                if max_steps == 0 || max_steps > MAX_STEPS {
                    return Err(format!("max_steps must be in 1..={MAX_STEPS}"));
                }
                let boot_frames = request.boot_frames.unwrap_or(0);
                if boot_frames > MAX_GBA_BOOT_FRAMES {
                    return Err(format!("boot_frames must be <= {MAX_GBA_BOOT_FRAMES}"));
                }
                let timeout_ms = bounded(request.timeout_ms, DEFAULT_GBA_TIMEOUT_MS, MAX_GBA_TIMEOUT_MS, "timeout_ms")?;
                let deadline = Instant::now() + Duration::from_millis(timeout_ms);
                let adapter = locate_named("ir-mgba-adapter", "CUSTOM_IR_MGBA_ADAPTER", request.adapter.as_deref().map(Path::new))?;
                let mut cmd = Command::new(&adapter);
                cmd.arg("--rom").arg(rom_path);
                if let Some(state) = &request.savestate {
                    cmd.arg("--state").arg(state);
                }
                if boot_frames > 0 {
                    cmd.arg("--boot-frames").arg(boot_frames.to_string());
                }
                cmd.arg("--max-steps").arg(max_steps.to_string());
                AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?
            }
        };
        let mut process = process;
        let contract = process.machine().contract().clone();
        let objects: Vec<Value> = process
            .machine()
            .loaded_objects()
            .iter()
            .map(|o| {
                json!({
                    "name": o.name,
                    "runtime_base": format!("{:#x}", o.runtime_base),
                    "spans": o.spans.iter().map(|s| json!([format!("{:#x}", s.start), s.len])).collect::<Vec<_>>(),
                })
            })
            .collect();
        self.next_id += 1;
        let id = self.next_id;
        self.sessions.insert(
            id,
            LiveSession {
                backend,
                process,
                poisoned: false,
                last_location: None,
                last_epoch: 0,
                last_snapshot: None,
                witnessed_targets: BTreeMap::new(),
                probes: BTreeSet::new(),
                checkpoints: BTreeSet::new(),
            },
        );
        Ok(json!({
            "session_id": id,
            "backend": backend.as_str(),
            "state": "live",
            "arch": format!("{:?}", contract.arch),
            "sha1": contract.sha1.to_string(),
            "objects": objects,
            "provenance": "Observed",
        }))
    }

    pub(crate) fn inspect(&mut self, request: InspectRequest) -> Result<Value, String> {
        let id = request.session_id;
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        session.ensure_live(id)?;
        let arch = session.process.machine().contract().arch;
        let mut regs = Vec::new();
        for name in &request.registers {
            let r = parse_reg(arch, name)?;
            regs.push(r);
        }
        let mut mem_spans = Vec::new();
        for spec in &request.memory {
            let (addr_s, len_s) = spec
                .rsplit_once(':')
                .ok_or_else(|| format!("memory slice expects ADDR:LEN, got {spec:?}"))?;
            let addr = parse_u64(addr_s, "memory addr")?;
            let len = u32::try_from(parse_u64(len_s, "memory len")?)
                .ok()
                .filter(|&n| n > 0 && n <= MAX_MEM_READ_BYTES)
                .ok_or_else(|| format!("memory length must be in 1..={MAX_MEM_READ_BYTES}"))?;
            mem_spans.push(MemSpanQuery::Absolute(
                AddrSpan::new(addr, u64::from(len)).map_err(|e| e.to_string())?,
            ));
        }
        let query = StateQuery { regs, mem_spans };
        let snap = match session.process.machine().snapshot(&query) {
            Ok(s) => s,
            Err(e) => {
                session.poisoned = true;
                return Err(format!("session {id} snapshot failed (marked poisoned): {e}"));
            }
        };
        let regs_json: BTreeMap<String, String> = snap
            .regs
            .iter()
            .map(|(r, v)| (format!("r{}", r.0), v.to_string()))
            .collect();
        let mem_json: Vec<Value> = snap
            .mem
            .segments()
            .map(|(start, seg)| {
                json!({
                    "addr": format!("{start:#x}"),
                    "len": seg.bytes.len(),
                    "writable": seg.writable,
                    "hex": hex_bytes(&seg.bytes),
                })
            })
            .collect();
        let loc_json = target_addr_json(snap.location);
        session.last_location = Some(loc_json.clone());
        session.last_epoch = snap.epoch.0;
        let snap_value = json!({"registers": regs_json, "memory": mem_json});
        session.last_snapshot = Some(snap_value.clone());
        let mut out = json!({
            "session_id": id,
            "backend": session.backend.as_str(),
            "location": loc_json,
            "epoch": snap.epoch.0,
            "registers": regs_json,
            "memory": mem_json,
            "witnessed_targets": session.witnessed_json(),
            "provenance": "Observed",
        });
        if request.include_objects {
            out["objects"] = session
                .process
                .machine()
                .loaded_objects()
                .iter()
                .map(|o| {
                    json!({
                        "name": o.name,
                        "runtime_base": format!("{:#x}", o.runtime_base),
                        "spans": o.spans.iter().map(|s| json!([format!("{:#x}", s.start), s.len])).collect::<Vec<_>>(),
                    })
                })
                .collect::<Vec<_>>()
                .into();
        }
        if request.include_events {
            let drained = session.process.machine().drain_events().unwrap_or_default();
            out["events"] = session.record_events(&drained).into();
        }
        Ok(out)
    }

    pub(crate) fn control(&mut self, request: ControlRequest) -> Result<Value, String> {
        let id = request.session_id;
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        session.ensure_live(id)?;
        let arch = session.process.machine().contract().arch;
        match request.action {
            ControlAction::InstallProbe { addr, context, regs, mode } => {
                let pc = parse_u64(&addr, "probe addr")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let reg_ids = regs
                    .iter()
                    .map(|name| parse_reg(arch, name))
                    .collect::<Result<Vec<_>, _>>()?;
                let probe_mode = match mode.as_deref().unwrap_or("stream") {
                    "stream" | "record" => ProbeMode::Stream,
                    "break" | "stop" => ProbeMode::Break,
                    other => return Err(format!("unknown probe mode {other:?}; expected stream or break")),
                };
                let projections = if reg_ids.is_empty() {
                    vec![Projection::Count]
                } else {
                    vec![Projection::Regs(reg_ids)]
                };
                let spec = ProbeSpec {
                    trigger: Trigger::Exec(Coord { context: ctx, addr: pc }),
                    projections,
                    mode: probe_mode,
                };
                let pid = session.process.machine().install(spec).map_err(|e| {
                    session.poisoned = true;
                    format!("session {id} install probe failed: {e}")
                })?;
                session.probes.insert(pid.0);
                Ok(json!({"session_id": id, "action": "install_probe", "probe_id": pid.0, "pc": format!("{pc:#x}")}))
            }
            ControlAction::InstallWatch { addr, len, access } => {
                let start = parse_u64(&addr, "watch addr")?;
                if len == 0 || len > MAX_MEM_READ_BYTES {
                    return Err(format!("watch len must be in 1..={MAX_MEM_READ_BYTES}"));
                }
                let kind = match access.as_deref().unwrap_or("w") {
                    "w" | "write" => AccessKind::Write,
                    "rw" | "read_write" => AccessKind::ReadWrite,
                    other => return Err(format!("unknown watch access {other:?}; expected w or rw")),
                };
                let spec = ProbeSpec {
                    trigger: Trigger::MemAccess {
                        span: AddrSpan::new(start, u64::from(len)).map_err(|e| e.to_string())?,
                        access: kind,
                    },
                    projections: vec![Projection::WriteDelta],
                    mode: ProbeMode::Break,
                };
                let pid = session.process.machine().install(spec).map_err(|e| {
                    session.poisoned = true;
                    format!("session {id} install watch failed: {e}")
                })?;
                session.probes.insert(pid.0);
                Ok(json!({"session_id": id, "action": "install_watch", "probe_id": pid.0, "addr": format!("{start:#x}"), "len": len}))
            }
            ControlAction::RemoveProbe { probe_id } => {
                session.process.machine().remove(ProbeId(probe_id)).map_err(|e| format!("remove probe {probe_id}: {e}"))?;
                session.probes.remove(&probe_id);
                Ok(json!({"session_id": id, "action": "remove_probe", "probe_id": probe_id, "removed": true}))
            }
            ControlAction::Step { steps } => {
                let n = steps.unwrap_or(1);
                if n == 0 || n > MAX_STEPS {
                    return Err(format!("steps must be in 1..={MAX_STEPS}"));
                }
                run_and_report(id, session, RunUntil::Steps(n))
            }
            ControlAction::ContinueToPc { addr, context } => {
                let pc = parse_u64(&addr, "target pc")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let spec = ProbeSpec {
                    trigger: Trigger::Exec(Coord { context: ctx, addr: pc }),
                    projections: Vec::new(),
                    mode: ProbeMode::Break,
                };
                let pid = session.process.machine().install(spec).map_err(|e| {
                    session.poisoned = true;
                    format!("session {id} install temp breakpoint failed: {e}")
                })?;
                let res = run_and_report(id, session, RunUntil::Trigger(pid));
                if !session.poisoned {
                    let _ = session.process.machine().remove(pid);
                }
                res
            }
            ControlAction::ContinueToReturn { sentinel_lr } => {
                let boundary = match (arch, sentinel_lr) {
                    (Arch::Gba, Some(lr_s)) => {
                        let pc = parse_u64(&lr_s, "sentinel_lr")?;
                        ReturnBoundary::Address(Coord { context: default_context(arch), addr: pc })
                    }
                    (Arch::Gba, None) => ReturnBoundary::LinkRegister { reg: arch_gba::LR },
                    (Arch::X86_64, _) => ReturnBoundary::StackSlot {
                        sp: RegId(4),
                        offset: 0,
                        width: ir_core::ast::Width::B64,
                        endian: ir_core::ast::Endian::Little,
                    },
                    (other, _) => return Err(format!("continue_to_return unsupported for {other:?}")),
                };
                run_and_report(id, session, RunUntil::Return(boundary))
            }
            ControlAction::ContinueToExit => run_and_report(id, session, RunUntil::Exit),
            ControlAction::Checkpoint => {
                let ck = session.process.machine().checkpoint().map_err(|e| format!("checkpoint failed: {e}"))?;
                session.checkpoints.insert(ck.0);
                Ok(json!({"session_id": id, "action": "checkpoint", "checkpoint_id": ck.0}))
            }
            ControlAction::Restore { checkpoint_id } => {
                session.process.machine().restore(CheckpointId(checkpoint_id)).map_err(|e| format!("restore failed: {e}"))?;
                Ok(json!({"session_id": id, "action": "restore", "checkpoint_id": checkpoint_id, "restored": true}))
            }
            ControlAction::ReleaseCheckpoint { checkpoint_id } => {
                session.process.machine().release_checkpoint(CheckpointId(checkpoint_id)).map_err(|e| format!("release failed: {e}"))?;
                session.checkpoints.remove(&checkpoint_id);
                Ok(json!({"session_id": id, "action": "release_checkpoint", "checkpoint_id": checkpoint_id, "released": true}))
            }
            ControlAction::SetKeys { mask } => {
                if session.backend != Backend::Gba {
                    return Err("set_keys applies only to GBA runtime sessions".into());
                }
                let val = parse_u64(&mask, "key mask")?;
                if val & !0x3ff != 0 {
                    return Err("GBA key mask must fit in 10 bits (0x0..=0x3ff)".into());
                }
                let mut delta = StateDelta::default();
                delta.inputs.insert(PRIMARY_INPUT_PORT, val);
                session.process.machine().apply(&delta).map_err(|e| format!("set_keys failed: {e}"))?;
                Ok(json!({"session_id": id, "action": "set_keys", "mask": format!("{val:#x}")}))
            }
        }
    }

    pub(crate) fn close(&mut self, session_id: u64) -> Result<Value, String> {
        let Some(session) = self.sessions.remove(&session_id) else {
            return Err(format!("unknown runtime session {session_id}"));
        };
        // Explicit drop triggers AdapterProcess::drop (shutdown -> wait -> kill -> wait).
        drop(session);
        Ok(json!({"session_id": session_id, "closed": true, "reaped": true}))
    }

    /// Bridge witnessed dynamic facts directly into an *untrusted* Track 1 proposal.
    /// Never promotes `Observed` facts to `Closed`.
    pub(crate) fn extract_observations(&self, session_id: u64, label: Option<String>) -> Result<Value, String> {
        let session = self.sessions.get(&session_id).ok_or_else(|| format!("unknown runtime session {session_id}"))?;
        let observed_targets: Vec<crate::proof::ObservedSite> = session
            .witnessed_targets
            .iter()
            .filter(|(_, ts)| !ts.is_empty())
            .map(|(site, ts)| crate::proof::ObservedSite {
                site: format!("{site:#x}"),
                targets: ts.iter().map(|t| format!("{t:#x}")).collect(),
            })
            .collect();
        crate::proof::run_propose(crate::proof::ProposeRequest {
            candidate_spec_ir: None,
            observed_targets,
            entry_snapshot: session.last_snapshot.clone(),
            label: label.or_else(|| Some(format!("runtime_session_{session_id}"))),
            trust: None,
            claim_closed: None,
        })
    }
}

fn run_and_report(id: u64, session: &mut LiveSession, until: RunUntil) -> Result<Value, String> {
    let report = match session.process.machine().run(until) {
        Ok(r) => r,
        Err(e) => {
            session.poisoned = true;
            return Err(format!("session {id} run failed (marked poisoned): {e}"));
        }
    };
    if matches!(report.reason, StopReason::Exited(_) | StopReason::Fault(_)) {
        session.poisoned = true;
    }
    let drained = session.process.machine().drain_events().unwrap_or_default();
    let events = session.record_events(&drained);
    let loc = target_addr_json(report.location);
    session.last_location = Some(loc.clone());
    session.last_epoch = report.epoch.0;
    Ok(json!({
        "session_id": id,
        "stop_reason": format!("{:?}", report.reason),
        "location": loc,
        "epoch": report.epoch.0,
        "steps": report.steps,
        "poisoned": session.poisoned,
        "events_drained": events.len(),
        "events": events,
        "witnessed_targets": session.witnessed_json(),
        "provenance": "Observed",
    }))
}

fn default_context(arch: Arch) -> u32 {
    match arch {
        Arch::X86_64 => arch_x86::LONG.0,
        Arch::Gba => arch_gba::THUMB.0,
        Arch::MipsO32 => 0,
    }
}

fn parse_reg(arch: Arch, name: &str) -> Result<RegId, String> {
    if let Some(num) = name.strip_prefix("reg").or_else(|| name.strip_prefix('r'))
        && let Ok(id) = num.parse::<u16>()
        && !(arch == Arch::X86_64 && matches!(name, "r8" | "r9" | "r10" | "r11" | "r12" | "r13" | "r14" | "r15"))
    {
        return Ok(RegId(id));
    }
    match arch {
        Arch::X86_64 => {
            if name == "rflags" {
                return Ok(ir_runtime::X86_RFLAGS);
            }
            (0..48)
                .map(RegId)
                .find(|&r| arch_common::Lifter::register(&arch_x86::X86, r).is_some_and(|d| d.name == name))
                .ok_or_else(|| format!("unknown x86 register {name:?}"))
        }
        Arch::Gba => (0..24)
            .map(RegId)
            .find(|&r| arch_common::Lifter::register(&arch_gba::Gba, r).is_some_and(|d| d.name == name))
            .ok_or_else(|| format!("unknown GBA register {name:?}")),
        Arch::MipsO32 => Err(format!("register lookup by name unsupported for MIPS O32 ({name:?}); use regN")),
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
    pub savestate: Option<String>,
    #[serde(default)]
    pub timeout_ms: Option<u64>,
    #[serde(default)]
    pub adapter: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct InspectRequest {
    pub session_id: u64,
    #[serde(default)]
    pub registers: Vec<String>,
    #[serde(default)]
    pub memory: Vec<String>,
    #[serde(default)]
    pub include_objects: bool,
    #[serde(default)]
    pub include_events: bool,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum ControlAction {
    InstallProbe {
        addr: String,
        #[serde(default)]
        context: Option<u32>,
        #[serde(default)]
        regs: Vec<String>,
        #[serde(default)]
        mode: Option<String>,
    },
    InstallWatch {
        addr: String,
        len: u32,
        #[serde(default)]
        access: Option<String>,
    },
    RemoveProbe { probe_id: u64 },
    Step { #[serde(default)] steps: Option<u64> },
    ContinueToPc {
        addr: String,
        #[serde(default)]
        context: Option<u32>,
    },
    ContinueToReturn { #[serde(default)] sentinel_lr: Option<String> },
    ContinueToExit,
    Checkpoint,
    Restore { checkpoint_id: u64 },
    ReleaseCheckpoint { checkpoint_id: u64 },
    SetKeys { mask: String },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ControlRequest {
    pub session_id: u64,
    #[serde(flatten)]
    pub action: ControlAction,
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
    #[serde(default)]
    pub label: Option<String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unknown_and_closed_sessions_fail_cleanly() {
        let mut mgr = SessionManager::new();
        assert_eq!(mgr.active_count(), 0);
        assert!(mgr.inspect(InspectRequest {
            session_id: 99,
            registers: vec![],
            memory: vec![],
            include_objects: false,
            include_events: false,
        }).is_err());
        assert!(mgr.close(99).is_err());
        assert!(mgr.extract_observations(99, None).is_err());
    }

    #[test]
    fn start_without_live_capability_is_refused() {
        let mut mgr = SessionManager::new();
        let err = mgr.start(None, None, StartRequest::default()).unwrap_err();
        assert!(err.contains("--allow-live-runtime"), "{err}");
    }

    #[test]
    fn parse_reg_handles_x86_and_gba_names() {
        assert_eq!(parse_reg(Arch::X86_64, "rdi").unwrap(), RegId(7));
        assert_eq!(parse_reg(Arch::X86_64, "r8").unwrap(), RegId(8));
        assert_eq!(parse_reg(Arch::X86_64, "rflags").unwrap(), ir_runtime::X86_RFLAGS);
        assert_eq!(parse_reg(Arch::Gba, "r0").unwrap(), RegId(0));
        assert_eq!(parse_reg(Arch::Gba, "lr").unwrap(), arch_gba::LR);
        assert!(parse_reg(Arch::X86_64, "no_such_reg").is_err());
    }
}
