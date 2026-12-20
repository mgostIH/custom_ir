//! Persistent interactive runtime sessions for MCP (Linux `ir-linux-adapter`
//! and GBA `ir-mgba-adapter`) over unchanged `IRPB v4`.
//!
//! Every session owns its `AdapterProcess` (`Option<AdapterProcess>`). On close,
//! terminal exit/fault, fatal transport error, or `SessionManager` drop, the
//! child process is immediately shut down, killed if needed, and reaped.
//! Historical observations (`witnessed_targets`, `last_snapshot`) are retained
//! until explicit `close` so `extract_observations` stays available.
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
    ProbeSpec, Projection, ReturnBoundary, ReversibleMachine, RunUntil, RuntimeError, StateDelta,
    StateQuery, StopReason, TargetAddr, TransferKind, Trigger,
};
use object::{Object, ObjectSegment};
use serde::Deserialize;
use serde_json::{Value, json};

use super::{
    MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_EVENTS, MAX_PROBES, MAX_STEPS, MAX_TIMEOUT_MS, bounded,
    process::{AdapterProcess, locate, locate_named},
};
use crate::runtime::LiveImage;

pub(crate) const MAX_SESSIONS: usize = 4;
const MAX_MEM_READ_BYTES: u32 = 65_536;
const MAX_REGS_PER_OP: usize = 64;
const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;
const DEFAULT_LINUX_OP_TIMEOUT_MS: u64 = 10_000;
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

/// Distinguish fatal transport/protocol errors (must reap process) from
/// recoverable remote errors (leave the framed session usable).
fn is_fatal_transport_error(err: &RuntimeError) -> bool {
    matches!(err, RuntimeError::Io(_) | RuntimeError::Protocol(_))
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

type WitnessedSite = (u32, u64);
type WitnessedTarget = (bool, u32, u64);

struct LiveSession {
    backend: Backend,
    process: Option<AdapterProcess>,
    op_timeout: Duration,
    terminal_reason: Option<String>,
    last_location: Option<Value>,
    last_epoch: u64,
    last_snapshot: Option<Value>,
    /// Keyed by `(source_context, source_pc)` -> set of `(target_is_module, target_context, target_pc)`.
    witnessed_targets: BTreeMap<WitnessedSite, BTreeSet<WitnessedTarget>>,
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

fn target_key(loc: TargetAddr) -> (bool, u32, u64) {
    match loc {
        TargetAddr::Module(c) => (true, c.context, c.addr),
        TargetAddr::External { context, addr } => (false, context, addr),
    }
}

impl LiveSession {
    fn machine(&mut self, id: u64) -> Result<&mut AdapterProcess, String> {
        let Some(proc) = self.process.as_mut() else {
            let reason = self.terminal_reason.as_deref().unwrap_or("exited or poisoned");
            return Err(format!("runtime session {id} is no longer live ({reason}); close it or extract observations"));
        };
        proc.set_deadline(Instant::now() + self.op_timeout);
        Ok(proc)
    }

    fn terminate(&mut self, reason: String) {
        self.terminal_reason = Some(reason);
        // Drop process immediately so child is reaped without waiting for close.
        self.process.take();
        self.probes.clear();
        self.checkpoints.clear();
    }

    fn record_events(&mut self, events: &[ir_runtime::RuntimeEvent]) -> Vec<Value> {
        let mut out = Vec::with_capacity(events.len());
        for ev in events {
            match &ev.payload {
                EventPayload::Transfer { src, dst, kind, .. } => {
                    self.witnessed_targets
                        .entry((src.context, src.addr))
                        .or_default()
                        .insert(target_key(*dst));
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "transfer",
                        "transfer_kind": format!("{kind:?}"),
                        "from": format!("{:#x}", src.addr),
                        "from_context": src.context,
                        "to": target_addr_json(*dst),
                    }));
                }
                EventPayload::CallSample { site, callee, .. } => {
                    self.witnessed_targets
                        .entry((site.context, site.addr))
                        .or_default()
                        .insert(target_key(*callee));
                    out.push(json!({
                        "epoch": ev.epoch.0,
                        "probe_id": ev.probe_id.0,
                        "kind": "call_sample",
                        "site": format!("{:#x}", site.addr),
                        "site_context": site.context,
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
                        "context": coord.context,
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
                other @ (EventPayload::RegCapture { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::VptrSample { .. }
                | EventPayload::Snapshot { .. }
                | EventPayload::Stop { .. }
                | EventPayload::ProjectionOmitted { .. }
                | EventPayload::ObjectMapped { .. }) => {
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
            .map(|((ctx, site), targets)| {
                json!({
                    "site": format!("{site:#x}"),
                    "context": ctx,
                    "targets": targets.iter().map(|(is_mod, tctx, t)| json!({
                        "kind": if *is_mod { "module" } else { "external" },
                        "context": tctx,
                        "pc": format!("{t:#x}"),
                    })).collect::<Vec<_>>(),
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

    pub(crate) fn ensure_live(&self, id: u64) -> Result<(), String> {
        let session = self.sessions.get(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        if session.process.is_none() {
            let reason = session.terminal_reason.as_deref().unwrap_or("exited or poisoned");
            return Err(format!("runtime session {id} is no longer live ({reason})"));
        }
        Ok(())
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
        let (process, op_timeout) = match backend {
            Backend::Linux => {
                if request.max_steps.is_some() {
                    return Err("max_steps does not apply to Linux runtime sessions; use step/continue limits".into());
                }
                if request.boot_frames.is_some() {
                    return Err("boot_frames applies only to GBA runtime sessions".into());
                }
                let image = linux.ok_or("Linux session requires --elf and --allow-live-runtime at startup")?;
                if request.args.len() > MAX_ARGUMENTS
                    || request.args.iter().any(|a| a.len() > MAX_ARGUMENT_BYTES || a.contains('\0'))
                {
                    return Err(format!("expected at most {MAX_ARGUMENTS} args of {MAX_ARGUMENT_BYTES} bytes without NUL"));
                }
                let max_events = bounded(request.max_events.map(|n| n as u64), 1024, MAX_EVENTS as u64, "max_events")? as usize;
                let timeout_ms = bounded(request.timeout_ms, DEFAULT_LINUX_OP_TIMEOUT_MS, MAX_TIMEOUT_MS, "timeout_ms")?;
                let op_timeout = Duration::from_millis(timeout_ms);
                let deadline = Instant::now() + op_timeout;
                // Security boundary: always use the system/colocated adapter, never request-supplied executables.
                let adapter = locate(None)?;
                let bytes = image.target.as_analysis().bytes();
                let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
                let sha1 = image.target.as_analysis().digest().parse().map_err(|e: RuntimeError| e.to_string())?;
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
                let proc = AdapterProcess::start(&adapter, image.path, &request.args, deadline, max_events, &expected)
                    .map_err(|e| e.to_string())?;
                (proc, op_timeout)
            }
            Backend::Gba => {
                if !request.args.is_empty() {
                    return Err("args apply only to Linux runtime sessions".into());
                }
                if request.max_events.is_some() {
                    return Err("max_events does not apply to GBA runtime sessions".into());
                }
                let rom_path = gba_rom.ok_or("GBA session requires --rom or --real with --allow-live-runtime at startup")?;
                let rom_bytes = ir_core::io::read_file(rom_path, GBA_MAX_ROM_BYTES as usize)
                    .map_err(|e| format!("{}: {e}", rom_path.display()))?;
                if rom_bytes.is_empty() {
                    return Err("ROM file is empty".into());
                }
                let expected = ImageContract {
                    arch: Arch::Gba,
                    sha1: ir_runtime::ImageDigest(arch_common::image_sha1(&rom_bytes)),
                    placement: Placement {
                        static_base: GBA_ROM_BASE,
                        runtime_base: GBA_ROM_BASE,
                        mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_bytes.len() as u64).map_err(|e| e.to_string())?],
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
                let op_timeout = Duration::from_millis(timeout_ms);
                let deadline = Instant::now() + op_timeout;
                let adapter = locate_named("ir-mgba-adapter", "CUSTOM_IR_MGBA_ADAPTER", None)?;
                let mut cmd = Command::new(&adapter);
                cmd.arg("--rom").arg(rom_path);
                if boot_frames > 0 {
                    cmd.arg("--boot-frames").arg(boot_frames.to_string());
                }
                cmd.arg("--max-steps").arg(max_steps.to_string());
                let proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
                (proc, op_timeout)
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
                process: Some(process),
                op_timeout,
                terminal_reason: None,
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
        if request.registers.len() > MAX_REGS_PER_OP {
            return Err(format!("at most {MAX_REGS_PER_OP} registers per inspect"));
        }
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        let proc = session.machine(id)?;
        let arch = proc.machine().contract().arch;
        let regs = request.registers.iter().map(|name| parse_reg(arch, name)).collect::<Result<Vec<_>, _>>()?;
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
        let snap = match proc.machine().snapshot(&query) {
            Ok(s) => s,
            Err(e) => {
                if is_fatal_transport_error(&e) {
                    session.terminate(format!("transport error during snapshot: {e}"));
                }
                return Err(format!("session {id} snapshot failed: {e}"));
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
        session.last_snapshot = Some(json!({
            "location": loc_json,
            "epoch": snap.epoch.0,
            "registers": regs_json,
            "memory": mem_json,
            "provenance": "Observed",
        }));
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
            let proc = session.machine(id)?;
            out["objects"] = proc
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
            let drained = match session.machine(id)?.machine().drain_events() {
                Ok(ev) => ev,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        session.terminate(format!("transport error during drain_events: {e}"));
                    }
                    return Err(format!("session {id} drain_events failed: {e}"));
                }
            };
            out["events"] = session.record_events(&drained).into();
        }
        Ok(out)
    }

    /// Parses `session_id` separately from the tagged `ControlAction` so
    /// `serde(deny_unknown_fields)` works cleanly without `serde(flatten)`.
    pub(crate) fn control_json(&mut self, value: Value) -> Result<Value, String> {
        let Value::Object(mut obj) = value else {
            return Err("expected JSON object".into());
        };
        let session_id = obj
            .remove("session_id")
            .and_then(|v| v.as_u64())
            .ok_or("runtime_session_control requires integer session_id")?;
        let action: ControlAction =
            serde_json::from_value(Value::Object(obj)).map_err(|e| e.to_string())?;
        self.control(session_id, action)
    }

    pub(crate) fn control(&mut self, id: u64, action: ControlAction) -> Result<Value, String> {
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        let arch = session.machine(id)?.machine().contract().arch;
        match action {
            ControlAction::InstallProbe { addr, context, regs, mode } => {
                if session.probes.len() >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
                if regs.len() > MAX_REGS_PER_OP {
                    return Err(format!("at most {MAX_REGS_PER_OP} registers per probe"));
                }
                let pc = parse_u64(&addr, "probe addr")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let reg_ids = regs.iter().map(|name| parse_reg(arch, name)).collect::<Result<Vec<_>, _>>()?;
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
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.terminate(format!("transport error installing probe: {e}"));
                        }
                        return Err(format!("session {id} install probe failed: {e}"));
                    }
                };
                session.probes.insert(pid.0);
                Ok(json!({"session_id": id, "action": "install_probe", "probe_id": pid.0, "pc": format!("{pc:#x}"), "context": ctx}))
            }
            ControlAction::InstallTransferProbe { addr, context, kind } => {
                if session.probes.len() >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
                let pc = parse_u64(&addr, "transfer probe addr")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let transfer_kind = match kind.as_deref().unwrap_or("indirect_call") {
                    "indirect_call" => TransferKind::IndirectCall,
                    "indirect_jump" => TransferKind::IndirectJump,
                    "direct_call" => TransferKind::DirectCall,
                    other => return Err(format!("unknown transfer kind {other:?}; expected indirect_call, indirect_jump, or direct_call")),
                };
                let spec = ProbeSpec::transfer(Coord { context: ctx, addr: pc }, transfer_kind);
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.terminate(format!("transport error installing transfer probe: {e}"));
                        }
                        return Err(format!("session {id} install transfer probe failed: {e}"));
                    }
                };
                session.probes.insert(pid.0);
                Ok(json!({"session_id": id, "action": "install_transfer_probe", "probe_id": pid.0, "pc": format!("{pc:#x}"), "context": ctx, "transfer_kind": format!("{transfer_kind:?}")}))
            }
            ControlAction::InstallWatch { addr, len, access } => {
                if session.probes.len() >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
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
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.terminate(format!("transport error installing watch: {e}"));
                        }
                        return Err(format!("session {id} install watch failed: {e}"));
                    }
                };
                session.probes.insert(pid.0);
                Ok(json!({"session_id": id, "action": "install_watch", "probe_id": pid.0, "addr": format!("{start:#x}"), "len": len}))
            }
            ControlAction::RemoveProbe { probe_id } => {
                if let Err(e) = session.machine(id)?.machine().remove(ProbeId(probe_id)) {
                    if is_fatal_transport_error(&e) {
                        session.terminate(format!("transport error removing probe: {e}"));
                    }
                    return Err(format!("remove probe {probe_id}: {e}"));
                }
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
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.terminate(format!("transport error installing temp breakpoint: {e}"));
                        }
                        return Err(format!("session {id} install temp breakpoint failed: {e}"));
                    }
                };
                let res = run_and_report(id, session, RunUntil::Trigger(pid));
                if session.process.is_some()
                    && let Err(e) = session.machine(id)?.machine().remove(pid)
                {
                    session.terminate(format!("failed to remove temp breakpoint {pid:?}: {e}"));
                    return Err(format!("session {id} cleanup failed (terminated): {e}"));
                }
                res
            }
            ControlAction::ContinueToReturn { sentinel_lr } => {
                let boundary = match (arch, sentinel_lr) {
                    (Arch::Gba, Some(lr_s)) => {
                        let raw = parse_u64(&lr_s, "sentinel_lr")?;
                        let is_thumb = (raw & 1) != 0;
                        let ctx = if is_thumb { arch_gba::THUMB.0 } else { arch_gba::ARM.0 };
                        let pc = raw & if is_thumb { !1 } else { !3 };
                        ReturnBoundary::Address(Coord { context: ctx, addr: pc })
                    }
                    (Arch::Gba, None) => ReturnBoundary::LinkRegister { reg: arch_gba::LR },
                    (Arch::X86_64, Some(_)) => {
                        return Err("sentinel_lr applies only to GBA sessions; x86-64 uses the entry stack return slot".into());
                    }
                    (Arch::X86_64, None) => ReturnBoundary::StackSlot {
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
                let ck = match session.machine(id)?.machine().checkpoint() {
                    Ok(c) => c,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.terminate(format!("transport error checkpointing: {e}"));
                        }
                        return Err(format!("checkpoint failed: {e}"));
                    }
                };
                session.checkpoints.insert(ck.0);
                Ok(json!({"session_id": id, "action": "checkpoint", "checkpoint_id": ck.0}))
            }
            ControlAction::Restore { checkpoint_id } => {
                if let Err(e) = session.machine(id)?.machine().restore(CheckpointId(checkpoint_id)) {
                    if is_fatal_transport_error(&e) {
                        session.terminate(format!("transport error restoring: {e}"));
                    }
                    return Err(format!("restore failed: {e}"));
                }
                Ok(json!({"session_id": id, "action": "restore", "checkpoint_id": checkpoint_id, "restored": true}))
            }
            ControlAction::ReleaseCheckpoint { checkpoint_id } => {
                if let Err(e) = session.machine(id)?.machine().release_checkpoint(CheckpointId(checkpoint_id)) {
                    if is_fatal_transport_error(&e) {
                        session.terminate(format!("transport error releasing checkpoint: {e}"));
                    }
                    return Err(format!("release failed: {e}"));
                }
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
                if let Err(e) = session.machine(id)?.machine().apply(&delta) {
                    if is_fatal_transport_error(&e) {
                        session.terminate(format!("transport error setting keys: {e}"));
                    }
                    return Err(format!("set_keys failed: {e}"));
                }
                Ok(json!({"session_id": id, "action": "set_keys", "mask": format!("{val:#x}")}))
            }
        }
    }

    pub(crate) fn close(&mut self, session_id: u64) -> Result<Value, String> {
        let Some(mut session) = self.sessions.remove(&session_id) else {
            return Err(format!("unknown runtime session {session_id}"));
        };
        let reaped = session.process.take().is_none_or(AdapterProcess::close_and_reap);
        Ok(json!({"session_id": session_id, "closed": true, "reaped": reaped}))
    }

    /// Bridge witnessed dynamic facts directly into an *untrusted* Track 1 proposal.
    /// Never promotes `Observed` facts to `Closed`.
    pub(crate) fn extract_observations(&self, session_id: u64, label: Option<String>) -> Result<Value, String> {
        let session = self.sessions.get(&session_id).ok_or_else(|| format!("unknown runtime session {session_id}"))?;
        let mut grouped = BTreeMap::<u64, BTreeSet<u64>>::new();
        for (&(_, site), targets) in &session.witnessed_targets {
            let entry = grouped.entry(site).or_default();
            for &(_, _, t) in targets {
                entry.insert(t);
            }
        }
        let observed_targets: Vec<crate::proof::ObservedSite> = grouped
            .into_iter()
            .filter(|(_, ts)| !ts.is_empty())
            .map(|(site, ts)| crate::proof::ObservedSite {
                site: format!("{site:#x}"),
                targets: ts.into_iter().map(|t| format!("{t:#x}")).collect(),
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
    let report = match session.machine(id)?.machine().run(until) {
        Ok(r) => r,
        Err(e) => {
            if is_fatal_transport_error(&e) {
                session.terminate(format!("transport error during run: {e}"));
            }
            return Err(format!("session {id} run failed: {e}"));
        }
    };
    let drained = match session.machine(id)?.machine().drain_events() {
        Ok(ev) => ev,
        Err(e) => {
            session.terminate(format!("drain_events failed after run: {e}"));
            return Err(format!("session {id} drain_events failed (terminated): {e}"));
        }
    };
    let events = session.record_events(&drained);
    let loc = target_addr_json(report.location);
    session.last_location = Some(loc.clone());
    session.last_epoch = report.epoch.0;
    let terminal = matches!(report.reason, StopReason::Exited(_) | StopReason::Fault(_));
    if terminal {
        session.terminate(format!("{:?}", report.reason));
    }
    Ok(json!({
        "session_id": id,
        "stop_reason": format!("{:?}", report.reason),
        "location": loc,
        "epoch": report.epoch.0,
        "steps": report.steps,
        "terminated": terminal,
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
        let reg = RegId(id);
        if arch.register_width(reg).is_some() {
            return Ok(reg);
        }
        return Err(format!("register ID {id} is not valid for {arch:?}"));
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
    pub timeout_ms: Option<u64>,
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
    InstallTransferProbe {
        addr: String,
        #[serde(default)]
        context: Option<u32>,
        #[serde(default)]
        kind: Option<String>,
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
    fn control_json_accepts_all_tagged_actions_and_rejects_unknown_fields() {
        let mut mgr = SessionManager::new();
        // Should reach session lookup (not serde failure!) for valid action JSON.
        let err = mgr
            .control_json(json!({"session_id": 42, "action": "step", "steps": 5}))
            .expect_err("unknown session");
        assert!(err.contains("unknown runtime session 42"), "{err}");

        let err_tp = mgr
            .control_json(json!({"session_id": 42, "action": "install_transfer_probe", "addr": "0x401695", "kind": "indirect_call"}))
            .expect_err("unknown session");
        assert!(err_tp.contains("unknown runtime session 42"), "{err_tp}");

        // Unknown field must still be rejected by deny_unknown_fields.
        let bad = mgr
            .control_json(json!({"session_id": 42, "action": "step", "bogus": true}))
            .expect_err("unknown field");
        assert!(bad.contains("unknown field"), "{bad}");
    }

    #[test]
    fn unknown_and_closed_sessions_fail_cleanly() {
        let mut mgr = SessionManager::new();
        assert!(mgr.ensure_live(99).is_err());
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
        let err = mgr.start(None, None, StartRequest::default()).expect_err("missing capability");
        assert!(err.contains("--allow-live-runtime"), "{err}");
    }

    #[test]
    fn parse_reg_validates_isa_register_ids() {
        assert_eq!(parse_reg(Arch::X86_64, "rdi").expect("rdi"), RegId(7));
        assert_eq!(parse_reg(Arch::X86_64, "r8").expect("r8"), RegId(8));
        assert_eq!(parse_reg(Arch::X86_64, "rflags").expect("rflags"), ir_runtime::X86_RFLAGS);
        assert_eq!(parse_reg(Arch::Gba, "r0").expect("r0"), RegId(0));
        assert_eq!(parse_reg(Arch::Gba, "lr").expect("lr"), arch_gba::LR);
        assert!(parse_reg(Arch::X86_64, "reg999").is_err());
        assert!(parse_reg(Arch::Gba, "reg999").is_err());
        assert!(parse_reg(Arch::X86_64, "no_such_reg").is_err());
    }
}
