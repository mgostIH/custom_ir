//! Persistent interactive runtime sessions for MCP (Linux `ir-linux-adapter`,
//! GBA `ir-mgba-adapter`, and GDB `ir-gdb-adapter`) over `IRPB v7`.
//!
//! Every session owns its `AdapterProcess` (`Option<AdapterProcess>`). On close,
//! terminal exit/fault, fatal transport error, or `SessionManager` drop, the
//! child process is immediately shut down, killed if needed, and reaped.
//! The session journal survives termination until explicit close. Extraction
//! selects a clipped execution lineage and yields only untrusted v2 evidence.
use std::{
    collections::BTreeMap,
    process::Command,
    time::{Duration, Instant},
};

use ir_core::ast::RegId;
use arch_common::MachineTarget;
use ir_image::{AdmissionPolicy, AdmittedImage, ImageSource, PatchSet, PlacementRequest, RevisionId};
use ir_runtime::journal::{BranchId, EventJournal, Gap, MutationScope, Sequence, SessionId, SnapshotId, inventory_bytes};
use ir_workbench::evidence::{SelectionRequest, propose_attributed, select};
use ir_protocol::{
    AccessKind, AddrSpan, AttestationReport, Bits, CheckpointId, Completeness, Coord,
    EvidenceLevel, ImageContract, MemSpanQuery, MutableMachine, ObservableMachine,
    PRIMARY_INPUT_PORT, Placement, ProbeId, ProbeMode, ProbeSpec, Projection, ReturnGoal,
    ReversibleMachine, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason, StopReport,
    TargetAddr, TransferKind, Trigger, TruncationReason, truncate_attestation_detail,
    validate_thread_id,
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

fn decode_hex(text: &str) -> Result<Vec<u8>, String> {
    let raw = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    if raw.is_empty() {
        return Err("hex payload must be non-empty".into());
    }
    if !raw.len().is_multiple_of(2) {
        return Err("hex payload must have an even number of digits".into());
    }
    if raw.len() / 2 > MAX_MEM_READ_BYTES as usize {
        return Err(format!("write length exceeds maximum ({MAX_MEM_READ_BYTES} bytes)"));
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = (pair[0] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex digit {:?}", pair[0] as char))? as u8;
        let lo = (pair[1] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex digit {:?}", pair[1] as char))? as u8;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

/// Distinguish fatal transport/protocol errors (must reap process) from
/// recoverable remote errors (leave the framed session usable).
fn is_fatal_transport_error(err: &RuntimeError) -> bool {
    matches!(err, RuntimeError::Io(_) | RuntimeError::Protocol(_) | RuntimeError::RemoteIo
        | RuntimeError::EventQueueFull | RuntimeError::DrainPageLimit)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Backend {
    Linux,
    Gba,
    Gdb,
}

impl Backend {
    fn as_str(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::Gba => "gba",
            Self::Gdb => "gdb",
        }
    }
}

const MAX_HISTORY_BYTES: usize = 64 * 1024 * 1024;
const MAX_PREFLIGHT_SPANS_PER_BATCH: usize = 256;
const MAX_WRITE_RUNS_PER_BATCH: usize = 256;
pub(crate) type RevisionEntry = (RevisionId, PatchSet, String, u64);
pub(crate) type RevisionLookup<'a> = &'a dyn Fn(&str) -> Result<RevisionEntry, String>;
type PatchTransitionRun = (u64, Vec<u8>, Vec<u8>);
pub(crate) use super::{CloseRequest, ExtractRequest, InspectRequest, StartRequest};

struct LiveSession {
    backend: Backend,
    process: Option<AdapterProcess>,
    op_timeout: Duration,
    terminal_reason: Option<String>,
    base_image: AdmittedImage,
    image: AdmittedImage,
    evidence_image: Option<AdmittedImage>,
    active_revision: RevisionId,
    active_patches: PatchSet,
    checkpoint_revisions: BTreeMap<u64, (RevisionId, PatchSet)>,
    journal: EventJournal,
    retained: usize,
    probes: BTreeMap<u64, Option<Coord>>,
    active_thread: Option<String>,
    thread_epoch: u64,
    snapshot_threads: BTreeMap<u64, (Option<String>, u64)>,
    /// Sticky latch set as soon as the adapter reports divergence or code mutation,
    /// before journal retention checks, so metadata stays suppressed even if
    /// journal publication fails or the adapter is reaped.
    diverged_or_mutated_code: bool,
}

fn gba_scope_json(boot_frames: u32, max_steps: u64, rom_sha1: &str) -> Value {
    let scope = crate::proof::GbaScope {
        boot_frames,
        max_steps,
        skip_bios: true,
        interrupts_suppressed: false,
        swi_suppressed_on_return: true,
        savestate_bound: false,
        rom_sha1: rom_sha1.to_string(),
    };
    serde_json::to_value(scope).expect("GbaScope serializes cleanly")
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

impl LiveSession {
    fn note_attestation(&mut self, att: &AttestationReport) {
        if att.evidence_level == EvidenceLevel::Diverged || att.code_generation.0 > 0 {
            self.diverged_or_mutated_code = true;
        }
    }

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
        // Capture cached transport attestation before dropping the adapter so metadata
        // stays suppressed even if a lost reply marked the transport Diverged.
        if let Some(mut proc) = self.process.take() {
            let att = proc.machine().attestation();
            self.note_attestation(&att);
            let _ = self.journal.record_attestation(&att);
        }
        self.probes.clear();
    }

    fn poison(&mut self, reason: String) {
        self.journal.close_gap(Gap::Transport, None);
        self.terminate(reason);
    }

    fn retain(&mut self, bytes: usize, stop: Option<StopReport>) -> Result<(), String> {
        if bytes > MAX_HISTORY_BYTES - self.retained {
            self.journal.close_gap(Gap::RetentionLimit, stop);
            self.terminate("journal retention limit".into());
            return Err("session terminated: journal retention limit".into());
        }
        self.retained += bytes;
        Ok(())
    }

    fn publish<T>(&mut self, transition: impl FnOnce(&mut EventJournal) -> Result<T, RuntimeError>) -> Result<T, String> {
        transition(&mut self.journal).map_err(|e| {
            self.poison(format!("invalid acknowledged transition: {e}"));
            e.to_string()
        })
    }

    /// TransportMachine stages every page and the object table before return.
    fn drain(&mut self, id: u64, run: Option<(RunUntil, StopReport)>) -> Result<usize, String> {
        let first = self.journal.occurrences().len();
        let stop = run.map(|(_, report)| report);
        let events = self.machine(id)?.machine().drain_events().map_err(|e| {
            self.journal.close_gap(Gap::InvalidDrain, stop);
            self.terminate(format!("drain failed: {e}"));
            format!("session {id} drain failed (terminated): {e}")
        })?;
        let completeness = match run {
            Some((until, report)) if report.reason == StopReason::StepLimit => {
                // IRPB reports a rolled-back projection batch or GDB event-queue
                // exhaustion as StepLimit, even when the requested steps ran.
                let reason = if matches!(self.backend, Backend::Linux | Backend::Gdb)
                    && (!self.probes.is_empty() || !matches!(until, RunUntil::Steps(n) if n == report.steps)) {
                    TruncationReason::EventLimit
                } else { TruncationReason::StepLimit };
                Completeness::Truncated(reason)
            }
            Some((_, report)) if report.reason == StopReason::Interrupted => {
                Completeness::Truncated(TruncationReason::EventLimit)
            }
            _ => Completeness::Complete,
        };
        let charge = self.journal.inventory_charge(self.process.as_mut().expect("drained process").machine().loaded_objects());
        let attestation = self.process.as_mut().expect("drained process").machine().attestation();
        self.note_attestation(&attestation);
        if !events.is_empty() || stop.is_some() || charge != 0 {
            self.retain(256 + charge + events.iter().map(ir_protocol::RuntimeEvent::retained_bytes).sum::<usize>(), stop)?;
        }
        self.journal.record_attestation(&attestation).map_err(|e| {
            self.journal.close_gap(Gap::InvalidDrain, stop);
            self.terminate(format!("invalid attestation report: {e}"));
            e.to_string()
        })?;
        let inventory = self.process.as_mut().expect("drained process").machine().loaded_objects();
        self.journal.append(events, stop, completeness, Some(inventory)).map_err(|e| {
            self.journal.close_gap(Gap::InvalidDrain, stop);
            self.terminate(format!("invalid event batch: {e}"));
            e.to_string()
        })?;
        Ok(first)
    }

    fn sync_thread(&mut self, id: u64, force_bump_if_multithread: bool) -> Result<(), String> {
        if self.backend != Backend::Gdb || self.process.is_none() {
            return Ok(());
        }
        let res = self.machine(id)?.machine().list_threads();
        match res {
            Ok(list) => {
                let observed = list.iter().find(|t| t.current).map(|t| t.id.clone());
                if observed != self.active_thread
                    || (force_bump_if_multithread && (list.len() != 1 || observed.is_none()))
                {
                    self.thread_epoch = self.thread_epoch.saturating_add(1);
                }
                self.active_thread = observed;
                Ok(())
            }
            Err(e) if is_fatal_transport_error(&e) => {
                self.poison(format!("transport error querying threads: {e}"));
                Err(format!("session {id} thread sync failed (terminated): {e}"))
            }
            Err(_) => {
                self.thread_epoch = self.thread_epoch.saturating_add(1);
                self.active_thread = None;
                Ok(())
            }
        }
    }

    fn events_json(&self, first: usize) -> Vec<Value> {
        let arch = self.journal.contract().target;
        self.journal.occurrences()[first..].iter().flat_map(|o| {
            o.projections.iter().map(move |ev| json!({
                "branch": o.cursor.branch.get(), "sequence": o.cursor.sequence.get(), "epoch": ev.epoch.0,
                "probe_id": ev.probe_id.0, "payload": super::render::payload(arch, &ev.payload),
            }))
        }).collect()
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

    pub(crate) fn is_patched_or_diverged(&mut self, id: u64) -> bool {
        let Some(s) = self.sessions.get_mut(&id) else {
            return false;
        };
        if let Some(proc) = s.process.as_mut() {
            let att = proc.machine().attestation();
            s.note_attestation(&att);
        }
        let att = s.journal.attestation();
        s.diverged_or_mutated_code
            || !s.active_revision.is_base()
            || s.journal.contract().sha1.to_string() != s.base_image.digest()
            || att.evidence_level == EvidenceLevel::Diverged
            || att.code_generation.0 > 0
    }

    pub(crate) fn start(
        &mut self,
        linux: Option<LiveImage<'_>>,
        gba_rom: Option<crate::runtime::GbaLiveImage<'_>>,
        gdb_extra: Option<crate::runtime::GdbExtraImage<'_>>,
        request: StartRequest,
        initial_patch: Option<RevisionEntry>,
    ) -> Result<Value, String> {
        if self.sessions.len() >= MAX_SESSIONS {
            return Err(format!("maximum active runtime sessions ({MAX_SESSIONS}) reached; close one first"));
        }
        let backend = match request.backend.as_deref() {
            Some("linux") => Backend::Linux,
            Some("gba") => Backend::Gba,
            Some("gdb") => Backend::Gdb,
            None if request.gdb_endpoint.is_some() || request.runtime_base.is_some() => Backend::Gdb,
            None if linux.is_some() => Backend::Linux,
            None if gba_rom.is_some() => Backend::Gba,
            None if gdb_extra.is_some() => Backend::Gdb,
            None => return Err("runtime_session_start requires --elf, --pe, --n64, or --rom/--real with --allow-live-runtime at startup".into()),
            Some(other) => return Err(format!("unknown runtime session backend {other:?}; expected linux, gba, or gdb")),
        };
        let mut evidence_image: Option<AdmittedImage> = None;
        let mut gba_scope = None;
        let mut active_revision = RevisionId::BASE;
        let mut active_patches = PatchSet::empty();
        let (process, op_timeout, base_image, image) = match backend {
            Backend::Linux => {
                if request.revision_id.is_some() || initial_patch.is_some() {
                    return Err("revision_id applies only to the gdb backend".into());
                }
                if request.gdb_endpoint.is_some() || request.runtime_base.is_some() {
                    return Err("gdb_endpoint/runtime_base apply only to the gdb backend".into());
                }
                if request.max_steps.is_some() {
                    return Err("max_steps does not apply to Linux runtime sessions; use step/continue limits".into());
                }
                if request.boot_frames.is_some() {
                    return Err("boot_frames applies only to GBA runtime sessions".into());
                }
                if request.allow_unverified {
                    return Err("allow_unverified applies only to the gdb backend".into());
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
                    target: MachineTarget::X86_SYSV,
                    sha1,
                    placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: spans },
                };
                let placement = || if image.elf.pie { PlacementRequest::at(0) } else { PlacementRequest::default() };
                let admitted = ir_image::admit(ImageSource::Elf(bytes), placement(), AdmissionPolicy::default()).map_err(|e| e.to_string())?;
                let proc = AdapterProcess::start(&adapter, image.path, &request.args, deadline, max_events, &expected)
                    .map_err(|e| e.to_string())?;
                let base_copy = ir_image::admit(ImageSource::Elf(bytes), placement(), AdmissionPolicy::default()).map_err(|e| e.to_string())?;
                (proc, op_timeout, base_copy, admitted)
            }
            Backend::Gba => {
                if request.revision_id.is_some() || initial_patch.is_some() {
                    return Err("revision_id applies only to the gdb backend".into());
                }
                if request.gdb_endpoint.is_some() || request.runtime_base.is_some() {
                    return Err("gdb_endpoint/runtime_base apply only to the gdb backend".into());
                }
                if !request.args.is_empty() {
                    return Err("args apply only to Linux runtime sessions".into());
                }
                if request.max_events.is_some() {
                    return Err("max_events does not apply to GBA runtime sessions".into());
                }
                if request.allow_unverified {
                    return Err("allow_unverified applies only to the gdb backend".into());
                }
                let gba = gba_rom.ok_or("GBA session requires --rom or --real with --allow-live-runtime at startup")?;
                if !std::fs::metadata(gba.path).map_err(|e| format!("{}: {e}", gba.path.display()))?.is_file() {
                    return Err("--rom requires a regular file".into());
                }
                let rom_bytes = ir_core::io::read_file(gba.path, GBA_MAX_ROM_BYTES as usize)
                    .map_err(|e| format!("{}: {e}", gba.path.display()))?;
                if rom_bytes.is_empty() {
                    return Err("ROM file is empty".into());
                }
                let actual_sha1 = arch_common::image_sha1(&rom_bytes);
                if rom_bytes.len() as u64 != gba.len || actual_sha1 != gba.sha1 {
                    return Err(format!("{}: ROM changed since MCP startup; refusing to boot mismatched image", gba.path.display()));
                }
                let expected = ImageContract {
                    target: MachineTarget::GBA,
                    sha1: ir_protocol::ImageDigest(gba.sha1),
                    placement: Placement {
                        static_base: GBA_ROM_BASE,
                        runtime_base: GBA_ROM_BASE,
                        mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, gba.len).map_err(|e| e.to_string())?],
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
                gba_scope = Some((boot_frames, max_steps));
                let timeout_ms = bounded(request.timeout_ms, DEFAULT_GBA_TIMEOUT_MS, MAX_GBA_TIMEOUT_MS, "timeout_ms")?;
                let op_timeout = Duration::from_millis(timeout_ms);
                let deadline = Instant::now() + op_timeout;
                let adapter = locate_named("ir-mgba-adapter", "CUSTOM_IR_MGBA_ADAPTER", None)?;
                let mut cmd = Command::new(&adapter);
                cmd.arg("--rom").arg(gba.path);
                if boot_frames > 0 {
                    cmd.arg("--boot-frames").arg(boot_frames.to_string());
                }
                cmd.arg("--max-steps").arg(max_steps.to_string());
                let admitted = ir_image::admit_cartridge(
                    rom_bytes.clone(),
                    gba.symbols.map(<[u8]>::to_vec),
                    PlacementRequest::default(),
                    AdmissionPolicy::AllowRawCartridge,
                )
                .map_err(|e| e.to_string())?;
                let base_copy = ir_image::admit_cartridge(
                    rom_bytes,
                    gba.symbols.map(<[u8]>::to_vec),
                    PlacementRequest::default(),
                    AdmissionPolicy::AllowRawCartridge,
                )
                .map_err(|e| e.to_string())?;
                let proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
                (proc, op_timeout, base_copy, admitted)
            }
            Backend::Gdb => {
                if !request.args.is_empty() {
                    return Err("args does not apply to GDB runtime sessions; launch the target under your GDB stub with its arguments".into());
                }
                if request.max_steps.is_some() {
                    return Err("max_steps does not apply to GDB runtime sessions; use step/continue limits".into());
                }
                if request.boot_frames.is_some() {
                    return Err("boot_frames does not apply to GDB runtime sessions".into());
                }
                let endpoint = request
                    .gdb_endpoint
                    .as_deref()
                    .ok_or("GDB session requires gdb_endpoint (e.g. 127.0.0.1:1234)")?;
                if !super::gdb::is_loopback_endpoint(endpoint) {
                    return Err(format!("MCP GDB backend accepts loopback endpoints only (got {endpoint:?})"));
                }
                let runtime_base = request
                    .runtime_base
                    .as_deref()
                    .map(|s| parse_u64(s, "runtime_base"))
                    .transpose()?;
                let max_events = bounded(request.max_events.map(|n| n as u64), 1024, MAX_EVENTS as u64, "max_events")? as usize;
                let timeout_ms = super::gdb::bounded_gdb_timeout(request.timeout_ms)?;
                let op_timeout = Duration::from_millis(timeout_ms + super::gdb::GDB_INTERRUPT_CUSHION_MS);
                let deadline = Instant::now() + op_timeout;
                let (mut gdb_target, base_admitted, eff_base_admitted) = if let Some(image) = linux {
                    let bytes = image.target.as_analysis().bytes();
                    let placement = || if image.elf.pie { PlacementRequest::at(image.elf.base) } else { PlacementRequest::default() };
                    let admitted = ir_image::admit(ImageSource::Elf(bytes), placement(), AdmissionPolicy::default()).map_err(|e| e.to_string())?;
                    let copy = ir_image::admit(ImageSource::Elf(bytes), placement(), AdmissionPolicy::default()).map_err(|e| e.to_string())?;
                    let target = super::gdb::GdbTarget::from_elf_bytes(image.path, bytes.to_vec())?;
                    if image.elf.pie && image.elf.base != target.static_base {
                        evidence_image = Some(
                            ir_image::admit(ImageSource::Elf(bytes), PlacementRequest::at(target.static_base), AdmissionPolicy::default())
                                .map_err(|e| e.to_string())?,
                        );
                    }
                    (target, admitted, copy)
                } else if let Some(gba) = gba_rom {
                    let rom_bytes = ir_core::io::read_file(gba.path, GBA_MAX_ROM_BYTES as usize)
                        .map_err(|e| format!("{}: {e}", gba.path.display()))?;
                    if rom_bytes.len() as u64 != gba.len || arch_common::image_sha1(&rom_bytes) != gba.sha1 {
                        return Err(format!("{}: ROM changed since MCP startup; refusing to attach mismatched image", gba.path.display()));
                    }
                    let admitted = ir_image::admit_cartridge(
                        rom_bytes.clone(),
                        gba.symbols.map(<[u8]>::to_vec),
                        PlacementRequest::default(),
                        AdmissionPolicy::AllowRawCartridge,
                    )
                    .map_err(|e| e.to_string())?;
                    let copy = ir_image::admit_cartridge(
                        rom_bytes.clone(),
                        gba.symbols.map(<[u8]>::to_vec),
                        PlacementRequest::default(),
                        AdmissionPolicy::AllowRawCartridge,
                    )
                    .map_err(|e| e.to_string())?;
                    let target = super::gdb::GdbTarget::from_rom_bytes(gba.path, rom_bytes)?;
                    (target, admitted, copy)
                } else if let Some(extra) = gdb_extra {
                    let raw = super::gdb::read_regular_bounded(extra.path)?;
                    if raw.len() as u64 != extra.len || arch_common::image_sha1(&raw) != extra.sha1 {
                        return Err(format!("{}: image changed since MCP startup; refusing to attach mismatched image", extra.path.display()));
                    }
                    match extra.kind {
                        super::GdbExtraKind::Pe => {
                            let placement = || extra.base.map_or_else(PlacementRequest::default, PlacementRequest::at);
                            let admitted = ir_image::admit(ImageSource::Pe(&raw), placement(), AdmissionPolicy::default())
                                .map_err(|e| e.to_string())?;
                            let copy = ir_image::admit(ImageSource::Pe(&raw), placement(), AdmissionPolicy::default())
                                .map_err(|e| e.to_string())?;
                            let target = super::gdb::GdbTarget::from_pe_bytes(extra.path, raw)?;
                            if admitted.load_base() != target.static_base {
                                evidence_image = Some(
                                    ir_image::admit(ImageSource::Pe(&target.raw_bytes), PlacementRequest::at(target.static_base), AdmissionPolicy::default())
                                        .map_err(|e| e.to_string())?,
                                );
                            }
                            (target, admitted, copy)
                        }
                        super::GdbExtraKind::N64 => {
                            let admitted = ir_image::admit(ImageSource::N64(raw.clone()), PlacementRequest::default(), AdmissionPolicy::default())
                                .map_err(|e| e.to_string())?;
                            let copy = ir_image::admit(ImageSource::N64(raw.clone()), PlacementRequest::default(), AdmissionPolicy::default())
                                .map_err(|e| e.to_string())?;
                            let target = super::gdb::GdbTarget::from_n64_bytes(extra.path, raw)?;
                            (target, admitted, copy)
                        }
                    }
                } else {
                    return Err("GDB session requires --elf, --pe, --n64, or --rom/--real with --allow-live-runtime at startup".into());
                };
                let effective_admitted = if let Some((rev_id, patches, rev_base_sha1, rev_static_base)) = initial_patch {
                    if rev_base_sha1 != base_admitted.digest() {
                        return Err(format!(
                            "revision {} base SHA-1 {rev_base_sha1} does not match startup image {}",
                            rev_id.short(),
                            base_admitted.digest()
                        ));
                    }
                    if rev_static_base != base_admitted.load_base() {
                        return Err(format!(
                            "revision {} static_base {rev_static_base:#x} does not match startup image load base {:#x}",
                            rev_id.short(),
                            base_admitted.load_base()
                        ));
                    }
                    let rev = base_admitted.with_patch_set(patches.clone()).map_err(|e| e.to_string())?;
                    if rev.revision_id() != rev_id {
                        return Err(format!(
                            "revision id mismatch after binding: expected {}, got {}",
                            rev_id.short(),
                            rev.revision_id().short()
                        ));
                    }
                    // Do not leave an unpatched evidence_image behind when initial_patch is bound;
                    // effective_sha1 hashes the revision's static_base so shifted coordinates cannot match.
                    evidence_image = None;
                    gdb_target.apply_revision(&rev)?;
                    active_revision = rev.revision_id();
                    active_patches = patches;
                    rev.into_admitted()
                } else {
                    eff_base_admitted
                };
                let expected = gdb_target.expected_contract()?;
                let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", None)?;
                let cmd = gdb_target.command(&adapter, endpoint, runtime_base, timeout_ms, max_events, "detach", request.allow_unverified);
                let proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
                (proc, op_timeout, base_admitted, effective_admitted)
            }
        };
        let mut process = process;
        // MCP session close must never hang or sleep waiting to flush child stderr.
        process.set_forward_stderr(false);
        let contract = process.machine().contract().clone();
        let attestation = process.machine().attestation();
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
        let id = self.next_id.checked_add(1).ok_or("session ID exhausted")?;
        let inventory = process.machine().loaded_objects();
        let retained = inventory_bytes(inventory);
        if retained > MAX_HISTORY_BYTES { return Err("initial object inventory exceeds journal retention limit".into()); }
        let mut journal = EventJournal::new_with_attestation(
            SessionId::new(id).map_err(|e| e.to_string())?,
            contract.clone(),
            inventory.to_vec(),
            attestation.clone(),
        )
        .map_err(|e| e.to_string())?;
        if !active_revision.is_base() {
            journal
                .set_initial_revision(Some(*active_revision.as_bytes()))
                .map_err(|e| e.to_string())?;
        }
        self.next_id = id;
        let initial_thread = if backend == Backend::Gdb {
            match process.machine().list_threads() {
                Ok(list) => list.into_iter().find(|t| t.current).map(|t| t.id),
                Err(e) if is_fatal_transport_error(&e) => {
                    return Err(format!("session startup thread query failed: {e}"));
                }
                Err(_) => None,
            }
        } else {
            None
        };
        let base_sha1 = base_image.digest().to_owned();
        let effective_sha1 = image.digest().to_owned();
        self.sessions.insert(
            id,
            LiveSession {
                backend,
                process: Some(process),
                op_timeout,
                terminal_reason: None,
                base_image,
                image,
                evidence_image,
                active_revision,
                active_patches,
                checkpoint_revisions: BTreeMap::new(),
                journal,
                retained,
                probes: BTreeMap::new(),
                active_thread: initial_thread,
                thread_epoch: 0,
                snapshot_threads: BTreeMap::new(),
                diverged_or_mutated_code: attestation.evidence_level == EvidenceLevel::Diverged
                    || attestation.code_generation.0 > 0,
            },
        );
        let mut resp = json!({
            "session_id": id,
            "backend": backend.as_str(),
            "state": "live",
            "arch": super::render::arch_json(contract.target),
            "sha1": contract.sha1.to_string(),
            "revision_id": active_revision.to_id_string(),
            "patched": !active_revision.is_base(),
            "base_sha1": base_sha1,
            "effective_sha1": effective_sha1,
            "evidence_level": attestation.evidence_level.as_str(),
            "code_generation": attestation.code_generation.0,
            "attestation": {
                "evidence_level": attestation.evidence_level.as_str(),
                "code_generation": attestation.code_generation.0,
                "verified_bytes": attestation.verified_bytes,
                "total_exec_bytes": attestation.total_exec_bytes,
                "detail": attestation.detail,
            },
            "objects": objects,
            "provenance": "Observed",
        });
        if let (Some((boot_frames, max_steps)), Some(obj)) = (gba_scope, resp.as_object_mut()) {
            obj.insert("gba_scope".into(), gba_scope_json(boot_frames, max_steps, &contract.sha1.to_string()));
        }
        Ok(resp)
    }

    pub(crate) fn inspect(&mut self, request: InspectRequest) -> Result<Value, String> {
        let id = request.session_id;
        if request.registers.len() > MAX_REGS_PER_OP {
            return Err(format!("at most {MAX_REGS_PER_OP} registers per inspect"));
        }
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        let proc = session.machine(id)?;
        let arch = proc.machine().contract().target;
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
        query.validate().map_err(|e| e.to_string())?;
        let first = session.drain(id, None)?;
        let snap = match session.machine(id)?.machine().snapshot(&query) {
            Ok(s) => s,
            Err(e) => {
                if is_fatal_transport_error(&e) {
                    session.poison(format!("transport error during snapshot: {e}"));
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
        session.retain(256 + snap.regs.len() * 256 + snap.mem.segments().map(|(_, m)| m.bytes.len() + 128).sum::<usize>()
            + query.mem_spans.len() * size_of::<MemSpanQuery>(), None)?;
        let epoch = snap.epoch.0;
        session.sync_thread(id, false)?;
        let snapshot_id = session.publish(|j| j.capture(query, snap))?;
        if session.backend == Backend::Gdb {
            session
                .snapshot_threads
                .insert(snapshot_id.get(), (session.active_thread.clone(), session.thread_epoch));
        }
        let attestation = session.journal.attestation();
        let mut out = json!({
            "session_id": id,
            "backend": session.backend.as_str(),
            "revision_id": session.active_revision.to_id_string(),
            "patched": !session.active_revision.is_base(),
            "location": loc_json,
            "epoch": epoch,
            "evidence_level": attestation.evidence_level.as_str(),
            "code_generation": attestation.code_generation.0,
            "registers": regs_json,
            "memory": mem_json,
            "snapshot_id": snapshot_id.get(),
            "branch": session.journal.cursor().branch.get(),
            "sequence": session.journal.cursor().sequence.get(),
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
            out["events"] = session.events_json(first).into();
        }
        Ok(out)
    }

    /// Parses `session_id` separately from the tagged `ControlAction` so
    /// `serde(deny_unknown_fields)` works cleanly without `serde(flatten)`.
    pub(crate) fn control_json(
        &mut self,
        value: Value,
        lookup: RevisionLookup<'_>,
    ) -> Result<Value, String> {
        let Value::Object(mut obj) = value else {
            return Err("expected JSON object".into());
        };
        let session_id = obj
            .remove("session_id")
            .and_then(|v| v.as_u64())
            .ok_or("runtime_session_control requires integer session_id")?;
        let action: ControlAction =
            serde_json::from_value(Value::Object(obj)).map_err(|e| e.to_string())?;
        self.control(session_id, action, lookup)
    }

    pub(crate) fn control(
        &mut self,
        id: u64,
        action: ControlAction,
        lookup: RevisionLookup<'_>,
    ) -> Result<Value, String> {
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        let arch = session.machine(id)?.machine().contract().target;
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
                            session.poison(format!("transport error installing probe: {e}"));
                        }
                        return Err(format!("session {id} install probe failed: {e}"));
                    }
                };
                session.probes.insert(pid.0, Some(Coord { context: ctx, addr: pc }));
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
                            session.poison(format!("transport error installing transfer probe: {e}"));
                        }
                        return Err(format!("session {id} install transfer probe failed: {e}"));
                    }
                };
                session.probes.insert(pid.0, Some(Coord { context: ctx, addr: pc }));
                let transfer_label = match transfer_kind {
                    TransferKind::DirectCall => "direct_call",
                    TransferKind::IndirectCall => "indirect_call",
                    TransferKind::IndirectJump => "indirect_jump",
                };
                Ok(json!({"session_id": id, "action": "install_transfer_probe", "probe_id": pid.0, "pc": format!("{pc:#x}"), "context": ctx, "transfer_kind": transfer_label}))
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
                    "r" | "read" => AccessKind::Read,
                    "w" | "write" => AccessKind::Write,
                    "rw" | "read_write" => AccessKind::ReadWrite,
                    other => return Err(format!("unknown watch access {other:?}; expected r, w, or rw")),
                };
                let projections = if kind.writes() {
                    vec![Projection::WriteDelta]
                } else {
                    Vec::new()
                };
                let spec = ProbeSpec {
                    trigger: Trigger::MemAccess {
                        span: AddrSpan::new(start, u64::from(len)).map_err(|e| e.to_string())?,
                        access: kind,
                    },
                    projections,
                    mode: ProbeMode::Break,
                };
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.poison(format!("transport error installing watch: {e}"));
                        }
                        return Err(format!("session {id} install watch failed: {e}"));
                    }
                };
                session.probes.insert(pid.0, None);
                Ok(json!({"session_id": id, "action": "install_watch", "probe_id": pid.0, "addr": format!("{start:#x}"), "len": len}))
            }
            ControlAction::RemoveProbe { probe_id } => {
                if let Err(e) = session.machine(id)?.machine().remove(ProbeId(probe_id)) {
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error removing probe: {e}"));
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
                let target = Coord { context: ctx, addr: pc };
                if let Some((&existing_id, _)) = session.probes.iter().find(|(_, coord)| **coord == Some(target)) {
                    return run_and_report(id, session, RunUntil::Trigger(ProbeId(existing_id)));
                }
                let spec = ProbeSpec {
                    trigger: Trigger::Exec(target),
                    projections: Vec::new(),
                    mode: ProbeMode::Break,
                };
                let pid = match session.machine(id)?.machine().install(spec) {
                    Ok(p) => p,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.poison(format!("transport error installing temp breakpoint: {e}"));
                        }
                        return Err(format!("session {id} install temp breakpoint failed: {e}"));
                    }
                };
                let res = run_and_report(id, session, RunUntil::Trigger(pid));
                if session.process.is_some()
                    && let Err(e) = session.machine(id)?.machine().remove(pid)
                {
                    session.terminate(format!("failed to remove temp breakpoint {}: {e}", pid.0));
                    return Err(format!("session {id} cleanup failed (terminated): {e}"));
                }
                res
            }
            ControlAction::ContinueToReturn { sentinel_lr } => {
                let boundary = match sentinel_lr {
                    Some(lr) if arch.profile().isa() == arch_common::Isa::Gba => {
                        let raw = parse_u64(&lr, "sentinel_lr")?;
                        let entry = ir_protocol::Address { context: ir_protocol::ContextId(default_context(arch)), pc: 0 };
                        let address = ir_protocol::TokenEncoding::ReturnToken.decode(arch, entry, raw).map_err(|e| e.to_string())?;
                        ReturnGoal::Address(address.into())
                    }
                    Some(_) => return Err("sentinel_lr applies only to GBA sessions; x86-64 uses the entry stack return slot".into()),
                    None => ReturnGoal::Abi,
                };
                run_and_report(id, session, RunUntil::Return(boundary))
            }
            ControlAction::ContinueToExit => run_and_report(id, session, RunUntil::Exit),
            ControlAction::Checkpoint => {
                session.drain(id, None)?;
                let ck = match session.machine(id)?.machine().checkpoint() {
                    Ok(c) => c,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.poison(format!("transport error checkpointing: {e}"));
                        }
                        return Err(format!("checkpoint failed: {e}"));
                    }
                };
                session.publish(|j| j.checkpoint(ck))?;
                session
                    .checkpoint_revisions
                    .insert(ck.0, (session.active_revision, session.active_patches.clone()));
                Ok(json!({"session_id": id, "action": "checkpoint", "checkpoint_id": ck.0,
                    "revision_id": session.active_revision.to_id_string(),
                    "branch": session.journal.cursor().branch.get(), "sequence": session.journal.cursor().sequence.get()}))
            }
            ControlAction::Restore { checkpoint_id } => {
                session.journal.binding(CheckpointId(checkpoint_id)).map_err(|e| e.to_string())?;
                session.drain(id, None)?;
                if let Err(e) = session.machine(id)?.machine().restore(CheckpointId(checkpoint_id)) {
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error restoring: {e}"));
                    }
                    return Err(format!("restore failed: {e}"));
                }
                session.retain(256, None)?;
                let cursor = session.publish(|j| j.restore(CheckpointId(checkpoint_id)))?;
                if let Some((saved_rev, saved_patches)) = session.checkpoint_revisions.get(&checkpoint_id).cloned() {
                    session.active_revision = saved_rev;
                    session.active_patches = saved_patches;
                }
                Ok(json!({"session_id": id, "action": "restore", "checkpoint_id": checkpoint_id, "restored": true,
                    "revision_id": session.active_revision.to_id_string(),
                    "code_generation": session.journal.attestation().code_generation.0,
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "branch": cursor.branch.get(), "sequence": cursor.sequence.get()}))
            }
            ControlAction::ReleaseCheckpoint { checkpoint_id } => {
                session.journal.binding(CheckpointId(checkpoint_id)).map_err(|e| e.to_string())?;
                session.drain(id, None)?;
                if let Err(e) = session.machine(id)?.machine().release_checkpoint(CheckpointId(checkpoint_id)) {
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error releasing checkpoint: {e}"));
                    }
                    return Err(format!("release failed: {e}"));
                }
                session.publish(|j| j.release(CheckpointId(checkpoint_id)))?;
                session.checkpoint_revisions.remove(&checkpoint_id);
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
                session.drain(id, None)?;
                if let Err(e) = session.machine(id)?.machine().apply(&delta) {
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error setting keys: {e}"));
                    }
                    return Err(format!("set_keys failed: {e}"));
                }
                session.retain(512, None)?;
                let cursor = session.publish(|j| j.apply(delta))?;
                Ok(json!({"session_id": id, "action": "set_keys", "mask": format!("{val:#x}"),
                    "branch": cursor.branch.get(), "sequence": cursor.sequence.get(),
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "code_generation": session.journal.attestation().code_generation.0}))
            }
            ControlAction::WriteMemory { addr, hex } => {
                let start = parse_u64(&addr, "write addr")?;
                let bytes = decode_hex(&hex)?;
                let len = bytes.len();
                let _ = AddrSpan::new(start, len as u64).map_err(|e| e.to_string())?;
                let mut delta = StateDelta::default();
                delta.mem.push((start, bytes));
                session.drain(id, None)?;
                let prev_adapter_gen = session.machine(id)?.machine().attestation().code_generation;
                let prev_journal_gen = session.journal.attestation().code_generation;
                if let Err(e) = session.machine(id)?.machine().apply(&delta) {
                    if let Some(proc) = session.process.as_mut() {
                        let att = proc.machine().attestation();
                        session.note_attestation(&att);
                        let _ = session.journal.record_attestation(&att);
                    }
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error writing memory: {e}"));
                    }
                    let att = session.journal.attestation();
                    return Err(format!(
                        "write_memory failed: {e} (evidence_level={}, code_generation={})",
                        att.evidence_level.as_str(),
                        att.code_generation.0
                    ));
                }
                let mut att = session.machine(id)?.machine().attestation();
                session.note_attestation(&att);
                let scope = if att.code_generation != prev_adapter_gen {
                    session.diverged_or_mutated_code = true;
                    let new_gen = att.code_generation.max(prev_journal_gen.next().map_err(|e| e.to_string())?);
                    att.code_generation = new_gen;
                    MutationScope::Code { new_generation: new_gen }
                } else {
                    MutationScope::DataOnly
                };
                session.retain(512 + len, None)?;
                let cursor = session.publish(|j| j.apply_scoped(delta, scope, &att))?;
                let scope_label = match scope {
                    MutationScope::DataOnly => "data_only",
                    MutationScope::Code { .. } => "code",
                };
                Ok(json!({
                    "session_id": id,
                    "action": "write_memory",
                    "addr": format!("{start:#x}"),
                    "len": len,
                    "branch": cursor.branch.get(),
                    "sequence": cursor.sequence.get(),
                    "mutation_scope": scope_label,
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "code_generation": session.journal.attestation().code_generation.0,
                }))
            }
            ControlAction::WriteRegs { registers } => {
                if registers.is_empty() {
                    return Err("write_regs requires at least one register".into());
                }
                if registers.len() > MAX_REGS_PER_OP {
                    return Err(format!("at most {MAX_REGS_PER_OP} registers per write_regs"));
                }
                let mut delta = StateDelta::default();
                for (name, val_s) in &registers {
                    let reg = parse_reg(arch, name)?;
                    let width = arch.bank().width(reg).ok_or_else(|| format!("unknown register width for {name:?}"))?;
                    if width.bits() > 64 {
                        return Err(format!("register {name:?} ({}-bit) exceeds 64-bit write_regs limit", width.bits()));
                    }
                    let val = parse_u64(val_s, "register value")?;
                    if width.bits() < 64 && (val >> width.bits()) != 0 {
                        return Err(format!("value {val_s:?} exceeds {}-bit width of register {name:?}", width.bits()));
                    }
                    delta.regs.insert(reg, Bits::from_u64(width, val));
                }
                let count = delta.regs.len();
                session.drain(id, None)?;
                let prev_adapter_gen = session.machine(id)?.machine().attestation().code_generation;
                let prev_journal_gen = session.journal.attestation().code_generation;
                if let Err(e) = session.machine(id)?.machine().apply(&delta) {
                    if let Some(proc) = session.process.as_mut() {
                        let att = proc.machine().attestation();
                        session.note_attestation(&att);
                        let _ = session.journal.record_attestation(&att);
                    }
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error writing registers: {e}"));
                    }
                    let att = session.journal.attestation();
                    return Err(format!(
                        "write_regs failed: {e} (evidence_level={}, code_generation={})",
                        att.evidence_level.as_str(),
                        att.code_generation.0
                    ));
                }
                let mut att = session.machine(id)?.machine().attestation();
                session.note_attestation(&att);
                let scope = if att.code_generation != prev_adapter_gen {
                    session.diverged_or_mutated_code = true;
                    let new_gen = att.code_generation.max(prev_journal_gen.next().map_err(|e| e.to_string())?);
                    att.code_generation = new_gen;
                    MutationScope::Code { new_generation: new_gen }
                } else {
                    MutationScope::DataOnly
                };
                session.retain(256 + count * 128, None)?;
                let cursor = session.publish(|j| j.apply_scoped(delta, scope, &att))?;
                Ok(json!({
                    "session_id": id,
                    "action": "write_regs",
                    "count": count,
                    "branch": cursor.branch.get(),
                    "sequence": cursor.sequence.get(),
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "code_generation": session.journal.attestation().code_generation.0,
                }))
            }
            ControlAction::ApplyRevision { revision_id } => {
                if session.backend != Backend::Gdb {
                    return Err("apply_revision applies only to GDB runtime sessions".into());
                }
                let (target_rev_id, target_patches, rev_base_sha1, rev_static_base) = lookup(&revision_id)?;
                if !target_rev_id.is_base() && rev_base_sha1 != session.base_image.digest() {
                    return Err(format!(
                        "revision {} base SHA-1 {rev_base_sha1} does not match session base image {}",
                        target_rev_id.short(),
                        session.base_image.digest()
                    ));
                }
                if !target_rev_id.is_base() && rev_static_base != session.base_image.load_base() {
                    return Err(format!(
                        "revision {} static_base {rev_static_base:#x} does not match session base load base {:#x}",
                        target_rev_id.short(),
                        session.base_image.load_base()
                    ));
                }
                let validated = session
                    .base_image
                    .with_patch_set(target_patches.clone())
                    .map_err(|e| e.to_string())?;
                if validated.revision_id() != target_rev_id {
                    return Err(format!(
                        "revision id mismatch after binding: expected {}, got {}",
                        target_rev_id.short(),
                        validated.revision_id().short()
                    ));
                }
                let (preflight_runs, write_runs) =
                    compute_patch_transition_runs(&session.active_patches, &target_patches)?;
                let placement = session.journal.contract().placement.clone();
                let base_load_base = session.base_image.load_base();
                let is_cart_or_boot = matches!(
                    session.base_image.bytes(),
                    ir_image::ImageBytes::Gba { .. } | ir_image::ImageBytes::N64(_)
                );
                let to_runtime = |static_addr: u64| -> Result<u64, String> {
                    let gdb_static = if is_cart_or_boot {
                        static_addr
                    } else {
                        static_addr
                            .checked_sub(base_load_base)
                            .and_then(|rva| rva.checked_add(placement.static_base))
                            .ok_or_else(|| format!("patch address {static_addr:#x} outside session static base {base_load_base:#x}"))?
                    };
                    placement
                        .static_to_runtime(gdb_static)
                        .ok_or_else(|| format!("patch address {static_addr:#x} lies outside session placement"))
                };
                let mut rt_preflight = Vec::with_capacity(preflight_runs.len());
                for (static_addr, expected_cur, _) in preflight_runs {
                    let rt_addr = to_runtime(static_addr)?;
                    let span = AddrSpan::new(rt_addr, expected_cur.len() as u64).map_err(|e| e.to_string())?;
                    rt_preflight.push((rt_addr, static_addr, expected_cur, span));
                }
                let mut rt_writes = Vec::with_capacity(write_runs.len());
                let mut total_changed = 0usize;
                for (static_addr, _, next_bytes) in write_runs {
                    let rt_addr = to_runtime(static_addr)?;
                    let _ = AddrSpan::new(rt_addr, next_bytes.len() as u64).map_err(|e| e.to_string())?;
                    total_changed += next_bytes.len();
                    rt_writes.push((rt_addr, next_bytes));
                }
                session.drain(id, None)?;
                // Verify the full union of active and target patch ranges in bounded
                // batches BEFORE mutating any remote memory (including no-op requests).
                for chunk in rt_preflight.chunks(MAX_PREFLIGHT_SPANS_PER_BATCH) {
                    let query = StateQuery {
                        regs: Vec::new(),
                        mem_spans: chunk.iter().map(|(_, _, _, span)| MemSpanQuery::Absolute(*span)).collect(),
                    };
                    let snap = match session.machine(id)?.machine().snapshot(&query) {
                        Ok(s) => s,
                        Err(e) => {
                            if is_fatal_transport_error(&e) {
                                session.poison(format!("transport error during apply_revision preflight: {e}"));
                            }
                            return Err(format!("apply_revision preflight read failed: {e}"));
                        }
                    };
                    for &(rt_addr, static_addr, ref expected_cur, _) in chunk {
                        for (off, &exp_byte) in expected_cur.iter().enumerate() {
                            let target_addr = rt_addr.wrapping_add(off as u64);
                            let got = snap
                                .mem
                                .segments()
                                .find_map(|(start, seg)| {
                                    let idx = usize::try_from(target_addr.checked_sub(start)?).ok()?;
                                    seg.bytes.get(idx).copied()
                                })
                                .ok_or_else(|| format!("apply_revision preflight missing byte at {rt_addr:#x}+{off:#x}"))?;
                            if got != exp_byte {
                                let prev_att = session.journal.attestation();
                                let diverged = AttestationReport {
                                    evidence_level: EvidenceLevel::Diverged,
                                    code_generation: prev_att.code_generation,
                                    verified_bytes: 0,
                                    total_exec_bytes: prev_att.total_exec_bytes,
                                    detail: Some(truncate_attestation_detail(format!(
                                        "apply_revision preflight mismatch at {static_addr:#x}+{off:#x}"
                                    ))),
                                };
                                let _ = session.journal.record_attestation(&diverged);
                                session.diverged_or_mutated_code = true;
                                let att = session.journal.attestation();
                                return Err(format!(
                                    "apply_revision preflight original byte mismatch at {static_addr:#x}+{off:#x} (runtime {target_addr:#x}): expected {exp_byte:#04x}, remote {got:#04x} (evidence_level={}, code_generation={})",
                                    att.evidence_level.as_str(),
                                    att.code_generation.0
                                ));
                            }
                        }
                    }
                }
                if rt_writes.is_empty() {
                    let att = session.journal.attestation();
                    return Ok(json!({
                        "session_id": id,
                        "action": "apply_revision",
                        "revision_id": session.active_revision.to_id_string(),
                        "requested_revision_id": target_rev_id.to_id_string(),
                        "previous_revision_id": session.active_revision.to_id_string(),
                        "changed_bytes": 0,
                        "no_op": true,
                        "patched": !session.active_revision.is_base(),
                        "evidence_level": att.evidence_level.as_str(),
                        "code_generation": att.code_generation.0,
                    }));
                }
                let run_count = rt_writes.len();
                let prev_gen = session.journal.attestation().code_generation;
                let _ = prev_gen.next().map_err(|e| e.to_string())?;
                session.retain(512 + total_changed + run_count.saturating_mul(64), None)?;
                let mut applied_delta = StateDelta::default();
                let mut max_seen_gen = prev_gen;
                let mut write_err = None;
                for chunk in rt_writes.chunks(MAX_WRITE_RUNS_PER_BATCH) {
                    let mut chunk_delta = StateDelta::default();
                    for (rt_addr, next_bytes) in chunk {
                        chunk_delta.mem.push((*rt_addr, next_bytes.clone()));
                    }
                    session.diverged_or_mutated_code = true;
                    match session.machine(id)?.machine().apply(&chunk_delta) {
                        Ok(()) => {
                            let chunk_att = session.machine(id)?.machine().attestation();
                            if chunk_att.code_generation > max_seen_gen {
                                max_seen_gen = chunk_att.code_generation;
                            }
                            applied_delta.mem.extend(chunk_delta.mem);
                        }
                        Err(e) => {
                            write_err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = write_err {
                    if let Some(proc) = session.process.as_mut() {
                        let mut att = proc.machine().attestation();
                        if !applied_delta.mem.is_empty() {
                            let partial_gen = max_seen_gen
                                .max(att.code_generation);
                            let partial_gen = if partial_gen > prev_gen {
                                partial_gen
                            } else {
                                prev_gen.next().unwrap_or(prev_gen)
                            };
                            att = AttestationReport {
                                evidence_level: EvidenceLevel::Diverged,
                                code_generation: partial_gen,
                                verified_bytes: 0,
                                total_exec_bytes: att.total_exec_bytes,
                                detail: Some(truncate_attestation_detail(format!(
                                    "partial apply_revision failure after {} run(s): {e}",
                                    applied_delta.mem.len()
                                ))),
                            };
                            let _ = session.journal.apply_scoped(
                                applied_delta,
                                MutationScope::Code { new_generation: partial_gen },
                                &att,
                            );
                        } else {
                            let _ = session.journal.record_attestation(&att);
                        }
                    }
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error applying revision: {e}"));
                    }
                    let att = session.journal.attestation();
                    return Err(format!(
                        "apply_revision failed: {e} (evidence_level={}, code_generation={})",
                        att.evidence_level.as_str(),
                        att.code_generation.0
                    ));
                }
                let delta = applied_delta;
                let mut att = session.machine(id)?.machine().attestation();
                let new_gen = if max_seen_gen > prev_gen {
                    max_seen_gen
                } else if att.code_generation > prev_gen {
                    att.code_generation
                } else {
                    prev_gen.next().map_err(|e| e.to_string())?
                };
                att.code_generation = new_gen;
                if att.evidence_level != EvidenceLevel::Diverged {
                    att = AttestationReport {
                        evidence_level: EvidenceLevel::Diverged,
                        code_generation: new_gen,
                        verified_bytes: 0,
                        total_exec_bytes: att.total_exec_bytes,
                        detail: Some(truncate_attestation_detail(format!(
                            "live patch revision {} applied over session image",
                            target_rev_id.short()
                        ))),
                    };
                }
                let next_rev_bytes = (!target_rev_id.is_base()).then_some(*target_rev_id.as_bytes());
                let prev_rev_id = session.active_revision;
                let cursor = match session.journal.apply_revision_scoped(delta, new_gen, next_rev_bytes, &att) {
                    Ok(c) => c,
                    Err(e) => {
                        let _ = session.journal.record_attestation(&att);
                        session.poison(format!("invalid acknowledged transition: {e}"));
                        return Err(e.to_string());
                    }
                };
                session.active_revision = target_rev_id;
                session.active_patches = target_patches;
                Ok(json!({
                    "session_id": id,
                    "action": "apply_revision",
                    "revision_id": target_rev_id.to_id_string(),
                    "previous_revision_id": prev_rev_id.to_id_string(),
                    "changed_bytes": total_changed,
                    "runs": run_count,
                    "patched": !target_rev_id.is_base(),
                    "branch": cursor.branch.get(),
                    "sequence": cursor.sequence.get(),
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "code_generation": session.journal.attestation().code_generation.0,
                }))
            }
            ControlAction::ListThreads => {
                let threads = match session.machine(id)?.machine().list_threads() {
                    Ok(list) => list,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.poison(format!("transport error listing threads: {e}"));
                        }
                        return Err(format!("list_threads failed: {e}"));
                    }
                };
                let items: Vec<Value> = threads
                    .into_iter()
                    .map(|t| {
                        json!({
                            "id": t.id,
                            "current": t.current,
                            "location": t.location.map(target_addr_json),
                        })
                    })
                    .collect();
                let att = session.journal.attestation();
                Ok(json!({
                    "session_id": id,
                    "action": "list_threads",
                    "threads": items,
                    "evidence_level": att.evidence_level.as_str(),
                    "code_generation": att.code_generation.0,
                }))
            }
            ControlAction::SelectThread { thread_id } => {
                validate_thread_id(&thread_id).map_err(|e| e.to_string())?;
                session.drain(id, None)?;
                if let Err(e) = session.machine(id)?.machine().select_thread(&thread_id) {
                    if is_fatal_transport_error(&e) {
                        session.poison(format!("transport error selecting thread: {e}"));
                    }
                    return Err(format!("select_thread failed: {e}"));
                }
                let att = session.machine(id)?.machine().attestation();
                if session.backend == Backend::Gdb && session.active_thread.as_deref() != Some(thread_id.as_str()) {
                    session.thread_epoch = session.thread_epoch.saturating_add(1);
                    session.active_thread = Some(thread_id.clone());
                }
                session.publish(|j| j.record_attestation(&att))?;
                Ok(json!({
                    "session_id": id,
                    "action": "select_thread",
                    "thread_id": thread_id,
                    "branch": session.journal.cursor().branch.get(),
                    "sequence": session.journal.cursor().sequence.get(),
                    "evidence_level": session.journal.attestation().evidence_level.as_str(),
                    "code_generation": session.journal.attestation().code_generation.0,
                }))
            }
            ControlAction::Interrupt => {
                session.drain(id, None)?;
                let report = match session.machine(id)?.machine().interrupt() {
                    Ok(r) => r,
                    Err(e) => {
                        if is_fatal_transport_error(&e) {
                            session.poison(format!("transport error interrupting session: {e}"));
                        }
                        return Err(format!("interrupt failed: {e}"));
                    }
                };
                let att = session.machine(id)?.machine().attestation();
                session.sync_thread(id, false)?;
                session.publish(|j| j.record_attestation(&att))?;
                let merged = session.journal.attestation();
                let loc = target_addr_json(report.location);
                let reason_label = super::render::stop_reason_label(report.reason);
                Ok(json!({
                    "session_id": id,
                    "action": "interrupt",
                    "stop_reason": reason_label,
                    "stop_detail": super::render::stop(arch, report.reason),
                    "location": loc,
                    "epoch": report.epoch.0,
                    "evidence_level": merged.evidence_level.as_str(),
                    "code_generation": merged.code_generation.0,
                    "branch": session.journal.cursor().branch.get(),
                    "sequence": session.journal.cursor().sequence.get(),
                }))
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

    pub(crate) fn extract_observations(&mut self, req: ExtractRequest) -> Result<Value, String> {
        let id = req.session_id;
        let session = self.sessions.get_mut(&id).ok_or_else(|| format!("unknown runtime session {id}"))?;
        let seed = match (req.snapshot_id, req.entry) {
            (Some(snapshot), Some(entry)) => Some((SnapshotId::new(snapshot).map_err(|e| e.to_string())?, entry.into())),
            (None, None) => None,
            _ => return Err("entry seed requires both snapshot_id and entry".into()),
        };
        let request = SelectionRequest {
            branch: req.branch.map(BranchId::new).transpose().map_err(|e| e.to_string())?,
            after: req.after.map(Sequence::new).transpose().map_err(|e| e.to_string())?,
            through: req.through.map(Sequence::new).transpose().map_err(|e| e.to_string())?,
            seed,
        };
        if session.process.is_some() { session.drain(id, None)?; }
        if session.backend == Backend::Gdb
            && let Some((snap_id, _)) = &seed
        {
            match session.snapshot_threads.get(&snap_id.get()) {
                Some((Some(_), snap_epoch))
                    if session.active_thread.is_some() && *snap_epoch == session.thread_epoch => {}
                _ => {
                    return Err(
                        "cannot seed GDB observations with a snapshot across a thread switch or unknown thread continuity"
                            .into(),
                    );
                }
            }
        }
        if session.journal.revision() != session.journal.initial_revision() {
            return Err("cannot extract base-image observations after apply_revision changed session revision".into());
        }
        if !session.active_revision.is_base()
            && session
                .image
                .mapping()
                .coordinates()
                .rva_to_static(arch_common::Rva(0))
                .is_none_or(|a| a.get() != session.journal.contract().placement.static_base)
        {
            return Err(format!(
                "cannot extract observations from initially patched session whose adapter static_base ({:#x}) differs from admitted image base",
                session.journal.contract().placement.static_base,
            ));
        }
        let selection = select(&session.journal, request).map_err(|e| e.to_string())?;
        let attr_image = session.evidence_image.as_ref().unwrap_or(&session.image);
        let proposal = propose_attributed(selection, attr_image).map_err(|e| e.to_string())?;
        // Emit the pure frozen custom-ir-proof-propose-v2 envelope without extra top-level keys.
        crate::proof::render_proposal(&proposal, req.label)
    }
}

fn run_and_report(id: u64, session: &mut LiveSession, until: RunUntil) -> Result<Value, String> {
    session.drain(id, None)?;
    let report = match session.machine(id)?.machine().run(until) {
        Ok(r) => r,
        Err(e) => {
            if is_fatal_transport_error(&e) {
                session.poison(format!("transport error during run: {e}"));
            }
            return Err(format!("session {id} run failed: {e}"));
        }
    };
    let first = session.drain(id, Some((until, report)))?;
    let events = session.events_json(first);
    let loc = target_addr_json(report.location);
    let terminal = matches!(report.reason, StopReason::Exited(_) | StopReason::Fault(_));
    if !terminal {
        session.sync_thread(id, true)?;
    }
    let arch = session.journal.contract().target;
    let reason_label = super::render::stop_reason_label(report.reason);
    if terminal {
        session.terminate(reason_label.clone());
    }
    let att = session.journal.attestation();
    Ok(json!({
        "session_id": id,
        "stop_reason": reason_label,
        "stop_detail": super::render::stop(arch, report.reason),
        "location": loc,
        "epoch": report.epoch.0,
        "steps": report.steps,
        "terminated": terminal,
        "evidence_level": att.evidence_level.as_str(),
        "code_generation": att.code_generation.0,
        "events_drained": events.len(),
        "events": events,
        "branch": session.journal.cursor().branch.get(),
        "sequence": session.journal.cursor().sequence.get(),
        "provenance": "Observed",
    }))
}

fn default_context(arch: MachineTarget) -> u32 {
    u32::from(arch.profile().isa() == arch_common::Isa::Gba)
}

fn parse_reg(arch: MachineTarget, name: &str) -> Result<RegId, String> {
    if let Some(num) = name.strip_prefix("reg").or_else(|| name.strip_prefix('r'))
        && let Ok(id) = num.parse::<u16>()
        && !(arch.profile().isa() == arch_common::Isa::X86_64 && matches!(name, "r8" | "r9" | "r10" | "r11" | "r12" | "r13" | "r14" | "r15"))
    {
        let reg = RegId(id);
        if arch.bank().width(reg).is_some() {
            return Ok(reg);
        }
        return Err(format!("register ID {id} is not valid for {}", arch.profile().isa()));
    }
    if arch.profile().isa() == arch_common::Isa::X86_64 && name == "rflags" {
        return Ok(arch_common::registers::x86::RFLAGS);
    }
    if arch.profile().isa() == arch_common::Isa::Gba && name.eq_ignore_ascii_case("cpsr") {
        return Err("GBA does not expose a packed 'cpsr' register; use the individual flag registers: n, z, c, v, t".into());
    }
    arch.bank().physical().map(|(r, _)| r).find(|&r| arch.bank().name(r) == Some(name))
        .ok_or_else(|| format!("unknown {} register {name:?}", arch.profile().isa()))
}

fn compute_patch_transition_runs(
    current: &PatchSet,
    target: &PatchSet,
) -> Result<(Vec<PatchTransitionRun>, Vec<PatchTransitionRun>), String> {
    // Map static_addr -> (base_byte, Option<cur_byte>, Option<next_byte>).
    let mut map: BTreeMap<u64, (u8, Option<u8>, Option<u8>)> = BTreeMap::new();
    for edit in current.edits() {
        for (i, (&orig, &repl)) in edit.original().iter().zip(edit.replacement()).enumerate() {
            let addr = edit.addr() + i as u64;
            map.insert(addr, (orig, Some(repl), None));
        }
    }
    for edit in target.edits() {
        for (i, (&orig, &repl)) in edit.original().iter().zip(edit.replacement()).enumerate() {
            let addr = edit.addr() + i as u64;
            let entry = map.entry(addr).or_insert((orig, None, None));
            if entry.0 != orig {
                return Err(format!("inconsistent base byte at {addr:#x} between active and target revision"));
            }
            entry.2 = Some(repl);
        }
    }
    let mut preflight_runs: Vec<PatchTransitionRun> = Vec::new();
    let mut write_runs: Vec<PatchTransitionRun> = Vec::new();
    for (addr, (base, cur_opt, next_opt)) in map {
        let cur = cur_opt.unwrap_or(base);
        let next = next_opt.unwrap_or(base);
        if let Some((start, exp, repl)) = preflight_runs.last_mut()
            && *start + exp.len() as u64 == addr
        {
            exp.push(cur);
            repl.push(next);
        } else {
            preflight_runs.push((addr, vec![cur], vec![next]));
        }
        if cur != next {
            if let Some((start, exp, repl)) = write_runs.last_mut()
                && *start + exp.len() as u64 == addr
            {
                exp.push(cur);
                repl.push(next);
            } else {
                write_runs.push((addr, vec![cur], vec![next]));
            }
        }
    }
    Ok((preflight_runs, write_runs))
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
    WriteMemory { addr: String, hex: String },
    WriteRegs { registers: BTreeMap<String, String> },
    ApplyRevision { revision_id: String },
    ListThreads,
    SelectThread { thread_id: String },
    Interrupt,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn control_json_accepts_all_tagged_actions_and_rejects_unknown_fields() {
        let mut mgr = SessionManager::new();
        let no_rev = |_: &str| Err("unknown revision".into());
        // Should reach session lookup (not serde failure!) for valid action JSON.
        let err = mgr
            .control_json(json!({"session_id": 42, "action": "step", "steps": 5}), &no_rev)
            .expect_err("unknown session");
        assert!(err.contains("unknown runtime session 42"), "{err}");

        let err_tp = mgr
            .control_json(json!({"session_id": 42, "action": "install_transfer_probe", "addr": "0x401695", "kind": "indirect_call"}), &no_rev)
            .expect_err("unknown session");
        assert!(err_tp.contains("unknown runtime session 42"), "{err_tp}");

        for payload in [
            json!({"session_id": 42, "action": "write_memory", "addr": "0x2000", "hex": "deadbeef"}),
            json!({"session_id": 42, "action": "write_regs", "registers": {"rax": "0x1"}}),
            json!({"session_id": 42, "action": "apply_revision", "revision_id": "base"}),
            json!({"session_id": 42, "action": "list_threads"}),
            json!({"session_id": 42, "action": "select_thread", "thread_id": "1"}),
            json!({"session_id": 42, "action": "interrupt"}),
        ] {
            let err_act = mgr.control_json(payload, &no_rev).expect_err("unknown session");
            assert!(err_act.contains("unknown runtime session 42"), "{err_act}");
        }

        // Unknown field must still be rejected by deny_unknown_fields.
        let bad = mgr
            .control_json(json!({"session_id": 42, "action": "step", "bogus": true}), &no_rev)
            .expect_err("unknown field");
        assert!(bad.contains("unknown field"), "{bad}");
        let bad_wm = mgr
            .control_json(json!({"session_id": 42, "action": "write_memory", "addr": "0x1", "hex": "00", "extra": 1}), &no_rev)
            .expect_err("unknown field");
        assert!(bad_wm.contains("unknown field"), "{bad_wm}");
    }

    #[test]
    fn unknown_and_closed_sessions_fail_cleanly() {
        let mut mgr = SessionManager::new();
        assert!(mgr.inspect(InspectRequest {
            session_id: 99,
            registers: vec![],
            memory: vec![],
            include_objects: false,
            include_events: false,
        }).is_err());
        assert!(mgr.close(99).is_err());
        assert!(mgr.extract_observations(serde_json::from_value(json!({"session_id":99})).expect("extract")).is_err());
    }

    #[test]
    fn start_without_live_capability_is_refused() {
        let mut mgr = SessionManager::new();
        let err = mgr.start(None, None, None, StartRequest::default(), None).expect_err("missing capability");
        assert!(err.contains("--allow-live-runtime"), "{err}");
    }

    #[test]
    fn parse_reg_validates_isa_register_ids() {
        assert_eq!(parse_reg(MachineTarget::X86_SYSV, "rdi").expect("rdi"), RegId(7));
        assert_eq!(parse_reg(MachineTarget::X86_SYSV, "r8").expect("r8"), RegId(8));
        assert_eq!(parse_reg(MachineTarget::X86_SYSV, "rflags").expect("rflags"), arch_common::registers::x86::RFLAGS);
        assert_eq!(parse_reg(MachineTarget::GBA, "r0").expect("r0"), RegId(0));
        assert_eq!(parse_reg(MachineTarget::GBA, "lr").expect("lr"), arch_common::registers::gba::LR);
        let cpsr_err = parse_reg(MachineTarget::GBA, "cpsr").expect_err("gba cpsr hint");
        assert!(cpsr_err.contains("n, z, c, v, t"), "{cpsr_err}");
        let cpsr_upper = parse_reg(MachineTarget::GBA, "CPSR").expect_err("gba CPSR hint");
        assert!(cpsr_upper.contains("n, z, c, v, t"), "{cpsr_upper}");
        assert!(parse_reg(MachineTarget::X86_SYSV, "reg999").is_err());
        assert!(parse_reg(MachineTarget::GBA, "reg999").is_err());
        assert!(parse_reg(MachineTarget::X86_SYSV, "no_such_reg").is_err());
    }
}
