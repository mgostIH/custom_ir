//! Persistent interactive runtime sessions for MCP delegating all transport,
//! journaling, mutation, and evidence orchestration to `ir-sdk::live::Session`.

use std::collections::BTreeMap;

use arch_common::MachineTarget;
use ir_core::ast::RegId;
use ir_image::{AdmissionPolicy, PatchSet, RevisionId};
use ir_protocol::{
    AccessKind, AddrSpan, Coord, MemSpanQuery, ProbeMode, ProbeSpec, Projection, ReturnGoal,
    RunUntil, StateQuery, TargetAddr, TransferKind, Trigger,
};
use ir_runtime::journal::{BranchId, Sequence, SnapshotId};
use ir_sdk::{
    live::{
        EvidenceError, GbaSaveRamInput, GbaStateInput, Gdb, GdbAttachConfig, GdbClosePolicy,
        GdbTargetSpec, KeysSource, Linux, LinuxLaunchConfig, Mgba, MgbaLaunchConfig,
        MutationOutcome, MutationScopeKind, RevisionRecord, RtcEpoch, SelectionRequest, Session,
        SessionEvent, StopOutcome,
        gdb::bounded_gdb_timeout,
        linux::DEFAULT_LINUX_SESSION_TIMEOUT_MS,
        mgba::{DEFAULT_GBA_TIMEOUT_MS, MAX_GBA_BOOT_FRAMES, MAX_GBA_TIMEOUT_MS},
        session::{
            MAX_MEM_READ_BYTES, MAX_PROBES, MAX_REGS_PER_OP, MAX_SESSIONS, MAX_STEPS,
            MAX_TIMEOUT_MS, decode_hex, hex_bytes, parse_reg_name, parse_write_regs,
        },
    },
    program::Program,
    target::{Elf64, Gba, N64, Pe64},
};
use serde::Deserialize;
use serde_json::{Value, json};

use super::bounded;
use crate::runtime::LiveImage;

pub(crate) use super::{CloseRequest, ExtractRequest, InspectRequest, StartRequest};

pub(crate) type RevisionEntry = (RevisionId, PatchSet, String, u64);
pub(crate) type RevisionLookup<'a> = &'a dyn Fn(&str) -> Result<RevisionEntry, String>;

const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;

fn parse_u64_arg(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) = if let Some(h) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        (16, h)
    } else {
        (10, text)
    };
    u64::from_str_radix(digits, radix).map_err(|e| format!("invalid {what} {text:?}: {e}"))
}

fn decode_hex_arg(text: &str) -> Result<Vec<u8>, String> {
    decode_hex(text).map_err(|e| e.to_string())
}

fn hex_bytes_arg(bytes: &[u8]) -> String {
    hex_bytes(bytes)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Backend {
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

enum TypedSession {
    LinuxElf(Session<Elf64, Linux>),
    MgbaGba(Session<Gba, Mgba>),
    GdbElf(Session<Elf64, Gdb>),
    GdbPe(Session<Pe64, Gdb>),
    GdbGba(Session<Gba, Gdb>),
    GdbN64(Session<N64, Gdb>),
}

macro_rules! with_session {
    ($self:expr, $s:ident => $body:expr) => {
        match $self {
            TypedSession::LinuxElf($s) => $body,
            TypedSession::MgbaGba($s) => $body,
            TypedSession::GdbElf($s) => $body,
            TypedSession::GdbPe($s) => $body,
            TypedSession::GdbGba($s) => $body,
            TypedSession::GdbN64($s) => $body,
        }
    };
}

impl TypedSession {
    fn backend(&self) -> Backend {
        match self {
            Self::LinuxElf(_) => Backend::Linux,
            Self::MgbaGba(_) => Backend::Gba,
            Self::GdbElf(_) | Self::GdbPe(_) | Self::GdbGba(_) | Self::GdbN64(_) => Backend::Gdb,
        }
    }

    fn is_patched_or_diverged(&mut self) -> bool {
        with_session!(self, s => s.is_patched_or_diverged())
    }

    fn arch(&self) -> MachineTarget {
        with_session!(self, s => s.contract().target)
    }

    fn close(self) -> ir_sdk::live::CloseOutcome {
        with_session!(self, s => s.close())
    }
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

fn events_json(arch: MachineTarget, events: &[SessionEvent]) -> Vec<Value> {
    events
        .iter()
        .map(|ev| {
            json!({
                "branch": ev.branch.get(),
                "sequence": ev.sequence.get(),
                "epoch": ev.epoch.0,
                "probe_id": ev.probe_id.0,
                "payload": super::render::payload(arch, &ev.payload),
            })
        })
        .collect()
}

fn revision_record_json(rec: &RevisionRecord) -> Value {
    let mut obj = json!({
        "requested_revision_id": rec.requested_revision_id.to_id_string(),
        "previous_revision_id": rec.previous_revision_id.to_id_string(),
        "from_observed": rec.from_observed,
        "status": rec.status.as_str(),
    });
    if let Some(changed) = rec.changed_bytes {
        obj["changed_bytes"] = json!(changed);
    }
    if let Some(runs) = rec.runs {
        obj["runs"] = json!(runs);
    }
    if let Some(applied_runs) = rec.applied_runs {
        obj["applied_runs"] = json!(applied_runs);
    }
    if let Some((addr, off)) = rec.mismatch_location {
        obj["addr"] = json!(format!("{addr:#x}+{off:#x}"));
    }
    if let Some(err) = &rec.error {
        obj["error"] = json!(err);
    }
    obj
}

fn format_stop_outcome(id: u64, arch: MachineTarget, outcome: &StopOutcome) -> Value {
    let loc = target_addr_json(outcome.location);
    let reason_label = super::render::stop_reason_label(outcome.reason);
    json!({
        "session_id": id,
        "stop_reason": reason_label,
        "stop_detail": super::render::stop(arch, outcome.reason),
        "location": loc,
        "epoch": outcome.epoch.0,
        "steps": outcome.steps,
        "events_truncated": outcome.events_truncated,
        "terminated": outcome.terminated,
        "evidence_level": outcome.evidence_level.as_str(),
        "code_generation": outcome.code_generation.0,
        "events_drained": outcome.events.len(),
        "events": events_json(arch, &outcome.events),
        "branch": outcome.branch.get(),
        "sequence": outcome.sequence.get(),
        "provenance": "Observed",
    })
}

fn format_mutation_outcome(
    id: u64,
    active_revision: RevisionId,
    outcome: MutationOutcome,
) -> Result<Value, String> {
    match outcome {
        MutationOutcome::NoOp {
            revision_id,
            previous_revision_id,
            from_observed,
            evidence_level,
            code_generation,
        } => Ok(json!({
            "session_id": id,
            "action": "apply_revision",
            "revision_id": revision_id.to_id_string(),
            "requested_revision_id": revision_id.to_id_string(),
            "previous_revision_id": previous_revision_id.to_id_string(),
            "from_observed": from_observed,
            "changed_bytes": 0,
            "no_op": true,
            "patched": !revision_id.is_base(),
            "evidence_level": evidence_level.as_str(),
            "code_generation": code_generation.0,
        })),
        MutationOutcome::MetadataOnly {
            revision_id,
            previous_revision_id,
            from_observed,
            evidence_level,
            code_generation,
        } => Ok(json!({
            "session_id": id,
            "action": "apply_revision",
            "revision_id": revision_id.to_id_string(),
            "requested_revision_id": revision_id.to_id_string(),
            "previous_revision_id": previous_revision_id.to_id_string(),
            "from_observed": from_observed,
            "changed_bytes": 0,
            "no_op": false,
            "patched": !revision_id.is_base(),
            "evidence_level": evidence_level.as_str(),
            "code_generation": code_generation.0,
        })),
        MutationOutcome::Applied {
            revision_id,
            previous_revision_id,
            from_observed,
            changed_bytes,
            runs,
            branch,
            sequence,
            evidence_level,
            code_generation,
        } => Ok(json!({
            "session_id": id,
            "action": "apply_revision",
            "revision_id": revision_id.to_id_string(),
            "previous_revision_id": previous_revision_id.to_id_string(),
            "from_observed": from_observed,
            "changed_bytes": changed_bytes,
            "runs": runs,
            "managed_revision_active": !active_revision.is_base(),
            "patched": !active_revision.is_base(),
            "branch": branch.get(),
            "sequence": sequence.get(),
            "evidence_level": evidence_level.as_str(),
            "code_generation": code_generation.0,
        })),
        MutationOutcome::PreflightMismatch {
            static_addr,
            offset,
            runtime_addr,
            expected,
            remote,
            evidence_level,
            code_generation,
            ..
        } => Err(format!(
            "session {id} apply_revision preflight original byte mismatch at {static_addr:#x}+{offset:#x} (runtime {runtime_addr:#x}): expected {expected:#04x}, remote {remote:#04x} (evidence_level={}, code_generation={}); no patch bytes were written. Check diff_live before retrying",
            evidence_level.as_str(),
            code_generation.0
        )),
        MutationOutcome::Partial {
            applied_runs,
            error,
            evidence_level,
            code_generation,
            ..
        } => Err(format!(
            "session {id} apply_revision failed after {applied_runs} confirmed write ranges: {error} (evidence_level={}, code_generation={}); the failed batch may also have changed bytes. Verify the target before resuming",
            evidence_level.as_str(),
            code_generation.0
        )),
        MutationOutcome::Uncertain {
            error,
            evidence_level,
            code_generation,
            ..
        } => Err(format!(
            "session {id} apply_revision failed after 0 confirmed write ranges: {error} (evidence_level={}, code_generation={}); the failed batch may also have changed bytes. Verify the target before resuming",
            evidence_level.as_str(),
            code_generation.0
        )),
    }
}

fn default_context(arch: MachineTarget) -> u32 {
    ir_sdk::live::default_context(arch)
}

fn parse_reg(arch: MachineTarget, name: &str) -> Result<RegId, String> {
    parse_reg_name(arch, name).map_err(|e| e.to_string())
}

fn gba_scope_json(scope: &ir_sdk::live::MgbaReplayScope) -> Value {
    let proof_scope = crate::proof::GbaScope {
        boot_frames: scope.boot_frames,
        rtc_epoch: scope.rtc_epoch,
        max_steps: scope.max_steps,
        skip_bios: scope.skip_bios,
        interrupts_suppressed: scope.interrupts_suppressed,
        swi_suppressed_on_return: scope.swi_suppressed_on_return,
        savestate_bound: scope.savestate_bound,
        rom_sha1: scope.rom_sha1.clone(),
    };
    serde_json::to_value(proof_scope).expect("GbaScope serializes cleanly")
}

/// Owns all active interactive runtime sessions for an MCP server lifetime.
/// Dropping `SessionManager` immediately closes and reaps every child process.
#[derive(Default)]
pub(crate) struct SessionManager {
    next_id: u64,
    sessions: BTreeMap<u64, TypedSession>,
}

impl SessionManager {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn is_patched_or_diverged(&mut self, id: u64) -> bool {
        self.sessions
            .get_mut(&id)
            .is_some_and(TypedSession::is_patched_or_diverged)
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
            return Err(format!(
                "maximum active runtime sessions ({MAX_SESSIONS}) reached; close one first"
            ));
        }
        let backend = match request.backend.as_deref() {
            Some("linux") => Backend::Linux,
            Some("gba") => Backend::Gba,
            Some("gdb") => Backend::Gdb,
            None if request.gdb_endpoint.is_some() || request.runtime_base.is_some() => Backend::Gdb,
            None if linux.is_some() => Backend::Linux,
            None if gba_rom.is_some() => Backend::Gba,
            None if gdb_extra.is_some() => Backend::Gdb,
            None => {
                return Err(
                    "runtime_session_start requires --elf, --pe, --n64, or --rom/--real with --allow-live-runtime at startup".into(),
                );
            }
            Some(other) => {
                return Err(format!(
                    "unknown runtime session backend {other:?}; expected linux, gba, or gdb"
                ));
            }
        };
        if backend != Backend::Gba
            && (request.state_path.is_some()
                || request.save_path.is_some()
                || request.keys.is_some()
                || request.keys_file.is_some()
                || request.rtc_epoch.is_some())
        {
            return Err("state_path/save_path/keys/keys_file/rtc_epoch apply only to GBA runtime sessions".into());
        }
        let rtc_epoch = request
            .rtc_epoch
            .map(|e| super::validate_rtc_epoch(e, "rtc_epoch"))
            .transpose()?
            .map(RtcEpoch::new)
            .transpose()
            .map_err(|e| e.to_string())?;
        let id = self.next_id.checked_add(1).ok_or("session ID exhausted")?;
        let session = match backend {
            Backend::Linux => {
                if request.revision_id.is_some() || initial_patch.is_some() {
                    return Err("revision_id applies only to the gdb backend".into());
                }
                if request.gdb_endpoint.is_some() || request.runtime_base.is_some() {
                    return Err("gdb_endpoint/runtime_base apply only to the gdb backend".into());
                }
                if request.max_steps.is_some() {
                    return Err(
                        "max_steps does not apply to Linux runtime sessions; use the step action with steps, or set timeout_ms to bound each operation".into(),
                    );
                }
                if request.boot_frames.is_some() {
                    return Err("boot_frames applies only to GBA runtime sessions".into());
                }
                if request.allow_unverified {
                    return Err("allow_unverified applies only to the gdb backend".into());
                }
                let image = linux.ok_or("Linux session requires --elf and --allow-live-runtime at startup")?;
                let max_events = bounded(
                    request.max_events.map(|n| n as u64),
                    1024,
                    ir_sdk::live::MAX_EVENTS as u64,
                    "max_events",
                )? as usize;
                let timeout_ms = bounded(
                    request.timeout_ms,
                    DEFAULT_LINUX_SESSION_TIMEOUT_MS,
                    MAX_TIMEOUT_MS,
                    "timeout_ms",
                )?;
                let program = Program::<Elf64>::from_elf_bytes(image.target.as_analysis().bytes().to_vec())
                    .map_err(|e| e.to_string())?;
                let cfg = LinuxLaunchConfig {
                    args: request.args,
                    max_events,
                    timeout_ms,
                    adapter: None,
                    forward_stderr: false,
                };
                TypedSession::LinuxElf(
                    Session::<Elf64, Linux>::launch_linux_with_id(id, &program, image.path, &cfg)
                        .map_err(|e| e.to_string())?,
                )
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
                if !std::fs::metadata(gba.path)
                    .map_err(|e| format!("{}: {e}", gba.path.display()))?
                    .is_file()
                {
                    return Err("--rom requires a regular file".into());
                }
                let rom_bytes = ir_core::io::read_file(gba.path, GBA_MAX_ROM_BYTES as usize)
                    .map_err(|e| format!("{}: {e}", gba.path.display()))?;
                if rom_bytes.is_empty() {
                    return Err("ROM file is empty".into());
                }
                let actual_sha1 = arch_common::image_sha1(&rom_bytes);
                if rom_bytes.len() as u64 != gba.len || actual_sha1 != gba.sha1 {
                    return Err(format!(
                        "{}: ROM changed since MCP startup; refusing to boot mismatched image",
                        gba.path.display()
                    ));
                }
                let max_steps = request.max_steps.unwrap_or(200_000);
                if max_steps == 0 || max_steps > MAX_STEPS {
                    return Err(format!("max_steps must be in 1..={MAX_STEPS}"));
                }
                let keys = match (request.keys.as_deref(), request.keys_file.as_deref()) {
                    (Some(_), Some(_)) => return Err("pass either keys or keys_file, not both".into()),
                    (Some(k), None) => Some(KeysSource::Inline(k.to_owned())),
                    (None, Some(f)) => Some(KeysSource::File(f.into())),
                    (None, None) => None,
                };
                if let Some(ref k) = keys {
                    k.validate_with_label("keys", "keys_file")
                        .map_err(|e| e.to_string())?;
                }
                let save_ram = request
                    .save_path
                    .map(|p| GbaSaveRamInput::new_with_label(p.into(), "save_path"))
                    .transpose()
                    .map_err(|e| e.to_string())?;
                let initial_state = request
                    .state_path
                    .map(|p| GbaStateInput::new_with_label(p.into(), "state_path"))
                    .transpose()
                    .map_err(|e| e.to_string())?;
                let boot_frames = request.boot_frames.unwrap_or(0);
                if boot_frames > MAX_GBA_BOOT_FRAMES {
                    return Err(format!("boot_frames must be <= {MAX_GBA_BOOT_FRAMES}"));
                }
                let timeout_ms = bounded(
                    request.timeout_ms,
                    DEFAULT_GBA_TIMEOUT_MS,
                    MAX_GBA_TIMEOUT_MS,
                    "timeout_ms",
                )?;
                let program = Program::<Gba>::from_gba_bytes(
                    rom_bytes,
                    gba.symbols.map(<[u8]>::to_vec),
                    AdmissionPolicy::AllowRawCartridge,
                )
                .map_err(|e| e.to_string())?;
                let cfg = MgbaLaunchConfig {
                    boot_frames,
                    rtc_epoch,
                    save_ram,
                    initial_state,
                    keys,
                    max_steps,
                    timeout_ms,
                    adapter: None,
                    forward_stderr: false,
                };
                TypedSession::MgbaGba(
                    Session::<Gba, Mgba>::launch_mgba_with_id(id, &program, gba.path, &cfg)
                        .map_err(|e| e.to_string())?,
                )
            }
            Backend::Gdb => {
                if !request.args.is_empty() {
                    return Err(
                        "args does not apply to GDB runtime sessions; launch the target under your GDB stub with its arguments".into(),
                    );
                }
                if request.max_steps.is_some() {
                    return Err(
                        "max_steps does not apply to GDB runtime sessions; use the step action with steps, or set timeout_ms to bound each operation".into(),
                    );
                }
                if request.boot_frames.is_some() {
                    return Err("boot_frames does not apply to GDB runtime sessions".into());
                }
                let endpoint = request
                    .gdb_endpoint
                    .as_deref()
                    .ok_or("GDB session requires gdb_endpoint (e.g. 127.0.0.1:1234)")?;
                let runtime_base = request
                    .runtime_base
                    .as_deref()
                    .map(|s| parse_u64_arg(s, "runtime_base"))
                    .transpose()?;
                let max_events = bounded(
                    request.max_events.map(|n| n as u64),
                    1024,
                    ir_sdk::live::MAX_EVENTS as u64,
                    "max_events",
                )? as usize;
                let timeout_ms = bounded_gdb_timeout(request.timeout_ms).map_err(|e| e.to_string())?;
                let cfg = GdbAttachConfig {
                    endpoint: endpoint.to_owned(),
                    runtime_base,
                    timeout_ms,
                    max_events,
                    on_close: GdbClosePolicy::Detach,
                    adapter: None,
                    allow_unverified: request.allow_unverified,
                    loopback_only: true,
                    forward_stderr: false,
                };
                if let Some(image) = linux {
                    let bytes = image.target.as_analysis().bytes();
                    let req = if image.elf.pie {
                        ir_image::PlacementRequest::at(image.elf.base)
                    } else {
                        ir_image::PlacementRequest::default()
                    };
                    let program = Program::<Elf64>::from_elf_bytes_at(bytes.to_vec(), req)
                        .map_err(|e| e.to_string())?;
                    let spec = GdbTargetSpec::from_elf(&program, image.path.to_path_buf())
                        .map_err(|e| e.to_string())?;
                    let s = attach_gdb_maybe_patched(id, &program, &spec, &cfg, initial_patch)?;
                    TypedSession::GdbElf(s)
                } else if let Some(gba) = gba_rom {
                    let rom_bytes = ir_core::io::read_file(gba.path, GBA_MAX_ROM_BYTES as usize)
                        .map_err(|e| format!("{}: {e}", gba.path.display()))?;
                    if rom_bytes.len() as u64 != gba.len || arch_common::image_sha1(&rom_bytes) != gba.sha1 {
                        return Err(format!(
                            "{}: ROM changed since MCP startup; refusing to attach mismatched image",
                            gba.path.display()
                        ));
                    }
                    let program = Program::<Gba>::from_gba_bytes(
                        rom_bytes,
                        gba.symbols.map(<[u8]>::to_vec),
                        AdmissionPolicy::AllowRawCartridge,
                    )
                    .map_err(|e| e.to_string())?;
                    let spec = GdbTargetSpec::from_gba(&program, gba.path.to_path_buf())
                        .map_err(|e| e.to_string())?;
                    let s = attach_gdb_maybe_patched(id, &program, &spec, &cfg, initial_patch)?;
                    TypedSession::GdbGba(s)
                } else if let Some(extra) = gdb_extra {
                    let raw = super::gdb::read_regular_bounded(extra.path)?;
                    if raw.len() as u64 != extra.len || arch_common::image_sha1(&raw) != extra.sha1 {
                        return Err(format!(
                            "{}: image changed since MCP startup; refusing to attach mismatched image",
                            extra.path.display()
                        ));
                    }
                    match extra.kind {
                        super::GdbExtraKind::Pe => {
                            let req = extra.base.map_or_else(
                                ir_image::PlacementRequest::default,
                                ir_image::PlacementRequest::at,
                            );
                            let program = Program::<Pe64>::from_pe_bytes_at(raw.clone(), req)
                                .map_err(|e| e.to_string())?;
                            let base_program = Program::<Pe64>::from_pe_bytes(raw)
                                .map_err(|e| e.to_string())?;
                            let spec = GdbTargetSpec::from_pe(&base_program, extra.path.to_path_buf())
                                .map_err(|e| e.to_string())?;
                            let s = attach_gdb_maybe_patched(id, &program, &spec, &cfg, initial_patch)?;
                            TypedSession::GdbPe(s)
                        }
                        super::GdbExtraKind::N64 => {
                            let program = Program::<N64>::from_n64_bytes(raw)
                                .map_err(|e| e.to_string())?;
                            let spec = GdbTargetSpec::from_n64(&program, extra.path.to_path_buf())
                                .map_err(|e| e.to_string())?;
                            let s = attach_gdb_maybe_patched(id, &program, &spec, &cfg, initial_patch)?;
                            TypedSession::GdbN64(s)
                        }
                    }
                } else {
                    return Err(
                        "GDB session requires --elf, --pe, --n64, or --rom/--real with --allow-live-runtime at startup".into(),
                    );
                }
            }
        };
        let mut session = session;
        self.next_id = id;
        let backend_name = session.backend().as_str();
        let resp = with_session!(&mut session, s => {
            let objects: Vec<Value> = s
                .loaded_objects()
                .into_iter()
                .map(|obj| {
                    json!({
                        "name": obj.name,
                        "runtime_base": format!("{:#x}", obj.runtime_base),
                        "spans": obj.spans.iter().map(|sp| json!([format!("{:#x}", sp.start), sp.len])).collect::<Vec<_>>(),
                    })
                })
                .collect();
            let contract = s.contract();
            let att = s.attestation();
            let active_rev = s.active_revision();
            let address_space = json!({
                "static_base": format!("{:#x}", contract.placement.static_base),
                "runtime_base": format!("{:#x}", contract.placement.runtime_base),
                "module_coord_base": format!("{:#x}", contract.placement.static_base),
            });
            let mut resp = json!({
                "session_id": id,
                "backend": backend_name,
                "state": "live",
                "arch": super::render::arch_json(contract.target),
                "sha1": contract.sha1.to_string(),
                "revision_id": active_rev.to_id_string(),
                "managed_revision_active": !active_rev.is_base(),
                "patched": !active_rev.is_base(),
                "base_sha1": s.base_digest(),
                "effective_sha1": s.effective_digest(),
                "address_space": address_space,
                "evidence_level": att.evidence_level.as_str(),
                "code_generation": att.code_generation.0,
                "attestation": {
                    "evidence_level": att.evidence_level.as_str(),
                    "code_generation": att.code_generation.0,
                    "verified_bytes": att.verified_bytes,
                    "total_exec_bytes": att.total_exec_bytes,
                    "detail": att.detail,
                },
                "objects": objects,
                "provenance": "Observed",
            });
            if let (Some(scope), Some(obj)) = (s.mgba_scope(), resp.as_object_mut()) {
                obj.insert("gba_scope".into(), gba_scope_json(scope));
            }
            resp
        });
        self.sessions.insert(id, session);
        Ok(resp)
    }

    pub(crate) fn inspect(&mut self, request: InspectRequest) -> Result<Value, String> {
        let id = request.session_id;
        if request.registers.len() > MAX_REGS_PER_OP {
            return Err(format!("at most {MAX_REGS_PER_OP} registers per inspect"));
        }
        let session = self
            .sessions
            .get_mut(&id)
            .ok_or_else(|| format!("unknown runtime session {id}"))?;
        let backend = session.backend();
        let arch = session.arch();
        let regs = request
            .registers
            .iter()
            .map(|name| parse_reg(arch, name))
            .collect::<Result<Vec<_>, _>>()?;
        let mut mem_spans = Vec::new();
        for spec in &request.memory {
            let (addr, len) = match spec {
                super::MemorySpanArg::Text(s) => {
                    let (addr_s, len_s) = s
                        .rsplit_once(':')
                        .ok_or_else(|| format!("memory slice expects ADDR:LEN, got {s:?}"))?;
                    let addr = parse_u64_arg(addr_s, "memory addr")?;
                    let len = u32::try_from(parse_u64_arg(len_s, "memory len")?)
                        .ok()
                        .filter(|&n| n > 0 && n <= MAX_MEM_READ_BYTES)
                        .ok_or_else(|| {
                            format!("memory length must be in 1..={MAX_MEM_READ_BYTES}")
                        })?;
                    (addr, len)
                }
                super::MemorySpanArg::Structured { addr: addr_s, len } => {
                    if *len == 0 || *len > MAX_MEM_READ_BYTES {
                        return Err(format!("memory length must be in 1..={MAX_MEM_READ_BYTES}"));
                    }
                    (parse_u64_arg(addr_s, "memory addr")?, *len)
                }
            };
            mem_spans.push(MemSpanQuery::Absolute(
                AddrSpan::new(addr, u64::from(len)).map_err(|e| e.to_string())?,
            ));
        }
        let query = StateQuery { regs, mem_spans };
        let outcome = with_session!(session, s => s.inspect(query, request.include_objects))
            .map_err(|e| format!("session {id} snapshot failed: {e}"))?;
        let regs_json: BTreeMap<String, String> = outcome
            .snapshot
            .regs
            .iter()
            .map(|(r, v)| (format!("r{}", r.0), v.to_string()))
            .collect();
        let named_regs_json: BTreeMap<String, String> = outcome
            .snapshot
            .regs
            .iter()
            .map(|(r, v)| {
                let name = arch
                    .bank()
                    .name(*r)
                    .map_or_else(|| format!("r{}", r.0), str::to_string);
                (name, v.to_string())
            })
            .collect();
        let is_gdb = backend == Backend::Gdb;
        let mem_json: Vec<Value> = outcome
            .snapshot
            .mem
            .segments()
            .map(|(start, seg)| {
                let mut entry = json!({
                    "addr": format!("{start:#x}"),
                    "len": seg.bytes.len(),
                    "writable": seg.writable,
                    "hex": hex_bytes_arg(&seg.bytes),
                });
                if is_gdb && !seg.writable {
                    entry["permissions"] = Value::String("unknown".into());
                }
                entry
            })
            .collect();
        let loc_json = target_addr_json(outcome.snapshot.location);
        let (active_rev, placement, rev_hist) = with_session!(session, s => {
            (
                s.active_revision(),
                s.contract().placement.clone(),
                s.revision_history().iter().map(revision_record_json).collect::<Vec<_>>(),
            )
        });
        let address_space = json!({
            "static_base": format!("{:#x}", placement.static_base),
            "runtime_base": format!("{:#x}", placement.runtime_base),
            "module_coord_base": format!("{:#x}", placement.static_base),
        });
        let mut out = json!({
            "session_id": id,
            "backend": backend.as_str(),
            "revision_id": active_rev.to_id_string(),
            "managed_revision_active": !active_rev.is_base(),
            "patched": !active_rev.is_base(),
            "address_space": address_space,
            "revision_history": rev_hist,
            "location": loc_json,
            "epoch": outcome.snapshot.epoch.0,
            "evidence_level": outcome.evidence_level.as_str(),
            "code_generation": outcome.code_generation.0,
            "registers": regs_json,
            "named_registers": named_regs_json,
            "memory": mem_json,
            "snapshot_id": outcome.snapshot_id.get(),
            "branch": outcome.branch.get(),
            "sequence": outcome.sequence.get(),
            "provenance": "Observed",
        });
        if request.include_objects {
            out["objects"] = outcome
                .objects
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
            out["events"] = events_json(arch, &outcome.events).into();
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
        let session = self
            .sessions
            .get_mut(&id)
            .ok_or_else(|| format!("unknown runtime session {id}"))?;
        let backend = session.backend();
        let arch = session.arch();
        match action {
            ControlAction::InstallProbe { addr, context, regs, mode } => {
                let probe_count = with_session!(session, s => s.probe_count());
                if probe_count >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
                if regs.len() > MAX_REGS_PER_OP {
                    return Err(format!("at most {MAX_REGS_PER_OP} registers per probe"));
                }
                let pc = parse_u64_arg(&addr, "probe addr")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let reg_ids = regs
                    .iter()
                    .map(|name| parse_reg(arch, name))
                    .collect::<Result<Vec<_>, _>>()?;
                let probe_mode = match mode.as_deref().unwrap_or("stream") {
                    "stream" | "record" => ProbeMode::Stream,
                    "break" | "stop" => ProbeMode::Break,
                    other => {
                        return Err(format!(
                            "unknown probe mode {other:?}; expected stream or break"
                        ));
                    }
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
                let pid = with_session!(session, s => s.install_probe(spec)).map_err(|e| {
                    format!("session {id} could not install execution probe at {ctx}:{pc:#x}: {e}")
                })?;
                Ok(json!({
                    "session_id": id,
                    "action": "install_probe",
                    "probe_id": pid.0,
                    "pc": format!("{pc:#x}"),
                    "context": ctx,
                }))
            }
            ControlAction::InstallTransferProbe { addr, context, kind } => {
                let probe_count = with_session!(session, s => s.probe_count());
                if probe_count >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
                let pc = parse_u64_arg(&addr, "transfer probe addr")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let transfer_kind = match kind.as_deref().unwrap_or("indirect_call") {
                    "indirect_call" => TransferKind::IndirectCall,
                    "indirect_jump" => TransferKind::IndirectJump,
                    "direct_call" => TransferKind::DirectCall,
                    other => {
                        return Err(format!(
                            "unknown transfer kind {other:?}; expected indirect_call, indirect_jump, or direct_call"
                        ));
                    }
                };
                let spec = ProbeSpec::transfer(Coord { context: ctx, addr: pc }, transfer_kind);
                let pid = with_session!(session, s => s.install_probe(spec)).map_err(|e| {
                    format!("session {id} could not install transfer probe at {ctx}:{pc:#x}: {e}")
                })?;
                let transfer_label = match transfer_kind {
                    TransferKind::DirectCall => "direct_call",
                    TransferKind::IndirectCall => "indirect_call",
                    TransferKind::IndirectJump => "indirect_jump",
                };
                Ok(json!({
                    "session_id": id,
                    "action": "install_transfer_probe",
                    "probe_id": pid.0,
                    "pc": format!("{pc:#x}"),
                    "context": ctx,
                    "transfer_kind": transfer_label,
                    "extraction_note": "transfer observations remain unpromoted unless attested and unmutated",
                }))
            }
            ControlAction::InstallWatch { addr, len, access } => {
                let probe_count = with_session!(session, s => s.probe_count());
                if probe_count >= MAX_PROBES {
                    return Err(format!("maximum active probes ({MAX_PROBES}) reached"));
                }
                let start = parse_u64_arg(&addr, "watch addr")?;
                if len == 0 || len > MAX_MEM_READ_BYTES {
                    return Err(format!("watch len must be in 1..={MAX_MEM_READ_BYTES}"));
                }
                let kind = match access.as_deref().unwrap_or("w") {
                    "r" | "read" => AccessKind::Read,
                    "w" | "write" => AccessKind::Write,
                    "rw" | "read_write" => AccessKind::ReadWrite,
                    other => {
                        return Err(format!(
                            "unknown watch access {other:?}; expected r/read, w/write, or rw/read_write"
                        ));
                    }
                };
                let write_delta_supported = backend != Backend::Gdb;
                let projections = if kind.writes() && write_delta_supported {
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
                let pid = with_session!(session, s => s.install_probe(spec)).map_err(|e| {
                    format!("session {id} could not watch {len} bytes at {start:#x}: {e}")
                })?;
                Ok(json!({
                    "session_id": id,
                    "action": "install_watch",
                    "probe_id": pid.0,
                    "addr": format!("{start:#x}"),
                    "len": len,
                    "write_delta_supported": write_delta_supported,
                }))
            }
            ControlAction::RemoveProbe { probe_id } => {
                with_session!(session, s => s.remove_probe(ir_protocol::ProbeId(probe_id)))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(json!({
                    "session_id": id,
                    "action": "remove_probe",
                    "probe_id": probe_id,
                    "removed": true,
                }))
            }
            ControlAction::Step { steps } => {
                let n = steps.unwrap_or(1);
                if n == 0 || n > MAX_STEPS {
                    return Err(format!("steps must be in 1..={MAX_STEPS}"));
                }
                let out = with_session!(session, s => s.step_n(n))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(format_stop_outcome(id, arch, &out))
            }
            ControlAction::ContinueToPc { addr, context } => {
                let pc = parse_u64_arg(&addr, "target pc")?;
                let ctx = context.unwrap_or_else(|| default_context(arch));
                let out = with_session!(session, s => s.continue_to_pc(Coord { context: ctx, addr: pc }))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(format_stop_outcome(id, arch, &out))
            }
            ControlAction::ContinueToReturn { sentinel_lr } => {
                let boundary = match sentinel_lr {
                    Some(lr) if arch.profile().isa() == arch_common::Isa::Gba => {
                        let raw = parse_u64_arg(&lr, "sentinel_lr")?;
                        let entry = ir_protocol::Address {
                            context: ir_protocol::ContextId(default_context(arch)),
                            pc: 0,
                        };
                        let address = ir_protocol::TokenEncoding::ReturnToken
                            .decode(arch, entry, raw)
                            .map_err(|e| e.to_string())?;
                        ReturnGoal::Address(address.into())
                    }
                    Some(_) => {
                        return Err(
                            "sentinel_lr applies only to GBA sessions; x86-64 uses the entry stack return slot".into(),
                        );
                    }
                    None => ReturnGoal::Abi,
                };
                let out = with_session!(session, s => s.run(RunUntil::Return(boundary)))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(format_stop_outcome(id, arch, &out))
            }
            ControlAction::ContinueToExit => {
                let out = with_session!(session, s => s.run(RunUntil::Exit))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(format_stop_outcome(id, arch, &out))
            }
            ControlAction::Checkpoint => {
                let ck = with_session!(session, s => s.checkpoint())
                    .map_err(|e| format!("session {id} {e}"))?;
                let (rev, cursor) = with_session!(session, s => (s.active_revision(), s.cursor()));
                Ok(json!({
                    "session_id": id,
                    "action": "checkpoint",
                    "checkpoint_id": ck.0,
                    "revision_id": rev.to_id_string(),
                    "branch": cursor.branch.get(),
                    "sequence": cursor.sequence.get(),
                }))
            }
            ControlAction::Restore { checkpoint_id } => {
                let (branch, sequence) = with_session!(
                    session,
                    s => s.restore(ir_protocol::CheckpointId(checkpoint_id))
                )
                .map_err(|e| format!("session {id} {e}"))?;
                let (rev, att) = with_session!(session, s => (s.active_revision(), s.attestation().clone()));
                Ok(json!({
                    "session_id": id,
                    "action": "restore",
                    "checkpoint_id": checkpoint_id,
                    "restored": true,
                    "revision_id": rev.to_id_string(),
                    "code_generation": att.code_generation.0,
                    "evidence_level": att.evidence_level.as_str(),
                    "branch": branch.get(),
                    "sequence": sequence.get(),
                }))
            }
            ControlAction::ReleaseCheckpoint { checkpoint_id } => {
                with_session!(
                    session,
                    s => s.release_checkpoint(ir_protocol::CheckpointId(checkpoint_id))
                )
                .map_err(|e| format!("session {id} {e}"))?;
                Ok(json!({
                    "session_id": id,
                    "action": "release_checkpoint",
                    "checkpoint_id": checkpoint_id,
                    "released": true,
                }))
            }
            ControlAction::SetKeys { mask } => {
                let TypedSession::MgbaGba(mgba) = session else {
                    return Err("set_keys applies only to GBA runtime sessions".into());
                };
                let val = parse_u64_arg(&mask, "key mask")?;
                let (branch, sequence) = mgba
                    .set_keys(val)
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(json!({
                    "session_id": id,
                    "action": "set_keys",
                    "mask": format!("{val:#x}"),
                    "branch": branch.get(),
                    "sequence": sequence.get(),
                    "evidence_level": mgba.evidence_level().as_str(),
                    "code_generation": mgba.code_generation().0,
                }))
            }
            ControlAction::WriteMemory { addr, hex } => {
                let start = parse_u64_arg(&addr, "write addr")?;
                let bytes = decode_hex_arg(&hex)?;
                let len = bytes.len();
                let out = with_session!(session, s => s.write_memory(start, bytes))
                    .map_err(|e| format!("session {id} {e}"))?;
                let scope_label = match out.mutation_scope {
                    MutationScopeKind::DataOnly => "data_only",
                    MutationScopeKind::Code => "code",
                };
                Ok(json!({
                    "session_id": id,
                    "action": "write_memory",
                    "addr": format!("{start:#x}"),
                    "len": len,
                    "branch": out.branch.get(),
                    "sequence": out.sequence.get(),
                    "mutation_scope": scope_label,
                    "evidence_level": out.evidence_level.as_str(),
                    "code_generation": out.code_generation.0,
                }))
            }
            ControlAction::WriteRegs { registers } => {
                let delta = parse_write_regs(arch, &registers).map_err(|e| e.to_string())?;
                let out = with_session!(session, s => s.write_regs(delta))
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(json!({
                    "session_id": id,
                    "action": "write_regs",
                    "count": out.count,
                    "branch": out.branch.get(),
                    "sequence": out.sequence.get(),
                    "evidence_level": out.evidence_level.as_str(),
                    "code_generation": out.code_generation.0,
                }))
            }
            ControlAction::DiffLive { max_bytes } => {
                let budget = max_bytes.unwrap_or(MAX_MEM_READ_BYTES as usize);
                let report = match session {
                    TypedSession::LinuxElf(s) => s.diff_live(budget),
                    TypedSession::GdbElf(s) => s.diff_live(budget),
                    TypedSession::GdbPe(s) => s.diff_live(budget),
                    TypedSession::GdbGba(s) => s.diff_live(budget),
                    TypedSession::GdbN64(s) => s.diff_live(budget),
                    TypedSession::MgbaGba(_) => {
                        return Err("diff_live supports gdb and linux runtime sessions".into());
                    }
                }
                .map_err(|e| e.to_string())?;
                let diffs: Vec<Value> = report
                    .diffs
                    .iter()
                    .map(|d| {
                        json!({
                            "static_addr": format!("{:#x}", d.static_addr),
                            "runtime_addr": format!("{:#x}", d.runtime_addr),
                            "len": d.live_bytes.len(),
                            "base_hex": hex_bytes_arg(&d.base_bytes),
                            "live_hex": hex_bytes_arg(&d.live_bytes),
                            "classification": d.kind.as_str(),
                        })
                    })
                    .collect();
                Ok(json!({
                    "session_id": id,
                    "action": "diff_live",
                    "read_only": true,
                    "revision_id": report.revision_id.to_id_string(),
                    "managed_revision_active": !report.revision_id.is_base(),
                    "evidence_level": report.evidence_level.as_str(),
                    "code_generation": report.code_generation.0,
                    "scanned_bytes": report.scanned_bytes,
                    "skipped_spans": report.skipped_spans,
                    "omitted_tracked_bytes": report.omitted_tracked_bytes,
                    "diff_count": diffs.len(),
                    "diffs": diffs,
                }))
            }
            ControlAction::ApplyRevision {
                revision_id,
                expected_live_revision_id,
                from_observed,
            } => {
                if backend != Backend::Gdb {
                    return Err("apply_revision applies only to GDB runtime sessions".into());
                }
                let expected = expected_live_revision_id
                    .as_deref()
                    .map(RevisionId::from_str_id)
                    .transpose()
                    .map_err(|e| e.to_string())?;
                let (target_rev_id, target_patches, rev_base_sha1, rev_static_base) =
                    lookup(&revision_id)?;
                let (outcome, active_rev) = match session {
                    TypedSession::GdbElf(s) => {
                        let o = s.apply_revision_transition(
                            target_rev_id,
                            &target_patches,
                            &rev_base_sha1,
                            rev_static_base,
                            expected,
                            from_observed,
                        );
                        (o, s.active_revision())
                    }
                    TypedSession::GdbPe(s) => {
                        let o = s.apply_revision_transition(
                            target_rev_id,
                            &target_patches,
                            &rev_base_sha1,
                            rev_static_base,
                            expected,
                            from_observed,
                        );
                        (o, s.active_revision())
                    }
                    TypedSession::GdbGba(s) => {
                        let o = s.apply_revision_transition(
                            target_rev_id,
                            &target_patches,
                            &rev_base_sha1,
                            rev_static_base,
                            expected,
                            from_observed,
                        );
                        (o, s.active_revision())
                    }
                    TypedSession::GdbN64(s) => {
                        let o = s.apply_revision_transition(
                            target_rev_id,
                            &target_patches,
                            &rev_base_sha1,
                            rev_static_base,
                            expected,
                            from_observed,
                        );
                        (o, s.active_revision())
                    }
                    TypedSession::LinuxElf(_) | TypedSession::MgbaGba(_) => {
                        unreachable!("checked backend == Backend::Gdb above")
                    }
                };
                format_mutation_outcome(id, active_rev, outcome.map_err(|e| format!("session {id} {e}"))?)
            }
            ControlAction::ListThreads => {
                let threads = with_session!(session, s => s.list_threads())
                    .map_err(|e| format!("session {id} {e}"))?;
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
                let att = with_session!(session, s => s.attestation().clone());
                Ok(json!({
                    "session_id": id,
                    "action": "list_threads",
                    "threads": items,
                    "evidence_level": att.evidence_level.as_str(),
                    "code_generation": att.code_generation.0,
                }))
            }
            ControlAction::SelectThread { thread_id } => {
                with_session!(session, s => s.select_thread(&thread_id))
                    .map_err(|e| format!("session {id} {e}"))?;
                let (cursor, att) =
                    with_session!(session, s => (s.cursor(), s.attestation().clone()));
                Ok(json!({
                    "session_id": id,
                    "action": "select_thread",
                    "thread_id": thread_id,
                    "branch": cursor.branch.get(),
                    "sequence": cursor.sequence.get(),
                    "evidence_level": att.evidence_level.as_str(),
                    "code_generation": att.code_generation.0,
                }))
            }
            ControlAction::Interrupt => {
                let out = with_session!(session, s => s.interrupt())
                    .map_err(|e| format!("session {id} {e}"))?;
                Ok(json!({
                    "session_id": id,
                    "action": "interrupt",
                    "stop_reason": super::render::stop_reason_label(out.stop.reason),
                    "stop_detail": super::render::stop(arch, out.stop.reason),
                    "location": target_addr_json(out.stop.location),
                    "epoch": out.stop.epoch.0,
                    "evidence_level": out.evidence_level.as_str(),
                    "code_generation": out.code_generation.0,
                    "branch": out.branch.get(),
                    "sequence": out.sequence.get(),
                }))
            }
        }
    }

    pub(crate) fn close(&mut self, session_id: u64) -> Result<Value, String> {
        let Some(session) = self.sessions.remove(&session_id) else {
            return Err(format!("unknown runtime session {session_id}"));
        };
        let outcome = session.close();
        let mut obj = json!({
            "session_id": session_id,
            "closed": true,
            "reaped": outcome.reaped,
            "detach_ok": outcome.detach_ok,
        });
        if let Some(err) = outcome.cleanup_error {
            obj["cleanup_error"] = Value::String(err);
        }
        Ok(obj)
    }

    pub(crate) fn extract_observations(&mut self, req: ExtractRequest) -> Result<Value, String> {
        let id = req.session_id;
        let session = self
            .sessions
            .get_mut(&id)
            .ok_or_else(|| format!("unknown runtime session {id}"))?;
        let seed = match (req.snapshot_id, req.entry) {
            (Some(snapshot), Some(entry)) => Some((
                SnapshotId::new(snapshot).map_err(|e| e.to_string())?,
                entry.into(),
            )),
            (None, None) => None,
            _ => return Err("entry seed requires both snapshot_id and entry".into()),
        };
        let request = SelectionRequest {
            branch: req.branch.map(BranchId::new).transpose().map_err(|e| e.to_string())?,
            after: req.after.map(Sequence::new).transpose().map_err(|e| e.to_string())?,
            through: req.through.map(Sequence::new).transpose().map_err(|e| e.to_string())?,
            seed,
        };
        let (seed_bad, rev_changed, bad_initial_base, static_base, had_rev_history) = with_session!(session, s => {
            let is_gdb = s.backend_name() == "gdb";
            let seed_bad = is_gdb && seed.as_ref().is_some_and(|(snap_id, _)| {
                !matches!(
                    s.snapshot_thread(snap_id.get()),
                    Some((Some(_), snap_epoch)) if s.active_thread().is_some() && snap_epoch == s.thread_epoch()
                )
            });
            let rev_changed = s.journal().revision() != s.journal().initial_revision();
            let sb = s.contract().placement.static_base;
            let bad_initial_base = !s.active_revision().is_base()
                && s.effective_image()
                    .mapping()
                    .coordinates()
                    .rva_to_static(arch_common::Rva(0))
                    .is_none_or(|a| a.get() != sb);
            (seed_bad, rev_changed, bad_initial_base, sb, !s.revision_history().is_empty())
        });
        if seed_bad {
            return Err(
                "cannot seed GDB observations with a snapshot across a thread switch or unknown thread continuity".into(),
            );
        }
        if rev_changed {
            return Err(
                "cannot extract base-image observations after apply_revision changed session revision".into(),
            );
        }
        if bad_initial_base {
            return Err(format!(
                "cannot extract observations from initially patched session whose adapter static_base ({static_base:#x}) differs from admitted image base",
            ));
        }
        with_session!(session, s => {
            let proposal = s.observations(request).map_err(|err| match err {
                EvidenceError::CodeGenerationMutated(_) if had_rev_history => {
                    format!("cannot extract base-image observations after apply_revision diverged code generation: {err}")
                }
                EvidenceError::CodeGenerationMutated(_) => {
                    format!("cannot extract base-image observations after code diverged: {err}")
                }
                other @ (EvidenceError::UnknownBranch
                | EvidenceError::InvalidInterval
                | EvidenceError::IneligibleSeed
                | EvidenceError::ImageMismatch
                | EvidenceError::UnverifiedEvidence(_)
                | EvidenceError::MutatedLineage) => other.to_string(),
            })?;
            crate::proof::render_proposal(&proposal, req.label)
        })
    }
}

fn attach_gdb_maybe_patched<T: ir_sdk::target::Target>(
    id: u64,
    program: &Program<T>,
    spec: &GdbTargetSpec,
    cfg: &GdbAttachConfig,
    initial_patch: Option<RevisionEntry>,
) -> Result<Session<T, Gdb>, String> {
    if let Some((rev_id, patches, rev_base_sha1, rev_static_base)) = initial_patch {
        if rev_base_sha1 != program.digest() {
            return Err(format!(
                "revision {} base SHA-1 {rev_base_sha1} does not match startup image {}",
                rev_id.short(),
                program.digest()
            ));
        }
        if rev_static_base != program.image().load_base() {
            return Err(format!(
                "revision {} static_base {rev_static_base:#x} does not match startup image load base {:#x}",
                rev_id.short(),
                program.image().load_base()
            ));
        }
        let rev = program.apply_patch(patches).map_err(|e| e.to_string())?;
        if rev.revision_id() != rev_id {
            return Err(format!(
                "revision id mismatch after binding: expected {}, got {}",
                rev_id.short(),
                rev.revision_id().short()
            ));
        }
        Session::<T, Gdb>::attach_gdb_revision_with_id(id, &rev, spec, cfg)
            .map_err(|e| e.to_string())
    } else {
        Session::<T, Gdb>::attach_gdb_with_id(id, program, spec, cfg).map_err(|e| e.to_string())
    }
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
    RemoveProbe {
        probe_id: u64,
    },
    Step {
        #[serde(default)]
        steps: Option<u64>,
    },
    ContinueToPc {
        addr: String,
        #[serde(default)]
        context: Option<u32>,
    },
    ContinueToReturn {
        #[serde(default)]
        sentinel_lr: Option<String>,
    },
    ContinueToExit,
    Checkpoint,
    Restore {
        checkpoint_id: u64,
    },
    ReleaseCheckpoint {
        checkpoint_id: u64,
    },
    SetKeys {
        mask: String,
    },
    WriteMemory {
        addr: String,
        hex: String,
    },
    WriteRegs {
        registers: BTreeMap<String, String>,
    },
    DiffLive {
        #[serde(default)]
        max_bytes: Option<usize>,
    },
    ApplyRevision {
        revision_id: String,
        #[serde(default)]
        expected_live_revision_id: Option<String>,
        #[serde(default)]
        from_observed: bool,
    },
    ListThreads,
    SelectThread {
        thread_id: String,
    },
    Interrupt,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn control_json_accepts_all_tagged_actions_and_rejects_unknown_fields() {
        let mut mgr = SessionManager::new();
        let no_rev = |_: &str| Err("unknown revision".into());
        let err = mgr
            .control_json(json!({"session_id": 42, "action": "step", "steps": 5}), &no_rev)
            .expect_err("unknown session");
        assert!(err.contains("unknown runtime session 42"), "{err}");

        let err_tp = mgr
            .control_json(
                json!({"session_id": 42, "action": "install_transfer_probe", "addr": "0x401695", "kind": "indirect_call"}),
                &no_rev,
            )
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

        let bad = mgr
            .control_json(json!({"session_id": 42, "action": "step", "bogus": true}), &no_rev)
            .expect_err("unknown field");
        assert!(bad.contains("unknown field"), "{bad}");
        let bad_wm = mgr
            .control_json(
                json!({"session_id": 42, "action": "write_memory", "addr": "0x1", "hex": "00", "extra": 1}),
                &no_rev,
            )
            .expect_err("unknown field");
        assert!(bad_wm.contains("unknown field"), "{bad_wm}");
    }

    #[test]
    fn unknown_and_closed_sessions_fail_cleanly() {
        let mut mgr = SessionManager::new();
        assert!(mgr
            .inspect(InspectRequest {
                session_id: 99,
                registers: vec![],
                memory: vec![],
                include_objects: false,
                include_events: false,
            })
            .is_err());
        assert!(mgr.close(99).is_err());
        assert!(mgr
            .extract_observations(serde_json::from_value(json!({"session_id": 99})).expect("extract"))
            .is_err());
    }

    #[test]
    fn start_without_live_capability_is_refused() {
        let mut mgr = SessionManager::new();
        let err = mgr
            .start(None, None, None, StartRequest::default(), None)
            .expect_err("missing capability");
        assert!(err.contains("--allow-live-runtime"), "{err}");
    }

    #[test]
    fn start_rejects_gba_only_fields_on_linux_and_gdb_backends() {
        let mut mgr = SessionManager::new();
        for backend in ["linux", "gdb"] {
            let endpoint = (backend == "gdb").then(|| "127.0.0.1:1234".into());
            for req in [
                StartRequest {
                    backend: Some(backend.into()),
                    gdb_endpoint: endpoint.clone(),
                    rtc_epoch: Some(946_684_800),
                    ..StartRequest::default()
                },
                StartRequest {
                    backend: Some(backend.into()),
                    gdb_endpoint: endpoint.clone(),
                    state_path: Some("state.ss1".into()),
                    ..StartRequest::default()
                },
                StartRequest {
                    backend: Some(backend.into()),
                    gdb_endpoint: endpoint.clone(),
                    save_path: Some("game.sav".into()),
                    ..StartRequest::default()
                },
                StartRequest {
                    backend: Some(backend.into()),
                    gdb_endpoint: endpoint.clone(),
                    keys: Some("10:Start".into()),
                    ..StartRequest::default()
                },
                StartRequest {
                    backend: Some(backend.into()),
                    gdb_endpoint: endpoint.clone(),
                    keys_file: Some("movie.keys".into()),
                    ..StartRequest::default()
                },
            ] {
                let err = mgr
                    .start(None, None, None, req, None)
                    .expect_err("gba-only option must be rejected");
                assert!(err.contains("GBA runtime sessions"), "{backend}: {err}");
            }
        }
        const {
            assert!(MAX_GBA_BOOT_FRAMES >= 108_000);
        }
    }

    #[test]
    fn parse_reg_validates_isa_register_ids() {
        assert_eq!(parse_reg(MachineTarget::X86_SYSV, "rdi").expect("rdi"), RegId(7));
        assert_eq!(parse_reg(MachineTarget::X86_SYSV, "r8").expect("r8"), RegId(8));
        assert_eq!(
            parse_reg(MachineTarget::X86_SYSV, "rflags").expect("rflags"),
            arch_common::registers::x86::RFLAGS
        );
        assert_eq!(parse_reg(MachineTarget::GBA, "r0").expect("r0"), RegId(0));
        assert_eq!(
            parse_reg(MachineTarget::GBA, "lr").expect("lr"),
            arch_common::registers::gba::LR
        );
        let cpsr_err = parse_reg(MachineTarget::GBA, "cpsr").expect_err("gba cpsr hint");
        assert!(cpsr_err.contains("n, z, c, v, t"), "{cpsr_err}");
        let cpsr_upper = parse_reg(MachineTarget::GBA, "CPSR").expect_err("gba CPSR hint");
        assert!(cpsr_upper.contains("n, z, c, v, t"), "{cpsr_upper}");
        assert!(parse_reg(MachineTarget::X86_SYSV, "reg999").is_err());
        assert!(parse_reg(MachineTarget::GBA, "reg999").is_err());
        assert!(parse_reg(MachineTarget::X86_SYSV, "no_such_reg").is_err());
    }

    #[test]
    fn parse_write_regs_accepts_128bit_hex_and_rejects_overflow() {
        let ok = parse_write_regs(
            MachineTarget::X86_SYSV,
            &BTreeMap::from([
                ("xmm0".into(), "0x0123456789abcdef0011223344556677".into()),
                ("ymm0h".into(), "0xfedcba9876543210ffeeddccbbaa9988".into()),
                ("rax".into(), "0x42".into()),
            ]),
        )
        .expect("128-bit write_regs");
        assert_eq!(ok.regs[&RegId(32)].width().bits(), 128);
        assert_eq!(ok.regs[&RegId(48)].width().bits(), 128);
        assert_eq!(ok.regs[&RegId(0)].low_u64(), 0x42);

        let too_wide = parse_write_regs(
            MachineTarget::X86_SYSV,
            &BTreeMap::from([("xmm0".into(), "0x100000000000000000000000000000000".into())]),
        );
        assert!(too_wide.is_err(), "129-bit value must fail for xmm0");
        let bad_hex = parse_write_regs(
            MachineTarget::X86_SYSV,
            &BTreeMap::from([("ymm0h".into(), "not-hex".into())]),
        );
        assert!(bad_hex.is_err(), "non-hex value must fail for ymm0h");
        let conflict = parse_write_regs(
            MachineTarget::X86_SYSV,
            &BTreeMap::from([("r48".into(), "0x1".into()), ("ymm0h".into(), "0x2".into())]),
        );
        assert!(
            conflict.is_err(),
            "conflicting alias writes r48 vs ymm0h must fail"
        );
    }
}
