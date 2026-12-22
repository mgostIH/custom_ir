//! GDB RSP runtime orchestration over the out-of-process `ir-gdb-adapter` (`IRPB v6`).

use std::{
    io::Write,
    net::SocketAddr,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_core::ast::ContextId;
use ir_core::provenance::Address;
use ir_image::{elf, pe};
use ir_index::WorkspaceSession;
use ir_protocol::{
    AddrSpan, Completeness, Coord, ImageContract, ImageDigest, ObservableMachine,
    Placement, ProbeMode, ProbeSpec, Projection, Recording, ReturnGoal, RunUntil, StopReason,
    TargetAddr, TransferKind, Trigger, TruncationReason,
};
use object::{Object, ObjectSegment, ObjectSymbol};

use crate::format::Format;

use super::{
    DivergeRun, MAX_EVENTS, MAX_PROBES, ObserveArgs, bounded,
    process::{AdapterProcess, locate_named},
    render,
};

pub(super) const DEFAULT_GDB_TIMEOUT_MS: u64 = 10_000;
pub(super) const MAX_GDB_TIMEOUT_MS: u64 = 60_000;

#[derive(Clone, Debug)]
pub(super) struct ExecSpanArg {
    pub file_offset: u64,
    pub static_va: u64,
    pub len: u64,
}

pub(super) struct GdbTarget {
    pub image_path: PathBuf,
    pub target: MachineTarget,
    pub isa_flag: &'static str,
    pub abi_flag: &'static str,
    pub format_flag: &'static str,
    pub static_base: u64,
    pub sha1: ImageDigest,
    pub exec_spans: Vec<ExecSpanArg>,
    pub elf: Option<elf::Executable>,
    pub raw_bytes: Vec<u8>,
}

pub(super) fn is_loopback_endpoint(endpoint: &str) -> bool {
    endpoint
        .parse::<SocketAddr>()
        .is_ok_and(|addr| addr.ip().is_loopback() && addr.port() != 0)
}

const MAX_IMAGE_BYTES: usize = 512 << 20;

fn read_regular_bounded(path: &Path) -> Result<Vec<u8>, String> {
    ir_core::io::read_file(path, MAX_IMAGE_BYTES).map_err(|e| format!("{}: {e}", path.display()))
}

impl GdbTarget {
    pub(super) fn load_elf(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_elf_bytes(path, bytes)
    }

    pub(super) fn from_elf_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        let obj = object::File::parse(&*bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let arch = obj.architecture();
        let (target, isa_flag, abi_flag, elf_opt) = if arch == object::Architecture::X86_64 {
            let parsed = elf::Executable::load(&bytes, None)?;
            (MachineTarget::X86_SYSV, "x86_64", "sysv", Some(parsed))
        } else if arch == object::Architecture::Mips {
            (MachineTarget::MIPS_O32, "mips", "o32", None)
        } else if arch == object::Architecture::Arm {
            (MachineTarget::GBA, "gba", "aapcs", None)
        } else {
            return Err(format!("unsupported GDB ELF architecture: {arch:?}"));
        };
        let mut exec_spans = Vec::new();
        for seg in obj.segments() {
            let (file_off, file_sz) = seg.file_range();
            let is_exec = match seg.flags() {
                object::SegmentFlags::Elf { p_flags, .. } => {
                    (p_flags & object::elf::PF_X) != object::elf::ProgramFlags(0)
                }
                object::SegmentFlags::None => false,
                _ => false,
            };
            if is_exec && file_sz > 0 {
                exec_spans.push(ExecSpanArg {
                    file_offset: file_off,
                    static_va: seg.address(),
                    len: file_sz,
                });
            }
        }
        if exec_spans.is_empty() {
            return Err(format!("{}: ELF has no executable file-backed segments for attestation", path.display()));
        }
        let static_base = if obj.architecture() == object::Architecture::X86_64 {
            elf_opt.as_ref().map_or(0, |e| e.base)
        } else {
            exec_spans[0].static_va
        };
        Ok(Self {
            image_path: path.to_path_buf(),
            target,
            isa_flag,
            abi_flag,
            format_flag: "elf",
            static_base,
            sha1,
            exec_spans,
            elf: elf_opt,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_pe(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        let parsed = pe::Executable::load(&bytes, None)?;
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let mut exec_spans = Vec::new();
        for m in parsed.mappings() {
            if m.len > 0 {
                exec_spans.push(ExecSpanArg {
                    file_offset: m.file_offset,
                    static_va: m.guest.pc,
                    len: m.len,
                });
            }
        }
        if exec_spans.is_empty() {
            return Err(format!("{}: PE has no executable file-backed sections for attestation", path.display()));
        }
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::X86_WIN64,
            isa_flag: "x86_64",
            abi_flag: "win64",
            format_flag: "pe",
            static_base: parsed.base(),
            sha1,
            exec_spans,
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_rom(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_rom_bytes(path, bytes)
    }

    pub(super) fn from_rom_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        if bytes.is_empty() {
            return Err("ROM file is empty".into());
        }
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let len = (bytes.len() as u64).min(0x0200_0000);
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::GBA,
            isa_flag: "gba",
            abi_flag: "aapcs",
            format_flag: "gba",
            static_base: 0x0800_0000,
            sha1,
            exec_spans: vec![ExecSpanArg {
                file_offset: 0,
                static_va: 0x0800_0000,
                len,
            }],
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_n64(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        if bytes.len() < 0x1000 || bytes[..4] != [0x80, 0x37, 0x12, 0x40] {
            return Err(format!("{}: invalid or truncated big-endian N64 image (expected 0x80371240)", path.display()));
        }
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let entry = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as i32 as i64 as u64;
        let len = ((bytes.len() - 0x1000) as u64).min(0x0080_0000);
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::MIPS_O32,
            isa_flag: "mips",
            abi_flag: "o32",
            format_flag: "n64",
            static_base: entry,
            sha1,
            exec_spans: vec![ExecSpanArg {
                file_offset: 0x1000,
                static_va: entry,
                len,
            }],
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn expected_contract(&self) -> Result<ImageContract, String> {
        let spans = self
            .exec_spans
            .iter()
            .map(|s| AddrSpan::new(s.static_va, s.len).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ImageContract {
            target: self.target,
            sha1: self.sha1,
            placement: Placement {
                static_base: self.static_base,
                runtime_base: self.static_base,
                mapping_spans: spans,
            },
        })
    }

    pub(super) fn command(
        &self,
        adapter: &Path,
        endpoint: &str,
        runtime_base: Option<u64>,
        timeout_ms: u64,
        max_events: usize,
        on_close: &str,
    ) -> Command {
        let mut cmd = Command::new(adapter);
        cmd.arg("--connect")
            .arg(endpoint)
            .arg("--image")
            .arg(&self.image_path)
            .arg("--isa")
            .arg(self.isa_flag)
            .arg("--abi")
            .arg(self.abi_flag)
            .arg("--format")
            .arg(self.format_flag)
            .arg("--static-base")
            .arg(format!("{:#x}", self.static_base))
            .arg("--expect-sha1")
            .arg(self.sha1.to_string())
            .arg("--timeout-ms")
            .arg(timeout_ms.to_string())
            .arg("--max-events")
            .arg(max_events.to_string())
            .arg("--on-close")
            .arg(on_close);
        if let Some(rb) = runtime_base {
            cmd.arg("--runtime-base").arg(format!("{rb:#x}"));
        }
        for s in &self.exec_spans {
            cmd.arg("--exec-span")
                .arg(format!("{:#x}:{:#x}:{:#x}", s.file_offset, s.static_va, s.len));
        }
        cmd
    }

    fn resolve_addr(&self, selector: &str, index: Option<&mut WorkspaceSession>) -> Result<u64, String> {
        if let Some(hex) = selector.strip_prefix("0x").or_else(|| selector.strip_prefix("0X")) {
            return u64::from_str_radix(hex, 16)
                .map_err(|_| format!("invalid hex address {selector:?}"));
        }
        if let Ok(obj) = object::File::parse(&*self.raw_bytes) {
            for sym in obj.symbols().chain(obj.dynamic_symbols()) {
                if sym.is_definition() && sym.name().ok() == Some(selector) {
                    return Ok(sym.address());
                }
            }
        }
        if let Some(session) = index {
            let at = ir_workbench::coord_from_pc(session.select_entry(selector, None)?);
            return Ok(at.addr);
        }
        Err(format!("cannot resolve GDB probe selector {selector:?}"))
    }

    fn parse_probe(&self, s: &str, index: Option<&mut WorkspaceSession>) -> Result<ProbeSpec, String> {
        let (kind, rest) = s
            .split_once(':')
            .ok_or_else(|| format!("probe requires KIND:SELECTOR: {s:?}"))?;
        if kind == "watch" {
            return Err("GDB adapter does not advertise hardware watchpoint support".into());
        }
        let mut parts = rest.split(':');
        let selector = parts.next().filter(|p| !p.is_empty()).ok_or("probe missing selector")?;
        let addr = self.resolve_addr(selector, index)?;
        let mut ctx = 0u32;
        let mut projections = Vec::new();
        let mut transfer_kind = TransferKind::IndirectCall;
        for modifier in parts {
            match modifier {
                "arm" if self.target.profile().isa() == arch_common::Isa::Gba => ctx = 0,
                "thumb" if self.target.profile().isa() == arch_common::Isa::Gba => ctx = 1,
                "jump" if kind == "transfer" => transfer_kind = TransferKind::IndirectJump,
                "direct" if kind == "transfer" => transfer_kind = TransferKind::DirectCall,
                "call" if kind == "transfer" => transfer_kind = TransferKind::IndirectCall,
                m if m.starts_with("regs=") => {
                    let names = &m[5..];
                    let mut regs = Vec::new();
                    for name in names.split(',') {
                        let reg = (0..68)
                            .map(ir_core::ast::RegId)
                            .find(|&r| self.target.bank().name(r) == Some(name))
                            .ok_or_else(|| format!("unknown register {name:?} for {}", self.target.profile().isa()))?;
                        regs.push(reg);
                    }
                    projections.push(Projection::Regs(regs));
                }
                other => return Err(format!("unsupported GDB probe modifier {other:?}")),
            }
        }
        let coord = Coord { context: ctx, addr };
        let trigger = match kind {
            "exec" => Trigger::Exec(coord),
            "call" => Trigger::CallBoundary(coord),
            "transfer" => {
                projections.push(Projection::TransferTarget);
                Trigger::Transfer {
                    at: coord,
                    kind: transfer_kind,
                }
            }
            other => return Err(format!("unknown probe kind {other:?}")),
        };
        Ok(ProbeSpec {
            trigger,
            projections,
            mode: ProbeMode::Stream,
        })
    }
}

pub(super) struct GdbRunArgs {
    pub endpoint: String,
    pub runtime_base: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub on_close: String,
    pub adapter: Option<PathBuf>,
}

pub(super) fn run_probe(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    mut index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    trace_out: Option<&str>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    if !observe.watches.is_empty() {
        return Err("GDB adapter does not advertise hardware watchpoint support".into());
    }
    let timeout_ms = bounded(gdb.timeout_ms, DEFAULT_GDB_TIMEOUT_MS, MAX_GDB_TIMEOUT_MS, "timeout_ms")?;
    let max_events = bounded(observe.max_events, 1024, MAX_EVENTS, "max_events")?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let cmd = target.command(
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        max_events,
        &gdb.on_close,
    );
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
    let mut specs = Vec::new();
    for raw in &observe.probes {
        specs.push(target.parse_probe(raw, index.as_deref_mut())?);
    }
    if specs.len() > MAX_PROBES {
        return Err(format!("probe count {} exceeds {MAX_PROBES}", specs.len()));
    }
    for spec in specs {
        proc.machine().install(spec).map_err(|e| e.to_string())?;
    }
    let stop = proc.machine().run(RunUntil::Exit).map_err(|e| e.to_string())?;
    let events = proc.machine().drain_events().map_err(|e| e.to_string())?;
    let contract = proc.machine().contract().clone();
    let objects = proc.machine().loaded_objects().to_vec();
    let _ = proc.close_and_reap();
    let recording = Recording::with_objects(contract, objects, events, stop, TruncationReason::EventLimit);
    if let Some(path) = trace_out {
        let text = ir_workbench::to_ir_trace_v2_json(&recording).map_err(|e| e.to_string())?;
        let mut file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("{path}: {e}"))?;
        writeln!(file, "{text}").map_err(|e| e.to_string())?;
    }
    let _ = Address { context: ContextId(0), pc: 0 };
    if let Some(elf) = target.elf.as_ref() {
        render::write_probe(&recording, elf, format, out)
    } else {
        let complete = recording.completeness == Completeness::Complete;
        if format == Format::Json {
            let val = serde_json::json!({
                "image_sha1": recording.contract.sha1.to_string(),
                "arch": recording.contract.target.profile().isa().as_str(),
                "stop": {
                    "location": match recording.stop.location {
                        TargetAddr::Module(c) => serde_json::json!({"kind": "Module", "coord": {"context": c.context, "addr": c.addr}}),
                        TargetAddr::External { context, addr } => serde_json::json!({"kind": "External", "context": context, "addr": addr}),
                    },
                    "reason": render::stop(recording.contract.target, recording.stop.reason),
                    "epoch": recording.stop.epoch.0,
                    "steps": recording.stop.steps,
                },
                "complete": complete,
                "event_count": recording.events.len(),
                "events": recording.events.iter().map(|e| serde_json::json!({
                    "epoch": e.epoch.0,
                    "probe_id": e.probe_id.0,
                    "payload": render::payload(recording.contract.target, &e.payload),
                })).collect::<Vec<_>>(),
            });
            writeln!(out, "{}", serde_json::to_string(&val).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        } else {
            writeln!(
                out,
                "GDB probe complete={complete} events={} stop={}",
                recording.events.len(),
                render::stop_reason_label(recording.stop.reason)
            )
            .map_err(|e| e.to_string())
        }
    }
}

pub(super) fn run_diverge(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    mut index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    endpoint_b: &str,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    if !observe.watches.is_empty() {
        return Err("GDB adapter does not advertise hardware watchpoint support".into());
    }
    let timeout_ms = bounded(gdb.timeout_ms, DEFAULT_GDB_TIMEOUT_MS, MAX_GDB_TIMEOUT_MS, "timeout_ms")?;
    let max_events = bounded(observe.max_events, 1024, MAX_EVENTS, "max_events")?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let mut specs = Vec::new();
    for raw in &observe.probes {
        specs.push(target.parse_probe(raw, index.as_deref_mut())?);
    }
    if specs.len() > MAX_PROBES {
        return Err(format!("probe count {} exceeds {MAX_PROBES}", specs.len()));
    }
    let collect = |ep: &str| -> Result<Recording, String> {
        let cmd = target.command(&adapter, ep, gdb.runtime_base, timeout_ms, max_events, &gdb.on_close);
        let deadline = Instant::now() + Duration::from_millis(timeout_ms);
        let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
        for spec in &specs {
            proc.machine().install(spec.clone()).map_err(|e| e.to_string())?;
        }
        let stop = proc.machine().run(RunUntil::Exit).map_err(|e| e.to_string())?;
        let events = proc.machine().drain_events().map_err(|e| e.to_string())?;
        let contract = proc.machine().contract().clone();
        let objects = proc.machine().loaded_objects().to_vec();
        let _ = proc.close_and_reap();
        Ok(Recording::with_objects(contract, objects, events, stop, TruncationReason::EventLimit))
    };
    let rec_a = collect(&gdb.endpoint)?;
    let rec_b = collect(endpoint_b)?;
    let comparison = ir_runtime::engines::find_divergence(&rec_a, &rec_b);
    let divergence = match comparison {
        ir_runtime::engines::Comparison::Diverged(d) => Some(d),
        ir_runtime::engines::Comparison::Equal | ir_runtime::engines::Comparison::Inconclusive(_) => None,
    };
    let event_a = divergence.and_then(|d| rec_a.events.get(d.raw_index_a.unwrap_or(d.index)).cloned());
    let event_b = divergence.and_then(|d| rec_b.events.get(d.raw_index_b.unwrap_or(d.index)).cloned());
    let run = DivergeRun {
        arch: target.target,
        divergence,
        events_a: rec_a.events.len(),
        events_b: rec_b.events.len(),
        stop_a: rec_a.stop,
        stop_b: rec_b.stop,
        event_a,
        event_b,
    };
    if let Some(elf) = target.elf.as_ref() {
        render::write_divergence(&run, elf, format, out)
    } else if format == Format::Json {
        writeln!(
            out,
            "{}",
            serde_json::json!({
                "status": match comparison {
                    ir_runtime::engines::Comparison::Diverged(_) => "Divergence",
                    ir_runtime::engines::Comparison::Equal => "NoDivergence",
                    ir_runtime::engines::Comparison::Inconclusive(_) => "Inconclusive",
                },
                "events_a": run.events_a,
                "events_b": run.events_b,
                "stop_a": render::stop(run.arch, run.stop_a.reason),
                "stop_b": render::stop(run.arch, run.stop_b.reason),
            })
        )
        .map_err(|e| e.to_string())
    } else {
        let status = match comparison {
            ir_runtime::engines::Comparison::Diverged(_) => "Divergence",
            ir_runtime::engines::Comparison::Equal => "NoDivergence",
            ir_runtime::engines::Comparison::Inconclusive(_) => "Inconclusive",
        };
        writeln!(
            out,
            "GDB diverge {status} events_a={} events_b={} stop_a={} stop_b={}",
            run.events_a,
            run.events_b,
            render::stop_reason_label(run.stop_a.reason),
            render::stop_reason_label(run.stop_b.reason),
        )
        .map_err(|e| e.to_string())
    }
}

pub(super) fn run_return_check(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    entry_selector: &str,
    format: Format,
    out: &mut impl Write,
) -> Result<std::process::ExitCode, String> {
    let timeout_ms = bounded(gdb.timeout_ms, DEFAULT_GDB_TIMEOUT_MS, MAX_GDB_TIMEOUT_MS, "timeout_ms")?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let entry_addr = target.resolve_addr(entry_selector, None)?;
    let cmd = target.command(
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        1024,
        &gdb.on_close,
    );
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
    let id = proc
        .machine()
        .install(ProbeSpec {
            trigger: Trigger::Exec(Coord { context: 0, addr: entry_addr }),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .map_err(|e| e.to_string())?;
    let hit = proc.machine().run(RunUntil::Trigger(id)).map_err(|e| e.to_string())?;
    let _ = proc.machine().remove(id);
    if hit.reason != StopReason::ProbeHit(id) {
        let _ = proc.close_and_reap();
        return Err(format!("did not reach entry {entry_addr:#x}: {:?}", hit.reason));
    }
    let ret_stop = proc.machine().run(RunUntil::Return(ReturnGoal::Abi)).map_err(|e| e.to_string())?;
    let _ = proc.close_and_reap();
    let status = match ret_stop.reason {
        StopReason::Returned(_) => "Returned",
        StopReason::StepLimit
        | StopReason::ProbeHit(_)
        | StopReason::Exited(_)
        | StopReason::Fault(_)
        | StopReason::ExternalBoundary(_)
        | StopReason::MissingMemorySpan(_) => "StoppedAtBoundary",
    };
    if format == Format::Json {
        writeln!(
            out,
            "{}",
            serde_json::json!({
                "status": status,
                "entry": format!("{entry_addr:#x}"),
                "stop": render::stop(target.target, ret_stop.reason),
            })
        )
        .map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "GDB {status} for {entry_addr:#x}").map_err(|e| e.to_string())?;
    }
    Ok(if status == "Returned" {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::from(2)
    })
}
