use std::{collections::BTreeMap, io::Write};

use ir_core::ast::{Bits, RegId};
use arch_common::MachineTarget;
use ir_protocol::{AddrSpan, Boundary, Completeness, Coord, EventPayload, FaultKind, ObservedVptr, ProbeSpec, Projection, ProjectionFailure, Recording, StopReason, TargetAddr, Trigger};
use ir_runtime::engines::{BoundaryKind, DifferentialReport};
use serde_json::{Value, json};

use super::{DiffRun, DivergeRun, ProbePlanOptions};
use ir_image::elf::Executable;
use crate::format::Format;

mod text;

fn name(arch: MachineTarget, reg: RegId) -> &'static str { arch.bank().name(reg).expect("validated register") }
fn tag(kind: impl std::fmt::Debug) -> String { format!("{kind:?}") }
fn coord(at: Coord) -> Value { json!({"context":at.context,"addr":at.addr}) }
fn span(s: AddrSpan) -> Value { json!({"start":s.start,"start_hex":format!("{:#x}", s.start),"len":s.len}) }
pub(super) fn arch_json(arch: MachineTarget) -> Value {
    let profile = arch.profile();
    json!({
        "isa": profile.isa().as_str(),
        "format": profile.format().as_str(),
        "abi": arch.abi_id().as_str(),
        "endian": match profile.endian() {
            ir_core::ast::Endian::Little => "le",
            ir_core::ast::Endian::Big => "be",
        },
        "pointer_width": profile.register_pointer_width().bits(),
    })
}
pub(super) fn stop_reason_label(reason: StopReason) -> String {
    match reason {
        StopReason::Returned(_) => "returned".into(),
        StopReason::ExternalBoundary(_) => "external_boundary".into(),
        StopReason::Fault(FaultKind::Signal(sig)) => format!("signal:{sig}"),
        StopReason::Fault(FaultKind::Trap(ir_core::ast::TrapReason::Arch(code))) => format!("trap_arch:{code}"),
        StopReason::Fault(FaultKind::Trap(_)) => "trap".into(),
        StopReason::Fault(FaultKind::MissingRegister(_)) => "missing_register".into(),
        StopReason::Fault(FaultKind::RegisterWidth(_)) => "register_width".into(),
        StopReason::Fault(FaultKind::ReadOnlyMemory(_)) => "read_only_memory".into(),
        StopReason::Fault(FaultKind::MisalignedMemory(_)) => "misaligned_memory".into(),
        StopReason::Fault(FaultKind::Syscall) => "syscall".into(),
        StopReason::Fault(FaultKind::UnmodeledOp) => "unmodeled_op".into(),
        StopReason::Fault(FaultKind::InvalidAddress) => "invalid_address".into(),
        StopReason::Fault(FaultKind::ReturnAddressMismatch) => "return_address_mismatch".into(),
        StopReason::MissingMemorySpan(_) => "missing_memory_span".into(),
        StopReason::Exited(code) => format!("exited:{code}"),
        StopReason::StepLimit => "step_limit".into(),
        StopReason::ProbeHit(_) => "probe_hit".into(),
        StopReason::Interrupted => "interrupted".into(),
        StopReason::SignalStop(sig) => format!("gdb_signal:{sig}"),
    }
}
fn target(t: TargetAddr) -> Value {
    match t {
        TargetAddr::Module(at) => json!({"kind":"Module","coord":coord(at)}),
        TargetAddr::External { context, addr } => json!({"kind":"External","context":context,"addr":addr}),
    }
}
fn vptr(t: ObservedVptr) -> Value {
    match t {
        ObservedVptr::Module(addr) => json!({"kind":"Module","addr":addr}),
        ObservedVptr::External(addr) => json!({"kind":"External","addr":addr}),
    }
}
fn reg_bits(arch: MachineTarget, regs: &BTreeMap<RegId, Bits>) -> Value {
    Value::Object(regs.iter().map(|(&reg, value)| (name(arch, reg).to_owned(), json!({"bits":value.width().bits(),"value":value.to_string()}))).collect())
}
fn fault(arch: MachineTarget, fault: FaultKind) -> Value {
    match fault {
        FaultKind::Trap(ir_core::ast::TrapReason::Arch(code)) => json!({"kind":"Trap","reason":"Arch","code":code}),
        FaultKind::Trap(reason) => json!({"kind":"Trap","reason":tag(reason)}),
        FaultKind::Signal(signal) => json!({"kind":"Signal","signal":signal}),
        FaultKind::MissingRegister(reg) => json!({"kind":"MissingRegister","reg":name(arch, reg)}),
        FaultKind::RegisterWidth(reg) => json!({"kind":"RegisterWidth","reg":name(arch, reg)}),
        FaultKind::ReadOnlyMemory(s) => json!({"kind":"ReadOnlyMemory","span":span(s)}),
        FaultKind::MisalignedMemory(s) => json!({"kind":"MisalignedMemory","span":span(s)}),
        other @ (FaultKind::Syscall | FaultKind::UnmodeledOp | FaultKind::InvalidAddress | FaultKind::ReturnAddressMismatch) =>
            json!({"kind":tag(other)}),
    }
}
fn boundary(arch: MachineTarget, kind: BoundaryKind) -> Value {
    match kind {
        BoundaryKind::MissingMemorySpan(s) => json!({"kind":"MissingMemorySpan","span":span(s)}),
        BoundaryKind::ExternalCall(t) => json!({"kind":"ExternalCall","target":target(t)}),
        BoundaryKind::ExternalJump(t) => json!({"kind":"ExternalJump","target":target(t)}),
        BoundaryKind::UnmappedCode(t) => json!({"kind":"UnmappedCode","target":target(t)}),
        BoundaryKind::HostOp(at) => json!({"kind":"HostOp","coord":coord(at)}),
        BoundaryKind::Interrupt(t) => json!({"kind":"Interrupt","target":target(t)}),
        BoundaryKind::Syscall(at) => json!({"kind":"Syscall","coord":coord(at)}),
        BoundaryKind::UnmodeledOp(at) => json!({"kind":"UnmodeledOp","coord":coord(at)}),
        BoundaryKind::Fault(f) => json!({"kind":"Fault","fault":fault(arch, f)}),
        BoundaryKind::StepLimit => json!({"kind":"StepLimit"}),
        BoundaryKind::Exited(code) => json!({"kind":"Exited","code":code}),
        BoundaryKind::ProbeHit(id) => json!({"kind":"ProbeHit","probe_id":id.0}),
        BoundaryKind::Interrupted => json!({"kind":"Interrupted"}),
        BoundaryKind::SignalStop(sig) => json!({"kind":"SignalStop","signal":sig,"numbering":"gdb"}),
    }
}
enum StopDetail {
    Returned(TargetAddr),
    Boundary(BoundaryKind),
}

fn stop_detail(reason: StopReason) -> StopDetail {
    StopDetail::Boundary(match reason {
        StopReason::Returned(t) => return StopDetail::Returned(t),
        StopReason::ExternalBoundary(b) => match b {
            Boundary::ExternalCall(t) => BoundaryKind::ExternalCall(t),
            Boundary::ExternalJump(t) => BoundaryKind::ExternalJump(t),
            Boundary::UnmappedCode(t) => BoundaryKind::UnmappedCode(t),
            Boundary::HostOp(at) => BoundaryKind::HostOp(at),
            Boundary::Interrupt(t) => BoundaryKind::Interrupt(t),
        },
        StopReason::Fault(f) => BoundaryKind::Fault(f),
        StopReason::MissingMemorySpan(s) => BoundaryKind::MissingMemorySpan(s),
        StopReason::Exited(code) => BoundaryKind::Exited(code),
        StopReason::StepLimit => BoundaryKind::StepLimit,
        StopReason::ProbeHit(id) => BoundaryKind::ProbeHit(id),
        StopReason::Interrupted => BoundaryKind::Interrupted,
        StopReason::SignalStop(sig) => BoundaryKind::SignalStop(sig),
    })
}

pub(super) fn stop(arch: MachineTarget, reason: StopReason) -> Value {
    match stop_detail(reason) {
        StopDetail::Returned(t) => json!({"kind":"Returned","target":target(t)}),
        StopDetail::Boundary(kind) if matches!(reason, StopReason::ExternalBoundary(_)) =>
            json!({"kind":"ExternalBoundary","boundary":boundary(arch, kind)}),
        StopDetail::Boundary(kind) => boundary(arch, kind),
    }
}

fn probe_spec(arch: MachineTarget, p: &ProbeSpec) -> Value {
    let trigger = match p.trigger {
        Trigger::Exec(at) => json!({"kind":"Exec","coord":coord(at)}),
        Trigger::CallBoundary(at) => json!({"kind":"CallBoundary","coord":coord(at)}),
        Trigger::Transfer { at, kind } => json!({"kind":"Transfer","coord":coord(at),"transfer_kind":tag(kind)}),
        Trigger::MemAccess { span: s, access } => json!({"kind":"MemAccess","span":span(s),"access":tag(access)}),
    };
    let projections: Vec<_> = p.projections.iter().map(|p| match p {
        Projection::Count => json!({"kind":"Count"}),
        Projection::TransferTarget => json!({"kind":"TransferTarget"}),
        Projection::WriteDelta => json!({"kind":"WriteDelta"}),
        Projection::Regs(regs) => json!({"kind":"Regs","regs":regs.iter().map(|&r| name(arch,r)).collect::<Vec<_>>()}),
        Projection::ReceiverVptr { reg, offset, vptr_offset } => json!({"kind":"ReceiverVptr","reg":name(arch,*reg),"offset":offset,"vptr_offset":vptr_offset}),
        Projection::MemSlice { base, offset, len } => json!({"kind":"MemSlice","base":name(arch,*base),"offset":offset,"len":len}),
    }).collect();
    json!({"trigger":trigger,"projections":projections,"mode":tag(p.mode)})
}

fn delta_json(delta: &ir_protocol::WriteDelta) -> Value {
    json!({"old_bytes":delta.old_bytes,"new_bytes":delta.new_bytes})
}

fn function(elf: &Executable, at: Coord) -> Option<(&str, u64)> {
    let pc = elf.base.checked_add(at.addr)?;
    let key = ir_core::provenance::Address { pc, ..at.into() };
    let (&entry, (name, _)) = elf.functions.range(..=key).next_back()?;
    let offset = pc.checked_sub(entry.pc)?;
    (entry.context == key.context && (offset == 0 || offset < elf.extent(entry)?)).then_some((name, offset))
}

pub(super) fn payload(arch: MachineTarget, e: &EventPayload) -> Value {
    match e {
        EventPayload::Hit { coord: at, regs } => json!({"kind":"Hit","coord":coord(*at),"regs":reg_bits(arch,regs)}),
        EventPayload::RegCapture { location, regs } => json!({"kind":"RegCapture","location":target(*location),"regs":reg_bits(arch,regs)}),
        EventPayload::Transfer { src, dst, kind, vptr: vp, vptr_offset, owner } => json!({"kind":"Transfer","src":coord(*src),"dst":target(*dst),
            "transfer_kind":tag(kind),"vptr":vp.map(vptr),"vptr_offset":vptr_offset,"owner":owner.map(coord)}),
        EventPayload::CallSample { site, callee, regs, return_reg, owner } => json!({"kind":"CallSample","site":coord(*site),"callee":target(*callee),
            "regs":regs.iter().map(|(&reg,&value)| (name(arch,reg),value)).collect::<BTreeMap<_,_>>(),"return_reg":return_reg,"owner":owner.map(coord)}),
        EventPayload::VptrSample { site, receiver_addr, vptr: vp, vptr_offset, vptr_at_load, owner } => json!({"kind":"VptrSample","site":coord(*site),
            "receiver_addr":receiver_addr,"vptr":vptr(*vp),"vptr_offset":vptr_offset,"vptr_at_load":vptr_at_load,"owner":owner.map(coord)}),
        EventPayload::MemAccess { coord: at, addr, width, kind, delta } => json!({"kind":"MemAccess","coord":coord(*at),"addr":addr,
            "width":width,"access":tag(kind),"delta":delta.as_ref().map(delta_json)}),
        EventPayload::WatchHit { stop_location, watched, trigger, delta } => json!({"kind":"WatchHit","stop_location":target(*stop_location),
            "watched":span(*watched),"trigger":tag(trigger),"delta":delta.as_ref().map(delta_json)}),
        EventPayload::Snapshot { id, state, note } => json!({"kind":"Snapshot","id":id,"location":target(state.location),"regs":reg_bits(arch,&state.regs),
            "mem":state.mem.segments().map(|(start,s)| json!({"start":start,"writable":s.writable,"bytes":s.bytes})).collect::<Vec<_>>(),"note":note}),
        EventPayload::ProjectionOmitted { location, failure } => json!({"kind":"ProjectionOmitted","location":target(*location),"failure":match failure {
            ProjectionFailure::MissingRegister(r) => json!({"kind":"MissingRegister","reg":name(arch,*r)}),
            ProjectionFailure::MissingMemorySpan(s) => json!({"kind":"MissingMemorySpan","span":span(*s)}),
            ProjectionFailure::InvalidAddress(a) => json!({"kind":"InvalidAddress","addr":a}),
            ProjectionFailure::CaptureTooLarge => json!({"kind":"CaptureTooLarge"}),
        }}),
        EventPayload::Stop { location, reason } => json!({"kind":"Stop","location":target(*location),"reason":stop(arch, *reason)}),
        EventPayload::ObjectMapped { object } => json!({"kind":"ObjectMapped","id":object.id.0,"digest":object.digest.to_string(),"runtime_base":object.runtime_base,"name":object.name}),
    }
}

fn json_line(out: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *out, value).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

pub(super) fn write_plan(arch: MachineTarget, specs: &[ProbeSpec], index: &ir_index::Index, options: &ProbePlanOptions,
    format: Format, out: &mut impl Write) -> Result<(), String>
{
    if format == Format::Json {
        let probes: Vec<_> = specs.iter().map(|p| probe_spec(arch, p)).collect();
        return json_line(out, &json!({"probes":probes}));
    }
    text::plan(arch, specs, index, options, out).map_err(|e| e.to_string())
}

pub(crate) fn write_probe_with(
    report: &Recording,
    symbol: &dyn Fn(Coord) -> Option<(String, u64)>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let Recording { contract, attestation, stop: stopped, events, completeness, .. } = report;
    let complete = *completeness == Completeness::Complete;
    let attributed = attestation.evidence_level.allows_attribution() && attestation.code_generation.is_initial();
    if format == Format::Json {
        let event_json: Vec<_> = events.iter().map(|e| {
            let mut data = payload(contract.target, &e.payload);
            // A watch stop gives context, not proof of the issuing instruction.
            if let EventPayload::WatchHit { stop_location: TargetAddr::Module(at), .. } = &e.payload
                && let Some((name, _)) = symbol(*at)
            {
                data["stop_function"] = Value::from(name);
            }
            json!({"epoch":e.epoch.0,"probe_id":e.probe_id.0,"payload":data})
        }).collect();
        return json_line(out, &json!({"image_sha1":contract.sha1.to_string(),"image_identity_role":if attributed { "verified" } else { "bound_base_image" },
            "evidence_level":attestation.evidence_level.as_str(),"code_generation":attestation.code_generation.0,
            "attestation":{"evidence_level":attestation.evidence_level.as_str(),"code_generation":attestation.code_generation.0,
                "verified_bytes":attestation.verified_bytes,"total_exec_bytes":attestation.total_exec_bytes,"detail":attestation.detail},
            "arch":contract.target.profile().isa().as_str(),
            "placement":{"static_base":contract.placement.static_base,"runtime_base":contract.placement.runtime_base,
                "mapping_spans":contract.placement.mapping_spans.iter().copied().map(span).collect::<Vec<_>>()},
            "stop":{"location":target(stopped.location),"reason":stop(contract.target, stopped.reason),"epoch":stopped.epoch.0,"steps":stopped.steps},
            "complete":complete,"event_count":events.len(),"events":event_json}));
    }
    text::probe_with(report, symbol, out).map_err(|e| e.to_string())
}

pub(crate) fn write_probe(report: &Recording, elf: &Executable, format: Format, out: &mut impl Write) -> Result<(), String> {
    write_probe_with(report, &|at| function(elf, at).map(|(n, off)| (n.to_owned(), off)), format, out)
}

fn chase_json(ends: &[ir_protocol::ChaseEnd]) -> Vec<Value> {
    use ir_protocol::ChaseEnd;
    ends.iter().map(|end| match end {
        ChaseEnd::Null => json!({"kind":"Null"}),
        ChaseEnd::DepthLimit => json!({"kind":"DepthLimit"}),
        ChaseEnd::Unavailable(addr) => json!({"kind":"Unavailable","addr":addr}),
    }).collect()
}

pub(super) fn diff_exit_code(report: &DifferentialReport) -> std::process::ExitCode {
    match report {
        DifferentialReport::ExactMatch { .. } => std::process::ExitCode::SUCCESS,
        DifferentialReport::Mismatch { .. } => std::process::ExitCode::from(1),
        DifferentialReport::StoppedAtBoundary { .. } => std::process::ExitCode::from(2),
    }
}

pub(crate) fn write_diff_with(
    run: &DiffRun,
    symbol: &dyn Fn(Coord) -> Option<(String, u64)>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let arch = run.arch;
    let report = &run.report;
    if format == Format::Json {
        let value = match report {
            DifferentialReport::ExactMatch { chase_ends, checked_regs, checked_spans, mem_bytes_checked, live_steps, ir_steps } =>
                json!({"status":"ExactMatch","chase_ends":chase_json(chase_ends),"checked_regs":checked_regs.iter().map(|&reg| name(arch,reg)).collect::<Vec<_>>(),
                    "checked_spans":checked_spans.iter().copied().map(span).collect::<Vec<_>>(),"mem_bytes_checked":mem_bytes_checked,"native_single_steps":live_steps,"ir_steps":ir_steps}),
            DifferentialReport::Mismatch { chase_ends, reg_diffs, mem_diffs } => json!({"status":"Mismatch","chase_ends":chase_json(chase_ends),
                "reg_diffs":reg_diffs.iter().map(|r| json!({"reg":name(arch,r.reg),"live":r.live.to_string(),"ir":r.ir.to_string()})).collect::<Vec<_>>(),
                "mem_diffs":mem_diffs.iter().map(|m| json!({"addr":m.addr,"addr_hex":format!("{:#x}", m.addr),"live":m.live,"ir":m.ir})).collect::<Vec<_>>()}),
            DifferentialReport::StoppedAtBoundary { side, kind } => json!({"status":"StoppedAtBoundary","side":tag(side),"boundary":boundary(arch,*kind)}),
        };
        return json_line(out, &value);
    }
    text::diff_with(run, symbol, out).map_err(|e| e.to_string())
}

pub(crate) fn write_diff(run: &DiffRun, elf: &Executable, format: Format, out: &mut impl Write) -> Result<(), String> {
    write_diff_with(run, &|at| function(elf, at).map(|(n, off)| (n.to_owned(), off)), format, out)
}

pub(crate) fn write_divergence_with(
    report: &DivergeRun,
    symbol: &dyn Fn(Coord) -> Option<(String, u64)>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let DivergeRun { arch, divergence, events_a, events_b, event_a, event_b, stop_a, stop_b } = report;
    if format == Format::Json {
        return json_line(out, &json!({"status":if divergence.is_some() { "Divergence" } else { "NoDivergence" },
            "divergence":divergence.map(|d| json!({"index":d.index,"epoch_a":d.epoch_a.map(|e| e.0),"epoch_b":d.epoch_b.map(|e| e.0),
                "location":target(d.location),"kind":tag(d.kind),"event_a":event_a.as_ref().map(|e| payload(*arch,&e.payload)),
                "event_b":event_b.as_ref().map(|e| payload(*arch,&e.payload))})),"events_a":events_a,"events_b":events_b,
                "stop_a":stop(*arch,stop_a.reason),"stop_b":stop(*arch,stop_b.reason)}));
    }
    text::divergence_with(report, symbol, out).map_err(|e| e.to_string())
}

pub(crate) fn write_divergence(report: &DivergeRun, elf: &Executable, format: Format, out: &mut impl Write) -> Result<(), String> {
    write_divergence_with(report, &|at| function(elf, at).map(|(n, off)| (n.to_owned(), off)), format, out)
}
