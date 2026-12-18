use std::{collections::BTreeMap, io::Write};

use ir_core::ast::{Bits, RegId};
use ir_runtime::{AddrSpan, Arch, Boundary, Coord, EventPayload, FaultKind, ObservedVptr, ProbeSpec, Projection, ProjectionFailure, StopReason, TargetAddr, Trigger, engines::{BoundaryKind, DifferentialReport}};
use serde_json::{Value, json};

use super::{DivergeRun, ProbeRun};
use crate::format::Format;

fn name(arch: Arch, reg: RegId) -> &'static str { arch.register_name(reg).expect("validated register") }
fn tag(kind: impl std::fmt::Debug) -> String { format!("{kind:?}") }
fn coord(at: Coord) -> Value { json!({"context":at.context,"addr":at.addr}) }
fn span(s: AddrSpan) -> Value { json!({"start":s.start,"len":s.len}) }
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
fn reg_bits(arch: Arch, regs: &BTreeMap<RegId, Bits>) -> Value {
    Value::Object(regs.iter().map(|(&reg, value)| (name(arch, reg).to_owned(), json!({"bits":value.width().bits(),"value":value.to_string()}))).collect())
}
fn fault(fault: FaultKind) -> Value {
    match fault {
        FaultKind::Trap(reason) => json!({"kind":"Trap","reason":tag(reason)}),
        FaultKind::MissingRegister(reg) => json!({"kind":"MissingRegister","reg":name(Arch::X86_64, reg)}),
        FaultKind::RegisterWidth(reg) => json!({"kind":"RegisterWidth","reg":name(Arch::X86_64, reg)}),
        FaultKind::ReadOnlyMemory(s) => json!({"kind":"ReadOnlyMemory","span":span(s)}),
        FaultKind::MisalignedMemory(s) => json!({"kind":"MisalignedMemory","span":span(s)}),
        other @ (FaultKind::Syscall | FaultKind::UnmodeledOp | FaultKind::InvalidAddress | FaultKind::ReturnAddressMismatch) =>
            json!({"kind":tag(other)}),
    }
}
fn boundary(kind: BoundaryKind) -> Value {
    match kind {
        BoundaryKind::MissingMemorySpan(s) => json!({"kind":"MissingMemorySpan","span":span(s)}),
        BoundaryKind::ExternalCall(t) => json!({"kind":"ExternalCall","target":target(t)}),
        BoundaryKind::ExternalJump(t) => json!({"kind":"ExternalJump","target":target(t)}),
        BoundaryKind::UnmappedCode(t) => json!({"kind":"UnmappedCode","target":target(t)}),
        BoundaryKind::HostOp(at) => json!({"kind":"HostOp","coord":coord(at)}),
        BoundaryKind::Syscall(at) => json!({"kind":"Syscall","coord":coord(at)}),
        BoundaryKind::UnmodeledOp(at) => json!({"kind":"UnmodeledOp","coord":coord(at)}),
        BoundaryKind::Fault(f) => json!({"kind":"Fault","fault":fault(f)}),
        BoundaryKind::StepLimit => json!({"kind":"StepLimit"}),
        BoundaryKind::Exited(code) => json!({"kind":"Exited","code":code}),
        BoundaryKind::ProbeHit(id) => json!({"kind":"ProbeHit","probe_id":id.0}),
    }
}
fn stop(reason: StopReason) -> Value {
    match reason {
        StopReason::Returned(t) => json!({"kind":"Returned","target":target(t)}),
        StopReason::ExternalBoundary(b) => json!({"kind":"ExternalBoundary","boundary":boundary(match b {
            Boundary::ExternalCall(t) => BoundaryKind::ExternalCall(t), Boundary::ExternalJump(t) => BoundaryKind::ExternalJump(t),
            Boundary::UnmappedCode(t) => BoundaryKind::UnmappedCode(t), Boundary::HostOp(at) => BoundaryKind::HostOp(at),
        })}),
        StopReason::Fault(f) => boundary(BoundaryKind::Fault(f)),
        StopReason::MissingMemorySpan(s) => boundary(BoundaryKind::MissingMemorySpan(s)),
        StopReason::Exited(code) => boundary(BoundaryKind::Exited(code)),
        StopReason::StepLimit => boundary(BoundaryKind::StepLimit),
        StopReason::ProbeHit(id) => boundary(BoundaryKind::ProbeHit(id)),
    }
}

pub(super) fn probe_spec(arch: Arch, p: &ProbeSpec) -> Value {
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

fn payload(arch: Arch, e: &EventPayload) -> Value {
    match e {
        EventPayload::Hit { coord: at, regs } => json!({"kind":"Hit","coord":coord(*at),"regs":reg_bits(arch,regs)}),
        EventPayload::RegCapture { coord: at, regs } => json!({"kind":"RegCapture","coord":coord(*at),"regs":reg_bits(arch,regs)}),
        EventPayload::Transfer { src, dst, kind, vptr: vp, vptr_offset, owner } => json!({"kind":"Transfer","src":coord(*src),"dst":target(*dst),
            "transfer_kind":tag(kind),"vptr":vp.map(vptr),"vptr_offset":vptr_offset,"owner":owner.map(coord)}),
        EventPayload::CallSample { site, callee, regs, return_reg, owner } => json!({"kind":"CallSample","site":coord(*site),"callee":target(*callee),
            "regs":regs.iter().map(|(&reg,&value)| (name(arch,reg),value)).collect::<BTreeMap<_,_>>(),"return_reg":return_reg,"owner":owner.map(coord)}),
        EventPayload::VptrSample { site, receiver_addr, vptr: vp, vptr_offset, vptr_at_load, owner } => json!({"kind":"VptrSample","site":coord(*site),
            "receiver_addr":receiver_addr,"vptr":vptr(*vp),"vptr_offset":vptr_offset,"vptr_at_load":vptr_at_load,"owner":owner.map(coord)}),
        EventPayload::MemAccess { coord: at, addr, width, kind, old_bytes, new_bytes } => json!({"kind":"MemAccess","coord":coord(*at),"addr":addr,
            "width":width,"access":tag(kind),"old_bytes":old_bytes,"new_bytes":new_bytes}),
        EventPayload::Snapshot { id, state, note } => json!({"kind":"Snapshot","id":id,"coord":coord(state.coord),"regs":reg_bits(arch,&state.regs),
            "mem":state.mem.segments().map(|(start,s)| json!({"start":start,"writable":s.writable,"bytes":s.bytes})).collect::<Vec<_>>(),"note":note}),
        EventPayload::ProjectionOmitted { coord: at, failure } => json!({"kind":"ProjectionOmitted","coord":coord(*at),"failure":match failure {
            ProjectionFailure::MissingRegister(r) => json!({"kind":"MissingRegister","reg":name(arch,*r)}),
            ProjectionFailure::MissingMemorySpan(s) => json!({"kind":"MissingMemorySpan","span":span(*s)}),
            ProjectionFailure::InvalidAddress(a) => json!({"kind":"InvalidAddress","addr":a}),
            ProjectionFailure::CaptureTooLarge => json!({"kind":"CaptureTooLarge"}),
        }}),
        EventPayload::Stop { coord: at, reason } => json!({"kind":"Stop","coord":coord(*at),"reason":stop(*reason)}),
    }
}

fn json_line(out: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *out, value).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

pub(crate) fn write_probe(report: &ProbeRun, format: Format, out: &mut impl Write) -> Result<(), String> {
    let ProbeRun { contract, stop: stopped, events } = report;
    let complete = stopped.reason != StopReason::StepLimit;
    if format == Format::Json {
        let event_json: Vec<_> = events.iter().map(|e| json!({"epoch":e.epoch.0,"probe_id":e.probe_id.0,"payload":payload(contract.arch,&e.payload)})).collect();
        return json_line(out, &json!({"image_sha1":contract.sha1.to_string(),"arch":contract.arch.isa(),
            "placement":{"static_base":contract.placement.static_base,"runtime_base":contract.placement.runtime_base,
                "mapping_spans":contract.placement.mapping_spans.iter().copied().map(span).collect::<Vec<_>>()},
            "stop":{"coord":coord(stopped.coord),"reason":stop(stopped.reason),"epoch":stopped.epoch.0,"steps":stopped.steps},
            "complete":complete,"event_count":events.len(),"events":event_json}));
    }
    writeln!(out, "{} at {:#x}: {} events{}; {:?}", contract.sha1, contract.placement.runtime_base, events.len(),
        if complete { "" } else { " (event limit)" }, stopped.reason).map_err(|e| e.to_string())?;
    for event in events {
        writeln!(out, "#{} probe {} {:?}", event.epoch.0, event.probe_id.0, event.payload).map_err(|e| e.to_string())?;
    }
    Ok(())
}

pub(crate) fn write_diff(report: &DifferentialReport, format: Format, out: &mut impl Write) -> Result<(), String> {
    if format == Format::Json {
        let value = match report {
            DifferentialReport::ExactMatch { checked_regs, checked_spans, mem_bytes_checked, live_steps, ir_steps } =>
                json!({"status":"ExactMatch","checked_regs":checked_regs.iter().map(|&reg| name(Arch::X86_64,reg)).collect::<Vec<_>>(),
                    "checked_spans":checked_spans.iter().copied().map(span).collect::<Vec<_>>(),"mem_bytes_checked":mem_bytes_checked,"live_steps":live_steps,"ir_steps":ir_steps}),
            DifferentialReport::Mismatch { reg_diffs, mem_diffs } => json!({"status":"Mismatch",
                "reg_diffs":reg_diffs.iter().map(|r| json!({"reg":name(Arch::X86_64,r.reg),"live":r.live.to_string(),"ir":r.ir.to_string()})).collect::<Vec<_>>(),
                "mem_diffs":mem_diffs.iter().map(|m| json!({"addr":m.addr,"live":m.live,"ir":m.ir})).collect::<Vec<_>>()}),
            DifferentialReport::StoppedAtBoundary { side, kind } => json!({"status":"StoppedAtBoundary","side":tag(side),"boundary":boundary(*kind)}),
        };
        return json_line(out, &value);
    }
    writeln!(out, "{report:?}").map_err(|e| e.to_string())
}

pub(crate) fn write_divergence(report: &DivergeRun, format: Format, out: &mut impl Write) -> Result<(), String> {
    let DivergeRun { divergence, events_a, events_b, event_a, event_b } = report;
    if format == Format::Json {
        return json_line(out, &json!({"status":if divergence.is_some() { "Divergence" } else { "NoDivergence" },
            "divergence":divergence.map(|d| json!({"index":d.index,"epoch_a":d.epoch_a.map(|e| e.0),"epoch_b":d.epoch_b.map(|e| e.0),
                "coord":coord(d.coord),"kind":tag(d.kind),"event_a":event_a.as_ref().map(|e| payload(Arch::X86_64,&e.payload)),
                "event_b":event_b.as_ref().map(|e| payload(Arch::X86_64,&e.payload))})),"events_a":events_a,"events_b":events_b}));
    }
    if let Some(d) = divergence {
        writeln!(out, "Divergence at event {} ({:#x}): {:?}", d.index, d.coord.addr, d.kind).map_err(|e| e.to_string())?;
        if let Some(e) = event_a { writeln!(out, "A: {:?}", e.payload).map_err(|e| e.to_string())?; }
        if let Some(e) = event_b { writeln!(out, "B: {:?}", e.payload).map_err(|e| e.to_string())?; }
        Ok(())
    } else { writeln!(out, "NoDivergence ({events_a} events vs {events_b})").map_err(|e| e.to_string()) }
}
