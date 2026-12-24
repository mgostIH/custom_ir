use std::{collections::BTreeMap, fmt::{self, Display}, io::{self, Write}};

use ir_core::ast::{Bits, RegId};
use arch_common::MachineTarget;
use ir_protocol::{
    AccessKind, AddrSpan, ChaseEnd, Completeness, Coord, EventPayload, FaultKind, MemoryOp,
    ObservedVptr, ProbeMode, ProbeSpec, Projection, ProjectionFailure, Recording, StopReason,
    TargetAddr, TransferKind, Trigger, WriteDelta,
};
use ir_runtime::engines::{BoundaryKind, DiffSide, DifferentialReport, DivergenceKind};
use ir_workbench::ProbePlanOptions;

use super::{DiffRun, DivergeRun, StopDetail, name, stop_detail};

fn escaped(value: &str) -> impl Display {
    fmt::from_fn(move |f| {
        let mut start = 0;
        for (i, ch) in value.match_indices(char::is_control) {
            f.write_str(&value[start..i])?;
            write!(f, "{}", ch.escape_default())?;
            start = i + ch.len();
        }
        f.write_str(&value[start..])
    })
}

fn coord(at: Coord) -> impl Display {
    fmt::from_fn(move |f| {
        if at.context != 0 {
            write!(f, "{}:", at.context)?;
        }
        write!(f, "{:#x}", at.addr)
    })
}

fn span(s: AddrSpan) -> impl Display {
    fmt::from_fn(move |f| write!(f, "{:#x}+{:#x}", s.start, s.len))
}

fn bits(value: &Bits) -> impl Display {
    fmt::from_fn(move |f| match value.as_biguint() {
        Some(wide) => write!(f, "{wide:#x}"),
        None => write!(f, "{:#x}", value.low_u64()),
    })
}

fn bytes(data: &[u8]) -> impl Display {
    fmt::from_fn(move |f| {
        for byte in data.iter().take(16) {
            write!(f, "{byte:02x}")?;
        }
        if data.len() > 16 {
            write!(f, "… ({} bytes)", data.len())?;
        }
        Ok(())
    })
}

fn delta(out: &mut impl Write, change: &Option<WriteDelta>) -> io::Result<()> {
    if let Some(change) = change {
        write!(out, " {} -> {}", bytes(&change.old_bytes), bytes(&change.new_bytes))?;
    }
    Ok(())
}

fn access(kind: AccessKind) -> &'static str {
    match kind {
        AccessKind::Read => "read",
        AccessKind::Write => "write",
        AccessKind::ReadWrite => "read/write",
    }
}

fn transfer(kind: TransferKind) -> &'static str {
    match kind {
        TransferKind::DirectCall => "direct call",
        TransferKind::IndirectCall => "indirect call",
        TransferKind::IndirectJump => "indirect jump",
    }
}

fn reg_list(out: &mut impl Write, arch: MachineTarget, regs: &[RegId]) -> io::Result<()> {
    for (i, &reg) in regs.iter().enumerate() {
        if i != 0 {
            write!(out, ", ")?;
        }
        write!(out, "{}", name(arch, reg))?;
    }
    Ok(())
}

fn projection(out: &mut impl Write, arch: MachineTarget, p: &Projection) -> io::Result<()> {
    match p {
        Projection::Count => write!(out, " count"),
        Projection::TransferTarget => write!(out, " target"),
        Projection::WriteDelta => write!(out, " write delta"),
        Projection::Regs(regs) => {
            write!(out, " registers: ")?;
            reg_list(out, arch, regs)
        }
        Projection::MemSlice { base, offset, len } => write!(out, " [{}{offset:+}]:{len}", name(arch, *base)),
        Projection::ReceiverVptr { reg, offset, vptr_offset } => {
            write!(out, " receiver={}{offset:+}", name(arch, *reg))?;
            if let Some(n) = vptr_offset {
                write!(out, " vptr offset={n:+}")?;
            }
            Ok(())
        }
    }
}

enum Owner<'a> {
    Unknown,
    Single(&'a ir_index::PublishedSummary),
    Ambiguous,
}

pub(super) fn plan(arch: MachineTarget, specs: &[ProbeSpec], index: &ir_index::Index, options: &ProbePlanOptions,
    out: &mut impl Write) -> io::Result<()>
{
    // Bound the annotation table by the requested plan, not the size of the image.
    let mut owners: BTreeMap<_, _> = specs.iter().filter_map(|spec| match spec.trigger {
        Trigger::Transfer { at, .. } => Some((at, Owner::Unknown)),
        Trigger::Exec(_) | Trigger::CallBoundary(_) | Trigger::MemAccess { .. } => None,
    }).collect();
    for (row, at, _) in options.transfer_sites(index) {
        if row.name.is_empty() {
            continue;
        }
        if let Some(owner) = owners.get_mut(&at) {
            match owner {
                Owner::Unknown => *owner = Owner::Single(row),
                Owner::Single(other) if other.entry != row.entry => *owner = Owner::Ambiguous,
                Owner::Single(_) | Owner::Ambiguous => {}
            }
        }
    }
    writeln!(out, "{}: {} planned probes (index coordinates)", arch.profile().isa().as_str(), specs.len())?;
    for spec in specs {
        match spec.trigger {
            Trigger::Transfer { at, kind } => {
                write!(out, "{} at {}", transfer(kind), coord(at))?;
                if let Owner::Single(row) = owners[&at] {
                    write!(out, " in {}", escaped(&row.name))?;
                }
            }
            Trigger::Exec(at) => write!(out, "execute at {}", coord(at))?,
            Trigger::CallBoundary(at) => write!(out, "call at {}", coord(at))?,
            Trigger::MemAccess { span: s, access: kind } => write!(out, "watch {} {}", access(kind), span(s))?,
        }
        write!(out, " —")?;
        for p in &spec.projections {
            projection(out, arch, p)?;
        }
        writeln!(out, " ({})", match spec.mode { ProbeMode::Stream => "stream", ProbeMode::Break => "break" })?;
    }
    Ok(())
}

struct Context<'a> {
    arch: MachineTarget,
    lookup: &'a dyn Fn(Coord) -> Option<(String, u64)>,
}

impl Context<'_> {
    fn target(&self, address: TargetAddr) -> impl Display {
        fmt::from_fn(move |f| match address {
            TargetAddr::External { context, addr } => write!(f, "external {}", coord(Coord { context, addr })),
            TargetAddr::Module(at) => {
                write!(f, "{}", coord(at))?;
                match (self.lookup)(at) {
                    Some((name, 0)) => write!(f, " <{}>", escaped(&name)),
                    Some((name, offset)) => write!(f, " <{}+{offset:#x}>", escaped(&name)),
                    None => Ok(()),
                }
            }
        })
    }

    fn fault(&self, fault: FaultKind) -> impl Display {
        fmt::from_fn(move |f| match fault {
            FaultKind::Trap(reason) => write!(f, "trap: {reason}"),
            FaultKind::Signal(signal) => write!(f, "signal {signal}"),
            FaultKind::MissingRegister(r) => write!(f, "missing register {}", name(self.arch, r)),
            FaultKind::RegisterWidth(r) => write!(f, "wrong register width for {}", name(self.arch, r)),
            FaultKind::ReadOnlyMemory(s) => write!(f, "read-only memory {}", span(s)),
            FaultKind::MisalignedMemory(s) => write!(f, "misaligned memory {}", span(s)),
            FaultKind::Syscall => f.write_str("system call"),
            FaultKind::UnmodeledOp => f.write_str("unmodeled operation"),
            FaultKind::InvalidAddress => f.write_str("invalid address"),
            FaultKind::ReturnAddressMismatch => f.write_str("return address mismatch"),
        })
    }

    fn boundary(&self, kind: BoundaryKind) -> impl Display {
        fmt::from_fn(move |f| match kind {
            BoundaryKind::MissingMemorySpan(s) => write!(
                f,
                "missing memory {} (rerun with --mem-abs {:#x}:{})",
                span(s),
                s.start,
                s.len
            ),
            BoundaryKind::ExternalCall(t) => write!(f, "external call to {}", self.target(t)),
            BoundaryKind::ExternalJump(t) => write!(f, "external jump to {}", self.target(t)),
            BoundaryKind::UnmappedCode(t) => write!(f, "unmapped code at {}", self.target(t)),
            BoundaryKind::HostOp(at) => write!(f, "host operation at {}", self.target(at.into())),
            BoundaryKind::Interrupt(t) => write!(f, "interrupt at {}", self.target(t)),
            BoundaryKind::Syscall(at) => write!(f, "system call at {}", self.target(at.into())),
            BoundaryKind::UnmodeledOp(at) => write!(f, "unmodeled operation at {}", self.target(at.into())),
            BoundaryKind::Fault(fault) => write!(f, "fault: {}", self.fault(fault)),
            BoundaryKind::StepLimit => f.write_str("step limit"),
            BoundaryKind::Exited(code) => write!(f, "exit {code}"),
            BoundaryKind::ProbeHit(id) => write!(f, "hit probe {}", id.0),
            BoundaryKind::Interrupted => f.write_str("interrupted"),
            BoundaryKind::SignalStop(signal) => write!(f, "gdb_signal:{signal}"),
        })
    }

    fn stop(&self, reason: StopReason) -> impl Display {
        fmt::from_fn(move |f| match stop_detail(reason) {
            StopDetail::Boundary(kind) => write!(f, "{}", self.boundary(kind)),
            StopDetail::Returned(t) => write!(f, "returned to {}", self.target(t)),
        })
    }

    fn registers(&self, out: &mut impl Write, regs: &BTreeMap<RegId, Bits>) -> io::Result<()> {
        for (&reg, value) in regs {
            write!(out, " {}={}", name(self.arch, reg), bits(value))?;
        }
        Ok(())
    }

    fn event(&self, out: &mut impl Write, event: &EventPayload) -> io::Result<()> {
        let at = self.target(event.location());
        match event {
            EventPayload::Hit { regs, .. } | EventPayload::RegCapture { regs, .. } => {
                let label = if matches!(event, EventPayload::Hit { .. }) { "execute" } else { "registers" };
                write!(out, "{label} at {at}")?;
                self.registers(out, regs)?;
            }
            EventPayload::Transfer { kind, dst, vptr, vptr_offset, .. } => {
                write!(out, "{} {at} -> {}", transfer(*kind), self.target(*dst))?;
                if let Some(value) = vptr {
                    write_vptr(out, *value, *vptr_offset)?;
                }
            }
            EventPayload::CallSample { callee, regs, return_reg, .. } => {
                write!(out, "call {at} -> {}", self.target(*callee))?;
                for (&reg, value) in regs {
                    write!(out, " {}={value:#x}", name(self.arch, reg))?;
                }
                if let Some(value) = return_reg {
                    write!(out, " result={value:#x}")?;
                }
            }
            EventPayload::VptrSample { receiver_addr, vptr, vptr_offset, .. } => {
                write!(out, "receiver at {at}: {receiver_addr:#x}")?;
                write_vptr(out, *vptr, *vptr_offset)?;
            }
            EventPayload::MemAccess { addr, width, kind, delta: change, .. } => {
                let op = match kind { MemoryOp::Read => "read", MemoryOp::Write => "write" };
                write!(out, "{op} at {at}: {width} bytes at {addr:#x}")?;
                delta(out, change)?;
            }
            EventPayload::WatchHit { watched, trigger, delta: change, .. } => {
                write!(out, "watch {} {} stopped at {at}", access(*trigger), span(*watched))?;
                delta(out, change)?;
            }
            EventPayload::Snapshot { id, state, note } => {
                write!(out, "snapshot {} at {at}", escaped(id))?;
                self.registers(out, &state.regs)?;
                for (start, segment) in state.mem.segments() {
                    write!(out, " {start:#x}:{}", bytes(&segment.bytes))?;
                }
                if let Some(note) = note {
                    write!(out, " ({})", escaped(note))?;
                }
            }
            EventPayload::ProjectionOmitted { failure, .. } => {
                write!(out, "projection omitted at {at}: ")?;
                match failure {
                    ProjectionFailure::MissingRegister(r) => write!(out, "missing {}", name(self.arch, *r))?,
                    ProjectionFailure::MissingMemorySpan(s) => write!(out, "missing memory {}", span(*s))?,
                    ProjectionFailure::InvalidAddress(addr) => write!(out, "invalid address {addr:#x}")?,
                    ProjectionFailure::CaptureTooLarge => write!(out, "capture too large")?,
                }
            }
            EventPayload::Stop { reason, .. } => write!(out, "stop at {at}: {}", self.stop(*reason))?,
            EventPayload::ObjectMapped { object } => write!(out, "mapped object #{} {} at {:#x}", object.id.0, object.name.as_deref().unwrap_or("<unnamed>"), object.runtime_base)?,
        }
        writeln!(out)
    }
}

fn write_vptr(out: &mut impl Write, value: ObservedVptr, offset: Option<i64>) -> io::Result<()> {
    match value {
        ObservedVptr::Module(addr) => write!(out, " vptr={addr:#x}")?,
        ObservedVptr::External(addr) => write!(out, " external vptr={addr:#x}")?,
    }
    if let Some(offset) = offset {
        write!(out, " offset={offset:+}")?;
    }
    Ok(())
}

pub(super) fn probe_with(
    report: &Recording,
    lookup: &dyn Fn(Coord) -> Option<(String, u64)>,
    out: &mut impl Write,
) -> io::Result<()> {
    let ctx = Context { arch: report.contract.target, lookup };
    let limit = match report.completeness {
        Completeness::Complete => "",
        Completeness::Truncated(ir_protocol::TruncationReason::EventLimit) => " (event limit)",
        Completeness::Truncated(ir_protocol::TruncationReason::StepLimit) => " (step limit)",
    };
    let att = &report.attestation;
    let role = if att.evidence_level.allows_attribution() && att.code_generation.is_initial() {
        ""
    } else {
        " (bound base image)"
    };
    writeln!(out, "{}{role} at {:#x} [evidence={} gen={}]: {} events{limit}; {}", report.contract.sha1,
        report.contract.placement.runtime_base, att.evidence_level.as_str(), att.code_generation.0,
        report.events.len(), ctx.stop(report.stop.reason))?;
    for event in &report.events {
        write!(out, "#{} probe {}: ", event.epoch.0, event.probe_id.0)?;
        ctx.event(out, &event.payload)?;
    }
    Ok(())
}

pub(super) fn diff_with(
    run: &DiffRun,
    lookup: &dyn Fn(Coord) -> Option<(String, u64)>,
    out: &mut impl Write,
) -> io::Result<()> {
    let ctx = Context { arch: run.arch, lookup };
    let ends = match &run.report {
        DifferentialReport::ExactMatch { chase_ends, checked_regs, checked_spans, mem_bytes_checked, live_steps, ir_steps } => {
            write!(out, "Exact match: ")?;
            reg_list(out, run.arch, checked_regs)?;
            writeln!(out, "; {mem_bytes_checked} bytes; {live_steps} native single-steps, {ir_steps} IR steps")?;
            for &s in checked_spans {
                writeln!(out, "  checked {}", span(s))?;
            }
            chase_ends
        }
        DifferentialReport::Mismatch { chase_ends, reg_diffs, mem_diffs } => {
            writeln!(out, "Mismatch: {} registers, {} memory ranges", reg_diffs.len(), mem_diffs.len())?;
            for r in reg_diffs {
                writeln!(out, "  {}: live={} IR={}", name(run.arch, r.reg), bits(&r.live), bits(&r.ir))?;
            }
            for m in mem_diffs {
                writeln!(out, "  {:#x}: live={} IR={}", m.addr, bytes(&m.live), bytes(&m.ir))?;
            }
            chase_ends
        }
        DifferentialReport::StoppedAtBoundary { side, kind } => {
            let side = match side { DiffSide::Live => "native", DiffSide::Ir => "IR" };
            return writeln!(out, "Stopped on {side} side: {}", ctx.boundary(*kind));
        }
    };
    for end in ends {
        match end {
            ChaseEnd::Null => writeln!(out, "  pointer chase: null")?,
            ChaseEnd::DepthLimit => writeln!(out, "  pointer chase: depth limit")?,
            ChaseEnd::Unavailable(a) => writeln!(out, "  pointer chase: unavailable at {a:#x}")?,
        }
    }
    Ok(())
}

pub(super) fn divergence_with(
    run: &DivergeRun,
    lookup: &dyn Fn(Coord) -> Option<(String, u64)>,
    out: &mut impl Write,
) -> io::Result<()> {
    let ctx = Context { arch: run.arch, lookup };
    let Some(d) = run.divergence else {
        return writeln!(out, "No divergence ({} events vs {})", run.events_a, run.events_b);
    };
    let kind = match d.kind {
        DivergenceKind::EventKind => "event kind",
        DivergenceKind::CausalGrouping => "causal grouping",
        DivergenceKind::Coord => "location",
        DivergenceKind::ControlTarget => "control target",
        DivergenceKind::WriteDelta => "memory change",
        DivergenceKind::RegDelta => "register change",
        DivergenceKind::MissingInA => "event missing in A",
        DivergenceKind::MissingInB => "event missing in B",
        DivergenceKind::TerminalOutcome => "terminal outcome",
        DivergenceKind::ImageIdentity => "image identity",
    };
    writeln!(out, "Divergence at event {} ({}): {kind}", d.index, ctx.target(d.location))?;
    for (label, event, stop) in [("A", &run.event_a, run.stop_a), ("B", &run.event_b, run.stop_b)] {
        write!(out, "{label} ({}): ", ctx.stop(stop.reason))?;
        match event {
            Some(event) => ctx.event(out, &event.payload)?,
            None => writeln!(out, "no event")?,
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::{PublishedSummary, Index, IndirectRecord, Pc, SiteKind, SiteOrigin};

    #[test]
    fn report_fields_escape_controls_without_changing_printable_text() {
        let field = "A<é>\\\"\n\r\t\u{1b}[31m\u{85}Z";
        assert_eq!(escaped(field).to_string(), "A<é>\\\"\\n\\r\\t\\u{1b}[31m\\u{85}Z");
    }

    #[test]
    fn plan_only_names_a_unique_selected_owner() {
        let site = IndirectRecord {
            source: Some(Pc(0, 0x20)),
            kind: SiteKind::IndirectJump,
            completeness: ir_index::Completeness::Open,
            origin: SiteOrigin::Unclassified,
            block: None,
            location: None,
            reason: None,
            targets: vec![],
            evidence: Default::default(),
        };
        let row = |entry, name: &str| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().name = name.into();
            fixture.edit_identity().entry = Pc(0, entry);
            fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
            fixture
        };
        let mut index = Index {
            functions: vec![row(1, ""), row(2, "one\n\u{1b}[0m"), row(3, "two")],
            ..Default::default()
        };
        let render = |index: &Index, function_entry| {
            let options = ProbePlanOptions { function_entry, ..Default::default() };
            let specs = ir_workbench::plan_probes(index, &options);
            let mut out = Vec::new();
            plan(MachineTarget::GBA, &specs, index, &options, &mut out).expect("plan");
            String::from_utf8(out).expect("text")
        };
        let all = render(&index, None);
        assert!(all.contains("indirect jump at 0x20 —"), "{all}");
        let selected = render(&index, Some(ir_workbench::coord_from_pc(Pc(0, 3))));
        assert!(selected.contains("0x20 in two —"), "{selected}");
        index.functions.pop();
        let unique = render(&index, None);
        assert!(unique.contains(r"0x20 in one\n\u{1b}[0m —"), "{unique}");
        assert_eq!(unique.lines().count(), 2);
    }
}
