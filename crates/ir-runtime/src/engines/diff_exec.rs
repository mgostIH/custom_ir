use ir_core::{ast::{Bits, RegId}, provenance::Address};

use ir_protocol::{AddrSpan, Boundary, ChaseEnd, Coord, FaultKind, ImageContract, MemSpanQuery, MemoryMap, ObservableMachine, PartialState, ReturnGoal, RunUntil, RuntimeError, StateQuery, StopReason, StopReport, TargetAddr, machine::resolve_return, state::word};

#[derive(Clone, Debug, Default)]
pub struct DiffConfig {
    pub entry_query: StateQuery,
    pub final_regs: Vec<RegId>,
    /// Also compare these absolute runtime spans, regardless of permission.
    pub mem_spans: Vec<AddrSpan>,
    /// Optional capture around entry SP; the return token is captured even without a window.
    pub stack_window: Option<StackWindow>,
    /// Independently supplied immutable image bytes; live captures take precedence.
    pub read_only_image: MemoryMap,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackWindow { pub sp: RegId, pub below: u32, pub above: u32 }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiffSide { Live, Ir }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundaryKind {
    MissingMemorySpan(AddrSpan), ExternalCall(TargetAddr), ExternalJump(TargetAddr), UnmappedCode(TargetAddr), HostOp(Coord),
    Interrupt(TargetAddr), Syscall(Coord), UnmodeledOp(Coord), Fault(FaultKind), StepLimit,
    Exited(i32), ProbeHit(ir_protocol::ProbeId), Interrupted, SignalStop(u32),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegDiff { pub reg: RegId, pub live: Bits, pub ir: Bits }

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemDiff { pub addr: u64, pub live: Vec<u8>, pub ir: Vec<u8> }

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DifferentialReport {
    /// Equality over exactly these captured architectural registers and byte
    /// spans (all captured writable spans, plus explicit memory checks).
    /// `live_steps` and `ir_steps` are backend work units (see `StopReport::steps`), not comparable instruction counts.
    ExactMatch { chase_ends: Vec<ChaseEnd>, checked_regs: Vec<RegId>, checked_spans: Vec<AddrSpan>, mem_bytes_checked: usize, live_steps: u64, ir_steps: u64 },
    Mismatch { chase_ends: Vec<ChaseEnd>, reg_diffs: Vec<RegDiff>, mem_diffs: Vec<MemDiff> },
    StoppedAtBoundary { side: DiffSide, kind: BoundaryKind },
}

fn boundary(side: DiffSide, kind: BoundaryKind) -> DifferentialReport { DifferentialReport::StoppedAtBoundary { side, kind } }

fn capture_error(side: DiffSide, error: RuntimeError) -> Result<DifferentialReport, RuntimeError> {
    let kind = if let RuntimeError::MissingMemorySpan(span) = error {
        BoundaryKind::MissingMemorySpan(span)
    } else if let RuntimeError::MissingRegister(reg) = error {
        BoundaryKind::Fault(FaultKind::MissingRegister(reg))
    } else if let RuntimeError::RegisterWidth { reg, .. } = error {
        BoundaryKind::Fault(FaultKind::RegisterWidth(reg))
    } else if let RuntimeError::ExternalBoundary(reason) = error {
        external(reason)
    } else if let RuntimeError::ReadOnlyMemory(span) = error {
        BoundaryKind::Fault(FaultKind::ReadOnlyMemory(span))
    } else if let RuntimeError::MisalignedMemory(span) = error {
        BoundaryKind::Fault(FaultKind::MisalignedMemory(span))
    } else if matches!(error, RuntimeError::InvalidAddress(_) | RuntimeError::InvalidSpan(_)) {
        BoundaryKind::Fault(FaultKind::InvalidAddress)
    } else if matches!(error, RuntimeError::StepBudgetExceeded { .. }) {
        BoundaryKind::StepLimit
    } else {
        return Err(error);
    };
    Ok(boundary(side, kind))
}

fn external(boundary: Boundary) -> BoundaryKind {
    match boundary {
        Boundary::ExternalCall(target) => BoundaryKind::ExternalCall(target),
        Boundary::ExternalJump(target) => BoundaryKind::ExternalJump(target),
        Boundary::UnmappedCode(target) => BoundaryKind::UnmappedCode(target),
        Boundary::HostOp(at) => BoundaryKind::HostOp(at),
        Boundary::Interrupt(target) => BoundaryKind::Interrupt(target),
    }
}

fn check_stop(side: DiffSide, stop: StopReport, expected: Address, image: &ImageContract, return_boundary: ReturnGoal) -> Result<u64, DifferentialReport> {
    let kind = match stop.reason {
        StopReason::Returned(target) => {
            let matched = match (return_boundary, target) {
                (ReturnGoal::Address(at), TargetAddr::Module(target)) => at == target,
                (ReturnGoal::Address(_), TargetAddr::External { .. }) => false,
                (ReturnGoal::Abi | ReturnGoal::StackSlot { .. } | ReturnGoal::Register { .. }, TargetAddr::External { context, addr }) => {
                    context == expected.context.0 && addr == expected.pc
                },
                (ReturnGoal::Abi | ReturnGoal::StackSlot { .. } | ReturnGoal::Register { .. }, TargetAddr::Module(at)) => {
                    expected.context.0 == at.context && image.placement.module_rva(at.addr).is_some()
                        && image.placement.static_to_runtime(at.addr) == Some(expected.pc)
                }
            };
            if matched { return Ok(stop.steps); }
            BoundaryKind::Fault(FaultKind::ReturnAddressMismatch)
        }
        StopReason::MissingMemorySpan(span) => BoundaryKind::MissingMemorySpan(span),
        StopReason::ExternalBoundary(reason) => external(reason),
        StopReason::Fault(FaultKind::Syscall) if let TargetAddr::Module(at) = stop.location => BoundaryKind::Syscall(at),
        StopReason::Fault(FaultKind::UnmodeledOp) if let TargetAddr::Module(at) = stop.location => BoundaryKind::UnmodeledOp(at),
        StopReason::Fault(fault) => BoundaryKind::Fault(fault),
        StopReason::StepLimit => BoundaryKind::StepLimit,
        StopReason::Exited(code) => BoundaryKind::Exited(code),
        StopReason::ProbeHit(id) => BoundaryKind::ProbeHit(id),
        StopReason::Interrupted => BoundaryKind::Interrupted,
        StopReason::SignalStop(sig) => BoundaryKind::SignalStop(sig),
    };
    Err(boundary(side, kind))
}

fn add_reg(query: &mut StateQuery, reg: RegId) { if !query.regs.contains(&reg) { query.regs.push(reg); } }

fn compare_spans(entry: &PartialState, additional: &[AddrSpan]) -> Result<Vec<AddrSpan>, RuntimeError> {
    let mut spans: Vec<_> = entry.mem.segments().filter(|(_, s)| s.writable).map(|(start, s)| AddrSpan { start, len: s.bytes.len() as u64 }).chain(additional.iter().copied()).collect();
    spans.sort_unstable();
    let mut merged: Vec<AddrSpan> = Vec::new();
    for span in spans {
        span.validate()?;
        let end = span.start + span.len;
        if let Some(last) = merged.last_mut() && span.start <= last.start + last.len {
            last.len = last.len.max(end - last.start);
        } else { merged.push(span); }
    }
    Ok(merged)
}

/// Construct the reference machine directly from the live entry capture, then
/// execute both sides to the same entry-defined return boundary.
pub fn diff_exec<M: ObservableMachine, E: ObservableMachine>(live: &mut M, make_ir: impl FnOnce(PartialState) -> Result<E, RuntimeError>, return_boundary: ReturnGoal, config: &DiffConfig) -> Result<DifferentialReport, RuntimeError> {
    let mut entry_query = config.entry_query.clone();
    for &reg in &config.final_regs { add_reg(&mut entry_query, reg); }
    entry_query.mem_spans.extend(config.mem_spans.iter().copied().map(MemSpanQuery::Absolute));
    let mut post_query = StateQuery::default();
    for &reg in &config.final_regs { add_reg(&mut post_query, reg); }
    match return_boundary.source(live.contract().target)? {
        ReturnGoal::Abi => unreachable!("ABI goal expanded to entry storage"),
        ReturnGoal::StackSlot { sp, offset, width, .. } => {
            add_reg(&mut entry_query, sp);
            add_reg(&mut post_query, sp);
            let len = u32::from(width.bits().div_ceil(8));
            entry_query.mem_spans.push(MemSpanQuery::RegRelative { reg: sp, offset, len });
        }
        ReturnGoal::Register { reg, .. } => add_reg(&mut entry_query, reg),
        ReturnGoal::Address(_) => {}
    }
    if let Some(StackWindow { sp, below, above }) = config.stack_window {
        add_reg(&mut entry_query, sp);
        let len = below.checked_add(above).ok_or(RuntimeError::InvalidAddress(u64::from(below) + u64::from(above)))?;
        if len != 0 { entry_query.mem_spans.push(MemSpanQuery::RegRelative { reg: sp, offset: -i64::from(below), len }); }
    }
    let mut initial = match live.snapshot(&entry_query) { Ok(state) => state, Err(error) => return capture_error(DiffSide::Live, error) };
    let expected = match resolve_return(live.contract(), return_boundary, initial.module_coord()?, &initial.mem, |reg| {
        word(reg, initial.regs.get(&reg).ok_or(RuntimeError::MissingRegister(reg))?)
    }) {
        Ok((target, _)) => target,
        Err(error) => return capture_error(DiffSide::Live, error),
    };
    let spans = compare_spans(&initial, &config.mem_spans)?;
    post_query.mem_spans.extend(spans.iter().copied().map(MemSpanQuery::Absolute));
    if config.read_only_image.segments().len() != 0 {
        let mut mem = MemoryMap::default();
        for (addr, segment) in config.read_only_image.segments() { mem.insert(addr, segment.bytes.clone(), false)?; }
        for (addr, segment) in initial.mem.into_segments() { mem.insert(addr, segment.bytes, segment.writable)?; }
        initial.mem = mem;
    }
    let chase_ends = std::mem::take(&mut initial.chase_ends);
    let mut ir = make_ir(initial)?;
    ir.contract().verify_identity(live.contract())?;
    let (a, b) = (&live.contract().placement, &ir.contract().placement);
    if a.static_base != b.static_base {
        return Err(RuntimeError::StaticPlacementMismatch { expected: a.static_base, actual: b.static_base });
    }
    if a.runtime_base != b.runtime_base {
        return Err(RuntimeError::RuntimePlacementMismatch { expected: a.runtime_base, actual: b.runtime_base });
    }
    let goal = RunUntil::Return(return_boundary);
    let live_stop = match live.run(goal) { Ok(stop) => stop, Err(error) => return capture_error(DiffSide::Live, error) };
    let live_steps = match check_stop(DiffSide::Live, live_stop, expected, live.contract(), return_boundary) { Ok(steps) => steps, Err(report) => return Ok(report) };
    let live = match live.snapshot(&post_query) { Ok(state) => state, Err(error) => return capture_error(DiffSide::Live, error) };
    let ir_stop = match ir.run(goal) { Ok(stop) => stop, Err(error) => return capture_error(DiffSide::Ir, error) };
    let ir_steps = match check_stop(DiffSide::Ir, ir_stop, expected, ir.contract(), return_boundary) { Ok(steps) => steps, Err(report) => return Ok(report) };
    let ir = match ir.snapshot(&post_query) { Ok(state) => state, Err(error) => return capture_error(DiffSide::Ir, error) };
    let mut reg_diffs = Vec::new();
    for &reg in &post_query.regs {
        let Some(a) = live.regs.get(&reg) else { return capture_error(DiffSide::Live, RuntimeError::MissingRegister(reg)); };
        let Some(b) = ir.regs.get(&reg) else { return capture_error(DiffSide::Ir, RuntimeError::MissingRegister(reg)); };
        if a != b { reg_diffs.push(RegDiff { reg, live: a.clone(), ir: b.clone() }); }
    }
    let mut mem_diffs = Vec::new();
    let mut mem_bytes_checked = 0;
    for &span in &spans {
        let a = match live.mem.read_cow(span.start, span.len) { Ok(bytes) => bytes, Err(span) => return Ok(boundary(DiffSide::Live, BoundaryKind::MissingMemorySpan(span))) };
        let b = match ir.mem.read_cow(span.start, span.len) { Ok(bytes) => bytes, Err(span) => return Ok(boundary(DiffSide::Ir, BoundaryKind::MissingMemorySpan(span))) };
        mem_bytes_checked += a.len();
        let mut start = 0;
        while start < a.len() {
            if a[start] == b[start] { start += 1; continue; }
            let end = (start + 1..a.len()).find(|&at| a[at] == b[at]).unwrap_or(a.len());
            mem_diffs.push(MemDiff { addr: span.start + start as u64, live: a[start..end].to_vec(), ir: b[start..end].to_vec() });
            start = end;
        }
    }
    Ok(if reg_diffs.is_empty() && mem_diffs.is_empty() {
        DifferentialReport::ExactMatch { chase_ends, checked_regs: post_query.regs, checked_spans: spans, mem_bytes_checked, live_steps, ir_steps }
    } else { DifferentialReport::Mismatch { chase_ends, reg_diffs, mem_diffs } })
}
