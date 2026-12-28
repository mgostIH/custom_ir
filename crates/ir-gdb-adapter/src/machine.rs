//! `ObservableMachine` + `MutableMachine` over GDB RSP
//! (`CAP_OBSERVE | CAP_MUTATE | CAP_HW_WATCHPOINT | CAP_ASYNC_INTERRUPT | CAP_THREADS`).
use std::collections::{BTreeMap, VecDeque};

mod capture;

use ir_protocol::{
    AccessKind, AddrSpan, AttestationReport, Bits, Capability, ContextId, Coord, Endian, Epoch,
    EventPayload, FaultKind, ImageContract, LoadedObject, MAX_QUEUED_EVENT_BYTES, MutableMachine,
    ObservableMachine, ObservedVptr, PartialState, ProbeId, ProbeMode, ProbeSpec, Projection,
    ProjectionFailure, RegId, ReturnGoal, RunUntil, RuntimeError, RuntimeEvent, StateDelta,
    StateQuery, StopReason, StopReport, TargetAddr, ThreadInfo, Trigger, resolve_return,
    validate_regs, validate_thread_id,
};

use crate::{
    regs::RegLayout,
    rsp::{BpError, RspClient, StopReply, is_valid_rsp_thread_id},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CloseMode {
    Detach,
    Kill,
}

#[derive(Clone, Debug)]
pub struct GdbConfig {
    pub contract: ImageContract,
    pub attestation: AttestationReport,
    pub objects: Vec<LoadedObject>,
    /// Verified executable spans in runtime VA coordinates (for attestation/write-overlap).
    pub exec_spans: Vec<AddrSpan>,
    /// Allowed probe spans in runtime VA coordinates (defaults to `exec_spans`).
    pub probe_spans: Vec<AddrSpan>,
    /// Expected relocated bytes for stop-time reverification when `VerifiedAtStop`.
    pub reverify_spans: Vec<(AddrSpan, Vec<u8>)>,
    pub layout: RegLayout,
    pub max_events: usize,
    pub close_mode: CloseMode,
}

struct InstalledProbe {
    id: ProbeId,
    spec: ProbeSpec,
    runtime_addr: u64,
    context: u32,
    bp_kind: u32,
    /// `0` = Z0 SW breakpoint, `1` = Z1 HW breakpoint, `2..=4` = Z2/Z3/Z4 watchpoint.
    bp_type: u8,
}

struct ReturnWatch {
    pc: u64,
    ctx: u32,
    kind: u32,
    bp_type: u8,
    owns_bp: bool,
    thread: Option<String>,
    stack_slot: Option<(RegId, AddrSpan)>,
}

pub struct GdbMachine {
    client: RspClient,
    capture: capture::StopMaps,
    contract: ImageContract,
    attestation: AttestationReport,
    objects: Vec<LoadedObject>,
    exec_spans: Vec<AddrSpan>,
    probe_spans: Vec<AddrSpan>,
    reverify_spans: Vec<(AddrSpan, Vec<u8>)>,
    layout: RegLayout,
    epoch: Epoch,
    next_probe: u64,
    probes: BTreeMap<u64, InstalledProbe>,
    events: VecDeque<RuntimeEvent>,
    event_bytes: usize,
    max_events: usize,
    capped: bool,
    close_mode: CloseMode,
    /// Only set for truly terminal stops (`W`/`X`), never live signals (`S`/`T`).
    exited: Option<StopReport>,
    /// Tracks a probe stop that has already been dispatched at the current (thread, probe, PC, ctx)
    /// so we only step past handled hits and never skip a newly installed probe.
    last_handled_probe: Option<(Option<String>, ProbeId, u64, u32)>,
    closed: bool,
    aborted: bool,
}

type RawState = (BTreeMap<RegId, Bits>, Option<u64>, TargetAddr);

enum ProbeOutcome {
    Continued(TargetAddr, Option<String>),
    Stopped(StopReport),
}

enum StepEvent {
    Trap {
        thread: Option<String>,
        reason: Option<String>,
        watch_addr: Option<u64>,
    },
    Exited(i32),
    Signal {
        thread: Option<String>,
        signal: u8,
        terminal: bool,
    },
}

struct WatchDispatch {
    matched: bool,
    stop_id: Option<ProbeId>,
}

impl GdbMachine {
    pub fn new(client: RspClient, config: GdbConfig) -> Self {
        let exec_spans = if config.exec_spans.is_empty() {
            config.contract.placement.mapping_spans.clone()
        } else {
            config.exec_spans
        };
        let probe_spans = if config.probe_spans.is_empty() {
            exec_spans.clone()
        } else {
            config.probe_spans
        };
        Self {
            client,
            capture: capture::StopMaps::default(),
            contract: config.contract,
            attestation: config.attestation,
            objects: config.objects,
            exec_spans,
            probe_spans,
            reverify_spans: config.reverify_spans,
            layout: config.layout,
            epoch: Epoch(0),
            next_probe: 1,
            probes: BTreeMap::new(),
            events: VecDeque::new(),
            event_bytes: 0,
            max_events: config.max_events.max(1),
            capped: false,
            close_mode: config.close_mode,
            exited: None,
            last_handled_probe: None,
            closed: false,
            aborted: false,
        }
    }

    fn read_state(&mut self) -> Result<RawState, RuntimeError> {
        let slots = self.client.read_regs_slots().map_err(|_| RuntimeError::RemoteIo)?;
        let (regs, status) = self
            .layout
            .decode_slots(&slots)
            .map_err(|_| RuntimeError::RemoteIo)?;
        let loc = self.location_from_regs(&regs, status);
        Ok((regs, status, loc))
    }

    fn location_from_regs(&self, regs: &BTreeMap<RegId, Bits>, status: Option<u64>) -> TargetAddr {
        let pc_reg = self.contract.target.bank().pc;
        let pc = regs.get(&pc_reg).map_or(0, Bits::low_u64);
        let ctx = match self.contract.target.profile().isa() {
            ir_protocol::Isa::Gba => regs
                .get(&ir_protocol::registers::gba::T)
                .map_or(0, |b| b.low_u64() as u32),
            ir_protocol::Isa::MipsO32 => status.map_or(0, |sr| ((sr >> 26) & 1) as u32),
            ir_protocol::Isa::X86_64 => 0,
        };
        if let Some(static_va) = self.runtime_to_static(pc) {
            TargetAddr::Module(Coord {
                context: ctx,
                addr: static_va,
            })
        } else {
            TargetAddr::External {
                context: ctx,
                addr: pc,
            }
        }
    }

    fn loc_runtime(&self, loc: TargetAddr) -> (u64, u32) {
        match loc {
            TargetAddr::Module(c) => (self.static_to_runtime(c.addr).unwrap_or(c.addr), c.context),
            TargetAddr::External { context, addr } => (addr, context),
        }
    }

    fn static_to_runtime(&self, static_va: u64) -> Option<u64> {
        self.contract.placement.static_to_runtime(static_va)
    }

    fn runtime_to_static(&self, runtime_va: u64) -> Option<u64> {
        let p = &self.contract.placement;
        if !p.mapping_spans.iter().any(|s| s.contains(runtime_va)) {
            return None;
        }
        p.runtime_to_static(runtime_va)
    }

    fn is_executable_runtime(&self, runtime_va: u64) -> bool {
        self.probe_spans.iter().any(|s| s.contains(runtime_va))
    }

    fn is_attested_runtime(&self, runtime_va: u64) -> bool {
        self.exec_spans.iter().any(|s| s.contains(runtime_va))
    }

    fn downgrade_unverified(&mut self, reason: &str) {
        if self.attestation.evidence_level == ir_protocol::EvidenceLevel::VerifiedAtStop {
            self.attestation.evidence_level = ir_protocol::EvidenceLevel::Unverified;
            self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(reason.into()));
        }
    }

    fn reverify_at_stop(&mut self) -> Result<(), RuntimeError> {
        if self.attestation.evidence_level != ir_protocol::EvidenceLevel::VerifiedAtStop {
            return Ok(());
        }
        if self.exited.is_some() {
            self.downgrade_unverified("target exited before stop-time executable reverification");
            return Ok(());
        }
        if self.reverify_spans.is_empty() {
            self.downgrade_unverified("no retained expected bytes for stop-time reverification");
            return Ok(());
        }
        let spans = std::mem::take(&mut self.reverify_spans);
        let mut outcome: Result<(), RuntimeError> = Ok(());
        for (span, expected) in &spans {
            match self.client.read_memory_classified(span.start, expected.len()) {
                Ok(actual) if actual == *expected => {}
                Ok(_) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "executable bytes changed at stop inside {:#x}..{:#x}",
                        span.start,
                        span.start.saturating_add(span.len)
                    )));
                    break;
                }
                Err(crate::rsp::ReadMemError::StubError(err)) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "stop-time executable reverification failed at {:#x}: {err}",
                        span.start
                    )));
                    break;
                }
                Err(crate::rsp::ReadMemError::Transport(err)) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "stop-time reverification transport failure at {:#x}: {err}",
                        span.start
                    )));
                    self.abort_transport();
                    outcome = Err(RuntimeError::RemoteIo);
                    break;
                }
            }
        }
        self.reverify_spans = spans;
        outcome
    }

    fn push_event(&mut self, probe_id: ProbeId, payload: EventPayload) -> Result<(), RuntimeError> {
        let event = RuntimeEvent {
            epoch: self.epoch,
            probe_id,
            payload,
        };
        let sz = event.retained_bytes();
        if self.events.len() >= self.max_events || self.event_bytes.saturating_add(sz) > MAX_QUEUED_EVENT_BYTES {
            self.capped = true;
            return Err(RuntimeError::EventQueueFull);
        }
        self.event_bytes += sz;
        self.events.push_back(event);
        Ok(())
    }

    fn read_word_remote(&mut self, addr: u64, bytes_len: usize, endian: Endian) -> Result<u64, RuntimeError> {
        let bytes = self
            .client
            .read_memory(addr, bytes_len)
            .map_err(|_| RuntimeError::MissingMemorySpan(AddrSpan { start: addr, len: bytes_len as u64 }))?;
        let mut buf = [0u8; 8];
        match endian {
            Endian::Little => buf[..bytes_len].copy_from_slice(&bytes),
            Endian::Big => buf[8 - bytes_len..].copy_from_slice(&bytes),
        }
        let raw = match endian {
            Endian::Little => u64::from_le_bytes(buf),
            Endian::Big => u64::from_be_bytes(buf),
        };
        if self.contract.target.profile().isa() == ir_protocol::Isa::MipsO32 && bytes_len == 4 {
            Ok(i64::from(raw as u32 as i32) as u64)
        } else {
            Ok(raw)
        }
    }

    fn capture_regs_event(
        &mut self,
        probe_id: ProbeId,
        loc: TargetAddr,
        spec: &ProbeSpec,
        regs: &BTreeMap<RegId, Bits>,
    ) -> Result<(), RuntimeError> {
        for proj in &spec.projections {
            if let Projection::Regs(list) = proj {
                let mut captured = BTreeMap::new();
                for &r in list {
                    if let Some(v) = regs.get(&r) {
                        captured.insert(r, v.clone());
                    } else {
                        self.push_event(
                            probe_id,
                            EventPayload::ProjectionOmitted {
                                location: loc,
                                failure: ProjectionFailure::MissingRegister(r),
                            },
                        )?;
                    }
                }
                if !captured.is_empty() {
                    self.push_event(probe_id, EventPayload::RegCapture { location: loc, regs: captured })?;
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_probe_events(
        &mut self,
        probe_id: ProbeId,
        spec: &ProbeSpec,
        loc: TargetAddr,
        regs: &BTreeMap<RegId, Bits>,
        steps: &mut u64,
        step_budget: Option<u64>,
        target_probe: Option<ProbeId>,
        entry_thread: Option<&str>,
    ) -> Result<ProbeOutcome, RuntimeError> {
        let coord = match loc {
            TargetAddr::Module(c) => c,
            TargetAddr::External { addr, .. } => return Err(RuntimeError::InvalidAddress(addr)),
        };
        let mut after_loc = loc;
        let mut after_thread = entry_thread.map(str::to_owned);
        match &spec.trigger {
            Trigger::Exec(_) => {
                let mut captured = BTreeMap::new();
                for proj in &spec.projections {
                    if let Projection::Regs(list) = proj {
                        for &r in list {
                            if let Some(v) = regs.get(&r) {
                                captured.insert(r, v.clone());
                            } else {
                                self.push_event(
                                    probe_id,
                                    EventPayload::ProjectionOmitted {
                                        location: loc,
                                        failure: ProjectionFailure::MissingRegister(r),
                                    },
                                )?;
                            }
                        }
                    }
                }
                // Record handled execution-probe identity before fallible event enqueue
                // so event-cap overflow never dispatches the same breakpoint twice.
                let (rt, ctx) = self.loc_runtime(loc);
                self.last_handled_probe = Some((self.client.current_thread.clone(), probe_id, rt, ctx));
                self.push_event(probe_id, EventPayload::Hit { coord, regs: captured })?;
            }
            Trigger::Transfer { at, kind } => {
                if let Some(limit) = step_budget && *steps >= limit {
                    return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::StepLimit, *steps, false)?));
                }
                self.capture_regs_event(probe_id, loc, spec, regs)?;
                let mut vptr = None;
                let mut vptr_offset = None;
                for proj in &spec.projections {
                    if let Projection::ReceiverVptr {
                        reg,
                        offset,
                        vptr_offset: vo,
                    } = proj
                    {
                        vptr_offset = *vo;
                        if let Some(base) = regs.get(reg) {
                            let recv_addr = base.low_u64().wrapping_add_signed(*offset);
                            let load_addr = recv_addr.wrapping_add_signed(vo.unwrap_or(0));
                            let ptr_bytes = usize::from(self.contract.target.profile().stored_pointer_bytes());
                            let e = self.contract.target.profile().endian();
                            if let Ok(raw_vp) = self.read_word_remote(load_addr, ptr_bytes, e) {
                                vptr = Some(if let Some(st) = self.runtime_to_static(raw_vp) {
                                    ObservedVptr::Module(st)
                                } else {
                                    ObservedVptr::External(raw_vp)
                                });
                            } else {
                                self.push_event(
                                    probe_id,
                                    EventPayload::ProjectionOmitted {
                                        location: loc,
                                        failure: ProjectionFailure::MissingMemorySpan(AddrSpan {
                                            start: load_addr,
                                            len: ptr_bytes as u64,
                                        }),
                                    },
                                )?;
                            }
                        } else {
                            self.push_event(
                                probe_id,
                                EventPayload::ProjectionOmitted {
                                    location: loc,
                                    failure: ProjectionFailure::MissingRegister(*reg),
                                },
                            )?;
                        }
                    }
                }
                let rt_addr = self.static_to_runtime(at.addr).unwrap_or(at.addr);
                let (bp_kind, bp_type) = self
                    .probes
                    .get(&probe_id.0)
                    .map_or((self.layout.sw_breakpoint_kind(at.context), 0), |p| (p.bp_kind, p.bp_type));
                let step_ev = self.step_over_breakpoint(rt_addr, bp_kind, bp_type, steps, entry_thread)?;
                match step_ev {
                    StepEvent::Trap { thread, reason, watch_addr } => {
                        after_thread = thread;
                        let (_, _, dst) = self.read_state()?;
                        after_loc = dst;
                        self.last_handled_probe = None;
                        let mut overflow = false;
                        match self.push_event(
                            probe_id,
                            EventPayload::Transfer {
                                src: *at,
                                dst,
                                kind: *kind,
                                vptr,
                                vptr_offset,
                                owner: None,
                            },
                        ) {
                            Ok(()) => {}
                            Err(RuntimeError::EventQueueFull) => overflow = true,
                            Err(e) => return Err(e),
                        }
                        if !overflow {
                            let (after_regs, _, _) = self.read_state()?;
                            match self.emit_extra_projections(probe_id, spec, dst, &after_regs) {
                                Ok(()) => {}
                                Err(RuntimeError::EventQueueFull) => overflow = true,
                                Err(e) => return Err(e),
                            }
                        }
                        // Resolve any confirmed watch stop on the stepped destination independently
                        // of event-queue retention before deciding the fallback overflow stop.
                        if let Some(r_str) = reason.as_deref()
                            && matches!(r_str, "watch" | "rwatch" | "awatch")
                        {
                            match self.handle_watch_stop(r_str, watch_addr, dst, target_probe) {
                                Ok(dispatch) => {
                                    if let Some(wid) = dispatch.stop_id {
                                        return Ok(ProbeOutcome::Stopped(self.finish_stop(dst, StopReason::ProbeHit(wid), *steps, false)?));
                                    }
                                }
                                Err(RuntimeError::EventQueueFull) => overflow = true,
                                Err(e) => return Err(e),
                            }
                        }
                        if overflow {
                            let stop_reason = if target_probe == Some(probe_id) || spec.mode == ProbeMode::Break {
                                StopReason::ProbeHit(probe_id)
                            } else {
                                StopReason::StepLimit
                            };
                            return Ok(ProbeOutcome::Stopped(self.finish_stop(dst, stop_reason, *steps, false)?));
                        }
                    }
                    StepEvent::Exited(code) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps, true)?));
                    }
                    StepEvent::Signal { signal: sig, terminal, .. } => {
                        let cur = if terminal {
                            loc
                        } else {
                            self.read_state().unwrap_or((BTreeMap::new(), None, loc)).2
                        };
                        let stop_reason = if terminal {
                            StopReason::Fault(FaultKind::Signal(u32::from(sig)))
                        } else {
                            StopReason::SignalStop(u32::from(sig))
                        };
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            cur,
                            stop_reason,
                            *steps,
                            terminal,
                        )?));
                    }
                }
            }
            Trigger::CallBoundary(at) => {
                if let Some(limit) = step_budget && *steps >= limit {
                    return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::StepLimit, *steps, false)?));
                }
                let mut reg_vals = BTreeMap::new();
                for proj in &spec.projections {
                    if let Projection::Regs(list) = proj {
                        for &r in list {
                            if let Some(v) = regs.get(&r) {
                                reg_vals.insert(r, v.low_u64());
                            } else {
                                self.push_event(
                                    probe_id,
                                    EventPayload::ProjectionOmitted {
                                        location: loc,
                                        failure: ProjectionFailure::MissingRegister(r),
                                    },
                                )?;
                            }
                        }
                    }
                }
                let rt_addr = self.static_to_runtime(at.addr).unwrap_or(at.addr);
                let (bp_kind, bp_type) = self
                    .probes
                    .get(&probe_id.0)
                    .map_or((self.layout.sw_breakpoint_kind(at.context), 0), |p| (p.bp_kind, p.bp_type));
                let step_ev = self.step_over_breakpoint(rt_addr, bp_kind, bp_type, steps, entry_thread)?;
                match step_ev {
                    StepEvent::Trap { thread, reason, watch_addr } => {
                        after_thread = thread;
                        let (_, _, dst) = self.read_state()?;
                        after_loc = dst;
                        self.last_handled_probe = None;
                        let mut overflow = false;
                        match self.push_event(
                            probe_id,
                            EventPayload::CallSample {
                                site: *at,
                                callee: dst,
                                regs: reg_vals,
                                return_reg: None,
                                owner: None,
                            },
                        ) {
                            Ok(()) => {}
                            Err(RuntimeError::EventQueueFull) => overflow = true,
                            Err(e) => return Err(e),
                        }
                        if !overflow {
                            match self.emit_extra_projections(probe_id, spec, loc, regs) {
                                Ok(()) => {}
                                Err(RuntimeError::EventQueueFull) => overflow = true,
                                Err(e) => return Err(e),
                            }
                        }
                        // Resolve any confirmed watch stop on the stepped destination independently
                        // of event-queue retention before deciding the fallback overflow stop.
                        if let Some(r_str) = reason.as_deref()
                            && matches!(r_str, "watch" | "rwatch" | "awatch")
                        {
                            match self.handle_watch_stop(r_str, watch_addr, dst, target_probe) {
                                Ok(dispatch) => {
                                    if let Some(wid) = dispatch.stop_id {
                                        return Ok(ProbeOutcome::Stopped(self.finish_stop(dst, StopReason::ProbeHit(wid), *steps, false)?));
                                    }
                                }
                                Err(RuntimeError::EventQueueFull) => overflow = true,
                                Err(e) => return Err(e),
                            }
                        }
                        if overflow {
                            let stop_reason = if target_probe == Some(probe_id) || spec.mode == ProbeMode::Break {
                                StopReason::ProbeHit(probe_id)
                            } else {
                                StopReason::StepLimit
                            };
                            return Ok(ProbeOutcome::Stopped(self.finish_stop(dst, stop_reason, *steps, false)?));
                        }
                    }
                    StepEvent::Exited(code) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps, true)?));
                    }
                    StepEvent::Signal { signal: sig, terminal, .. } => {
                        let cur = if terminal {
                            loc
                        } else {
                            self.read_state().unwrap_or((BTreeMap::new(), None, loc)).2
                        };
                        let stop_reason = if terminal {
                            StopReason::Fault(FaultKind::Signal(u32::from(sig)))
                        } else {
                            StopReason::SignalStop(u32::from(sig))
                        };
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            cur,
                            stop_reason,
                            *steps,
                            terminal,
                        )?));
                    }
                }
            }
            Trigger::MemAccess { .. } => {
                return Err(RuntimeError::UnsupportedCapability(Capability::HardwareWatchpoint));
            }
        }
        if !matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_)) {
            self.emit_extra_projections(probe_id, spec, loc, regs)?;
        }
        Ok(ProbeOutcome::Continued(after_loc, after_thread))
    }

    fn select_stop_thread(
        &mut self,
        thread: Option<String>,
        entry_thread: Option<&str>,
        remote_stop: bool,
    ) -> Result<Option<String>, RuntimeError> {
        let Some(tid) = thread else {
            if remote_stop
                && entry_thread.is_some()
                && self.attestation.evidence_level != ir_protocol::EvidenceLevel::Diverged
            {
                self.attestation.evidence_level = self
                    .attestation
                    .evidence_level
                    .meet(ir_protocol::EvidenceLevel::Unverified);
                self.attestation.verified_bytes = 0;
                self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(
                    "stop reply omitted thread id; thread continuity could not be verified".into(),
                ));
            }
            return Ok(if remote_stop { None } else { self.client.current_thread.clone() });
        };
        if !is_valid_rsp_thread_id(&tid) {
            return Err(RuntimeError::RemoteIo);
        }
        if self.client.select_thread(&tid).is_err() {
            // Close the backend on refused implicit thread selection so no later
            // snapshot can read registers from the prior thread under the new stop.
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        if entry_thread != Some(tid.as_str())
            && self.attestation.evidence_level != ir_protocol::EvidenceLevel::Diverged
        {
            self.attestation.evidence_level = self
                .attestation
                .evidence_level
                .meet(ir_protocol::EvidenceLevel::Unverified);
            self.attestation.verified_bytes = 0;
            self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(
                "inter-thread stop occurred during run; observations may span multiple threads".into(),
            ));
        }
        Ok(Some(tid))
    }

    fn step_over_breakpoint(
        &mut self,
        rt_addr: u64,
        bp_kind: u32,
        bp_type: u8,
        steps: &mut u64,
        entry_thread: Option<&str>,
    ) -> Result<StepEvent, RuntimeError> {
        if self.client.remove_breakpoint(bp_type, rt_addr, bp_kind).is_err() {
            if self.client.is_desynced() {
                self.abort_transport();
            }
            return Err(RuntimeError::RemoteIo);
        }
        let step_reply = self.client.single_step();
        *steps = steps.saturating_add(1);
        if self.client.is_desynced() {
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        let rearm = if matches!(step_reply, Ok(StopReply::Exited(_) | StopReply::Terminated(_))) {
            Ok(())
        } else {
            self.client.set_breakpoint(bp_type, rt_addr, bp_kind)
        };
        if rearm.is_err() {
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        let reply = step_reply.map_err(|_| RuntimeError::RemoteIo)?;
        Ok(match reply {
            StopReply::Signal { signal: 5, thread, reason, watch_addr } => {
                let confirmed = self.select_stop_thread(thread, entry_thread, true)?;
                StepEvent::Trap { thread: confirmed, reason, watch_addr }
            }
            StopReply::Signal { signal, thread, .. } => {
                let confirmed = self.select_stop_thread(thread, entry_thread, true)?;
                StepEvent::Signal { thread: confirmed, signal, terminal: false }
            }
            StopReply::Exited(code) => StepEvent::Exited(code),
            StopReply::Terminated(sig) => StepEvent::Signal { thread: None, signal: sig, terminal: true },
        })
    }

    fn emit_extra_projections(
        &mut self,
        probe_id: ProbeId,
        spec: &ProbeSpec,
        loc: TargetAddr,
        regs: &BTreeMap<RegId, Bits>,
    ) -> Result<(), RuntimeError> {
        for proj in &spec.projections {
            if let Projection::MemSlice { base, offset, len } = proj {
                if let Some(b) = regs.get(base) {
                    let addr = b.low_u64().wrapping_add_signed(*offset);
                    match self.client.read_memory(addr, *len as usize) {
                        Ok(bytes) => {
                            let mut mem = ir_protocol::MemoryMap::default();
                            mem.insert(addr, bytes, false)?;
                            self.push_event(
                                probe_id,
                                EventPayload::Snapshot {
                                    id: format!("slice:{addr:#x}:{len}"),
                                    state: PartialState {
                                        location: loc,
                                        epoch: self.epoch,
                                        regs: BTreeMap::new(),
                                        mem,
                                        chase_ends: Vec::new(),
                                    },
                                    note: None,
                                },
                            )?;
                        }
                        Err(_) => {
                            self.push_event(
                                probe_id,
                                EventPayload::ProjectionOmitted {
                                    location: loc,
                                    failure: ProjectionFailure::MissingMemorySpan(AddrSpan {
                                        start: addr,
                                        len: u64::from(*len),
                                    }),
                                },
                            )?;
                        }
                    }
                } else {
                    self.push_event(
                        probe_id,
                        EventPayload::ProjectionOmitted {
                            location: loc,
                            failure: ProjectionFailure::MissingRegister(*base),
                        },
                    )?;
                }
            }
        }
        Ok(())
    }

    fn find_probe_at(&self, runtime_pc: u64, context: u32) -> Option<ProbeId> {
        self.probes
            .values()
            .find(|p| p.bp_type < 2 && p.runtime_addr == runtime_pc && p.context == context)
            .map(|p| p.id)
    }

    fn find_watch_probes(&self, reason: &str, watch_addr: Option<u64>) -> Vec<ProbeId> {
        let matches_span = |p: &&InstalledProbe| {
            p.bp_type >= 2
                && match (watch_addr, &p.spec.trigger) {
                    (Some(addr), Trigger::MemAccess { span, .. }) => span.contains(addr),
                    (None, Trigger::MemAccess { .. }) => true,
                    _ => false,
                }
        };
        let matches_access = |access: AccessKind, strict_awatch: bool| match reason {
            "watch" => access.writes(),
            "rwatch" => matches!(access, AccessKind::Read | AccessKind::ReadWrite),
            "awatch" if strict_awatch => access == AccessKind::ReadWrite,
            "awatch" => true,
            _ => false,
        };
        let collect = |strict_awatch: bool| -> Vec<ProbeId> {
            self.probes
                .values()
                .filter(matches_span)
                .filter(|p| matches!(p.spec.trigger, Trigger::MemAccess { access, .. } if matches_access(access, strict_awatch)))
                .map(|p| p.id)
                .collect()
        };
        let hits = collect(true);
        if hits.is_empty() && reason == "awatch" {
            collect(false)
        } else {
            hits
        }
    }

    fn handle_watch_stop(
        &mut self,
        reason: &str,
        watch_addr: Option<u64>,
        stop_loc: TargetAddr,
        target_probe: Option<ProbeId>,
    ) -> Result<WatchDispatch, RuntimeError> {
        let ids = self.find_watch_probes(reason, watch_addr);
        if ids.is_empty() {
            return Ok(WatchDispatch { matched: false, stop_id: None });
        }
        let mut target_hit = None;
        let mut break_hit = None;
        let mut overflow = false;
        for id in ids {
            let mode = match self.emit_watch_event(id, stop_loc) {
                Ok(m) => m,
                Err(RuntimeError::EventQueueFull) => {
                    overflow = true;
                    if let Some(m) = self.probes.get(&id.0).map(|p| p.spec.mode) {
                        if target_probe == Some(id) {
                            target_hit = Some(id);
                        } else if break_hit.is_none() && m == ProbeMode::Break {
                            break_hit = Some(id);
                        }
                        continue;
                    }
                    return Err(RuntimeError::EventQueueFull);
                }
                Err(e) => return Err(e),
            };
            if target_probe == Some(id) {
                target_hit = Some(id);
            } else if break_hit.is_none() && mode == ProbeMode::Break {
                break_hit = Some(id);
            }
        }
        if let Some(stop_id) = target_hit.or(break_hit) {
            return Ok(WatchDispatch { matched: true, stop_id: Some(stop_id) });
        }
        if overflow {
            return Err(RuntimeError::EventQueueFull);
        }
        Ok(WatchDispatch { matched: true, stop_id: None })
    }

    fn emit_watch_event(&mut self, id: ProbeId, stop_loc: TargetAddr) -> Result<ProbeMode, RuntimeError> {
        let (span, access, mode) = match &self.probes[&id.0].spec {
            ProbeSpec { trigger: Trigger::MemAccess { span, access }, mode, .. } => (*span, *access, *mode),
            _ => return Err(RuntimeError::InvalidProbe),
        };
        self.reverify_at_stop()?;
        self.push_event(
            id,
            EventPayload::WatchHit {
                stop_location: stop_loc,
                watched: span,
                trigger: access,
                delta: None,
            },
        )?;
        Ok(mode)
    }

    fn matches_handled_probe(&self, runtime_pc: u64, context: u32) -> bool {
        self.last_handled_probe.as_ref().is_some_and(|(t, _, h_pc, h_ctx)| {
            *t == self.client.current_thread && *h_pc == runtime_pc && *h_ctx == context
        })
    }

    fn step_past_handled_probe(
        &mut self,
        runtime_pc: u64,
        context: u32,
        steps: &mut u64,
    ) -> Result<Option<StopReply>, RuntimeError> {
        let Some((ref h_thread, handled_id, h_pc, h_ctx)) = self.last_handled_probe else {
            return Ok(None);
        };
        if *h_thread != self.client.current_thread || h_pc != runtime_pc || h_ctx != context {
            self.last_handled_probe = None;
            return Ok(None);
        }
        let Some((bp_kind, bp_type)) = self.probes.get(&handled_id.0).map(|p| (p.bp_kind, p.bp_type)) else {
            self.last_handled_probe = None;
            return Ok(None);
        };
        self.last_handled_probe = None;
        if self.client.remove_breakpoint(bp_type, runtime_pc, bp_kind).is_err() {
            if self.client.is_desynced() {
                self.abort_transport();
            }
            return Err(RuntimeError::RemoteIo);
        }
        let reply = self.client.single_step();
        *steps = steps.saturating_add(1);
        if self.client.is_desynced() {
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        let rearm = if matches!(reply, Ok(StopReply::Exited(_) | StopReply::Terminated(_))) {
            Ok(())
        } else {
            self.client.set_breakpoint(bp_type, runtime_pc, bp_kind)
        };
        if rearm.is_err() {
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        let reply = reply.map_err(|_| RuntimeError::RemoteIo)?;
        Ok(Some(reply))
    }

    fn finish_stop(
        &mut self,
        loc: TargetAddr,
        reason: StopReason,
        steps: u64,
        terminal: bool,
    ) -> Result<StopReport, RuntimeError> {
        // Preserve the true stop reason even if the event queue is already full.
        let _ = self.push_event(ProbeId(0), EventPayload::Stop { location: loc, reason });
        let report = StopReport {
            location: loc,
            epoch: self.epoch,
            reason,
            steps,
            events_truncated: self.capped,
        };
        if terminal {
            self.exited = Some(report);
        }
        Ok(report)
    }

    fn abort_transport(&mut self) {
        self.closed = true;
        self.aborted = true;
        self.client.abort_close();
    }

    /// Cleanly detach or kill the target, removing every owned breakpoint/watchpoint
    /// under one shared bounded deadline before sending `D`.
    pub fn shutdown_report(&mut self) -> Result<(), String> {
        if self.closed {
            return if self.aborted {
                Err("GDB RSP transport aborted before confirmed detach".into())
            } else {
                Ok(())
            };
        }
        self.closed = true;
        if self.client.is_desynced() {
            self.client.abort_close();
            return Err("GDB RSP transport desynchronized; closed without detach".into());
        }
        // A confirmed terminal reply (`W`/`X`) means no inferior remains to detach;
        // stubs like GNU gdbserver/QEMU may immediately close the socket.
        if self.exited.is_some() {
            self.client.abort_close();
            return Ok(());
        }
        match self.close_mode {
            CloseMode::Detach => {
                let mut errors = Vec::new();
                let now = std::time::Instant::now();
                let total_deadline = now + std::time::Duration::from_millis(500);
                // Reserve at least 150 ms of the shared 500 ms budget for `D` so a slow
                // stub or large probe table cannot exhaust the parent close grace window.
                let probe_deadline = now + std::time::Duration::from_millis(350);
                self.client.set_deadline(Some(probe_deadline));
                let owned: Vec<(u64, u8, u64, u32)> = self
                    .probes
                    .values()
                    .map(|p| (p.id.0, p.bp_type, p.runtime_addr, p.bp_kind))
                    .collect();
                for (id, bp_type, rt_addr, bp_kind) in owned {
                    if self.client.is_desynced() {
                        errors.push(format!("transport desynced before removing probe {id}"));
                        break;
                    }
                    let rem = probe_deadline.saturating_duration_since(std::time::Instant::now());
                    if rem.is_zero() {
                        errors.push(format!("probe removal deadline exceeded before removing probe {id}"));
                        break;
                    }
                    let res = if bp_type >= 2 {
                        self.client.remove_watchpoint(bp_type, rt_addr, bp_kind)
                    } else {
                        self.client.remove_breakpoint(bp_type, rt_addr, bp_kind)
                    };
                    match res {
                        Ok(()) => {
                            self.probes.remove(&id);
                        }
                        Err(e) => {
                            errors.push(format!("failed removing probe {id} at {rt_addr:#x}: {e}"));
                        }
                    }
                }
                if !self.client.is_desynced() {
                    self.client.set_deadline(Some(total_deadline));
                    let d_rem = total_deadline
                        .saturating_duration_since(std::time::Instant::now())
                        .max(std::time::Duration::from_millis(10));
                    if let Err(e) = self.client.detach_within(d_rem) {
                        errors.push(format!("detach failed: {e}"));
                    }
                } else {
                    self.client.abort_close();
                }
                self.client.set_deadline(None);
                if errors.is_empty() {
                    Ok(())
                } else {
                    Err(errors.join("; "))
                }
            }
            CloseMode::Kill => {
                let res = self.client.kill_within(std::time::Duration::from_millis(500));
                self.client.set_deadline(None);
                res
            }
        }
    }

    fn shutdown(&mut self) {
        if let Err(err) = self.shutdown_report() {
            eprintln!("ir-gdb-adapter: shutdown warning: {err}");
        }
    }
}

impl Drop for GdbMachine {
    fn drop(&mut self) {
        self.shutdown();
    }
}

impl ObservableMachine for GdbMachine {
    fn irpb_version(&self) -> ir_protocol::IrpbVersion {
        ir_protocol::IrpbVersion::controller_offer()
    }

    fn capture_code(&mut self, request: &ir_protocol::CodeSnapshotRequest) -> Result<ir_protocol::CodeSnapshotCapture, RuntimeError> {
        self.capture_at_stop(request)
    }

    fn contract(&self) -> &ImageContract {
        &self.contract
    }

    fn attestation(&self) -> AttestationReport {
        self.attestation.clone()
    }

    fn loaded_objects(&self) -> &[LoadedObject] {
        &self.objects
    }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        let (all_regs, _, location) = self.read_state()?;
        let client = &mut self.client;
        query.capture_with(
            location,
            self.epoch,
            |r| all_regs.get(&r).cloned().ok_or(RuntimeError::MissingRegister(r)),
            |mem, span| {
                let bytes = client
                    .read_memory(span.start, span.len as usize)
                    .map_err(|_| RuntimeError::MissingMemorySpan(span))?;
                // Remote RSP does not report page permissions; keep captured bytes
                // conservatively read-only instead of asserting writability.
                mem.insert(span.start, bytes, false)
            },
        )
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        spec.validate_for_arch(self.contract.target)?;
        if matches!(spec.trigger, Trigger::Exec(_) | Trigger::CallBoundary(_))
            && spec.projections.iter().any(|p| matches!(p, Projection::ReceiverVptr { .. }))
        {
            return Err(RuntimeError::InvalidProbe);
        }
        let (runtime_addr, context, bp_kind, bp_type) = match spec.trigger {
            Trigger::MemAccess { span, access } => {
                let len = u32::try_from(span.len).map_err(|_| RuntimeError::InvalidProbe)?;
                let wp_type = match access {
                    AccessKind::Write => 2,
                    AccessKind::Read => 3,
                    AccessKind::ReadWrite => 4,
                };
                if self.probes.values().any(|p| p.bp_type == wp_type && p.runtime_addr == span.start && p.bp_kind == len) {
                    return Err(RuntimeError::InvalidProbe);
                }
                // GNU gdbserver emits `watch:` (not `awatch:`) for reads on Z4, so overlapping
                // Z2 (write-only) and Z4 (read-write) watchpoints cannot be disambiguated honestly.
                if matches!(wp_type, 2 | 4)
                    && self.probes.values().any(|p| {
                        matches!((wp_type, p.bp_type), (2, 4) | (4, 2))
                            && matches!(p.spec.trigger, Trigger::MemAccess { span: existing, .. }
                                if existing.overlaps(span))
                    })
                {
                    return Err(RuntimeError::Trace(
                        "overlapping write-only (Z2) and access (Z4) GDB watchpoints cannot be disambiguated".into(),
                    ));
                }
                match self.client.set_watchpoint(wp_type, span.start, len) {
                    Ok(true) => (span.start, 0, len, wp_type),
                    Ok(false) => {
                        return Err(RuntimeError::UnsupportedCapability(Capability::HardwareWatchpoint));
                    }
                    Err(BpError::Refused(_)) => return Err(RuntimeError::InvalidProbe),
                    Err(BpError::Transport(_)) => {
                        self.abort_transport();
                        return Err(RuntimeError::RemoteIo);
                    }
                }
            }
            Trigger::Exec(coord) | Trigger::CallBoundary(coord) | Trigger::Transfer { at: coord, .. } => {
                self.contract
                    .target
                    .pc(ContextId(coord.context), coord.addr)
                    .map_err(|_| RuntimeError::InvalidAddress(coord.addr))?;
                let runtime_addr = self
                    .static_to_runtime(coord.addr)
                    .ok_or(RuntimeError::InvalidAddress(coord.addr))?;
                if !self.is_executable_runtime(runtime_addr) {
                    return Err(RuntimeError::InvalidAddress(coord.addr));
                }
                if !self.is_attested_runtime(runtime_addr) {
                    self.downgrade_unverified("probe installed inside unattested ROM/MMIO gap");
                }
                if self.find_probe_at(runtime_addr, coord.context).is_some() {
                    return Err(RuntimeError::InvalidProbe);
                }
                let bp_kind = self.layout.sw_breakpoint_kind(coord.context);
                let bp_type = match self.client.set_breakpoint_with_fallback(runtime_addr, bp_kind) {
                    Ok(kind) => kind,
                    Err(BpError::Refused(_)) => return Err(RuntimeError::InvalidProbe),
                    Err(BpError::Transport(_)) => {
                        self.abort_transport();
                        return Err(RuntimeError::RemoteIo);
                    }
                };
                (runtime_addr, coord.context, bp_kind, bp_type)
            }
        };
        let id = ProbeId(self.next_probe);
        self.next_probe += 1;
        self.probes.insert(
            id.0,
            InstalledProbe {
                id,
                spec,
                runtime_addr,
                context,
                bp_kind,
                bp_type,
            },
        );
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        let (rt_addr, bp_kind, bp_type) = self
            .probes
            .get(&id.0)
            .map(|p| (p.runtime_addr, p.bp_kind, p.bp_type))
            .ok_or(RuntimeError::UnknownProbe(id))?;
        // Retain ownership until the stub confirms removal.
        let res = if bp_type >= 2 {
            self.client.remove_watchpoint(bp_type, rt_addr, bp_kind)
        } else {
            self.client.remove_breakpoint(bp_type, rt_addr, bp_kind)
        };
        if res.is_err() {
            if self.client.is_desynced() {
                self.abort_transport();
            }
            return Err(RuntimeError::RemoteIo);
        }
        self.probes.remove(&id.0);
        if self.last_handled_probe.as_ref().is_some_and(|(_, pid, _, _)| *pid == id) {
            self.last_handled_probe = None;
        }
        Ok(())
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        if let RunUntil::Trigger(id) = until
            && !self.probes.contains_key(&id.0)
        {
            return Err(RuntimeError::UnknownProbe(id));
        }
        if let Some(done) = self.exited {
            return Ok(done);
        }
        self.capture.resuming();
        self.capped = false;
        let prev_dl = self.client.deadline();
        let prev_read = self.client.read_timeout();
        let prev_write = self.client.write_timeout();
        // Establish one absolute run deadline across streamed probes, stepping, and
        // continuations, reserving 2.5 s so Ctrl-C + stop reply completes before parent timeout.
        let run_dl = prev_read.map(|d| {
            let reserve = std::time::Duration::from_millis(2500);
            let budget = if d >= std::time::Duration::from_secs(3) {
                d - reserve
            } else {
                d
            };
            std::time::Instant::now() + budget
        });
        let effective_dl = match (prev_dl, run_dl) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        self.client.set_deadline(effective_dl);
        let mut steps = 0u64;
        let setup_and_run = (|| -> Result<(Option<ReturnWatch>, Result<StopReport, RuntimeError>), RuntimeError> {
        let return_watch = match until {
            RunUntil::Return(goal) => {
                let (regs, _, loc) = self.read_state()?;
                let mut mem = ir_protocol::MemoryMap::default();
                let expanded = goal.source(self.contract.target)?;
                let mut stack_slot = None;
                if let ReturnGoal::StackSlot { sp, offset, width, .. } = expanded
                    && let Some(sp_val) = regs.get(&sp)
                {
                    let slot_addr = sp_val.low_u64().wrapping_add_signed(offset);
                    let slot_bytes = usize::from(width.bits() / 8);
                    let span = AddrSpan::new(slot_addr, slot_bytes as u64)?;
                    if let Ok(word) = self.client.read_memory(slot_addr, slot_bytes) {
                        mem.insert(slot_addr, word, true)?;
                        stack_slot = Some((sp, span));
                    }
                }
                let ret_addr = match loc {
                    // `resolve_return` translates static module coordinates to runtime once.
                    TargetAddr::Module(static_coord) => {
                        let (addr, _) = resolve_return(&self.contract, goal, static_coord, &mem, |r| {
                            regs.get(&r)
                                .map(Bits::low_u64)
                                .ok_or(RuntimeError::MissingRegister(r))
                        })?;
                        addr
                    }
                    // For routines outside the main image (e.g. GBA IWRAM), decode directly
                    // against the runtime PC without calling placement.static_to_runtime.
                    TargetAddr::External { context, addr: runtime_pc } => {
                        let entry = ir_protocol::Address {
                            context: ContextId(context),
                            pc: runtime_pc,
                        };
                        match expanded {
                            ReturnGoal::Abi => unreachable!("expanded by goal.source"),
                            ReturnGoal::Address(at) => {
                                let (addr, _) = resolve_return(&self.contract, ReturnGoal::Address(at), at, &mem, |r| {
                                    regs.get(&r)
                                        .map(Bits::low_u64)
                                        .ok_or(RuntimeError::MissingRegister(r))
                                })?;
                                addr
                            }
                            ReturnGoal::Register { reg, encoding } => {
                                let raw = regs.get(&reg).map(Bits::low_u64).ok_or(RuntimeError::MissingRegister(reg))?;
                                encoding.decode(self.contract.target, entry, raw)?
                            }
                            ReturnGoal::StackSlot { sp, offset, width, endian, encoding } => {
                                let sp_val = regs.get(&sp).map(Bits::low_u64).ok_or(RuntimeError::MissingRegister(sp))?;
                                let start = sp_val.checked_add_signed(offset).ok_or(RuntimeError::InvalidAddress(sp_val))?;
                                let raw = ir_protocol::read_word(&mem, start, width, endian)?;
                                encoding.decode(self.contract.target, entry, raw)?
                            }
                        }
                    }
                };
                let mut return_thread = self.client.current_thread.clone();
                if return_thread.is_none() {
                    match self.client.list_threads() {
                        Ok(Some(tids)) if tids.len() == 1 => {
                            if self.client.select_thread(&tids[0]).is_err() {
                                if self.client.is_desynced() {
                                    self.abort_transport();
                                    return Err(RuntimeError::RemoteIo);
                                }
                                return Err(RuntimeError::Trace(
                                    "could not confirm current thread for return goal".into(),
                                ));
                            }
                            return_thread = Some(tids[0].clone());
                        }
                        Ok(Some(tids)) if tids.len() > 1 => {
                            return Err(RuntimeError::Trace(
                                "return goal requires a known current thread on multithreaded target".into(),
                            ));
                        }
                        Ok(_) => {}
                        Err(_) => {
                            if self.client.is_desynced() {
                                self.abort_transport();
                            }
                            return Err(RuntimeError::RemoteIo);
                        }
                    }
                }
                if return_thread.is_none() {
                    return Err(RuntimeError::Trace(
                        "return goal requires a positively identified thread".into(),
                    ));
                }
                let kind = self.layout.sw_breakpoint_kind(ret_addr.context.0);
                // Do not clobber an existing user probe at ret_pc.
                let owns_bp = self.find_probe_at(ret_addr.pc, ret_addr.context.0).is_none();
                let bp_type = if owns_bp {
                    match self.client.set_breakpoint_with_fallback(ret_addr.pc, kind) {
                        Ok(t) => t,
                        Err(BpError::Refused(_)) => return Err(RuntimeError::InvalidAddress(ret_addr.pc)),
                        Err(BpError::Transport(_)) => {
                            self.abort_transport();
                            return Err(RuntimeError::RemoteIo);
                        }
                    }
                } else {
                    0
                };
                Some(ReturnWatch {
                    pc: ret_addr.pc,
                    ctx: ret_addr.context.0,
                    kind,
                    bp_type,
                    owns_bp,
                    thread: return_thread,
                    stack_slot,
                })
            }
            RunUntil::Steps(_) | RunUntil::Trigger(_) | RunUntil::Exit => None,
        };
        // Capture after return-goal setup so singleton thread discovery does not self-downgrade.
        let run_thread = self.client.current_thread.clone();

        let result = (|| -> Result<StopReport, RuntimeError> {
            match until {
                RunUntil::Steps(limit) => {
                    let mut pending_probe_stop = false;
                    while pending_probe_stop || steps < limit {
                        let (regs, _, loc) = self.read_state()?;
                        let (pc_rt, ctx) = self.loc_runtime(loc);
                        // Check an unhandled probe at the current PC before stepping away.
                        let (reply, did_step, is_remote_stop) = if pending_probe_stop {
                            pending_probe_stop = false;
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()), watch_addr: None }, true, false)
                        } else if !self.matches_handled_probe(pc_rt, ctx)
                            && self.find_probe_at(pc_rt, ctx).is_some()
                        {
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()), watch_addr: None }, false, false)
                        } else if let Some(r) = self.step_past_handled_probe(pc_rt, ctx, &mut steps)? {
                            (r, true, true)
                        } else {
                            let r = self.client.single_step().map_err(|_| {
                                if self.client.is_desynced() {
                                    self.abort_transport();
                                }
                                RuntimeError::RemoteIo
                            })?;
                            steps += 1;
                            (r, true, true)
                        };
                        match reply {
                            StopReply::Exited(code) => {
                                self.epoch.advance()?;
                                return self.finish_stop(loc, StopReason::Exited(code), steps, true);
                            }
                            StopReply::Terminated(sig) => {
                                self.epoch.advance()?;
                                return self.finish_stop(
                                    loc,
                                    StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                                    steps,
                                    true,
                                );
                            }
                            StopReply::Signal { signal, thread, reason, watch_addr } => {
                                let stop_thread = self.select_stop_thread(thread, run_thread.as_deref(), is_remote_stop)?;
                                if did_step {
                                    self.epoch.advance()?;
                                }
                                if signal != 5 {
                                    let (_, _, cur_loc) = self.read_state()?;
                                    return self.finish_stop(
                                        cur_loc,
                                        StopReason::SignalStop(u32::from(signal)),
                                        steps,
                                        false,
                                    );
                                }
                                let (cur_regs, _, cur_loc) = if did_step {
                                    self.read_state()?
                                } else {
                                    (regs, None, loc)
                                };
                                if let Some(r_str) = reason.as_deref()
                                    && matches!(r_str, "watch" | "rwatch" | "awatch")
                                    && let Some(id) = self.handle_watch_stop(r_str, watch_addr, cur_loc, None)?.stop_id
                                {
                                    return self.finish_stop(cur_loc, StopReason::ProbeHit(id), steps, false);
                                }
                                let (cur_rt, cur_ctx) = self.loc_runtime(cur_loc);
                                if let Some(id) = self.find_probe_at(cur_rt, cur_ctx) {
                                    self.reverify_at_stop()?;
                                    let spec = self.probes[&id.0].spec.clone();
                                    let is_stepped = matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_));
                                    let outcome = match self.emit_probe_events(id, &spec, cur_loc, &cur_regs, &mut steps, Some(limit), None, stop_thread.as_deref()) {
                                        Ok(o) => o,
                                        Err(RuntimeError::EventQueueFull) if spec.mode == ProbeMode::Break => {
                                            return self.finish_stop(cur_loc, StopReason::ProbeHit(id), steps, false);
                                        }
                                        Err(e) => return Err(e),
                                    };
                                    match outcome {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after, _) if spec.mode == ProbeMode::Break => {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps, false);
                                        }
                                        ProbeOutcome::Continued(after, _) => {
                                            if is_stepped {
                                                let (after_rt, after_ctx) = self.loc_runtime(after);
                                                if self.find_probe_at(after_rt, after_ctx).is_some() {
                                                    pending_probe_stop = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let (_, _, loc) = self.read_state()?;
                    self.finish_stop(loc, StopReason::StepLimit, steps, false)
                }
                RunUntil::Trigger(_) | RunUntil::Return(_) | RunUntil::Exit => {
                    let target_probe = match until {
                        RunUntil::Trigger(id) => Some(id),
                        RunUntil::Steps(_) | RunUntil::Return(_) | RunUntil::Exit => None,
                    };
                    let mut pending_synthetic_trap = false;
                    let mut step_past_ret = false;
                    let mut last_confirmed_thread = run_thread.clone();
                    loop {
                        let (cur_regs, _, cur_loc) = self.read_state()?;
                        let (cur_rt, cur_ctx) = self.loc_runtime(cur_loc);
                        let (reply, did_step, check_current, was_interrupted, thread_already_checked) = if pending_synthetic_trap {
                            pending_synthetic_trap = false;
                            (StopReply::Signal { signal: 5, thread: last_confirmed_thread.clone(), reason: Some("swbreak".into()), watch_addr: None }, true, false, false, true)
                        } else if step_past_ret && let Some(ref w) = return_watch && cur_rt == w.pc && cur_ctx == w.ctx {
                            step_past_ret = false;
                            let ev = self.step_over_breakpoint(w.pc, w.kind, w.bp_type, &mut steps, run_thread.as_deref())?;
                            match ev {
                                StepEvent::Trap { thread, reason, watch_addr } => (StopReply::Signal { signal: 5, thread, reason, watch_addr }, true, false, false, true),
                                StepEvent::Exited(c) => (StopReply::Exited(c), true, false, false, true),
                                StepEvent::Signal { signal: s, terminal: true, .. } => (StopReply::Terminated(s), true, false, false, true),
                                StepEvent::Signal { thread, signal: s, terminal: false } => (StopReply::Signal { signal: s, thread, reason: None, watch_addr: None }, true, false, false, true),
                            }
                        } else if !self.matches_handled_probe(cur_rt, cur_ctx)
                            && self.find_probe_at(cur_rt, cur_ctx).is_some()
                        {
                            // Dispatch an unhandled probe already located at the current PC.
                            (StopReply::Signal { signal: 5, thread: self.client.current_thread.clone(), reason: Some("swbreak".into()), watch_addr: None }, false, true, false, true)
                        } else if let Some(step_reply) = self.step_past_handled_probe(cur_rt, cur_ctx, &mut steps)? {
                            (step_reply, true, false, false, false)
                        } else {
                            let (r, interrupted) = self.client.continue_run_interruptible().map_err(|_| {
                                if self.client.is_desynced() {
                                    self.abort_transport();
                                }
                                RuntimeError::RemoteIo
                            })?;
                            if interrupted {
                                // Restore pre-run deadline and socket timeouts so post-interrupt
                                // stop inspection (`Hg` / `g` / `m`) is not killed by the expired budget.
                                self.client.set_deadline(prev_dl);
                                self.client.restore_timeouts(prev_read, prev_write);
                            }
                            (r, false, false, interrupted, false)
                        };
                        match reply {
                            StopReply::Exited(code) => {
                                self.epoch.advance()?;
                                return self.finish_stop(cur_loc, StopReason::Exited(code), steps, true);
                            }
                            StopReply::Terminated(sig) => {
                                self.epoch.advance()?;
                                return self.finish_stop(
                                    cur_loc,
                                    StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                                    steps,
                                    true,
                                );
                            }
                            StopReply::Signal { signal, thread, reason, watch_addr } => {
                                let stop_thread = if thread_already_checked {
                                    thread
                                } else {
                                    self.select_stop_thread(thread, run_thread.as_deref(), true)?
                                };
                                last_confirmed_thread = stop_thread.clone();
                                if !check_current {
                                    self.epoch.advance()?;
                                }
                                let (regs, _, stop_loc) = if check_current {
                                    (cur_regs, None, cur_loc)
                                } else {
                                    self.read_state()?
                                };
                                // Handle non-trap signals before return/probe address matching;
                                // never swallow a real non-SIGINT signal into a timed-out interrupt.
                                if signal != 5 {
                                    let stop_reason = if was_interrupted && signal == 2 {
                                        StopReason::Interrupted
                                    } else {
                                        StopReason::SignalStop(u32::from(signal))
                                    };
                                    return self.finish_stop(stop_loc, stop_reason, steps, false);
                                }
                                if let Some(r_str) = reason.as_deref()
                                    && matches!(r_str, "watch" | "rwatch" | "awatch")
                                {
                                    let dispatch = self.handle_watch_stop(r_str, watch_addr, stop_loc, target_probe)?;
                                    if dispatch.matched {
                                        if let Some(id) = dispatch.stop_id {
                                            return self.finish_stop(stop_loc, StopReason::ProbeHit(id), steps, false);
                                        }
                                        if was_interrupted {
                                            return self.finish_stop(stop_loc, StopReason::Interrupted, steps, false);
                                        }
                                        // Note: on fault-before-access stubs, continuing in Stream mode
                                        // can re-hit the same watchpoint; Break mode is preferred there.
                                        continue;
                                    }
                                }
                                let (stop_rt, stop_ctx) = self.loc_runtime(stop_loc);
                                if let Some(ref w) = return_watch
                                    && stop_rt == w.pc
                                    && stop_ctx == w.ctx
                                {
                                    let thread_ok = w.thread.as_ref().is_some_and(|exp| {
                                        stop_thread.as_deref() == Some(exp.as_str())
                                    });
                                    let frame_ok = thread_ok && match w.stack_slot {
                                        Some((sp_reg, slot)) => regs
                                            .get(&sp_reg)
                                            .is_some_and(|v| v.low_u64() >= slot.start + slot.len),
                                        None => true,
                                    };
                                    if frame_ok {
                                        return self.finish_stop(stop_loc, StopReason::Returned(stop_loc), steps, false);
                                    }
                                    if w.owns_bp && self.find_probe_at(stop_rt, stop_ctx).is_none() {
                                        if was_interrupted {
                                            return self.finish_stop(stop_loc, StopReason::Interrupted, steps, false);
                                        }
                                        step_past_ret = true;
                                        continue;
                                    }
                                }
                                if let Some(id) = self.find_probe_at(stop_rt, stop_ctx) {
                                    self.reverify_at_stop()?;
                                    let spec = self.probes[&id.0].spec.clone();
                                    let is_stepped = matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_));
                                    // Never single-step a Transfer/CallBoundary probe once Ctrl-C was sent.
                                    if was_interrupted && is_stepped {
                                        return self.finish_stop(stop_loc, StopReason::Interrupted, steps, false);
                                    }
                                    let outcome = match self.emit_probe_events(id, &spec, stop_loc, &regs, &mut steps, None, target_probe, last_confirmed_thread.as_deref()) {
                                        Ok(o) => o,
                                        Err(RuntimeError::EventQueueFull)
                                            if target_probe == Some(id) || spec.mode == ProbeMode::Break =>
                                        {
                                            return self.finish_stop(stop_loc, StopReason::ProbeHit(id), steps, false);
                                        }
                                        Err(e) => return Err(e),
                                    };
                                    match outcome {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after, _)
                                            if target_probe == Some(id) || spec.mode == ProbeMode::Break =>
                                        {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps, false);
                                        }
                                        ProbeOutcome::Continued(after, post_thread) => {
                                            if was_interrupted {
                                                return self.finish_stop(after, StopReason::Interrupted, steps, false);
                                            }
                                            if is_stepped {
                                                let (after_rt, after_ctx) = self.loc_runtime(after);
                                                if return_watch.as_ref().is_some_and(|w| after_rt == w.pc && after_ctx == w.ctx)
                                                    || self.find_probe_at(after_rt, after_ctx).is_some()
                                                {
                                                    last_confirmed_thread = post_thread;
                                                    pending_synthetic_trap = true;
                                                }
                                            }
                                            continue;
                                        }
                                    }
                                }
                                if did_step {
                                    continue;
                                }
                                if was_interrupted {
                                    return self.finish_stop(stop_loc, StopReason::Interrupted, steps, false);
                                }
                                return self.finish_stop(
                                    stop_loc,
                                    StopReason::SignalStop(u32::from(signal)),
                                    steps,
                                    false,
                                );
                            }
                        }
                    }
                }
            }
        })();
        Ok((return_watch, result))
        })();
        self.client.set_deadline(prev_dl);
        self.client.restore_timeouts(prev_read, prev_write);
        let (return_watch, result) = match setup_and_run {
            Ok((rw, res)) => (rw, res),
            Err(e) => (None, Err(e)),
        };

        let terminal_stop = matches!(
            result,
            Ok(StopReport { reason: StopReason::Exited(_), .. })
        ) || self.exited.is_some();
        if let Some(w) = return_watch
            && w.owns_bp
            && !terminal_stop
            && !self.closed
            && (self.client.is_desynced() || self.client.remove_breakpoint(w.bp_type, w.pc, w.kind).is_err())
        {
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        match result {
            Err(RuntimeError::EventQueueFull) if self.capped => {
                // Never query registers from an already-terminated inferior.
                let loc = match self.exited {
                    Some(done) => done.location,
                    None => self.read_state()?.2,
                };
                self.reverify_at_stop()?;
                Ok(StopReport {
                    location: loc,
                    epoch: self.epoch,
                    reason: StopReason::StepLimit,
                    steps,
                    events_truncated: true,
                })
            }
            Ok(report) => {
                self.reverify_at_stop()?;
                Ok(report)
            }
            Err(err) => {
                self.downgrade_unverified("run returned error before stop-time reverification");
                Err(err)
            }
        }
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        self.event_bytes = 0;
        Ok(self.events.drain(..).collect())
    }

    fn list_threads(&mut self) -> Result<Vec<ThreadInfo>, RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        let cur_loc = if self.exited.is_some() {
            None
        } else {
            self.read_state().ok().map(|(_, _, loc)| loc)
        };
        match self.client.list_threads_checked() {
            Ok(Some((_, true))) => Err(RuntimeError::Trace(format!(
                "GDB thread list truncated at {} threads",
                ir_protocol::MAX_THREADS
            ))),
            Ok(Some((tids, false))) if !tids.is_empty() => {
                let active = self.client.current_thread.clone();
                let out: Vec<ThreadInfo> = tids
                    .into_iter()
                    .map(|id| {
                        let current = active.as_deref() == Some(id.as_str());
                        ThreadInfo {
                            id,
                            current,
                            location: if current { cur_loc } else { None },
                        }
                    })
                    .collect();
                Ok(out)
            }
            Ok(Some(_)) | Ok(None) => match self.client.current_thread.clone() {
                Some(id) => Ok(vec![ThreadInfo {
                    id,
                    current: true,
                    location: cur_loc,
                }]),
                None => Ok(Vec::new()),
            },
            Err(_) => {
                if self.client.is_desynced() {
                    self.abort_transport();
                }
                Err(RuntimeError::RemoteIo)
            }
        }
    }

    fn select_thread(&mut self, thread_id: &str) -> Result<(), RuntimeError> {
        validate_thread_id(thread_id)?;
        if !is_valid_rsp_thread_id(thread_id) {
            return Err(RuntimeError::Trace(format!("invalid RSP thread id {thread_id:?}")));
        }
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        match self.client.list_threads_checked() {
            Ok(Some((tids, false))) if !tids.is_empty() && !tids.iter().any(|t| t == thread_id) => {
                return Err(RuntimeError::Trace(format!("unknown thread {thread_id:?}")));
            }
            Ok(_) => {}
            Err(_) => {
                if self.client.is_desynced() {
                    self.abort_transport();
                }
                return Err(RuntimeError::RemoteIo);
            }
        }
        let prev_thread = self.client.current_thread.clone();
        if self.client.select_thread(thread_id).is_err() {
            if self.client.is_desynced() {
                self.abort_transport();
            }
            return Err(RuntimeError::RemoteIo);
        }
        if prev_thread.as_deref() != Some(thread_id) {
            self.last_handled_probe = None;
        }
        Ok(())
    }

    fn interrupt(&mut self) -> Result<StopReport, RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        if let Some(done) = self.exited {
            return Ok(done);
        }
        let (_, _, location) = self.read_state()?;
        self.reverify_at_stop()?;
        Ok(StopReport {
            location,
            epoch: self.epoch,
            reason: StopReason::Interrupted,
            steps: 0,
            events_truncated: self.capped,
        })
    }
}

impl MutableMachine for GdbMachine {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        if self.closed || self.client.is_desynced() {
            return Err(RuntimeError::RemoteIo);
        }
        if !delta.inputs.is_empty() {
            return Err(RuntimeError::UnsupportedCapability(Capability::Mutate));
        }
        validate_regs(self.contract.target, &delta.regs)?;
        // Preflight every nonempty memory range before mutating any register or memory.
        let mut exec_overlap = None;
        let mut overlapping_bps: Vec<(u64, u32)> = Vec::new();
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            let span = AddrSpan::new(*addr, bytes.len() as u64)?;
            if exec_overlap.is_none()
                && (self.exec_spans.iter().chain(&self.probe_spans).any(|s| s.overlaps(span))
                    || self.probes.values().any(|p| {
                        p.bp_type < 2
                            && span.overlaps(AddrSpan {
                                start: p.runtime_addr,
                                len: u64::from(p.bp_kind.max(1)),
                            })
                    }))
            {
                exec_overlap = Some(span.start);
            }
            for p in self.probes.values() {
                if p.bp_type == 0
                    && span.overlaps(AddrSpan {
                        start: p.runtime_addr,
                        len: u64::from(p.bp_kind.max(1)),
                    })
                    && !overlapping_bps.contains(&(p.runtime_addr, p.bp_kind))
                {
                    overlapping_bps.push((p.runtime_addr, p.bp_kind));
                }
            }
        }
        overlapping_bps.sort_unstable();
        let mut raw_slots = self.client.read_regs_slots().map_err(|_| {
            if self.client.is_desynced() {
                self.abort_transport();
            }
            RuntimeError::RemoteIo
        })?;
        let mut writes = Vec::with_capacity(delta.regs.len());
        let mut modified_end = 0usize;
        // Preflight every register write before mutating the target.
        for (&reg, value) in &delta.regs {
            let Some(write) = self
                .layout
                .encode_single_slots_range(&mut raw_slots, reg, value)
                .map_err(RuntimeError::Trace)?
            else {
                return Err(RuntimeError::MissingRegister(reg));
            };
            modified_end = modified_end.max(write.end);
            writes.push((write.gdb_regnum, write.bytes));
        }
        let mut need_full_g = false;
        let mut wrote_any_reg = false;
        for (gdb_num, enc) in writes {
            if self.client.write_reg_raw(gdb_num, &enc).is_err() {
                if self.client.is_desynced() {
                    // Even on the first register write, a lost reply is ambiguous:
                    // the write may already have committed on the target.
                    self.last_handled_probe = None;
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(
                        "register write failed with transport desync".into(),
                    ));
                    self.abort_transport();
                    return Err(RuntimeError::RemoteIo);
                }
                need_full_g = true;
            } else {
                wrote_any_reg = true;
            }
        }
        if need_full_g {
            // Replay the full register packet when every byte is available (preserving
            // unmodeled trailing bytes on XML-less exact-length MIPS stubs). Only when
            // `xx` (`None`) appears do we send a slot-aligned prefix; never emit literal
            // `xx` (GNU gdbserver 18.1 partially mutates rax before E01) or zero-fill.
            let first_none = raw_slots.iter().position(Option::is_none).unwrap_or(raw_slots.len());
            let prefix_len = if first_none == raw_slots.len() {
                raw_slots.len()
            } else {
                self.layout
                    .slots
                    .iter()
                    .filter(|s| s.offset + s.byte_len <= first_none)
                    .map(|s| s.offset + s.byte_len)
                    .max()
                    .unwrap_or(0)
                    .min(first_none)
            };
            if modified_end > prefix_len || prefix_len == 0 {
                if wrote_any_reg || self.client.is_desynced() {
                    self.last_handled_probe = None;
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(
                        "register write fallback G unavailable after partial write".into(),
                    ));
                    self.abort_transport();
                    return Err(RuntimeError::RemoteIo);
                }
                return Err(RuntimeError::Trace(
                    "GDB target does not support P write and modified register overlaps or follows an unavailable register slot".into(),
                ));
            }
            let prefix: Vec<u8> = raw_slots[..prefix_len]
                .iter()
                .map(|b| b.expect("prefix slots verified available"))
                .collect();
            if let Err(err) = self.client.write_regs_raw(&prefix) {
                // Once a `G` packet is transmitted, even a synchronous error reply cannot
                // prove atomic rejection (e.g. GNU gdbserver mutates rax before returning E01).
                let _ = err;
                self.last_handled_probe = None;
                self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(
                    "register write fallback G failed (state uncertain)".into(),
                ));
                self.abort_transport();
                return Err(RuntimeError::RemoteIo);
            }
            wrote_any_reg = true;
        }
        if let Some(start) = exec_overlap {
            // Mark diverged and advance code generation before writing so even a
            // partial mid-flight RSP M failure cannot leave base-image authority intact.
            self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
            self.attestation.verified_bytes = 0;
            self.attestation.code_generation = self.attestation.code_generation.next()?;
            self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                "write overlapped executable image span at {start:#x}"
            )));
        }
        // Temporarily remove overlapping software breakpoints so writes never clobber
        // trap patches or get overwritten when breakpoints are later removed.
        let mut removed_bps = Vec::with_capacity(overlapping_bps.len());
        for (bp_addr, bp_kind) in overlapping_bps {
            if let Err(err) = self.client.remove_breakpoint(0, bp_addr, bp_kind) {
                self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                if exec_overlap.is_none() {
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "failed removing overlapping software breakpoint at {bp_addr:#x}: {err}"
                    )));
                }
                let mut restore_failed = false;
                if !self.client.is_desynced() {
                    for &(rb_addr, rb_kind) in &removed_bps {
                        if self.client.set_breakpoint(0, rb_addr, rb_kind).is_err() {
                            restore_failed = true;
                            break;
                        }
                    }
                }
                if wrote_any_reg || restore_failed || self.client.is_desynced() {
                    self.last_handled_probe = None;
                    self.abort_transport();
                }
                return Err(RuntimeError::RemoteIo);
            }
            removed_bps.push((bp_addr, bp_kind));
        }
        let mut write_err = None;
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            if let Err((written, err)) = self.client.write_memory_progress(*addr, bytes) {
                self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                if exec_overlap.is_none() {
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "memory write failed at {addr:#x} after {written} byte(s): {err}"
                    )));
                }
                write_err = Some(());
                break;
            }
        }
        let mut rearm_failed = false;
        if !self.client.is_desynced() {
            for &(bp_addr, bp_kind) in &removed_bps {
                if let Err(err) = self.client.set_breakpoint(0, bp_addr, bp_kind) {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    if exec_overlap.is_none() {
                        self.attestation.code_generation = self.attestation.code_generation.next()?;
                    }
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "failed re-arming software breakpoint at {bp_addr:#x}: {err}"
                    )));
                    rearm_failed = true;
                    break;
                }
            }
        } else if !removed_bps.is_empty() {
            rearm_failed = true;
        }
        if rearm_failed || write_err.is_some() || self.client.is_desynced() {
            self.last_handled_probe = None;
            self.abort_transport();
            return Err(RuntimeError::RemoteIo);
        }
        if !delta.regs.is_empty() || !delta.mem.is_empty() {
            let pc_reg = self.contract.target.bank().pc;
            let pc_or_ctx_changed = delta.regs.keys().any(|r| {
                *r == pc_reg
                    || (self.contract.target.profile().isa() == ir_protocol::Isa::Gba
                        && *r == ir_protocol::registers::gba::T)
            });
            let mem_overlaps_handled = self.last_handled_probe.as_ref().is_some_and(|(_, _, h_pc, _)| {
                delta.mem.iter().any(|(addr, bytes)| {
                    !bytes.is_empty()
                        && *addr < h_pc.saturating_add(16)
                        && addr.saturating_add(bytes.len() as u64) > *h_pc
                })
            });
            if pc_or_ctx_changed || mem_overlaps_handled {
                self.last_handled_probe = None;
            }
            self.epoch.advance()?;
        }
        Ok(())
    }
}
