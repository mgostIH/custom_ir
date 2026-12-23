//! `ObservableMachine` + `MutableMachine` over GDB RSP (`CAP_OBSERVE | CAP_MUTATE`).
use std::collections::{BTreeMap, VecDeque};

use ir_protocol::{
    AddrSpan, AttestationReport, Bits, Capability, ContextId, Coord, Endian, Epoch, EventPayload,
    FaultKind, ImageContract, LoadedObject, MAX_QUEUED_EVENT_BYTES, MutableMachine,
    ObservableMachine, ObservedVptr, PartialState, ProbeId, ProbeMode, ProbeSpec, Projection,
    ProjectionFailure, RegId, ReturnGoal, RunUntil, RuntimeError, RuntimeEvent, StateDelta,
    StateQuery, StopReason, StopReport, TargetAddr, Trigger, resolve_return, validate_regs,
};

use crate::{
    regs::RegLayout,
    rsp::{RspClient, StopReply},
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
}

struct ReturnWatch {
    pc: u64,
    ctx: u32,
    kind: u32,
    owns_bp: bool,
    stack_slot: Option<(RegId, AddrSpan)>,
}

pub struct GdbMachine {
    client: RspClient,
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
    /// Tracks a probe stop that has already been dispatched at the current PC/ctx
    /// so we only step past handled hits and never skip a newly installed probe.
    last_handled_probe: Option<(ProbeId, u64, u32)>,
    closed: bool,
}

type RawState = (BTreeMap<RegId, Bits>, Option<u64>, TargetAddr);

enum ProbeOutcome {
    Continued(TargetAddr),
    Stopped(StopReport),
}

enum StepEvent {
    Trap,
    Exited(i32),
    Signal(u8, bool),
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
        let spans = self.reverify_spans.clone();
        for (span, expected) in spans {
            match self.client.read_memory_classified(span.start, expected.len()) {
                Ok(actual) if actual == expected => {}
                Ok(_) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "executable bytes changed at stop inside {:#x}..{:#x}",
                        span.start,
                        span.start.saturating_add(span.len)
                    )));
                    return Ok(());
                }
                Err(crate::rsp::ReadMemError::StubError(err)) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "stop-time executable reverification failed at {:#x}: {err}",
                        span.start
                    )));
                    return Ok(());
                }
                Err(crate::rsp::ReadMemError::Transport(err)) => {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                    self.attestation.verified_bytes = 0;
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "stop-time reverification transport failure at {:#x}: {err}",
                        span.start
                    )));
                    self.abort_transport();
                    return Err(RuntimeError::RemoteIo);
                }
            }
        }
        Ok(())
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

    fn emit_probe_events(
        &mut self,
        probe_id: ProbeId,
        spec: &ProbeSpec,
        loc: TargetAddr,
        regs: &BTreeMap<RegId, Bits>,
        steps: &mut u64,
        step_budget: Option<u64>,
    ) -> Result<ProbeOutcome, RuntimeError> {
        let coord = match loc {
            TargetAddr::Module(c) => c,
            TargetAddr::External { addr, .. } => return Err(RuntimeError::InvalidAddress(addr)),
        };
        let mut after_loc = loc;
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
                self.push_event(probe_id, EventPayload::Hit { coord, regs: captured })?;
                let (rt, ctx) = self.loc_runtime(loc);
                self.last_handled_probe = Some((probe_id, rt, ctx));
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
                let bp_kind = self.layout.sw_breakpoint_kind(at.context);
                let step_ev = self.step_over_breakpoint(rt_addr, bp_kind, steps)?;
                match step_ev {
                    StepEvent::Trap => {
                        let (_, _, dst) = self.read_state()?;
                        after_loc = dst;
                        self.last_handled_probe = None;
                        self.push_event(
                            probe_id,
                            EventPayload::Transfer {
                                src: *at,
                                dst,
                                kind: *kind,
                                vptr,
                                vptr_offset,
                                owner: None,
                            },
                        )?;
                        let (after_regs, _, _) = self.read_state()?;
                        self.emit_extra_projections(probe_id, spec, dst, &after_regs)?;
                    }
                    StepEvent::Exited(code) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps, true)?));
                    }
                    StepEvent::Signal(sig, terminal) => {
                        let (_, _, cur) = self.read_state().unwrap_or((BTreeMap::new(), None, loc));
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            cur,
                            StopReason::Fault(FaultKind::Signal(u32::from(sig))),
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
                let bp_kind = self.layout.sw_breakpoint_kind(at.context);
                let step_ev = self.step_over_breakpoint(rt_addr, bp_kind, steps)?;
                match step_ev {
                    StepEvent::Trap => {
                        let (_, _, dst) = self.read_state()?;
                        after_loc = dst;
                        self.last_handled_probe = None;
                        self.push_event(
                            probe_id,
                            EventPayload::CallSample {
                                site: *at,
                                callee: dst,
                                regs: reg_vals,
                                return_reg: None,
                                owner: None,
                            },
                        )?;
                    }
                    StepEvent::Exited(code) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps, true)?));
                    }
                    StepEvent::Signal(sig, terminal) => {
                        let (_, _, cur) = self.read_state().unwrap_or((BTreeMap::new(), None, loc));
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            cur,
                            StopReason::Fault(FaultKind::Signal(u32::from(sig))),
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
        if !matches!(spec.trigger, Trigger::Transfer { .. }) {
            self.emit_extra_projections(probe_id, spec, loc, regs)?;
        }
        Ok(ProbeOutcome::Continued(after_loc))
    }

    fn step_over_breakpoint(&mut self, rt_addr: u64, bp_kind: u32, steps: &mut u64) -> Result<StepEvent, RuntimeError> {
        self.client
            .remove_sw_breakpoint(rt_addr, bp_kind)
            .map_err(|_| RuntimeError::RemoteIo)?;
        let step_reply = self.client.single_step();
        *steps = steps.saturating_add(1);
        let rearm = self.client.set_sw_breakpoint(rt_addr, bp_kind);
        let reply = step_reply.map_err(|_| RuntimeError::RemoteIo)?;
        if rearm.is_err() && !matches!(reply, StopReply::Exited(_) | StopReply::Terminated(_)) {
            return Err(RuntimeError::RemoteIo);
        }
        Ok(match reply {
            StopReply::Signal { signal: 5, thread, .. } => {
                if let Some(tid) = thread {
                    let _ = self.client.select_thread(&tid);
                }
                StepEvent::Trap
            }
            StopReply::Signal { signal, thread, .. } => {
                if let Some(tid) = thread {
                    let _ = self.client.select_thread(&tid);
                }
                StepEvent::Signal(signal, false)
            }
            StopReply::Exited(code) => StepEvent::Exited(code),
            StopReply::Terminated(sig) => StepEvent::Signal(sig, true),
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
            .find(|p| p.runtime_addr == runtime_pc && p.context == context)
            .map(|p| p.id)
    }

    fn step_past_handled_probe(
        &mut self,
        runtime_pc: u64,
        context: u32,
        steps: &mut u64,
    ) -> Result<Option<StopReply>, RuntimeError> {
        let Some((handled_id, h_pc, h_ctx)) = self.last_handled_probe else {
            return Ok(None);
        };
        if h_pc != runtime_pc || h_ctx != context {
            self.last_handled_probe = None;
            return Ok(None);
        }
        let Some(bp_kind) = self.probes.get(&handled_id.0).map(|p| p.bp_kind) else {
            self.last_handled_probe = None;
            return Ok(None);
        };
        self.last_handled_probe = None;
        self.client
            .remove_sw_breakpoint(runtime_pc, bp_kind)
            .map_err(|_| RuntimeError::RemoteIo)?;
        let reply = self.client.single_step();
        *steps = steps.saturating_add(1);
        let rearm = self.client.set_sw_breakpoint(runtime_pc, bp_kind);
        let reply = reply.map_err(|_| RuntimeError::RemoteIo)?;
        if rearm.is_err() && !matches!(reply, StopReply::Exited(_) | StopReply::Terminated(_)) {
            return Err(RuntimeError::RemoteIo);
        }
        Ok(Some(reply))
    }

    fn finish_stop(
        &mut self,
        loc: TargetAddr,
        reason: StopReason,
        steps: u64,
        terminal: bool,
    ) -> Result<StopReport, RuntimeError> {
        let report = StopReport {
            location: loc,
            epoch: self.epoch,
            reason,
            steps,
        };
        if terminal {
            self.exited = Some(report);
        }
        self.push_event(ProbeId(0), EventPayload::Stop { location: loc, reason })?;
        Ok(report)
    }

    fn abort_transport(&mut self) {
        self.closed = true;
        self.client.abort_close();
    }

    fn shutdown(&mut self) {
        if self.closed {
            return;
        }
        self.closed = true;
        if self.client.is_desynced() {
            self.client.abort_close();
            return;
        }
        match self.close_mode {
            CloseMode::Detach => {
                let _ = self.client.detach();
            }
            CloseMode::Kill => {
                let _ = self.client.kill();
            }
        }
    }
}

impl Drop for GdbMachine {
    fn drop(&mut self) {
        self.shutdown();
    }
}

impl ObservableMachine for GdbMachine {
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
        spec.validate_for_arch(self.contract.target)?;
        if matches!(spec.trigger, Trigger::Exec(_) | Trigger::CallBoundary(_))
            && spec.projections.iter().any(|p| matches!(p, Projection::ReceiverVptr { .. }))
        {
            return Err(RuntimeError::InvalidProbe);
        }
        let coord = match spec.trigger {
            Trigger::Exec(c) | Trigger::CallBoundary(c) | Trigger::Transfer { at: c, .. } => c,
            Trigger::MemAccess { .. } => {
                return Err(RuntimeError::UnsupportedCapability(Capability::HardwareWatchpoint));
            }
        };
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
        self.client
            .set_sw_breakpoint(runtime_addr, bp_kind)
            .map_err(|_| RuntimeError::RemoteIo)?;
        let id = ProbeId(self.next_probe);
        self.next_probe += 1;
        self.probes.insert(
            id.0,
            InstalledProbe {
                id,
                spec,
                runtime_addr,
                context: coord.context,
                bp_kind,
            },
        );
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        let (rt_addr, bp_kind) = self
            .probes
            .get(&id.0)
            .map(|p| (p.runtime_addr, p.bp_kind))
            .ok_or(RuntimeError::UnknownProbe(id))?;
        // Retain ownership until the stub confirms removal.
        self.client
            .remove_sw_breakpoint(rt_addr, bp_kind)
            .map_err(|_| RuntimeError::RemoteIo)?;
        self.probes.remove(&id.0);
        if self.last_handled_probe.is_some_and(|(pid, _, _)| pid == id) {
            self.last_handled_probe = None;
        }
        Ok(())
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        if let RunUntil::Trigger(id) = until
            && !self.probes.contains_key(&id.0)
        {
            return Err(RuntimeError::UnknownProbe(id));
        }
        if let Some(done) = self.exited {
            return Ok(done);
        }
        self.capped = false;
        let mut steps = 0u64;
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
                let kind = self.layout.sw_breakpoint_kind(ret_addr.context.0);
                // Do not clobber an existing user probe at ret_pc.
                let owns_bp = self.find_probe_at(ret_addr.pc, ret_addr.context.0).is_none();
                if owns_bp {
                    self.client
                        .set_sw_breakpoint(ret_addr.pc, kind)
                        .map_err(|_| RuntimeError::RemoteIo)?;
                }
                Some(ReturnWatch {
                    pc: ret_addr.pc,
                    ctx: ret_addr.context.0,
                    kind,
                    owns_bp,
                    stack_slot,
                })
            }
            RunUntil::Steps(_) | RunUntil::Trigger(_) | RunUntil::Exit => None,
        };

        let result = (|| -> Result<StopReport, RuntimeError> {
            match until {
                RunUntil::Steps(limit) => {
                    let mut pending_probe_stop = false;
                    while pending_probe_stop || steps < limit {
                        let (regs, _, loc) = self.read_state()?;
                        let (pc_rt, ctx) = self.loc_runtime(loc);
                        // Check an unhandled probe at the current PC before stepping away.
                        let (reply, did_step) = if pending_probe_stop {
                            pending_probe_stop = false;
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()) }, true)
                        } else if self.last_handled_probe.is_none()
                            && self.find_probe_at(pc_rt, ctx).is_some()
                        {
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()) }, false)
                        } else if let Some(r) = self.step_past_handled_probe(pc_rt, ctx, &mut steps)? {
                            (r, true)
                        } else {
                            let r = self.client.single_step().map_err(|_| RuntimeError::RemoteIo)?;
                            steps += 1;
                            (r, true)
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
                            StopReply::Signal { signal, thread, .. } => {
                                if let Some(tid) = thread {
                                    let _ = self.client.select_thread(&tid);
                                }
                                if did_step {
                                    self.epoch.advance()?;
                                }
                                if signal != 5 {
                                    let (_, _, cur_loc) = self.read_state()?;
                                    return self.finish_stop(
                                        cur_loc,
                                        StopReason::Fault(FaultKind::Signal(u32::from(signal))),
                                        steps,
                                        false,
                                    );
                                }
                                let (cur_regs, _, cur_loc) = if did_step {
                                    self.read_state()?
                                } else {
                                    (regs, None, loc)
                                };
                                let (cur_rt, cur_ctx) = self.loc_runtime(cur_loc);
                                if let Some(id) = self.find_probe_at(cur_rt, cur_ctx) {
                                    self.reverify_at_stop()?;
                                    let spec = self.probes[&id.0].spec.clone();
                                    let is_stepped = matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_));
                                    match self.emit_probe_events(id, &spec, cur_loc, &cur_regs, &mut steps, Some(limit))? {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after) if spec.mode == ProbeMode::Break => {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps, false);
                                        }
                                        ProbeOutcome::Continued(after) => {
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
                    loop {
                        let (cur_regs, _, cur_loc) = self.read_state()?;
                        let (cur_rt, cur_ctx) = self.loc_runtime(cur_loc);
                        let (reply, did_step, check_current) = if pending_synthetic_trap {
                            pending_synthetic_trap = false;
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()) }, true, false)
                        } else if step_past_ret && let Some(ref w) = return_watch && cur_rt == w.pc && cur_ctx == w.ctx {
                            step_past_ret = false;
                            let ev = self.step_over_breakpoint(w.pc, w.kind, &mut steps)?;
                            match ev {
                                StepEvent::Trap => (StopReply::Signal { signal: 5, thread: None, reason: None }, true, false),
                                StepEvent::Exited(c) => (StopReply::Exited(c), true, false),
                                StepEvent::Signal(s, true) => (StopReply::Terminated(s), true, false),
                                StepEvent::Signal(s, false) => (StopReply::Signal { signal: s, thread: None, reason: None }, true, false),
                            }
                        } else if self.last_handled_probe.is_none()
                            && self.find_probe_at(cur_rt, cur_ctx).is_some()
                        {
                            // Dispatch an unhandled probe already located at the current PC.
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()) }, false, true)
                        } else if let Some(step_reply) = self.step_past_handled_probe(cur_rt, cur_ctx, &mut steps)? {
                            (step_reply, true, false)
                        } else {
                            (self.client.continue_run().map_err(|_| RuntimeError::RemoteIo)?, false, false)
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
                            StopReply::Signal { signal, thread, .. } => {
                                if let Some(tid) = thread {
                                    let _ = self.client.select_thread(&tid);
                                }
                                if !check_current {
                                    self.epoch.advance()?;
                                }
                                let (regs, _, stop_loc) = if check_current {
                                    (cur_regs, None, cur_loc)
                                } else {
                                    self.read_state()?
                                };
                                // Handle non-trap signals before return/probe address matching.
                                if signal != 5 {
                                    return self.finish_stop(
                                        stop_loc,
                                        StopReason::Fault(FaultKind::Signal(u32::from(signal))),
                                        steps,
                                        false,
                                    );
                                }
                                let (stop_rt, stop_ctx) = self.loc_runtime(stop_loc);
                                if let Some(ref w) = return_watch
                                    && stop_rt == w.pc
                                    && stop_ctx == w.ctx
                                {
                                    let frame_ok = match w.stack_slot {
                                        Some((sp_reg, slot)) => regs
                                            .get(&sp_reg)
                                            .is_some_and(|v| v.low_u64() >= slot.start + slot.len),
                                        None => true,
                                    };
                                    if frame_ok {
                                        return self.finish_stop(stop_loc, StopReason::Returned(stop_loc), steps, false);
                                    }
                                    if w.owns_bp && self.find_probe_at(stop_rt, stop_ctx).is_none() {
                                        step_past_ret = true;
                                        continue;
                                    }
                                }
                                if let Some(id) = self.find_probe_at(stop_rt, stop_ctx) {
                                    self.reverify_at_stop()?;
                                    let spec = self.probes[&id.0].spec.clone();
                                    let is_stepped = matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_));
                                    match self.emit_probe_events(id, &spec, stop_loc, &regs, &mut steps, None)? {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after)
                                            if target_probe == Some(id) || spec.mode == ProbeMode::Break =>
                                        {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps, false);
                                        }
                                        ProbeOutcome::Continued(after) => {
                                            if is_stepped {
                                                let (after_rt, after_ctx) = self.loc_runtime(after);
                                                if return_watch.as_ref().is_some_and(|w| after_rt == w.pc && after_ctx == w.ctx)
                                                    || self.find_probe_at(after_rt, after_ctx).is_some()
                                                {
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
                                return self.finish_stop(
                                    stop_loc,
                                    StopReason::Fault(FaultKind::Trap(ir_protocol::TrapReason::Arch(u32::from(signal)))),
                                    steps,
                                    false,
                                );
                            }
                        }
                    }
                }
            }
        })();

        let terminal_stop = matches!(
            result,
            Ok(StopReport { reason: StopReason::Exited(_), .. })
        ) || self.exited.is_some();
        if let Some(w) = return_watch
            && w.owns_bp
            && !terminal_stop
            && !self.closed
            && (self.client.is_desynced() || self.client.remove_sw_breakpoint(w.pc, w.kind).is_err())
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
}

impl MutableMachine for GdbMachine {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        if !delta.inputs.is_empty() {
            return Err(RuntimeError::UnsupportedCapability(Capability::Mutate));
        }
        validate_regs(self.contract.target, &delta.regs)?;
        // Preflight every nonempty memory range before mutating any register or memory.
        let mut exec_overlap = None;
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            let span = AddrSpan::new(*addr, bytes.len() as u64)?;
            if exec_overlap.is_none()
                && self.exec_spans.iter().chain(&self.probe_spans).any(|s| s.overlaps(span))
            {
                exec_overlap = Some(span.start);
            }
        }
        let mut raw_slots = self.client.read_regs_slots().map_err(|_| RuntimeError::RemoteIo)?;
        let mut writes = Vec::with_capacity(delta.regs.len());
        // Preflight every register write before mutating the target.
        for (&reg, value) in &delta.regs {
            let Some((gdb_num, enc)) = self
                .layout
                .encode_single_slots(&mut raw_slots, reg, value)
                .map_err(|_| RuntimeError::MissingRegister(reg))?
            else {
                return Err(RuntimeError::MissingRegister(reg));
            };
            writes.push((gdb_num, enc));
        }
        let mut need_full_g = false;
        for (gdb_num, enc) in writes {
            if self.client.write_reg_raw(gdb_num, &enc).is_err() {
                need_full_g = true;
            }
        }
        if need_full_g {
            let full: Vec<u8> = raw_slots
                .into_iter()
                .collect::<Option<Vec<u8>>>()
                .ok_or(RuntimeError::RemoteIo)?;
            self.client
                .write_regs_raw(&full)
                .map_err(|_| RuntimeError::RemoteIo)?;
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
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            if let Err(err) = self.client.write_memory(*addr, bytes) {
                self.attestation.evidence_level = ir_protocol::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                if exec_overlap.is_none() {
                    self.attestation.detail = Some(ir_protocol::truncate_attestation_detail(format!(
                        "memory write failed at {addr:#x}: {err}"
                    )));
                }
                return Err(RuntimeError::RemoteIo);
            }
        }
        if !delta.regs.is_empty() || !delta.mem.is_empty() {
            self.last_handled_probe = None;
            self.epoch.advance()?;
        }
        Ok(())
    }
}
