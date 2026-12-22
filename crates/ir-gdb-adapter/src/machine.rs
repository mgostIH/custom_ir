//! `ObservableMachine` + `MutableMachine` over GDB RSP (`CAP_OBSERVE | CAP_MUTATE`).
use std::collections::{BTreeMap, VecDeque};

use ir_protocol::{
    AddrSpan, Bits, Capability, ContextId, Coord, Endian, Epoch, EventPayload, FaultKind,
    ImageContract, LoadedObject, MAX_QUEUED_EVENT_BYTES, MutableMachine,
    ObservableMachine, ObservedVptr, PartialState, ProbeId, ProbeMode, ProbeSpec, Projection,
    ProjectionFailure, RegId, ReturnGoal, RunUntil, RuntimeError, RuntimeEvent, StateDelta,
    StateQuery, StopReason, StopReport, TargetAddr, Trigger, Width, resolve_return,
    validate_regs,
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
    pub objects: Vec<LoadedObject>,
    pub layout: RegLayout,
    pub max_events: usize,
    pub close_mode: CloseMode,
}

struct InstalledProbe {
    id: ProbeId,
    spec: ProbeSpec,
    runtime_addr: u64,
    bp_kind: u32,
}

pub struct GdbMachine {
    client: RspClient,
    contract: ImageContract,
    objects: Vec<LoadedObject>,
    layout: RegLayout,
    epoch: Epoch,
    next_probe: u64,
    probes: BTreeMap<u64, InstalledProbe>,
    events: VecDeque<RuntimeEvent>,
    event_bytes: usize,
    max_events: usize,
    close_mode: CloseMode,
    exited: Option<StopReport>,
    closed: bool,
}

type RawState = (Vec<u8>, BTreeMap<RegId, Bits>, Option<u64>, TargetAddr);

enum ProbeOutcome {
    Continued(TargetAddr),
    Stopped(StopReport),
}

impl GdbMachine {
    pub fn new(client: RspClient, config: GdbConfig) -> Self {
        Self {
            client,
            contract: config.contract,
            objects: config.objects,
            layout: config.layout,
            epoch: Epoch(0),
            next_probe: 1,
            probes: BTreeMap::new(),
            events: VecDeque::new(),
            event_bytes: 0,
            max_events: config.max_events.max(1),
            close_mode: config.close_mode,
            exited: None,
            closed: false,
        }
    }

    fn read_state(&mut self) -> Result<RawState, RuntimeError> {
        let raw = self.client.read_regs_raw().map_err(|_| RuntimeError::RemoteIo)?;
        let (regs, flags) = self
            .layout
            .decode_bytes(&raw)
            .map_err(|_| RuntimeError::RemoteIo)?;
        let loc = self.location_from_regs(&regs);
        Ok((raw, regs, flags, loc))
    }

    fn location_from_regs(&self, regs: &BTreeMap<RegId, Bits>) -> TargetAddr {
        let pc_reg = self.contract.target.bank().pc;
        let pc = regs.get(&pc_reg).map_or(0, Bits::low_u64);
        let ctx = match self.contract.target.profile().isa() {
            ir_protocol::Isa::Gba => regs
                .get(&ir_protocol::registers::gba::T)
                .map_or(0, |b| b.low_u64() as u32),
            ir_protocol::Isa::X86_64 | ir_protocol::Isa::MipsO32 => 0,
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

    fn static_to_runtime(&self, static_va: u64) -> Option<u64> {
        self.contract.placement.static_to_runtime(static_va)
    }

    fn runtime_to_static(&self, runtime_va: u64) -> Option<u64> {
        let p = &self.contract.placement;
        let in_span = p.mapping_spans.iter().any(|s| s.contains(runtime_va));
        if !in_span {
            return None;
        }
        p.runtime_to_static(runtime_va)
    }

    fn push_event(&mut self, probe_id: ProbeId, payload: EventPayload) -> Result<(), RuntimeError> {
        let event = RuntimeEvent {
            epoch: self.epoch,
            probe_id,
            payload,
        };
        let sz = event.retained_bytes();
        if self.events.len() >= self.max_events || self.event_bytes.saturating_add(sz) > MAX_QUEUED_EVENT_BYTES {
            return Err(RuntimeError::EventQueueFull);
        }
        self.event_bytes += sz;
        self.events.push_back(event);
        Ok(())
    }

    fn read_word_remote(&mut self, addr: u64, width: Width, endian: Endian) -> Result<u64, RuntimeError> {
        let n = usize::from(width.bits() / 8);
        let bytes = self
            .client
            .read_memory(addr, n)
            .map_err(|_| RuntimeError::MissingMemorySpan(AddrSpan { start: addr, len: n as u64 }))?;
        let mut buf = [0u8; 8];
        match endian {
            Endian::Little => buf[..n].copy_from_slice(&bytes),
            Endian::Big => buf[8 - n..].copy_from_slice(&bytes),
        }
        Ok(match endian {
            Endian::Little => u64::from_le_bytes(buf),
            Endian::Big => u64::from_be_bytes(buf),
        })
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
            TargetAddr::External { context, addr } => Coord { context, addr },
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
                            }
                        }
                    }
                }
                self.push_event(probe_id, EventPayload::Hit { coord, regs: captured })?;
            }
            Trigger::Transfer { at, kind } => {
                if let Some(limit) = step_budget && *steps >= limit {
                    return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::StepLimit, *steps)?));
                }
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
                            let w = self.contract.target.profile().register_pointer_width();
                            let e = self.contract.target.profile().endian();
                            if let Ok(raw_vp) = self.read_word_remote(load_addr, w, e) {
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
                                            len: u64::from(w.bits() / 8),
                                        }),
                                    },
                                )?;
                            }
                        }
                    }
                }
                let rt_addr = self.static_to_runtime(at.addr).unwrap_or(at.addr);
                let bp_kind = self.layout.sw_breakpoint_kind(at.context);
                self.client
                    .remove_sw_breakpoint(rt_addr, bp_kind)
                    .map_err(|_| RuntimeError::RemoteIo)?;
                let step_reply = self.client.single_step();
                *steps = steps.saturating_add(1);
                let rearm = self.client.set_sw_breakpoint(rt_addr, bp_kind);
                if rearm.is_err() && !matches!(step_reply, Ok(StopReply::Exited(_) | StopReply::Terminated(_))) {
                    return Err(RuntimeError::RemoteIo);
                }
                match step_reply {
                    Ok(StopReply::Signal { thread, .. }) => {
                        if let Some(tid) = thread {
                            let _ = self.client.select_thread(&tid);
                        }
                        let (_, after_regs, _, dst) = self.read_state()?;
                        after_loc = dst;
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
                        self.emit_extra_projections(probe_id, spec, dst, &after_regs)?;
                    }
                    Ok(StopReply::Exited(code)) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps)?));
                    }
                    Ok(StopReply::Terminated(sig)) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            loc,
                            StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                            *steps,
                        )?));
                    }
                    Err(_) => return Err(RuntimeError::RemoteIo),
                }
            }
            Trigger::CallBoundary(at) => {
                if let Some(limit) = step_budget && *steps >= limit {
                    return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::StepLimit, *steps)?));
                }
                let mut reg_vals = BTreeMap::new();
                for proj in &spec.projections {
                    if let Projection::Regs(list) = proj {
                        for &r in list {
                            if let Some(v) = regs.get(&r) {
                                reg_vals.insert(r, v.low_u64());
                            }
                        }
                    }
                }
                let rt_addr = self.static_to_runtime(at.addr).unwrap_or(at.addr);
                let bp_kind = self.layout.sw_breakpoint_kind(at.context);
                self.client
                    .remove_sw_breakpoint(rt_addr, bp_kind)
                    .map_err(|_| RuntimeError::RemoteIo)?;
                let step_reply = self.client.single_step();
                *steps = steps.saturating_add(1);
                let rearm = self.client.set_sw_breakpoint(rt_addr, bp_kind);
                if rearm.is_err() && !matches!(step_reply, Ok(StopReply::Exited(_) | StopReply::Terminated(_))) {
                    return Err(RuntimeError::RemoteIo);
                }
                match step_reply {
                    Ok(StopReply::Signal { thread, .. }) => {
                        if let Some(tid) = thread {
                            let _ = self.client.select_thread(&tid);
                        }
                        let (_, _, _, dst) = self.read_state()?;
                        after_loc = dst;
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
                    Ok(StopReply::Exited(code)) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(loc, StopReason::Exited(code), *steps)?));
                    }
                    Ok(StopReply::Terminated(sig)) => {
                        return Ok(ProbeOutcome::Stopped(self.finish_stop(
                            loc,
                            StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                            *steps,
                        )?));
                    }
                    Err(_) => return Err(RuntimeError::RemoteIo),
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

    fn emit_extra_projections(
        &mut self,
        probe_id: ProbeId,
        spec: &ProbeSpec,
        loc: TargetAddr,
        regs: &BTreeMap<RegId, Bits>,
    ) -> Result<(), RuntimeError> {
        for proj in &spec.projections {
            if let Projection::MemSlice { base, offset, len } = proj
                && let Some(b) = regs.get(base)
            {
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
            }
        }
        Ok(())
    }

    fn find_probe_at(&self, runtime_pc: u64) -> Option<ProbeId> {
        self.probes
            .values()
            .find(|p| p.runtime_addr == runtime_pc)
            .map(|p| p.id)
    }

    fn step_past_current_probe(&mut self, runtime_pc: u64, steps: &mut u64) -> Result<Option<StopReply>, RuntimeError> {
        let Some(hit_id) = self.find_probe_at(runtime_pc) else {
            return Ok(None);
        };
        let bp_kind = self.probes[&hit_id.0].bp_kind;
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

    fn finish_stop(&mut self, loc: TargetAddr, reason: StopReason, steps: u64) -> Result<StopReport, RuntimeError> {
        let report = StopReport {
            location: loc,
            epoch: self.epoch,
            reason,
            steps,
        };
        if matches!(reason, StopReason::Exited(_) | StopReason::Fault(FaultKind::Signal(_))) {
            self.exited = Some(report);
        }
        self.push_event(ProbeId(0), EventPayload::Stop { location: loc, reason })?;
        Ok(report)
    }

    fn shutdown(&mut self) {
        if self.closed {
            return;
        }
        self.closed = true;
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

    fn loaded_objects(&self) -> &[LoadedObject] {
        &self.objects
    }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        let (_, all_regs, _, location) = self.read_state()?;
        let client = &mut self.client;
        query.capture_with(
            location,
            self.epoch,
            |r| all_regs.get(&r).cloned().ok_or(RuntimeError::MissingRegister(r)),
            |mem, span| {
                let bytes = client
                    .read_memory(span.start, span.len as usize)
                    .map_err(|_| RuntimeError::MissingMemorySpan(span))?;
                mem.insert(span.start, bytes, true)
            },
        )
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate_for_arch(self.contract.target)?;
        let coord = match spec.trigger {
            Trigger::Exec(c) | Trigger::CallBoundary(c) | Trigger::Transfer { at: c, .. } => c,
            Trigger::MemAccess { .. } => {
                return Err(RuntimeError::UnsupportedCapability(Capability::HardwareWatchpoint));
            }
        };
        let runtime_addr = self
            .static_to_runtime(coord.addr)
            .ok_or(RuntimeError::InvalidAddress(coord.addr))?;
        if self.find_probe_at(runtime_addr).is_some() {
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
                bp_kind,
            },
        );
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        let probe = self
            .probes
            .remove(&id.0)
            .ok_or(RuntimeError::UnknownProbe(id))?;
        self.client
            .remove_sw_breakpoint(probe.runtime_addr, probe.bp_kind)
            .map_err(|_| RuntimeError::RemoteIo)
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        if let Some(done) = self.exited {
            return Ok(done);
        }
        let mut steps = 0u64;
        let return_bp = match until {
            RunUntil::Return(goal) => {
                let (_, regs, _, loc) = self.read_state()?;
                let coord = match loc {
                    TargetAddr::Module(c) => c,
                    TargetAddr::External { context, addr } => Coord { context, addr },
                };
                let mut mem = ir_protocol::MemoryMap::default();
                let expanded = goal.source(self.contract.target)?;
                if let ReturnGoal::StackSlot { sp, offset, width, .. } = expanded
                    && let Some(sp_val) = regs.get(&sp)
                {
                    let slot_addr = sp_val.low_u64().wrapping_add_signed(offset);
                    let slot_bytes = usize::from(width.bits() / 8);
                    if let Ok(word) = self.client.read_memory(slot_addr, slot_bytes) {
                        mem.insert(slot_addr, word, true)?;
                    }
                }
                let (ret_addr, _) = resolve_return(&self.contract, goal, coord, &mem, |r| {
                    regs.get(&r)
                        .map(Bits::low_u64)
                        .ok_or(RuntimeError::MissingRegister(r))
                })?;
                let kind = self.layout.sw_breakpoint_kind(ret_addr.context.0);
                // Do not clobber an existing user probe at ret_pc.
                let owns_bp = self.find_probe_at(ret_addr.pc).is_none();
                if owns_bp {
                    self.client
                        .set_sw_breakpoint(ret_addr.pc, kind)
                        .map_err(|_| RuntimeError::RemoteIo)?;
                }
                Some((ret_addr.pc, kind, owns_bp))
            }
            RunUntil::Steps(_) | RunUntil::Trigger(_) | RunUntil::Exit => None,
        };

        let result = (|| -> Result<StopReport, RuntimeError> {
            match until {
                RunUntil::Steps(limit) => {
                    while steps < limit {
                        let (_, _, _, loc) = self.read_state()?;
                        let pc_rt = match loc {
                            TargetAddr::Module(c) => self.static_to_runtime(c.addr).unwrap_or(c.addr),
                            TargetAddr::External { addr, .. } => addr,
                        };
                        let reply = if let Some(r) = self.step_past_current_probe(pc_rt, &mut steps)? {
                            r
                        } else {
                            let r = self.client.single_step().map_err(|_| RuntimeError::RemoteIo)?;
                            steps += 1;
                            r
                        };
                        match reply {
                            StopReply::Exited(code) => {
                                self.epoch.advance()?;
                                return self.finish_stop(loc, StopReason::Exited(code), steps);
                            }
                            StopReply::Terminated(sig) => {
                                self.epoch.advance()?;
                                return self.finish_stop(
                                    loc,
                                    StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                                    steps,
                                );
                            }
                            StopReply::Signal { signal, thread, .. } => {
                                if let Some(tid) = thread {
                                    let _ = self.client.select_thread(&tid);
                                }
                                self.epoch.advance()?;
                                let (_, regs, _, cur_loc) = self.read_state()?;
                                let cur_rt = match cur_loc {
                                    TargetAddr::Module(c) => self.static_to_runtime(c.addr).unwrap_or(c.addr),
                                    TargetAddr::External { addr, .. } => addr,
                                };
                                if let Some(id) = self.find_probe_at(cur_rt) {
                                    let spec = self.probes[&id.0].spec.clone();
                                    match self.emit_probe_events(id, &spec, cur_loc, &regs, &mut steps, Some(limit))? {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after) if spec.mode == ProbeMode::Break => {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps);
                                        }
                                        ProbeOutcome::Continued(_) => {}
                                    }
                                } else if signal != 5 {
                                    return self.finish_stop(
                                        cur_loc,
                                        StopReason::Fault(FaultKind::Signal(u32::from(signal))),
                                        steps,
                                    );
                                }
                            }
                        }
                    }
                    let (_, _, _, loc) = self.read_state()?;
                    self.finish_stop(loc, StopReason::StepLimit, steps)
                }
                RunUntil::Trigger(_) | RunUntil::Return(_) | RunUntil::Exit => {
                    let target_probe = match until {
                        RunUntil::Trigger(id) => Some(id),
                        RunUntil::Steps(_) | RunUntil::Return(_) | RunUntil::Exit => None,
                    };
                    let mut just_stepped_transfer = false;
                    loop {
                        let (_, _, _, cur_loc) = self.read_state()?;
                        let cur_rt = match cur_loc {
                            TargetAddr::Module(c) => self.static_to_runtime(c.addr).unwrap_or(c.addr),
                            TargetAddr::External { addr, .. } => addr,
                        };
                        // If a Transfer/CallBoundary single-step landed directly on another
                        // probe B, emit B's event before stepping past it.
                        let (reply, did_step) = if just_stepped_transfer {
                            just_stepped_transfer = false;
                            (StopReply::Signal { signal: 5, thread: None, reason: Some("swbreak".into()) }, true)
                        } else if let Some(step_reply) = self.step_past_current_probe(cur_rt, &mut steps)? {
                            (step_reply, true)
                        } else {
                            (self.client.continue_run().map_err(|_| RuntimeError::RemoteIo)?, false)
                        };
                        match reply {
                            StopReply::Exited(code) => {
                                self.epoch.advance()?;
                                return self.finish_stop(cur_loc, StopReason::Exited(code), steps);
                            }
                            StopReply::Terminated(sig) => {
                                self.epoch.advance()?;
                                return self.finish_stop(
                                    cur_loc,
                                    StopReason::Fault(FaultKind::Signal(u32::from(sig))),
                                    steps,
                                );
                            }
                            StopReply::Signal { signal, thread, .. } => {
                                if let Some(tid) = thread {
                                    let _ = self.client.select_thread(&tid);
                                }
                                self.epoch.advance()?;
                                let (_, regs, _, stop_loc) = self.read_state()?;
                                let stop_rt = match stop_loc {
                                    TargetAddr::Module(c) => self.static_to_runtime(c.addr).unwrap_or(c.addr),
                                    TargetAddr::External { addr, .. } => addr,
                                };
                                if let Some((ret_pc, _, _)) = return_bp
                                    && stop_rt == ret_pc
                                {
                                    return self.finish_stop(stop_loc, StopReason::Returned(stop_loc), steps);
                                }
                                if let Some(id) = self.find_probe_at(stop_rt) {
                                    let spec = self.probes[&id.0].spec.clone();
                                    let is_stepped_trigger = matches!(spec.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_));
                                    match self.emit_probe_events(id, &spec, stop_loc, &regs, &mut steps, None)? {
                                        ProbeOutcome::Stopped(stop) => return Ok(stop),
                                        ProbeOutcome::Continued(after)
                                            if target_probe == Some(id) || spec.mode == ProbeMode::Break =>
                                        {
                                            return self.finish_stop(after, StopReason::ProbeHit(id), steps);
                                        }
                                        ProbeOutcome::Continued(after) => {
                                            if is_stepped_trigger {
                                                let after_rt = match after {
                                                    TargetAddr::Module(c) => self.static_to_runtime(c.addr).unwrap_or(c.addr),
                                                    TargetAddr::External { addr, .. } => addr,
                                                };
                                                if return_bp.is_some_and(|(ret_pc, _, _)| after_rt == ret_pc)
                                                    || self.find_probe_at(after_rt).is_some()
                                                {
                                                    just_stepped_transfer = true;
                                                }
                                            }
                                            continue;
                                        }
                                    }
                                }
                                if signal != 5 {
                                    return self.finish_stop(
                                        stop_loc,
                                        StopReason::Fault(FaultKind::Signal(u32::from(signal))),
                                        steps,
                                    );
                                }
                                // A SIGTRAP produced by step_past_current_probe simply moved off
                                // the re-armed breakpoint; continue running unless a probe/return hit.
                                if did_step {
                                    continue;
                                }
                                return self.finish_stop(
                                    stop_loc,
                                    StopReason::Fault(FaultKind::Trap(ir_protocol::TrapReason::Arch(u32::from(signal)))),
                                    steps,
                                );
                            }
                        }
                    }
                }
            }
        })();

        if let Some((ret_pc, kind, true)) = return_bp {
            let _ = self.client.remove_sw_breakpoint(ret_pc, kind);
        }
        result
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
        let (mut raw, _, _, _) = self.read_state()?;
        let mut modified = false;
        for (&reg, value) in &delta.regs {
            let Some((gdb_num, enc)) = self
                .layout
                .encode_single(&mut raw, reg, value)
                .map_err(|_| RuntimeError::MissingRegister(reg))?
            else {
                return Err(RuntimeError::MissingRegister(reg));
            };
            if self.client.write_reg_raw(gdb_num, &enc).is_err() {
                modified = true;
            }
        }
        if modified {
            self.client
                .write_regs_raw(&raw)
                .map_err(|_| RuntimeError::RemoteIo)?;
        }
        for (addr, bytes) in &delta.mem {
            self.client
                .write_memory(*addr, bytes)
                .map_err(|_| RuntimeError::RemoteIo)?;
        }
        let _ = ContextId(0);
        Ok(())
    }
}
