use iced_x86::Code;
use ir_protocol::{Bits, Endian};
use ir_protocol::registers::x86::{FLAGS, RFLAGS};
use ir_protocol::{
    AddrSpan, EvidenceLevel, FaultKind, Probe, ProbeId, ProbeMode, ReturnGoal, RunUntil, RuntimeError,
    StateDelta, StopReason, StopReport, TargetAddr, Trigger,
};

use super::{LinuxPtraceMachine, Result, image::DsoResolution, observe::TransferSample, registers::{Registers, TF}};
use crate::sys::{Resume, Stop, Syscall, SyscallStop};

#[derive(Clone, Copy)]
pub(super) struct Goal {
    requested: ReturnGoal,
    boundary: ReturnGoal,
    pc: u64,
    slot: Option<AddrSpan>,
}

struct ResumeContext {
    pc: u64,
    stepping: bool,
    guest_tf: bool,
    syscall: bool,
}

struct Run {
    until: RunUntil,
    hit: Option<ProbeId>,
    steps: u64,
    hit_event_limit: bool,
}

impl Run {
    fn mark(&mut self, probe: &Probe) {
        if self.until == RunUntil::Trigger(probe.id) || self.hit.is_none() && probe.mode == ProbeMode::Break {
            self.hit = Some(probe.id);
        }
    }
}

impl LinuxPtraceMachine {
    pub(super) fn invalidate_goal(&mut self, delta: &StateDelta) {
        if let Some((ReturnGoal::StackSlot { sp, .. }, _)) = self.saved_slot
            && sp != ir_protocol::registers::x86::RSP && delta.regs.contains_key(&sp) {
            self.saved_slot = None;
        }
        let Some(goal) = self.return_goal else { return; };
        match goal.boundary {
            ReturnGoal::Abi => unreachable!("cached goal has concrete storage"),
            ReturnGoal::Address(_) => {}
            ReturnGoal::Register { reg, .. } => {
                let aliases = FLAGS.iter().any(|&(flag, _)| {
                    reg == flag && delta.regs.contains_key(&RFLAGS)
                        || reg == RFLAGS && delta.regs.contains_key(&flag)
                });
                if aliases || delta.regs.contains_key(&reg) { self.return_goal = None; }
            }
            ReturnGoal::StackSlot { sp, .. } => {
                let slot = goal.slot.expect("resolved stack slot");
                if sp != ir_protocol::registers::x86::RSP && delta.regs.contains_key(&sp) {
                    self.return_goal = None;
                } else if delta.mem.iter().any(|(start, data)| {
                    slot.overlaps(AddrSpan { start: *start, len: data.len() as u64 })
                }) {
                    // A callee may already have moved SP. Keep the original
                    // slot address, but resolve its new contents on the next Run.
                    self.saved_slot = Some((goal.requested, slot));
                    self.return_goal = None;
                }
            }
        }
    }

    fn goal(&mut self, requested: ReturnGoal) -> Result<Goal> {
        let target = self.image.contract.target;
        let boundary = requested.source(target)?;
        if let Some(goal) = self.return_goal && goal.requested == requested { return Ok(goal); }
        let mut resolved = None;
        let entry = ir_protocol::Address { context: ir_protocol::registers::x86::LONG, pc: self.regs.gp.rip };
        let pc = match boundary {
            ReturnGoal::Abi => unreachable!("ABI goal expanded to entry storage"),
            ReturnGoal::Address(at) => self.image.address(at).ok_or(RuntimeError::InvalidAddress(at.addr))?,
            ReturnGoal::Register { reg, encoding } => {
                let raw = self.regs.word(&self.child, reg)?;
                encoding.decode(target, entry, raw)?.pc
            }
            ReturnGoal::StackSlot { sp, offset, width, endian, encoding } => {
                let span = if let Some((_, span)) = self.saved_slot.filter(|(key, _)| *key == requested) {
                    span
                } else {
                    let base = self.regs.word(&self.child, sp)?;
                    let slot = base.checked_add_signed(offset).ok_or(RuntimeError::InvalidAddress(base))?;
                    if sp.0 >= 16 {
                        return Err(RuntimeError::InvalidAddress(slot));
                    }
                    AddrSpan::new(slot, u64::from(width.bits() / 8))?
                };
                let data = self.memory.watch_bytes(&self.child, span)?;
                resolved = Some(span);
                let bytes = &data[..span.len as usize];
                let raw = match endian {
                    Endian::Little => Bits::from_le_bytes(width, bytes),
                    Endian::Big => Bits::from_be_bytes(width, bytes),
                };
                encoding.decode(target, entry, raw.low_u64())?.pc
            }
        };
        self.image.contract.target.pc(ir_protocol::registers::x86::LONG, pc)
            .map_err(|_| RuntimeError::InvalidAddress(pc))?;
        Ok(Goal { requested, boundary, pc, slot: resolved })
    }

    fn returned(&mut self) -> Result<bool> {
        let Some(goal) = self.return_goal else { return Ok(false); };
        if self.pending_signal != 0 || self.regs.gp.rip != goal.pc { return Ok(false); }
        if let ReturnGoal::StackSlot { sp, .. } = goal.boundary {
            // RET imm16 may release additional space beyond the return slot.
            let slot = goal.slot.expect("resolved stack slot");
            return Ok(self.regs.word(&self.child, sp)? >= slot.start + slot.len);
        }
        Ok(true)
    }

    pub(super) fn execute(&mut self, until: RunUntil) -> Result<StopReport> {
        let mut run = Run { until, hit: None, steps: 0, hit_event_limit: false };
        let result = if let Some(reason) = self.terminal {
            Ok(reason)
        } else {
            self.events.capped = false;
            self.run_with_goal(&mut run)
        };
        let (reason, events_truncated) = match result {
            Err(RuntimeError::EventQueueFull) if self.events.capped => (StopReason::StepLimit, true),
            Err(RuntimeError::MissingMemorySpan(span)) => {
                (StopReason::MissingMemorySpan(span), self.events.capped || run.hit_event_limit)
            }
            other => (other?, self.events.capped || run.hit_event_limit),
        };
        Ok(StopReport { location: self.location(), epoch: self.epoch, reason, steps: run.steps, events_truncated })
    }

    fn run_with_goal(&mut self, run: &mut Run) -> Result<StopReason> {
        let RunUntil::Return(boundary) = run.until else {
            self.return_goal = None;
            self.saved_slot = None;
            return self.run_loop(run);
        };
        let goal = self.goal(boundary)?;
        // Explicit `ReturnGoal::Address` in the main image must land on an
        // established instruction boundary; ABI/stack/register return targets
        // still require valid full-instruction decode and non-overlap.
        let require_boundary = matches!(boundary, ReturnGoal::Address(_))
            && self.image.contract.placement.contains_runtime_addr(goal.pc);
        self.memory.arm(&self.child, &self.image, &self.observed_pcs, goal.pc, None, require_boundary).map_err(|error| {
            if matches!(error, RuntimeError::InvalidProbe) { RuntimeError::InvalidAddress(goal.pc) } else { error }
        })?;
        self.return_goal = Some(goal);
        self.saved_slot = None;
        let result = self.run_loop(run);
        // Never patch a replacement image or a task in an unknown stop state.
        if !matches!(result, Err(RuntimeError::RemoteIo | RuntimeError::Io(_))) {
            self.memory.remove(&self.child, goal.pc, self.terminal.is_none(), false)?;
        }
        if matches!(result, Ok(StopReason::Returned(_))) { self.return_goal = None; }
        result
    }

    fn run_loop(&mut self, run: &mut Run) -> Result<StopReason> {
        // When resuming after a `SignalStop(sig)`, deliver that already-pending
        // signal on the first resume transition rather than immediately looping
        // back with `SignalStop(sig)` forever.
        let mut allow_initial_signal_delivery = self.pending_signal != 0;
        loop {
            if let Some(reason) = self.terminal { return Ok(reason); }
            if let Some(id) = run.hit { return Ok(StopReason::ProbeHit(id)); }
            if matches!(run.until, RunUntil::Return(_))
                && self.pending_signal != 0
                && !allow_initial_signal_delivery
            {
                // Preserve pending signal for exactly one delivery transition on
                // resume instead of silently swallowing it or marking terminal death.
                // Wire `StopReason::SignalStop` uses GDB target signal numbering
                // while `self.pending_signal` keeps native Linux numbering for ptrace.
                return Ok(StopReason::SignalStop(linux_signal_to_gdb(self.pending_signal)));
            }
            if self.returned()? {
                let loc = self.location();
                if let ir_protocol::TargetAddr::External { addr, .. } = loc {
                    let maps = self.memory.mappings(&self.child)?;
                    match self.image.verify_or_discover_for(&self.child, maps, addr) {
                        DsoResolution::MainOrUnchanged => {}
                        DsoResolution::Refresh(refresh) => {
                            let epoch = self.epoch.advance()?;
                            self.events.begin();
                            let mut ok = true;
                            for object in &refresh.added {
                                if let Err(RuntimeError::EventQueueFull) = self.events.push(ir_protocol::RuntimeEvent {
                                    epoch,
                                    probe_id: ir_protocol::ProbeId(0),
                                    payload: ir_protocol::EventPayload::ObjectMapped { object: object.clone() },
                                }) {
                                    run.hit_event_limit = true;
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                self.image.commit_refresh(refresh);
                            }
                        }
                        DsoResolution::StaleReplacement { addr } => {
                            self.image.evict_stale_at(addr);
                            if self.attestation.evidence_level.allows_attribution() {
                                self.attestation.evidence_level = EvidenceLevel::Unverified;
                                self.attestation.detail = Some(format!(
                                    "loaded shared object mapping changed at runtime VA {addr:#x}; external attribution invalidated"
                                ));
                            }
                        }
                    }
                }
                return Ok(StopReason::Returned(loc));
            }
            if run.until == RunUntil::Steps(run.steps) { return Ok(StopReason::StepLimit); }
            if self.events.at_limit() {
                run.hit_event_limit = true;
                return Ok(StopReason::StepLimit);
            }

            let pc = self.regs.gp.rip;
            let displaced = self.pending_signal == 0 && self.memory.armed(pc);
            let mut transfers = Vec::new();
            self.events.begin();
            let fired = if displaced {
                self.epoch.advance()?;
                let verified = if !self.consumed_exec { self.observe_exec(run)? } else { false };
                if run.hit.is_some() {
                    self.events.commit_refreshes(&mut self.image);
                    self.consumed_exec = true;
                    continue;
                }
                self.consumed_exec = false;
                let mark = self.events.mark();
                self.prepare_transfers(&mut transfers, verified)?;
                self.memory.patch(&self.child, pc, false)?;
                allow_initial_signal_delivery = false;
                let fired = self.resume(Resume::Step)?;
                if self.terminal.is_none() { self.memory.patch(&self.child, pc, true)?; }
                let Some(fired) = fired else {
                    self.events.rollback(mark);
                    self.events.commit_refreshes(&mut self.image);
                    continue;
                };
                run.steps += 1;
                fired
            } else {
                self.consumed_exec = false;
                let stepping = matches!(run.until, RunUntil::Steps(_));
                let mode = if stepping { Resume::Step } else { Resume::Continue };
                allow_initial_signal_delivery = false;
                let Some(fired) = self.resume(mode)? else { continue; };
                run.steps += u64::from(stepping);
                self.epoch.advance()?;
                fired
            };
            if self.terminal.is_none() && (!transfers.is_empty() || fired != 0) {
                self.publish(run, transfers, fired)?;
            }
            self.events.commit_refreshes(&mut self.image);
        }
    }

    fn observe_exec(&mut self, run: &mut Run) -> Result<bool> {
        let TargetAddr::Module(at) = self.location() else { return Ok(false); };
        let has_match = self.probes.values().any(|entry| entry.probe.trigger == Trigger::Exec(at));
        if has_match {
            self.verify_exec_immutable();
        }
        let (probes, mut obs) = self.observation();
        for entry in probes.values() {
            if entry.probe.trigger == Trigger::Exec(at) {
                obs.exec(&entry.probe, at)?;
                run.mark(&entry.probe);
            }
        }
        Ok(has_match)
    }

    fn prepare_transfers(&mut self, samples: &mut Vec<TransferSample>, already_verified: bool) -> Result<()> {
        let TargetAddr::Module(site) = self.location() else { return Ok(()); };
        if !already_verified
            && self.probes.values().any(|entry| {
                entry.transfer.is_some()
                    && matches!(entry.probe.trigger, Trigger::Transfer { at, .. } | Trigger::CallBoundary(at) if at == site)
            })
        {
            self.verify_exec_immutable();
        }
        let (probes, mut obs) = self.observation();
        for entry in probes.values() {
            let Some(kind) = entry.transfer else { continue; };
            if matches!(entry.probe.trigger, Trigger::Transfer { at, .. } | Trigger::CallBoundary(at) if at == site) {
                samples.push(obs.prepare(&entry.probe, site, kind)?);
            }
        }
        Ok(())
    }

    fn publish(&mut self, run: &mut Run, transfers: Vec<TransferSample>, fired: u64) -> Result<()> {
        let hits = self.watches.sample(&self.child, &self.memory, fired);
        if !transfers.is_empty() || hits.iter().any(Option::is_some) {
            self.verify_exec_immutable();
        }
        let location = self.location();
        let (probes, mut obs) = self.observation();
        for sample in transfers {
            let probe = &probes[&sample.id].probe;
            obs.transfer(probe, sample, location)?;
            run.mark(probe);
        }
        for hit in hits.into_iter().flatten() {
            let probe = &probes[&hit.id].probe;
            obs.watch(probe, hit, location)?;
            run.mark(probe);
        }
        Ok(())
    }

    // None is an interrupted instruction. A completed instruction may both
    // fire watchpoints and leave a guest-owned signal pending for delivery.
    fn resume(&mut self, mode: Resume) -> Result<Option<u64>> {
        let pc = self.regs.gp.rip;
        let stepping = mode == Resume::Step;
        let context = ResumeContext {
            pc, stepping, guest_tf: self.pending_signal == 0 && self.regs.gp.eflags & TF != 0,
            syscall: stepping && self.pending_signal == 0 && self.is_syscall_step(pc),
        };
        let signal = std::mem::take(&mut self.pending_signal);
        self.memory.invalidate_maps();
        let stop = if self.memory.dynamic.is_some() {
            self.resume_traced(mode, signal, context.syscall)?
        } else {
            self.child.resume(mode, signal)?
        };
        match stop {
            Stop::Syscall(_) => unreachable!("syscall stops consumed inside resume_traced"),
            Stop::ExitEvent => {
                // Verify executable mappings and bytes while the tracee is still stopped inside do_exit().
                self.verify_exec_immutable();
                self.exit_verified = true;
                match self.child.resume(Resume::Continue, 0)? {
                    Stop::Exited(code) => self.terminal = Some(StopReason::Exited(code)),
                    Stop::Killed(signal) => {
                        self.terminal = Some(StopReason::Fault(FaultKind::Signal(signal as u32)));
                    }
                    Stop::ExitEvent | Stop::Unsupported(_) | Stop::Syscall(_) => {
                        eprintln!("runtime adapter: unsupported process stop; observation incomplete");
                        return Err(RuntimeError::RemoteIo);
                    }
                    Stop::Signal { signal, code } => {
                        self.exit_verified = false;
                        self.regs = Registers::load(&self.child)?;
                        if signal == libc::SIGTRAP { return self.trap(context, code); }
                        self.observed_pcs.insert(self.regs.gp.rip);
                        self.pending_signal = signal;
                        return Ok(None);
                    }
                }
            }
            Stop::Exited(code) => {
                if !self.exit_verified
                    && self.attestation.evidence_level.allows_attribution()
                {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Unverified;
                    self.attestation.detail = Some("tracee exited without PTRACE_EVENT_EXIT verification".into());
                }
                self.terminal = Some(StopReason::Exited(code));
            }
            Stop::Killed(signal) => {
                if !self.exit_verified
                    && self.attestation.evidence_level.allows_attribution()
                {
                    self.attestation.evidence_level = ir_protocol::EvidenceLevel::Unverified;
                    self.attestation.detail = Some("tracee terminated by signal without PTRACE_EVENT_EXIT verification".into());
                }
                self.terminal = Some(StopReason::Fault(FaultKind::Signal(signal as u32)));
            }
            Stop::Unsupported(event) => {
                if let Some(maps) = &mut self.memory.dynamic { maps.gap()?; }
                eprintln!("runtime adapter: unsupported process stop ({event:?}); observation incomplete");
                return Err(RuntimeError::RemoteIo);
            }
            Stop::Signal { signal, code } => {
                self.regs = Registers::load(&self.child)?;
                if signal == libc::SIGTRAP { return self.trap(context, code); }
                self.observed_pcs.insert(self.regs.gp.rip);
                self.pending_signal = signal;
                return Ok(None);
            }
        }
        Ok(Some(0))
    }

    fn resume_traced(&mut self, mode: Resume, signal: i32, syscall_step: bool) -> Result<Stop> {
        let native = syscall_step && self.memory.decode(&self.child, self.regs.gp.rip).code() == Code::Syscall;
        let maps = self.memory.dynamic.as_mut().expect("v9");
        if signal != 0 { self.kernel_generation += 1; }
        if mode == Resume::Step {
            // SINGLESTEP (including rearming a displaced breakpoint) executes
            // exactly one instruction. Only a completed syscall trap has a result.
            let gp = &self.regs.gp;
            let call = syscall_step.then_some(Syscall {
                number: gp.rax as i64,
                args: [gp.rdi, gp.rsi, gp.rdx, gp.r10, gp.r8, gp.r9],
            });
            let stop = self.child.resume(mode, signal)?;
            if let Some(call) = call {
                self.kernel_generation += 1;
                if matches!(stop, Stop::Signal { signal: libc::SIGTRAP, code: libc::TRAP_TRACE | libc::TRAP_BRKPT })
                    && native
                    && (0..0x4000_0000).contains(&call.number)
                {
                    let result = self.child.gp()?.rax;
                    maps.completed(&self.child, self.epoch, call, result, result >= (-4095i64) as u64)?;
                } else if !matches!(stop, Stop::ExitEvent | Stop::Exited(_) | Stop::Killed(_)) {
                    maps.untraced_gap()?;
                }
            }
            return Ok(stop);
        }
        let mut delivery = signal;
        let mut pending = None;
        loop {
            let stop = self.child.resume(Resume::Syscall, std::mem::take(&mut delivery))?;
            match stop {
                Stop::Syscall(SyscallStop::Entry(call)) => {
                    self.kernel_generation += 1;
                    if pending.replace(call).is_some() { maps.untraced_gap()?; }
                }
                Stop::Syscall(SyscallStop::Exit { result, failed }) => {
                    if let Some(call) = pending.take() {
                        maps.completed(&self.child, self.epoch, call, result, failed)?;
                    } else {
                        maps.untraced_gap()?;
                    }
                }
                Stop::Syscall(SyscallStop::Unknown) => {
                    self.kernel_generation += 1;
                    pending = None;
                    maps.untraced_gap()?;
                }
                Stop::Signal { .. } | Stop::Unsupported(_) => {
                    if pending.is_some() { maps.untraced_gap()?; }
                    return Ok(stop);
                }
                Stop::ExitEvent | Stop::Exited(_) | Stop::Killed(_) => return Ok(stop),
            }
        }
    }

    fn is_syscall_step(&self, pc: u64) -> bool {
        let inst = self.memory.decode(&self.child, pc);
        matches!(inst.code(), Code::Syscall | Code::Sysenter)
            || inst.code() == Code::Int_imm8 && inst.immediate8() == 0x80
    }

    fn trap(&mut self, context: ResumeContext, code: i32) -> Result<Option<u64>> {
        let status = self.child.take_debug_status()?;
        let fired = self.watches.owned(status);
        // Linux reports TRAP_BRKPT when stepping across a syscall. Its page
        // need not still exist, so classification uses the pre-step decode.
        if code == libc::TRAP_TRACE || context.syscall && code == libc::TRAP_BRKPT {
            if !context.stepping || context.guest_tf { self.pending_signal = libc::SIGTRAP; }
            self.observed_pcs.insert(self.regs.gp.rip);
            return Ok(Some(fired));
        }
        if code == libc::TRAP_HWBKPT && fired != 0 {
            const DR6_SINGLE_STEP: u64 = 1 << 14;
            if context.guest_tf || !context.stepping && status & DR6_SINGLE_STEP != 0 {
                self.pending_signal = libc::SIGTRAP;
            }
            self.observed_pcs.insert(self.regs.gp.rip);
            return Ok(Some(fired));
        }
        if matches!(code, libc::TRAP_BRKPT | libc::SI_KERNEL)
            && let Some(pc) = self.regs.gp.rip.checked_sub(1)
            && self.memory.armed(pc) && !(context.stepping && pc == context.pc) {
            self.regs.gp.rip = pc;
            self.observed_pcs.insert(pc);
            self.child.set_gp(&self.regs.gp)?;
            return Ok(Some(fired));
        }
        self.observed_pcs.insert(self.regs.gp.rip);
        self.pending_signal = libc::SIGTRAP;
        Ok((fired != 0).then_some(fired))
    }
}

/// Map a native Linux x86-64 signal number to standard GDB target signal
/// numbering (`include/gdb/signals.def`) for wire `StopReason::SignalStop`.
fn linux_signal_to_gdb(sig: i32) -> u32 {
    match sig {
        libc::SIGHUP => 1,
        libc::SIGINT => 2,
        libc::SIGQUIT => 3,
        libc::SIGILL => 4,
        libc::SIGTRAP => 5,
        libc::SIGABRT => 6,
        libc::SIGFPE => 8,
        libc::SIGKILL => 9,
        libc::SIGBUS => 10,
        libc::SIGSEGV => 11,
        libc::SIGSYS => 12,
        libc::SIGPIPE => 13,
        libc::SIGALRM => 14,
        libc::SIGTERM => 15,
        libc::SIGURG => 16,
        libc::SIGSTOP => 17,
        libc::SIGTSTP => 18,
        libc::SIGCONT => 19,
        libc::SIGCHLD => 20,
        libc::SIGTTIN => 21,
        libc::SIGTTOU => 22,
        libc::SIGIO => 23,
        libc::SIGXCPU => 24,
        libc::SIGXFSZ => 25,
        libc::SIGVTALRM => 26,
        libc::SIGPROF => 27,
        libc::SIGWINCH => 28,
        libc::SIGUSR1 => 30,
        libc::SIGUSR2 => 31,
        libc::SIGPWR => 32,
        32 => 77,          // GDB_SIGNAL_REALTIME_32
        33..=63 => (sig - 33 + 45) as u32, // GDB_SIGNAL_REALTIME_33..=63
        64 => 78,          // GDB_SIGNAL_REALTIME_64
        _ => 143,          // GDB_SIGNAL_UNKNOWN
    }
}
