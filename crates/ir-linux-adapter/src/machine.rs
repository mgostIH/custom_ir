use std::collections::{BTreeMap, BTreeSet};

use ir_protocol::{
    AddrSpan, AttestationReport, Epoch, EvidenceLevel, ImageContract, MutableMachine,
    ObservableMachine, PartialState, Probe, ProbeId, ProbeSpec, RunUntil, RuntimeError,
    RuntimeEvent, StateDelta, StateQuery, StopReason, StopReport, TargetAddr, TransferKind,
    Trigger,
};

use crate::sys::Tracee;
use self::{image::Image, memory::Memory, observe::{EventQueue, Observation}, registers::Registers, run::Goal, watch::Watches};

mod checkpoint;
mod dynamic;
mod image;
mod memory;
mod observe;
mod registers;
mod run;
mod watch;

type Result<T, E = RuntimeError> = std::result::Result<T, E>;
const MAX_PROBES: usize = 4096;

struct Installed {
    probe: Probe,
    transfer: Option<TransferKind>,
}

pub struct LinuxPtraceMachine {
    child: Tracee,
    checkpoints: ir_protocol::CheckpointStore<checkpoint::Saved>,
    kernel_generation: u64,
    image: Image,
    attestation: AttestationReport,
    regs: Registers,
    memory: Memory,
    watches: Watches,
    probes: BTreeMap<ProbeId, Installed>,
    observed_pcs: BTreeSet<u64>,
    next_id: u64,
    events: EventQueue,
    epoch: Epoch,
    return_goal: Option<Goal>,
    saved_slot: Option<(ir_protocol::ReturnGoal, AddrSpan)>,
    consumed_exec: bool,
    pending_signal: i32,
    terminal: Option<StopReason>,
    exit_verified: bool,
    poisoned: bool,
}

impl LinuxPtraceMachine {
    pub fn new(child: Tracee) -> Result<Self> {
        let image = Image::attest(&child)?;
        // Verified at attach, probe/observation stops, non-terminal run stops,
        // and PTRACE_EVENT_EXIT. Boundary checks do not prove immutability
        // between stops, so advertise VerifiedAtStop rather than VerifiedInterval.
        let attestation = AttestationReport::verified_at_stop(image.exec_bytes);
        let regs = Registers::load(&child)?;
        let mut observed_pcs = BTreeSet::new();
        observed_pcs.insert(regs.gp.rip);
        let dynamic = (ir_protocol::IrpbVersion::controller_offer() == ir_protocol::IrpbVersion::V9)
            .then(|| dynamic::Mappings::new(&child)).transpose()?;
        Ok(Self {
            child, image, attestation, regs, memory: Memory::new(dynamic), watches: Watches::default(),
            probes: BTreeMap::new(), observed_pcs, next_id: 1, events: EventQueue::new(), epoch: Epoch::default(),
            return_goal: None, saved_slot: None, consumed_exec: false, pending_signal: 0, terminal: None,
            exit_verified: false, poisoned: false,
            kernel_generation: 0,
            checkpoints: ir_protocol::CheckpointStore::new(ir_protocol::CheckpointBudget {
                max_checkpoints: 16, max_total_bytes: 64 << 20,
            }),
        })
    }

    pub(super) fn verify_exec_immutable(&mut self) {
        if self.terminal.is_some() || self.attestation.evidence_level == EvidenceLevel::Diverged {
            return;
        }
        let bps: Vec<u64> = self.memory.breakpoint_addrs().collect();
        if !self.image.verify_exec_maps_immutable(&self.child, &bps) {
            self.attestation.evidence_level = EvidenceLevel::Diverged;
            self.attestation.verified_bytes = 0;
            self.attestation.detail = Some("executable segment mapping or bytes diverged at stop".into());
        }
    }

    fn location(&self) -> TargetAddr { self.image.location(self.regs.gp.rip) }

    fn check(&self) -> Result<()> {
        if self.poisoned { return Err(RuntimeError::RemoteIo); }
        Ok(())
    }

    fn stopped(&self) -> Result<()> {
        self.check()?;
        if self.terminal.is_some() { return Err(RuntimeError::RemoteIo); }
        Ok(())
    }

    fn poison(&mut self, error: RuntimeError) -> RuntimeError {
        self.poisoned = true;
        self.attestation.evidence_level = EvidenceLevel::Diverged;
        self.attestation.verified_bytes = 0;
        self.child.terminate();
        error
    }

    fn observation(&mut self) -> (&BTreeMap<ProbeId, Installed>, Observation<'_>) {
        (&self.probes, Observation {
            child: &self.child, image: &mut self.image, attestation: &mut self.attestation,
            regs: &mut self.regs, memory: &mut self.memory, queue: &mut self.events, epoch: self.epoch,
        })
    }

    fn commit(&mut self, delta: &StateDelta, staged: Registers) -> Result<()> {
        for (addr, bytes) in &delta.mem {
            if bytes.is_empty() {
                continue;
            }
            if !self.child.write(*addr, bytes) {
                return Err(RuntimeError::MissingMemorySpan(AddrSpan { start: *addr, len: bytes.len() as u64 }));
            }
            let span = AddrSpan::new(*addr, bytes.len() as u64)?;
            if self.image.exec_spans.iter().any(|s| s.overlaps(span)) {
                self.attestation.evidence_level = EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                self.attestation.code_generation = self.attestation.code_generation.next()?;
                self.attestation.detail = Some(format!("write overlapped executable image span at {:#x}", span.start));
            }
        }
        if !delta.regs.is_empty() {
            let next = staged.commit(&self.child, delta)?;
            if next.gp.rip != self.regs.gp.rip {
                self.consumed_exec = false;
            }
            if next.gp.rip != self.regs.gp.rip || next.gp.rsp != self.regs.gp.rsp {
                self.return_goal = None;
                self.saved_slot = None;
            }
            self.regs = next;
        }
        self.invalidate_goal(delta);
        if !delta.mem.is_empty() { self.watches.refresh(&self.child, &self.memory)?; }
        Ok(())
    }
}

impl ObservableMachine for LinuxPtraceMachine {
    fn contract(&self) -> &ImageContract { &self.image.contract }

    fn irpb_version(&self) -> ir_protocol::IrpbVersion {
        ir_protocol::IrpbVersion::controller_offer()
    }

    fn drain_mappings(&mut self) -> Result<ir_protocol::MappingBatch> {
        let maps = self.memory.dynamic.as_mut().ok_or(RuntimeError::InvalidProbe)?;
        if !self.poisoned && self.terminal.is_none() {
            maps.verify(&self.child, self.epoch)?;
        }
        Ok(maps.drain())
    }

    fn capture_code(&mut self, request: &ir_protocol::CodeSnapshotRequest) -> Result<ir_protocol::CodeSnapshotCapture> {
        self.stopped()?;
        request.validate(self.image.contract.target)?;
        self.memory.dynamic.as_mut().ok_or(RuntimeError::InvalidProbe)?.verify(&self.child, self.epoch)?;
        self.memory.dynamic.as_ref().expect("verified v9 maps")
            .capture(&self.child, &self.memory, self.epoch, request)
    }

    fn attestation(&self) -> AttestationReport { self.attestation.clone() }

    fn loaded_objects(&self) -> &[ir_protocol::LoadedObject] { &self.image.objects }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState> {
        self.stopped()?;
        query.capture_with(self.location(), self.epoch,
            |id| self.regs.read(&self.child, id),
            |mem, span| self.memory.capture(&self.child, mem, span))
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId> {
        self.stopped()?;
        if self.probes.len() == MAX_PROBES { return Err(RuntimeError::InvalidProbe); }
        let id = ProbeId(self.next_id);
        let next = self.next_id.checked_add(1).ok_or(RuntimeError::IdExhausted)?;
        let mut transfer = None;
        match spec.trigger {
            Trigger::MemAccess { span, access } => {
                self.watches.install(&self.child, &self.memory, id, span, access)?;
            }
            Trigger::Exec(at) | Trigger::Transfer { at, .. } | Trigger::CallBoundary(at) => {
                let pc = self.image.address(at).ok_or(RuntimeError::InvalidProbe)?;
                let mut transfer_len = None;
                if !matches!(spec.trigger, Trigger::Exec(_)) {
                    let (actual, len) = self.memory.transfer(&self.child, pc)?;
                    if matches!(spec.trigger, Trigger::Transfer { kind, .. } if kind != actual)
                        || matches!(spec.trigger, Trigger::CallBoundary(_)) && actual == TransferKind::IndirectJump {
                        return Err(RuntimeError::InvalidProbe);
                    }
                    transfer = Some(actual);
                    transfer_len = Some(len);
                }
                self.memory.arm(&self.child, &self.image, &self.observed_pcs, pc, transfer_len, true)?;
            }
        }
        self.probes.insert(id, Installed { probe: Probe::new(id, spec), transfer });
        self.next_id = next;
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<()> {
        self.check()?;
        let installed = self.probes.remove(&id).ok_or(RuntimeError::UnknownProbe(id))?;
        let live = self.terminal.is_none();
        match installed.probe.trigger {
            Trigger::MemAccess { .. } => self.watches.remove(&self.child, id, live),
            Trigger::Exec(at) | Trigger::Transfer { at, .. } | Trigger::CallBoundary(at) => {
                let pc = self.image.address(at).expect("installed probe");
                self.memory.remove(&self.child, pc, live, installed.transfer.is_some())
            }
        }.map_err(|error| self.poison(error))
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport> {
        self.check()?;
        if let RunUntil::Trigger(id) = until && !self.probes.contains_key(&id) {
            return Err(RuntimeError::UnknownProbe(id));
        }
        let result = match self.execute(until) {
            Err(error @ (RuntimeError::Io(_) | RuntimeError::RemoteIo)) => Err(self.poison(error)),
            result => result,
        };
        self.verify_exec_immutable();
        result
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>> {
        self.check()?;
        Ok(self.events.drain())
    }
}

impl MutableMachine for LinuxPtraceMachine {
    fn apply(&mut self, delta: &StateDelta) -> Result<()> {
        if let Some((&port, _)) = delta.inputs.iter().next() {
            return Err(RuntimeError::UnsupportedInputPort(port));
        }
        self.stopped()?;
        self.memory.preflight(&self.child, delta)?;
        let staged = self.regs.stage(&self.child, delta)?;
        self.epoch.advance()?;
        self.commit(delta, staged).map_err(|error| self.poison(error))?;
        if let Some(maps) = &mut self.memory.dynamic {
            maps.begin_branch(self.epoch)?;
        }
        Ok(())
    }
}
