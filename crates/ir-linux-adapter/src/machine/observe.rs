use std::{collections::BTreeMap, env};

use ir_protocol::{Bits, RegId};
use ir_protocol::{
    AddrSpan, Coord, Epoch, EventPayload, LoadedObject, MemoryMap, ObservedVptr, PartialState, Probe, ProbeId,
    Projection, ProjectionFailure, RuntimeError, RuntimeEvent, TargetAddr, TransferKind, Trigger,
};

use super::{Result, Tracee, image::Image, memory::Memory, registers::Registers, watch::Hit};

const MAX_EVENTS: usize = 8192;
const MAX_BYTES: usize = 4 << 20;

#[derive(Default, Clone, Copy)]
pub(super) struct Mark {
    rows: usize,
    bytes: usize,
}

pub(super) struct EventQueue {
    events: Vec<RuntimeEvent>,
    bytes: usize,
    limit: usize,
    occurrence: Mark,
    pub capped: bool,
}

impl EventQueue {
    pub fn new() -> Self {
        let limit = env::var("IRPB_EVENT_LIMIT").ok().and_then(|s| s.parse().ok())
            .filter(|&n| n > 0 && n < MAX_EVENTS).unwrap_or(MAX_EVENTS);
        Self { events: Vec::new(), bytes: 0, limit, occurrence: Mark::default(), capped: false }
    }

    pub fn mark(&self) -> Mark { Mark { rows: self.events.len(), bytes: self.bytes } }

    pub fn begin(&mut self) { self.occurrence = self.mark(); }

    pub fn rollback(&mut self, mark: Mark) {
        self.events.truncate(mark.rows);
        self.bytes = mark.bytes;
    }

    pub fn at_limit(&self) -> bool { self.limit < MAX_EVENTS && self.events.len() == self.limit }

    fn push(&mut self, event: RuntimeEvent) -> Result<()> {
        let used = self.bytes + event.retained_bytes();
        if self.events.len() == self.limit || used > MAX_BYTES {
            self.capped = self.at_limit();
            self.rollback(self.occurrence);
            return Err(RuntimeError::EventQueueFull);
        }
        self.events.push(event);
        self.bytes = used;
        Ok(())
    }

    pub fn drain(&mut self) -> Vec<RuntimeEvent> {
        self.bytes = 0;
        std::mem::take(&mut self.events)
    }
}

#[derive(Clone, Copy)]
struct Receiver {
    addr: u64,
    vptr: ObservedVptr,
    offset: Option<i64>,
}

type ReceiverSample = std::result::Result<Option<Receiver>, ProjectionFailure>;

pub(super) struct TransferSample {
    pub id: ProbeId,
    site: Coord,
    kind: TransferKind,
    regs: BTreeMap<RegId, Bits>,
    receiver: ReceiverSample,
}

pub(super) struct Observation<'a> {
    pub child: &'a Tracee,
    pub image: &'a mut Image,
    pub regs: &'a mut Registers,
    pub memory: &'a mut Memory,
    pub queue: &'a mut EventQueue,
    pub epoch: Epoch,
}

impl Observation<'_> {
    fn emit(&mut self, probe_id: ProbeId, payload: EventPayload) -> Result<()> {
        self.queue.push(RuntimeEvent { epoch: self.epoch, probe_id, payload })
    }

    fn regs(&mut self, probe: &Probe) -> Result<BTreeMap<RegId, Bits>> {
        let mut regs = BTreeMap::new();
        for projection in &probe.projections {
            if let Projection::Regs(ids) = projection {
                for &id in ids {
                    if let std::collections::btree_map::Entry::Vacant(entry) = regs.entry(id) {
                        entry.insert(self.regs.read(self.child, id)?);
                    }
                }
            }
        }
        Ok(regs)
    }

    fn receiver(&mut self, probe: &Probe) -> ReceiverSample {
        for projection in &probe.projections {
            let Projection::ReceiverVptr { reg, offset, vptr_offset } = *projection else { continue; };
            let base = self.regs.word(self.child, reg).map_err(|_| ProjectionFailure::MissingRegister(reg))?;
            let addr = base.checked_add_signed(offset).ok_or(ProjectionFailure::InvalidAddress(base))?;
            let span = addr.checked_add_signed(vptr_offset.unwrap_or(0))
                .and_then(|start| AddrSpan::new(start, 8).ok()).ok_or(ProjectionFailure::InvalidAddress(addr))?;
            let bytes = self.memory.watch_bytes(self.child, span).map_err(|_| ProjectionFailure::MissingMemorySpan(span))?;
            let vptr = match self.image.location(u64::from_le_bytes(bytes)) {
                TargetAddr::Module(at) => ObservedVptr::Module(at.addr),
                TargetAddr::External { addr, .. } => ObservedVptr::External(addr),
            };
            return Ok(Some(Receiver { addr, vptr, offset: vptr_offset }));
        }
        Ok(None)
    }

    fn emit_receiver(&mut self, id: ProbeId, site: Coord, sample: ReceiverSample, staged: &[LoadedObject]) -> Result<()> {
        match sample {
            Ok(None) => Ok(()),
            Ok(Some(s)) => {
                let mut refresh = None;
                if let ObservedVptr::External(addr) = s.vptr
                    && ir_protocol::resolve_loaded_object(staged, addr).is_none()
                {
                    refresh = self.image.discover_for(self.child, addr);
                    if let Some(pending) = &refresh {
                        for object in &pending.added {
                            self.emit(id, EventPayload::ObjectMapped { object: object.clone() })?;
                        }
                    }
                }
                self.emit(id, EventPayload::VptrSample {
                    site, receiver_addr: s.addr, vptr: s.vptr, vptr_offset: s.offset, vptr_at_load: false, owner: None,
                })?;
                if let Some(pending) = refresh {
                    self.image.commit_refresh(pending);
                }
                Ok(())
            }
            Err(failure) => self.emit(id, EventPayload::ProjectionOmitted { location: site.into(), failure }),
        }
    }

    fn slices(&mut self, probe: &Probe, location: TargetAddr) -> Result<()> {
        let mut index = 0;
        for projection in &probe.projections {
            let Projection::MemSlice { base, offset, len } = *projection else { continue; };
            let value = self.regs.word(self.child, base)?;
            let span = value.checked_add_signed(offset).and_then(|addr| AddrSpan::new(addr, len.into()).ok());
            let mut mem = MemoryMap::default();
            let result = span.ok_or(RuntimeError::InvalidAddress(value))
                .and_then(|span| self.memory.capture(self.child, &mut mem, span));
            let payload = match result {
                Ok(()) => {
                    let id = format!("probe_{}_{}_{}", self.epoch.0, probe.id.0, index);
                    let state = PartialState { location, mem, epoch: self.epoch, regs: BTreeMap::new(), chase_ends: Vec::new() };
                    EventPayload::Snapshot { id, state, note: None }
                }
                Err(RuntimeError::MissingMemorySpan(_)) => EventPayload::ProjectionOmitted {
                    location, failure: ProjectionFailure::MissingMemorySpan(span.expect("validated span")),
                },
                Err(RuntimeError::InvalidAddress(addr)) => EventPayload::ProjectionOmitted {
                    location, failure: ProjectionFailure::InvalidAddress(addr),
                },
                Err(error) => return Err(error),
            };
            self.emit(probe.id, payload)?;
            index += 1;
        }
        Ok(())
    }

    pub fn exec(&mut self, probe: &Probe, coord: Coord) -> Result<()> {
        let regs = self.regs(probe)?;
        self.emit(probe.id, EventPayload::Hit { coord, regs })?;
        let receiver = self.receiver(probe);
        self.emit_receiver(probe.id, coord, receiver, &[])?;
        self.slices(probe, coord.into())
    }

    pub fn prepare(&mut self, probe: &Probe, site: Coord, kind: TransferKind) -> Result<TransferSample> {
        self.slices(probe, site.into())?;
        Ok(TransferSample { id: probe.id, site, kind, regs: self.regs(probe)?, receiver: self.receiver(probe) })
    }

    pub fn transfer(&mut self, probe: &Probe, sample: TransferSample, dst: TargetAddr) -> Result<()> {
        let TransferSample { id, site, kind, regs, receiver } = sample;
        let refresh = match dst {
            TargetAddr::External { addr, .. } => self.image.discover_for(self.child, addr),
            TargetAddr::Module(_) => None,
        };
        if let Some(pending) = &refresh {
            for object in &pending.added {
                self.emit(id, EventPayload::ObjectMapped { object: object.clone() })?;
            }
        }
        let call = matches!(probe.trigger, Trigger::CallBoundary(_));
        if !call || regs.is_empty() || probe.projections.contains(&Projection::TransferTarget) {
            let sample = receiver.ok().flatten();
            self.emit(id, EventPayload::Transfer {
                src: site, dst, kind, vptr: sample.map(|s| s.vptr),
                vptr_offset: sample.and_then(|s| s.offset), owner: None,
            })?;
        }
        if call && !regs.is_empty() {
            let regs = regs.into_iter().map(|(id, bits)| (id, bits.low_u64())).collect();
            self.emit(id, EventPayload::CallSample { site, callee: dst, regs, return_reg: None, owner: None })?;
        } else if !regs.is_empty() {
            let staged = refresh.as_ref().map_or(&[][..], |r| r.added.as_slice());
            self.emit_receiver(id, site, receiver, staged)?;
            self.emit(id, EventPayload::RegCapture { location: site.into(), regs })?;
            if let Some(pending) = refresh {
                self.image.commit_refresh(pending);
            }
            return Ok(());
        }
        let staged = refresh.as_ref().map_or(&[][..], |r| r.added.as_slice());
        self.emit_receiver(id, site, receiver, staged)?;
        if let Some(pending) = refresh {
            self.image.commit_refresh(pending);
        }
        Ok(())
    }

    pub fn watch(&mut self, probe: &Probe, hit: Hit, location: TargetAddr) -> Result<()> {
        let Trigger::MemAccess { span, access } = probe.trigger else { unreachable!("watch slot") };
        let requested = probe.projections.contains(&Projection::WriteDelta);
        let missing = requested && hit.delta.is_none();
        self.emit(hit.id, EventPayload::WatchHit {
            stop_location: location, watched: span, trigger: access, delta: hit.delta.filter(|_| requested),
        })?;
        if missing {
            self.emit(hit.id, EventPayload::ProjectionOmitted { location, failure: ProjectionFailure::MissingMemorySpan(span) })?;
        }
        let regs = self.regs(probe)?;
        if !regs.is_empty() { self.emit(hit.id, EventPayload::RegCapture { location, regs })?; }
        self.slices(probe, location)
    }
}
