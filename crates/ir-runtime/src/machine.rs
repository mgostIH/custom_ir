use ir_core::{ast::{Endian, RegId, Width}, provenance::Address};

use crate::{AddrSpan, Boundary, Coord, Epoch, FaultKind, ImageContract, LoadedObject, MemoryMap, PartialState, ProbeId, ProbeSpec, RuntimeError, RuntimeEvent, StateDelta, StateQuery, TargetAddr, state::{read_word, relative}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckpointId(pub u64);

/// How the entry state's return address is identified. Addresses read from
/// registers or memory are runtime values; a fixed coordinate is static.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnBoundary {
    StackSlot { sp: RegId, offset: i64, width: Width, endian: Endian },
    LinkRegister { reg: RegId },
    Address(Coord),
}

pub(crate) type ReturnSlot = (RegId, AddrSpan, Endian);

pub(crate) fn resolve_return(
    image: &ImageContract, boundary: ReturnBoundary, coord: Coord, mem: &MemoryMap,
    reg: impl Fn(RegId) -> Result<u64, RuntimeError>,
) -> Result<(Address, Option<ReturnSlot>), RuntimeError> {
    let decode = |raw| {
        let runtime_pc = image.placement.static_to_runtime(coord.addr)
            .ok_or(RuntimeError::InconsistentPosition(coord))?;
        let entry = image.arch.pc(ir_core::ast::ContextId(coord.context), runtime_pc)
            .map_err(|_| RuntimeError::InconsistentPosition(coord))?;
        let rule = image.arch.return_boundary(entry).map_err(|_| RuntimeError::InconsistentPosition(coord))?;
        rule.capture(raw).and_then(|token| rule.decode(token)).map(|pc| pc.address())
            .map_err(|_| RuntimeError::InvalidAddress(raw))
    };
    Ok(match boundary {
        ReturnBoundary::Address(at) => {
            if image.placement.module_rva(at.addr).is_none() {
                return Err(RuntimeError::InvalidAddress(at.addr));
            }
            let mut addr: Address = at.into();
            addr.pc = image.placement.static_to_runtime(at.addr).ok_or(RuntimeError::InvalidAddress(at.addr))?;
            (addr, None)
        }
        ReturnBoundary::LinkRegister { reg: id } => (decode(reg(id)?)?, None),
        ReturnBoundary::StackSlot { sp, offset, width, endian } => {
            let start = relative(reg(sp)?, offset)?;
            let raw = read_word(mem, start, width, endian)?;
            let slot = AddrSpan::new(start, u64::from(width.bits() / 8))?;
            (decode(raw)?, Some((sp, slot, endian)))
        }
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RunUntil { Steps(u64), Trigger(ProbeId), Return(ReturnBoundary), Exit }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopReason {
    StepLimit,
    ProbeHit(ProbeId),
    Returned(TargetAddr),
    Exited(i32),
    Fault(FaultKind),
    ExternalBoundary(Boundary),
    MissingMemorySpan(AddrSpan),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StopReport {
    pub location: TargetAddr,
    pub epoch: Epoch,
    pub reason: StopReason,
    /// Backend work units: IR operations, or explicit native single-steps
    /// (including breakpoint rearming). Native continuation is not counted.
    pub steps: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TruncationReason { EventLimit, StepLimit }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completeness { Complete, Truncated(TruncationReason) }

/// The observation prefix and its provenance travel together through export
/// and comparison, including when a bound prevents observing the next event.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Recording {
    pub contract: ImageContract,
    pub objects: Vec<LoadedObject>,
    pub events: Vec<RuntimeEvent>,
    pub stop: StopReport,
    pub completeness: Completeness,
}

impl Recording {
    pub fn new(contract: ImageContract, events: Vec<RuntimeEvent>, stop: StopReport, on_limit: TruncationReason) -> Self {
        Self::with_objects(contract, Vec::new(), events, stop, on_limit)
    }

    pub fn with_objects(contract: ImageContract, objects: Vec<LoadedObject>, events: Vec<RuntimeEvent>, stop: StopReport, on_limit: TruncationReason) -> Self {
        let completeness = if stop.reason == StopReason::StepLimit { Completeness::Truncated(on_limit) } else { Completeness::Complete };
        Self { contract, objects, events, stop, completeness }
    }
}

pub trait ObservableMachine {
    fn contract(&self) -> &ImageContract;
    fn loaded_objects(&self) -> &[LoadedObject] { &[] }
    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError>;
    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError>;
    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError>;
    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError>;
    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError>;
}

pub trait MutableMachine: ObservableMachine {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError>;
}

pub trait ReversibleMachine: ObservableMachine {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError>;
    /// Restore execution state, not the observer's causal clock or probe configuration.
    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError>;
    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError>;
}
