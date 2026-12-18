use ir_core::{ast::{Endian, RegId, Width}, provenance::Address};

use crate::{AddrSpan, Boundary, Coord, Epoch, FaultKind, ImageContract, MemoryMap, PartialState, ProbeId, ProbeSpec, RuntimeError, RuntimeEvent, StateDelta, StateQuery, TargetAddr, state::{read_word, relative}};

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
    let decode = |raw| image.arch.return_address(coord.context, raw);
    Ok(match boundary {
        ReturnBoundary::Address(at) => {
            if image.placement.module_rva(at.addr).is_none() {
                return Err(RuntimeError::InvalidAddress(at.addr));
            }
            let mut addr: Address = at.into();
            addr.pc = image.placement.static_to_runtime(at.addr).ok_or(RuntimeError::InvalidAddress(at.addr))?;
            (addr, None)
        }
        ReturnBoundary::LinkRegister { reg: id } => (decode(reg(id)?), None),
        ReturnBoundary::StackSlot { sp, offset, width, endian } => {
            let start = relative(reg(sp)?, offset)?;
            let raw = read_word(mem, start, width, endian)?;
            let slot = AddrSpan::new(start, u64::from(width.bits() / 8))?;
            (decode(raw), Some((sp, slot, endian)))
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
pub struct StopReport { pub coord: Coord, pub epoch: Epoch, pub reason: StopReason, pub steps: u64 }

pub trait ObservableMachine {
    fn contract(&self) -> &ImageContract;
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
