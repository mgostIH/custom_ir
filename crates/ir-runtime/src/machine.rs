use ir_core::ast::{Endian, RegId, Width};

use crate::{AddrSpan, Coord, Epoch, FaultKind, ImageContract, PartialState, ProbeId, ProbeSpec, RuntimeError, RuntimeEvent, StateDelta, StateQuery};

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RunUntil { Steps(u64), Trigger(ProbeId), Return(ReturnBoundary), Exit }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopReason {
    StepLimit,
    ProbeHit(ProbeId),
    Returned(Coord),
    Exited(i32),
    Fault(FaultKind),
    ExternalBoundary(Coord),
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
}
