//! What an execution can observe, independently of control-flow metadata.
use crate::{MemoryContract, ast::{RegId, Width}};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadPolicy { Total, Fallible }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CommitPoint { Exit, Terminator, Instruction }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Addressing { Flat, GbaPhysical }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IoPolicy { Ordinary, ExternalBoundary }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HostBus { PlainRam, GenericBus }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContractError {
    SlotOverflow,
    DuplicateSlot(StatusSlot),
    DuplicateCarrier(RegId),
    ImpreciseBoundary,
}
impl std::fmt::Display for ContractError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SlotOverflow => f.write_str("status slot exceeds u16"),
            Self::DuplicateSlot(slot) => write!(f, "duplicate status slot {}", slot.index()),
            Self::DuplicateCarrier(reg) => write!(f, "aliased status carrier {}", reg.0),
            Self::ImpreciseBoundary => f.write_str("external I/O boundaries require precise register snapshots"),
        }
    }
}
impl std::error::Error for ContractError {}

/// Logical validity never aliases the architectural register namespace.
/// ```compile_fail
/// use ir_core::{ast::RegId, observation::StatusSlot};
/// fn alias(r: RegId) -> StatusSlot { r }
/// ```
/// ```
/// use ir_core::{ast::RegId, observation::{StatusSlot, StatusBinding}};
/// let slot = StatusSlot::new(0).unwrap();
/// assert_eq!(StatusBinding::new(slot, RegId(0)).slot(), slot);
/// ```
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StatusSlot(u16);
impl StatusSlot {
    pub fn new(index: usize) -> Result<Self, ContractError> {
        u16::try_from(index).map(Self).map_err(|_| ContractError::SlotOverflow)
    }
    pub const fn index(self) -> u16 { self.0 }
}

/// A one-bit architectural carrier and its independent validity slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StatusBinding { slot: StatusSlot, carrier: RegId }
impl StatusBinding {
    pub const WIDTH: Width = Width::B1;
    pub const fn new(slot: StatusSlot, carrier: RegId) -> Self { Self { slot, carrier } }
    pub const fn slot(self) -> StatusSlot { self.slot }
    pub const fn carrier(self) -> RegId { self.carrier }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayLayout { status: Box<[StatusBinding]>, opaque_widths: Box<[Width]> }
impl ReplayLayout {
    pub fn new(status: impl IntoIterator<Item = StatusBinding>, opaque_widths: impl IntoIterator<Item = Width>) -> Result<Self, ContractError> {
        let mut status: Box<[_]> = status.into_iter().collect();
        status.sort_unstable_by_key(|binding| binding.slot);
        let mut carriers = BTreeSet::new();
        for (i, binding) in status.iter().enumerate() {
            if i > 0 && status[i - 1].slot == binding.slot { return Err(ContractError::DuplicateSlot(binding.slot)); }
            if !carriers.insert(binding.carrier) { return Err(ContractError::DuplicateCarrier(binding.carrier)); }
        }
        let mut widths: Vec<_> = opaque_widths.into_iter().collect();
        widths.sort_unstable();
        widths.dedup();
        Ok(Self { status, opaque_widths: widths.into_boxed_slice() })
    }
    pub fn status(&self) -> &[StatusBinding] { &self.status }
    pub fn opaque_widths(&self) -> &[Width] { &self.opaque_widths }
    pub fn carrier(&self, slot: StatusSlot) -> Option<RegId> {
        self.status.binary_search_by_key(&slot, |b| b.slot).ok().map(|i| self.status[i].carrier)
    }
    pub fn slot(&self, carrier: RegId) -> Option<StatusSlot> {
        self.status.iter().find(|b| b.carrier == carrier).map(|b| b.slot)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutionPolicy {
    memory: MemoryContract,
    reads: ReadPolicy,
    addressing: Addressing,
    io: IoPolicy,
    host_bus: HostBus,
}
impl ExecutionPolicy {
    pub const fn new(memory: MemoryContract, reads: ReadPolicy, addressing: Addressing, io: IoPolicy, host_bus: HostBus) -> Self {
        Self { memory, reads, addressing, io, host_bus }
    }
}

/// An immutable, validated observation boundary.
/// ```compile_fail
/// use ir_core::observation::*;
/// fn weaken(mut c: ObservationContract) -> ObservationContract {
///     c.commits = CommitPoint::Exit;
///     c
/// }
/// ```
/// ```
/// use ir_core::{MemoryContract, observation::*};
/// let c = ObservationContract::canonical(MemoryContract::Normal, HostBus::PlainRam);
/// assert_eq!(c.reads(), ReadPolicy::Total);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservationContract {
    policy: ExecutionPolicy,
    commits: CommitPoint,
    replay: Option<ReplayLayout>,
}
impl ObservationContract {
    pub const fn canonical(memory: MemoryContract, bus: HostBus) -> Self {
        Self { policy: ExecutionPolicy::new(memory, ReadPolicy::Total, Addressing::Flat, IoPolicy::Ordinary, bus),
            commits: CommitPoint::Exit, replay: None }
    }
    pub const fn observing_terminators(memory: MemoryContract, bus: HostBus) -> Self {
        let mut contract = Self::canonical(memory, bus);
        contract.commits = CommitPoint::Terminator;
        contract
    }
    pub fn instruction(policy: ExecutionPolicy) -> Result<Self, ContractError> {
        if policy.io == IoPolicy::ExternalBoundary && policy.memory != MemoryContract::PreciseFaults {
            return Err(ContractError::ImpreciseBoundary);
        }
        Ok(Self { policy, commits: CommitPoint::Instruction, replay: None })
    }
    /// Replay exposes the bank at faults and explicit observer effects. Unlike
    /// single-stepping, it can promote across successful machine instructions.
    pub fn replay(policy: ExecutionPolicy, layout: ReplayLayout) -> Result<Self, ContractError> {
        let mut contract = Self::instruction(policy)?;
        contract.commits = CommitPoint::Exit;
        contract.replay = Some(layout);
        Ok(contract)
    }
    /// Replay variant for instruction-local normalization where completed loop
    /// iterations (e.g., x86 REP string ops) must commit before terminators.
    pub fn replay_terminators(policy: ExecutionPolicy, layout: ReplayLayout) -> Result<Self, ContractError> {
        let mut contract = Self::instruction(policy)?;
        contract.commits = CommitPoint::Terminator;
        contract.replay = Some(layout);
        Ok(contract)
    }
    pub const fn memory(&self) -> MemoryContract { self.policy.memory }
    pub const fn reads(&self) -> ReadPolicy { self.policy.reads }
    pub const fn addressing(&self) -> Addressing { self.policy.addressing }
    pub const fn io(&self) -> IoPolicy { self.policy.io }
    pub const fn host_bus(&self) -> HostBus { self.policy.host_bus }
    pub const fn commits(&self) -> CommitPoint { self.commits }
    pub fn layout(&self) -> Option<&ReplayLayout> { self.replay.as_ref() }

    /// Stable, self-delimiting identity. Tags are explicit, not enum ordinals;
    /// bindings and width sets are normalized when the layout is constructed.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut bytes = vec![
            match self.memory() { MemoryContract::Normal => 0, MemoryContract::PreciseFaults => 1 },
            match self.reads() { ReadPolicy::Total => 0, ReadPolicy::Fallible => 1 },
            match self.commits { CommitPoint::Exit => 0, CommitPoint::Terminator => 1, CommitPoint::Instruction => 2 },
            match self.addressing() { Addressing::Flat => 0, Addressing::GbaPhysical => 1 },
            match self.io() { IoPolicy::Ordinary => 0, IoPolicy::ExternalBoundary => 1 },
            match self.host_bus() { HostBus::PlainRam => 0, HostBus::GenericBus => 1 },
            u8::from(self.replay.is_some()),
        ];
        if let Some(layout) = self.layout() {
            bytes.extend((layout.status.len() as u32).to_le_bytes());
            for b in &layout.status {
                bytes.extend(b.slot.index().to_le_bytes());
                bytes.extend(b.carrier.0.to_le_bytes());
            }
            bytes.extend((layout.opaque_widths.len() as u32).to_le_bytes());
            for width in &layout.opaque_widths { bytes.extend(width.bits().to_le_bytes()); }
        }
        bytes
    }
}
