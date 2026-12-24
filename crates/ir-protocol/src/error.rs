use std::{fmt, io};

use ir_core::ast::{RegId, TrapReason, Width};

use arch_common::MachineTarget;
use crate::{AddrSpan, CheckpointId, Coord, Epoch, ImageDigest, ProbeId, TargetAddr};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Capability { Observe, Mutate, Reversible, HardwareWatchpoint, AsyncInterrupt, Threads }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Boundary {
    ExternalCall(TargetAddr),
    ExternalJump(TargetAddr),
    UnmappedCode(TargetAddr),
    HostOp(Coord),
    Interrupt(TargetAddr),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProjectionFailure { MissingRegister(RegId), MissingMemorySpan(AddrSpan), InvalidAddress(u64), CaptureTooLarge }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceLoss { ExternalVptrWithoutSample, MipsSnapshot }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FaultKind {
    Syscall,
    UnmodeledOp,
    Trap(TrapReason),
    /// OS termination by signal, never a guest architectural exception.
    Signal(u32),
    MissingRegister(RegId),
    RegisterWidth(RegId),
    ReadOnlyMemory(AddrSpan),
    MisalignedMemory(AddrSpan),
    InvalidAddress,
    ReturnAddressMismatch,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryWriteError {
    InvalidSpan(AddrSpan),
    MissingMemorySpan(AddrSpan),
    ReadOnlyMemory(AddrSpan),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolError {
    WrongMagic, WrongVersion(u8), UnknownMessage(u8), InvalidFlags(u16), Oversized(u64),
    Truncated, TrailingBytes, InvalidValue, InvalidUtf8, UnexpectedResponse, Closed,
}

#[derive(Debug)]
pub enum RuntimeError {
    InvalidDigest,
    ArchitectureMismatch { expected: MachineTarget, actual: MachineTarget },
    DigestMismatch { expected: ImageDigest, actual: ImageDigest },
    StaticPlacementMismatch { expected: u64, actual: u64 },
    RuntimePlacementMismatch { expected: u64, actual: u64 },
    InvalidSpan(AddrSpan),
    InvalidAddress(u64),
    MissingMemorySpan(AddrSpan),
    ReadOnlyMemory(AddrSpan),
    MisalignedMemory(AddrSpan),
    ExternalBoundary(Boundary),
    MissingRegister(RegId),
    RegisterWidth { reg: RegId, expected: Width, actual: Width },
    UnknownRegister(RegId),
    ContradictoryFlags(RegId),
    UnknownProbe(ProbeId),
    UnknownCheckpoint(CheckpointId),
    /// Diagnostic values are host-independent, including for remote backends.
    CheckpointBudgetExceeded {
        limit_checkpoints: u64,
        limit_bytes: u64,
        active_checkpoints: u64,
        active_bytes: u64,
        requested_bytes: u64,
    },
    UnsupportedCapability(Capability),
    UnsupportedInputPort(u32),
    InvalidProbe,
    EpochExhausted,
    IdExhausted,
    InvalidProgram(Coord, String),
    Trace(String),
    UnexportableEvent { epoch: Epoch, reason: TraceLoss },
    NonMonotonicEventEpoch { previous: Epoch, current: Epoch },
    FrameTooLarge(u64),
    StepBudgetExceeded { requested: u64, max_steps: u64 },
    InconsistentPosition(Coord),
    EventQueueFull,
    DrainPageLimit,
    Protocol(ProtocolError),
    Io(io::Error),
    RemoteIo,
}

impl From<MemoryWriteError> for RuntimeError {
    fn from(error: MemoryWriteError) -> Self {
        match error {
            MemoryWriteError::InvalidSpan(span) => Self::InvalidSpan(span),
            MemoryWriteError::MissingMemorySpan(span) => Self::MissingMemorySpan(span),
            MemoryWriteError::ReadOnlyMemory(span) => Self::ReadOnlyMemory(span),
        }
    }
}
impl From<ProtocolError> for RuntimeError {
    fn from(error: ProtocolError) -> Self { Self::Protocol(error) }
}
impl From<io::Error> for RuntimeError {
    fn from(error: io::Error) -> Self { Self::Io(error) }
}
impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CheckpointBudgetExceeded { limit_checkpoints, limit_bytes, active_checkpoints, active_bytes, requested_bytes } => {
                write!(f, "checkpoint budget exceeded: {active_checkpoints}/{limit_checkpoints} checkpoints, {active_bytes}/{limit_bytes} bytes active; requested {requested_bytes} bytes")
            }
            Self::NonMonotonicEventEpoch { previous, current } => {
                write!(f, "event epoch {} precedes previous epoch {}", current.0, previous.0)
            }
            Self::Io(error) => write!(f, "runtime I/O error: {error}"),
            Self::RemoteIo => f.write_str("remote adapter I/O error"),
            Self::Protocol(ProtocolError::Closed) => f.write_str("adapter closed connection before replying"),
            Self::Protocol(error) => write!(f, "adapter protocol error: {error:?}"),
            Self::EventQueueFull => f.write_str("adapter event queue limit reached"),
            Self::DrainPageLimit => f.write_str("adapter drain page limit exceeded"),
            Self::UnknownProbe(id) => write!(f, "unknown probe id {}", id.0),
            Self::UnknownCheckpoint(id) => write!(f, "unknown checkpoint id {}", id.0),
            Self::InvalidAddress(addr) => write!(f, "invalid target address {addr:#x}"),
            Self::MissingRegister(reg) => write!(f, "missing or unavailable register r{}", reg.0),
            Self::MissingMemorySpan(span) => write!(f, "missing memory span {:#x}..{:#x}", span.start, span.start.saturating_add(span.len)),
            Self::UnsupportedCapability(cap) => write!(f, "unsupported adapter capability: {cap:?}"),
            Self::Trace(msg) => f.write_str(msg),
            Self::InvalidDigest
            | Self::ArchitectureMismatch { .. }
            | Self::DigestMismatch { .. }
            | Self::StaticPlacementMismatch { .. }
            | Self::RuntimePlacementMismatch { .. }
            | Self::InvalidSpan(_)
            | Self::ReadOnlyMemory(_)
            | Self::MisalignedMemory(_)
            | Self::ExternalBoundary(_)
            | Self::RegisterWidth { .. }
            | Self::UnknownRegister(_)
            | Self::ContradictoryFlags(_)
            | Self::UnsupportedInputPort(_)
            | Self::InvalidProbe
            | Self::EpochExhausted
            | Self::IdExhausted
            | Self::InvalidProgram(..)
            | Self::UnexportableEvent { .. }
            | Self::FrameTooLarge(_)
            | Self::StepBudgetExceeded { .. }
            | Self::InconsistentPosition(_) => write!(f, "{self:?}"),
        }
    }
}
impl std::error::Error for RuntimeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        if let Self::Io(error) = self { Some(error) } else { None }
    }
}
