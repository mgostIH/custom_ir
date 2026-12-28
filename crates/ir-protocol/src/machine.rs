use arch_common::{MachineTarget, ReturnAddress};
use ir_core::{ast::{ContextId, Endian, RegId, Width}, provenance::Address};

use crate::{AddrSpan, AttestationReport, Boundary, Coord, Epoch, FaultKind, ImageContract, LoadedObject, MemoryMap, PartialState, ProbeId, ProbeSpec, RuntimeError, RuntimeEvent, StateDelta, StateQuery, TargetAddr, ThreadInfo, state::{read_word, relative}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckpointId(pub u64);

/// A requested stop condition, not evidence that the ABI was followed.
/// Fixed coordinates are static; register and stack captures are runtime values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnGoal {
    Abi,
    Address(Coord),
    Register { reg: RegId, encoding: TokenEncoding },
    StackSlot { sp: RegId, offset: i64, width: Width, endian: Endian, encoding: TokenEncoding },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenEncoding { ReturnToken, StoredCodePointer }

impl TokenEncoding {
    pub fn decode(self, target: MachineTarget, entry: Address, raw: u64) -> Result<Address, RuntimeError> {
        let invalid = |_| RuntimeError::InvalidAddress(raw);
        let pc = match self {
            Self::ReturnToken => {
                let entry = target.pc(entry.context, entry.pc).map_err(|_| RuntimeError::InconsistentPosition(entry.into()))?;
                let rule = target.return_boundary(entry).map_err(invalid)?;
                rule.capture(raw).and_then(|token| rule.decode(token)).map_err(invalid)?
            }
            Self::StoredCodePointer => target.stored_pointer(raw).and_then(|ptr| target.decode_pointer(ptr))
                .map_err(|_| RuntimeError::InvalidAddress(raw))?,
        };
        Ok(pc.address())
    }
}

impl ReturnGoal {
    /// Select the entry capture before requesting any memory. The ABI's storage
    /// location is context-independent; decoding a live token is not.
    pub fn source(self, target: MachineTarget) -> Result<Self, crate::ProtocolError> {
        let abi = target.abi();
        let pointer = target.profile().register_pointer_width();
        match self {
            Self::Abi => match abi.return_address {
                ReturnAddress::Stack { endian, .. } => Ok(Self::StackSlot {
                    sp: abi.stack_pointer, offset: 0, width: abi.pointer_width, endian, encoding: TokenEncoding::ReturnToken,
                }),
                ReturnAddress::Link { reg, .. } | ReturnAddress::Interwork { reg } =>
                    Ok(Self::Register { reg, encoding: TokenEncoding::ReturnToken }),
                ReturnAddress::None => Err(crate::ProtocolError::InvalidValue),
            },
            Self::StackSlot { sp, width, encoding, .. } => {
                let bits = match encoding {
                    TokenEncoding::ReturnToken => pointer.bits(),
                    TokenEncoding::StoredCodePointer => target.profile().stored_pointer_bytes() * 8,
                };
                if width.bits() != bits || target.bank().width(sp) != Some(pointer) {
                    return Err(crate::ProtocolError::InvalidValue);
                }
                Ok(self)
            }
            Self::Register { reg, .. } if target.bank().width(reg) != Some(pointer) => Err(crate::ProtocolError::InvalidValue),
            Self::Register { .. } => Ok(self),
            Self::Address(at) => target.pc(ContextId(at.context), at.addr)
                .map(|_| self).map_err(|_| crate::ProtocolError::InvalidValue),
        }
    }
}

pub type ReturnSlot = (RegId, AddrSpan, Endian);

pub fn resolve_return(
    image: &ImageContract, goal: ReturnGoal, coord: Coord, mem: &MemoryMap,
    reg: impl Fn(RegId) -> Result<u64, RuntimeError>,
) -> Result<(Address, Option<ReturnSlot>), RuntimeError> {
    let decode = |encoding: TokenEncoding, raw| {
        let pc = image.placement.static_to_runtime(coord.addr).ok_or(RuntimeError::InconsistentPosition(coord))?;
        encoding.decode(image.target, Address { context: ContextId(coord.context), pc }, raw)
    };
    Ok(match goal.source(image.target)? {
        ReturnGoal::Abi => unreachable!("ABI goal expanded to entry storage"),
        ReturnGoal::Address(at) => {
            if image.placement.module_rva(at.addr).is_none() {
                return Err(RuntimeError::InvalidAddress(at.addr));
            }
            let pc = image.placement.static_to_runtime(at.addr).ok_or(RuntimeError::InvalidAddress(at.addr))?;
            let addr = image.target.pc(ContextId(at.context), pc).map_err(|_| RuntimeError::InvalidAddress(pc))?;
            (addr.address(), None)
        }
        ReturnGoal::Register { reg: id, encoding } => (decode(encoding, reg(id)?)?, None),
        ReturnGoal::StackSlot { sp, offset, width, endian, encoding } => {
            let start = relative(reg(sp)?, offset)?;
            let raw = read_word(mem, start, width, endian)?;
            let slot = AddrSpan::new(start, u64::from(width.bits() / 8))?;
            (decode(encoding, raw)?, Some((sp, slot, endian)))
        }
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RunUntil { Steps(u64), Trigger(ProbeId), Return(ReturnGoal), Exit }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopReason {
    StepLimit,
    ProbeHit(ProbeId),
    Returned(TargetAddr),
    Exited(i32),
    Fault(FaultKind),
    ExternalBoundary(Boundary),
    MissingMemorySpan(AddrSpan),
    Interrupted,
    /// Resumable stop on a live target signal (distinct from terminal `Fault(Signal(_))`).
    SignalStop(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StopReport {
    pub location: TargetAddr,
    pub epoch: Epoch,
    pub reason: StopReason,
    /// Backend work units: IR operations, or explicit native single-steps
    /// (including breakpoint rearming). Native continuation is not counted.
    pub steps: u64,
    /// True when the adapter hit its event-queue cap during this run.
    /// Allows preserving the real terminal/probe `reason` without losing truncation honesty.
    pub events_truncated: bool,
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
    pub attestation: AttestationReport,
    pub objects: Vec<LoadedObject>,
    pub events: Vec<RuntimeEvent>,
    pub stop: StopReport,
    pub completeness: Completeness,
}

impl Recording {
    /// Fail-closed constructor (`EvidenceLevel::Unverified`). Backends and
    /// tests that establish verification should call [`Self::with_attestation`].
    pub fn new(contract: ImageContract, events: Vec<RuntimeEvent>, stop: StopReport, on_limit: TruncationReason) -> Self {
        Self::with_objects(contract, Vec::new(), events, stop, on_limit)
    }

    pub fn with_objects(contract: ImageContract, objects: Vec<LoadedObject>, events: Vec<RuntimeEvent>, stop: StopReport, on_limit: TruncationReason) -> Self {
        Self::with_attestation(contract, AttestationReport::default(), objects, events, stop, on_limit)
    }

    pub fn with_attestation(
        contract: ImageContract,
        attestation: AttestationReport,
        objects: Vec<LoadedObject>,
        events: Vec<RuntimeEvent>,
        stop: StopReport,
        on_limit: TruncationReason,
    ) -> Self {
        let completeness = if stop.events_truncated {
            Completeness::Truncated(TruncationReason::EventLimit)
        } else if matches!(stop.reason, StopReason::StepLimit | StopReason::Interrupted) {
            Completeness::Truncated(on_limit)
        } else {
            Completeness::Complete
        };
        Self { contract, attestation, objects, events, stop, completeness }
    }
}

pub trait ObservableMachine {
    fn contract(&self) -> &ImageContract;
    /// The version selected for this connection. The default keeps legacy
    /// backends on v8. V9 child adapters may select `IrpbVersion::controller_offer()`.
    fn irpb_version(&self) -> crate::IrpbVersion { crate::IrpbVersion::V8 }
    /// Drained before mutations and restores. V9 backends without a mapping
    /// stream have no events to drain and cannot attest to any transitions.
    fn drain_mappings(&mut self) -> Result<crate::MappingBatch, RuntimeError> {
        if self.irpb_version() == crate::IrpbVersion::V8 {
            return Err(RuntimeError::Trace("mapping journal unsupported by adapter".into()));
        }
        Ok(crate::MappingBatch {
            first_sequence: 1, coverage: crate::CoverageKind::StopBoundaryOnly, events: vec![],
        })
    }
    fn coverage_bitmap(&mut self, _window: crate::CoverageWindow) -> Result<crate::CoverageBitmap, RuntimeError> {
        Err(RuntimeError::Trace("coverage bitmap unsupported by adapter".into()))
    }
    fn capture_code(&mut self, _request: &crate::CodeSnapshotRequest) -> Result<crate::CodeSnapshotCapture, RuntimeError> {
        Err(RuntimeError::Trace("code capture unsupported by adapter".into()))
    }
    fn attestation(&self) -> AttestationReport { AttestationReport::default() }
    fn loaded_objects(&self) -> &[LoadedObject] { &[] }
    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError>;
    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError>;
    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError>;
    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError>;
    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError>;
    fn list_threads(&mut self) -> Result<Vec<ThreadInfo>, RuntimeError> {
        Err(RuntimeError::UnsupportedCapability(crate::Capability::Threads))
    }
    fn select_thread(&mut self, _thread_id: &str) -> Result<(), RuntimeError> {
        Err(RuntimeError::UnsupportedCapability(crate::Capability::Threads))
    }
    fn interrupt(&mut self) -> Result<StopReport, RuntimeError> {
        Err(RuntimeError::UnsupportedCapability(crate::Capability::AsyncInterrupt))
    }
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
