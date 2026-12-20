use ir_core::ast::RegId;

use arch_common::MachineTarget;
use crate::{AddrSpan, Coord, RuntimeError};

pub const MAX_MEM_SLICE_BYTES: u32 = 64 * 1024;
pub const MAX_PROJECTIONS_PER_PROBE: usize = 32;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProbeId(pub u64);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TransferKind { IndirectCall, IndirectJump, DirectCall }

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum AccessKind { Read, Write, ReadWrite }

impl AccessKind {
    pub const fn matches(self, other: Self) -> bool {
        matches!((self, other), (Self::Read, Self::Read) | (Self::Write, Self::Write) | (Self::ReadWrite, _) | (_, Self::ReadWrite))
    }
    pub const fn writes(self) -> bool { matches!(self, Self::Write | Self::ReadWrite) }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Trigger {
    Exec(Coord),
    Transfer { at: Coord, kind: TransferKind },
    /// Watch an absolute runtime address range.
    MemAccess { span: AddrSpan, access: AccessKind },
    CallBoundary(Coord),
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Projection {
    Count,
    Regs(Vec<RegId>),
    TransferTarget,
    ReceiverVptr { reg: RegId, offset: i64, vptr_offset: Option<i64> },
    MemSlice { base: RegId, offset: i64, len: u32 },
    WriteDelta,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProbeMode { Stream, Break }

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProbeSpec { pub trigger: Trigger, pub projections: Vec<Projection>, pub mode: ProbeMode }

impl ProbeSpec {
    pub fn transfer(at: Coord, kind: TransferKind) -> Self {
        Self {
            trigger: Trigger::Transfer { at, kind },
            projections: vec![Projection::TransferTarget],
            mode: ProbeMode::Stream,
        }
    }

    pub fn validate(&self) -> Result<(), RuntimeError> {
        if let Trigger::MemAccess { span, .. } = self.trigger { span.validate()?; }
        if self.projections.len() > MAX_PROJECTIONS_PER_PROBE { return Err(RuntimeError::InvalidProbe); }
        let mut vptr = false;
        let mut count = false;
        for projection in &self.projections {
            match projection {
                Projection::TransferTarget if !matches!(self.trigger, Trigger::Transfer { .. } | Trigger::CallBoundary(_)) => return Err(RuntimeError::InvalidProbe),
                Projection::ReceiverVptr { .. } => {
                    if vptr || !matches!(self.trigger, Trigger::Exec(_) | Trigger::Transfer { .. } | Trigger::CallBoundary(_)) {
                        return Err(RuntimeError::InvalidProbe);
                    }
                    vptr = true;
                }
                Projection::MemSlice { len, .. } => {
                    if *len == 0 || *len > MAX_MEM_SLICE_BYTES { return Err(RuntimeError::InvalidProbe); }
                }
                Projection::WriteDelta if !matches!(self.trigger, Trigger::MemAccess { access, .. } if access.writes()) => return Err(RuntimeError::InvalidProbe),
                Projection::Count => {
                    if count { return Err(RuntimeError::InvalidProbe); }
                    count = true;
                }
                Projection::Regs(_) | Projection::TransferTarget | Projection::WriteDelta => {}
            }
        }
        Ok(())
    }

    pub fn validate_for_arch(&self, arch: MachineTarget) -> Result<(), RuntimeError> {
        self.validate()?;
        for projection in &self.projections {
            match projection {
                Projection::Regs(regs) => for &reg in regs {
                    let width = arch.bank().width(reg).ok_or(RuntimeError::UnknownRegister(reg))?;
                    if matches!(self.trigger, Trigger::CallBoundary(_)) && width.bits() > 64 { return Err(RuntimeError::InvalidProbe); }
                },
                Projection::ReceiverVptr { reg, .. } | Projection::MemSlice { base: reg, .. } => {
                    if !arch.bank().is_gpr(*reg) { return Err(RuntimeError::InvalidProbe); }
                }
                Projection::Count | Projection::TransferTarget | Projection::WriteDelta => {}
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Probe { pub id: ProbeId, pub trigger: Trigger, pub projections: Vec<Projection>, pub mode: ProbeMode }

impl Probe {
    pub fn new(id: ProbeId, spec: ProbeSpec) -> Self {
        Self { id, trigger: spec.trigger, projections: spec.projections, mode: spec.mode }
    }
}
