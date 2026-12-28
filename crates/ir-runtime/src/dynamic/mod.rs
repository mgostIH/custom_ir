//! Uncached concrete execution over guest-owned coherent RAM. An instruction
//! owns its lift only until retirement. Native CALL/RET use the guest stack:
//! neither a caller nor a checkpoint retains a decoded continuation.
//!
//! This path has no static image, proof authority or immutable code view.

use std::{borrow::Cow, collections::BTreeMap, fmt, sync::Arc};

use arch_common::{Lifted, Lifter, MachineTarget, registers::x86};
use ir_core::{
    ast::{Bits, RegId, TrapReason, Width},
    observation::ReplayLayout,
};
use ir_eval::ObservationState;
use ir_protocol::{CheckpointId, CheckpointStore, Epoch, RuntimeError, contract};

mod execute;
mod memory;

pub use execute::OwnedUnit;
pub use ir_protocol::CheckpointBudget;
pub use memory::{MemoryAccess, MemoryError, Permissions};

use execute::InstructionJournal;
use memory::Ram;

/// Errors never cause a retry against another source of code bytes.
#[derive(Debug)]
pub enum DynamicExecError {
    Memory(MemoryError),
    /// A short executable prefix may be truncated or invalid. Preserve both
    /// the decoder's diagnostic and the reason the window could not grow.
    Decode {
        pc: u64,
        detail: String,
        boundary: Option<MemoryError>,
    },
    InvalidUnit {
        pc: u64,
        detail: String,
    },
    Trap {
        pc: u64,
        reason: TrapReason,
    },
    UnsupportedHostOperation {
        pc: u64,
        operation: String,
    },
    IrStepLimit {
        pc: u64,
        limit: usize,
    },
    InvalidRegister {
        reg: RegId,
        detail: &'static str,
    },
    ForeignCheckpoint,
    Runtime(RuntimeError),
}

impl fmt::Display for DynamicExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Memory(error) => error.fmt(f),
            Self::Decode {
                pc,
                detail,
                boundary,
            } => {
                write!(f, "decode at {pc:#x}: {detail}")?;
                if let Some(error) = boundary {
                    write!(f, "; window ended: {error}")?;
                }
                Ok(())
            }
            Self::InvalidUnit { pc, detail } => write!(f, "invalid unit at {pc:#x}: {detail}"),
            Self::Trap { pc, reason } => write!(f, "trap at {pc:#x}: {reason}"),
            Self::UnsupportedHostOperation { pc, operation } => {
                write!(f, "unsupported host operation at {pc:#x}: {operation}")
            }
            Self::IrStepLimit { pc, limit } => write!(f, "IR step limit {limit} at {pc:#x}"),
            Self::InvalidRegister { reg, detail } => {
                write!(f, "invalid register {reg:?}: {detail}")
            }
            Self::ForeignCheckpoint => f.write_str("checkpoint belongs to another dynamic machine"),
            Self::Runtime(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for DynamicExecError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Memory(error)
            | Self::Decode {
                boundary: Some(error),
                ..
            } => Some(error),
            Self::Runtime(error) => Some(error),
            Self::Decode { boundary: None, .. }
            | Self::InvalidUnit { .. }
            | Self::Trap { .. }
            | Self::UnsupportedHostOperation { .. }
            | Self::IrStepLimit { .. }
            | Self::InvalidRegister { .. }
            | Self::ForeignCheckpoint => None,
        }
    }
}

impl From<MemoryError> for DynamicExecError {
    fn from(error: MemoryError) -> Self {
        Self::Memory(error)
    }
}

impl From<RuntimeError> for DynamicExecError {
    fn from(error: RuntimeError) -> Self {
        Self::Runtime(error)
    }
}

type Result<T, E = DynamicExecError> = std::result::Result<T, E>;
const TARGET: MachineTarget = MachineTarget::X86_SYSV;
const FIXED_RFLAGS: u64 = 0x0202;

/// Per-instruction work bound (including loops inside a lift) and snapshot
/// retention limits. Each run also requires an explicit instruction budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicLimits {
    pub ir_steps_per_instruction: usize,
    pub checkpoints: CheckpointBudget,
}

impl Default for DynamicLimits {
    fn default() -> Self {
        Self {
            ir_steps_per_instruction: 100_000,
            checkpoints: CheckpointBudget {
                max_checkpoints: 64,
                max_total_bytes: 256 << 20,
            },
        }
    }
}

/// Optional instruction-local preparation and the corresponding replay
/// layout. The SDK supplies its existing x86 status-validity instrumentation.
#[derive(Clone, Copy)]
pub struct DynamicReplay {
    pub prepare: fn(&mut Lifted) -> std::result::Result<(), String>,
    pub layout: &'static ReplayLayout,
}

/// The next instruction address and number retired on the current branch.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicCursor {
    pub pc: u64,
    pub instructions: u64,
}

/// Outcome of retiring exactly one guest instruction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DynamicStep {
    Advanced,
    Returned,
}

/// Normal stops. Faults, including intra-instruction fuel exhaustion, are errors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DynamicStop {
    StepLimit,
    Returned,
}

/// A stop at an instruction boundary, not a proof of return or publication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicRun {
    pub cursor: DynamicCursor,
    /// Instructions retired during this invocation, not the branch total.
    pub steps: u64,
    pub stop: DynamicStop,
}

/// Opaque, machine-local handle. Restoring it does not consume it.
/// Dropping the handle does not reclaim the snapshot: explicitly call
/// [`DynamicMachine::release_checkpoint`] before discarding it.
#[must_use = "release the checkpoint explicitly before dropping its handle"]
#[derive(Debug)]
pub struct DynamicCheckpoint {
    owner: Arc<()>,
    id: CheckpointId,
}

#[derive(Clone, Default)]
struct Execution {
    registers: BTreeMap<RegId, Bits>,
    validity: ObservationState,
    ram: Ram,
    instructions: u64,
}

impl Execution {
    fn read(&self, reg: RegId, layout: Option<&ReplayLayout>) -> Result<Bits> {
        if reg == x86::RFLAGS {
            let mut word = FIXED_RFLAGS;
            for (flag, bit) in x86::FLAGS {
                word |= self.read(flag, layout)?.low_u64() << bit;
            }
            return Ok(Bits::from_u64(Width::B64, word));
        }
        if layout
            .and_then(|l| l.slot(reg))
            .is_some_and(|slot| !self.validity.valid(slot))
        {
            return Err(DynamicExecError::InvalidRegister {
                reg,
                detail: "undefined status bit",
            });
        }
        Ok(self
            .registers
            .get(&reg)
            .ok_or(RuntimeError::MissingRegister(reg))?
            .clone())
    }

    fn retained_bytes(&self) -> usize {
        // Replay layouts can have more than the SDK's six flag slots. Charge
        // sparse tree nodes and the root as in the static runtime's estimator.
        let slots = self.validity.invalid_slots().len();
        let validity = if slots == 0 { 0 } else { 512 + slots * 128 };
        self.ram
            .retained_bytes()
            .saturating_add(size_of::<Self>() + 1024 + self.registers.len() * 256 + validity)
    }
}

/// Initial, explicitly supplied register cells and disjoint RAM mappings.
/// Unbound registers are not silently initialized to zero.
pub struct DynamicConfig {
    entry: u64,
    initial: Execution,
    /// Match an ordinary near RET from the initial RSP to this target only.
    pub return_to: Option<u64>,
    pub limits: DynamicLimits,
}

impl DynamicConfig {
    pub fn new(entry: u64) -> Self {
        Self {
            entry,
            initial: Execution::default(),
            return_to: None,
            limits: DynamicLimits::default(),
        }
    }

    pub fn map(&mut self, start: u64, bytes: Vec<u8>, permissions: Permissions) -> Result<()> {
        Ok(self.initial.ram.map(start, bytes, permissions)?)
    }

    pub fn register(&mut self, reg: RegId, value: Bits) -> Result<()> {
        contract::validate_reg(TARGET, reg, &value)?;
        if reg == x86::RIP || self.initial.registers.contains_key(&reg) {
            return Err(DynamicExecError::InvalidRegister {
                reg,
                detail: "reserved or duplicate initial binding",
            });
        }
        self.initial.registers.insert(reg, value);
        Ok(())
    }
}

/// Uncached execution of one x86-64 instruction at a time. Only the stateless
/// decoder and replay policy are shared; no program or decoded IR is borrowed.
pub struct DynamicMachine {
    lifter: &'static dyn Lifter,
    replay: Option<DynamicReplay>,
    return_slot: Option<(u64, u64)>,
    limits: DynamicLimits,
    state: Execution,
    journal: InstructionJournal,
    owner: Arc<()>,
    checkpoints: CheckpointStore<Execution>,
    // Like the runtime observation journal's clock, never rewound by restore.
    epoch: Epoch,
}

fn check_pc(pc: u64) -> Result<()> {
    TARGET
        .pc(x86::LONG, pc)
        .map_err(|_| RuntimeError::InvalidAddress(pc))?;
    Ok(())
}

impl DynamicMachine {
    /// Use a lossless long-mode lifter. Mappings are checked at fetch time,
    /// including the first fetch, not assumed from the entry coordinate.
    pub fn new(
        config: DynamicConfig,
        lifter: &'static dyn Lifter,
        replay: Option<DynamicReplay>,
    ) -> Result<Self> {
        let DynamicConfig {
            entry,
            initial: mut state,
            return_to,
            limits,
        } = config;
        check_pc(entry)?;
        if lifter.specialized() {
            return Err(DynamicExecError::InvalidUnit {
                pc: entry,
                detail: "specialized lifter is not a lossless decoder".into(),
            });
        }
        contract::validate_regs(TARGET, &state.registers)?;
        if let Some(word) = state.registers.remove(&x86::RFLAGS) {
            let flags = word.low_u64();
            let modeled = x86::FLAGS
                .iter()
                .fold(0u64, |mask, &(_, bit)| mask | (1 << bit));
            if flags & !modeled != FIXED_RFLAGS {
                return Err(DynamicExecError::InvalidRegister {
                    reg: x86::RFLAGS,
                    detail: "unsupported fixed RFLAGS bits",
                });
            }
            for (flag, bit) in x86::FLAGS {
                state
                    .registers
                    .insert(flag, Bits::from_u64(Width::B1, flags >> bit));
            }
        }
        state
            .registers
            .insert(x86::RIP, Bits::from_u64(Width::B64, entry));
        let return_slot = if let Some(target) = return_to {
            check_pc(target)?;
            let slot = state.read(x86::RSP, None)?.low_u64();
            memory::end(slot, 8)?;
            Some((slot, target))
        } else {
            None
        };
        Ok(Self {
            lifter,
            replay,
            return_slot,
            limits,
            state,
            journal: InstructionJournal::default(),
            owner: Arc::new(()),
            checkpoints: CheckpointStore::new(limits.checkpoints),
            epoch: Epoch::default(),
        })
    }

    pub fn cursor(&self) -> DynamicCursor {
        DynamicCursor {
            pc: self.state.registers[&x86::RIP].low_u64(),
            instructions: self.state.instructions,
        }
    }

    /// Monotonic observer time, separate from the reversible execution cursor.
    pub fn epoch(&self) -> Epoch {
        self.epoch
    }

    pub fn register(&self, reg: RegId) -> Result<Bits> {
        self.state.read(reg, self.replay.map(|r| r.layout))
    }

    pub fn read(&self, start: u64, len: usize) -> Result<Cow<'_, [u8]>> {
        Ok(self.state.ram.read(start, len)?)
    }

    pub fn permissions(&self, address: u64) -> Option<Permissions> {
        self.state.ram.permissions(address)
    }

    fn mutate(&mut self, apply: impl FnOnce(&mut Execution) -> Result<()>) -> Result<()> {
        let mut next = self.epoch;
        next.advance()?;
        apply(&mut self.state)?;
        self.epoch = next;
        Ok(())
    }

    pub fn map(&mut self, start: u64, bytes: Vec<u8>, permissions: Permissions) -> Result<()> {
        self.mutate(|s| Ok(s.ram.map(start, bytes, permissions)?))
    }

    /// Remove exactly one mapping, identified by its base.
    pub fn unmap(&mut self, base: u64) -> Result<()> {
        self.mutate(|s| Ok(s.ram.unmap(base)?))
    }

    /// Change permissions of one complete mapping, identified by its base.
    pub fn protect(&mut self, base: u64, permissions: Permissions) -> Result<()> {
        self.mutate(|s| Ok(s.ram.protect(base, permissions)?))
    }

    /// Host patch. All bytes must be writable; failure commits no prefix.
    pub fn patch(&mut self, start: u64, bytes: &[u8]) -> Result<()> {
        self.mutate(|s| Ok(s.ram.write(start, bytes, None)?))
    }

    /// Redirect the next fetch without modifying the guest stack.
    pub fn set_pc(&mut self, pc: u64) -> Result<()> {
        check_pc(pc)?;
        self.mutate(|s| {
            s.registers.insert(x86::RIP, Bits::from_u64(Width::B64, pc));
            Ok(())
        })
    }

    /// Stop at a matching return or after `budget` complete instructions.
    /// A zero budget doesn't fetch, and an exhausted run is resumable.
    pub fn run(&mut self, budget: u64) -> Result<DynamicRun> {
        for retired in 0..budget {
            if self.step()? == DynamicStep::Returned {
                return Ok(DynamicRun {
                    cursor: self.cursor(),
                    steps: retired + 1,
                    stop: DynamicStop::Returned,
                });
            }
        }
        Ok(DynamicRun {
            cursor: self.cursor(),
            steps: budget,
            stop: DynamicStop::StepLimit,
        })
    }

    /// Save execution state until [`Self::release_checkpoint`] is called.
    #[must_use = "retain the handle to release the checkpoint explicitly"]
    pub fn checkpoint(&mut self) -> Result<DynamicCheckpoint> {
        let id = self
            .checkpoints
            .insert_with(self.state.retained_bytes(), || self.state.clone())?;
        Ok(DynamicCheckpoint {
            id,
            owner: self.owner.clone(),
        })
    }

    fn id(&self, checkpoint: &DynamicCheckpoint) -> Result<CheckpointId> {
        if !Arc::ptr_eq(&self.owner, &checkpoint.owner) {
            return Err(DynamicExecError::ForeignCheckpoint);
        }
        Ok(checkpoint.id)
    }

    /// Restore the exact execution branch, not the clock or checkpoint table.
    pub fn restore(&mut self, checkpoint: &DynamicCheckpoint) -> Result<()> {
        let saved = self.checkpoints.get(self.id(checkpoint)?)?;
        self.epoch.advance()?;
        self.state.clone_from(saved);
        Ok(())
    }

    pub fn release_checkpoint(&mut self, checkpoint: &DynamicCheckpoint) -> Result<()> {
        self.checkpoints.remove(self.id(checkpoint)?)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
