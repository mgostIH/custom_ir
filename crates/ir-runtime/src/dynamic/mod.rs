//! Concrete execution over guest-owned physical storage. Decoded units are
//! optional accelerators, never continuations or a source of code bytes.
//! Native CALL/RET use the guest stack and re-fetch on return.
//!
//! This path has no static image, proof authority or immutable code view.

use std::{borrow::Cow, collections::BTreeMap, fmt, sync::Arc};

use arch_common::{
    Lifted, Lifter,
    registers::{gba, x86},
};
use ir_core::{
    ast::{Bits, RegId, TrapReason, Width},
    observation::ReplayLayout,
    provenance::Address,
};
use ir_eval::ObservationState;
use ir_protocol::{CheckpointId, CheckpointStore, Epoch, RuntimeError, contract};

mod coherence;
mod execute;
mod memory;
mod n64;

pub use coherence::{CoherenceProfile, DmaTiming, GbaMode, UnknownVisibility};
pub use execute::{FetchMode, OwnedUnit};
pub use ir_protocol::CheckpointBudget;
pub use memory::{
    BackingId, DynamicMapping, Incarnation, MemoryAccess, MemoryError, Permissions,
    PhysicalAddress, PhysicalExtent,
};
pub use n64::CacheOp;

use coherence::Coherence;
use execute::{FetchCache, InstructionJournal};
use memory::{Ram, Span};

/// Errors never cause a retry against another source of code bytes.
#[derive(Debug)]
pub enum DynamicExecError {
    Memory(MemoryError),
    UnknownVisibility {
        address: u64,
        reason: UnknownVisibility,
    },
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

impl DynamicExecError {
    fn unknown(address: u64, reason: UnknownVisibility) -> Self {
        Self::UnknownVisibility { address, reason }
    }
}

impl fmt::Display for DynamicExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Memory(error) => error.fmt(f),
            Self::UnknownVisibility { address, reason } => {
                write!(f, "unknown visibility at {address:#x}: {reason:?}")
            }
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
            | Self::UnknownVisibility { .. }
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
type DelaySlot = fn(Address, &[u8]) -> Option<bool>;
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

/// The next PC and retired units on this branch. A VR4300 branch and its
/// delay slot retire atomically as one ordered unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DynamicCursor {
    pub pc: u64,
    pub instructions: u64,
}

/// Outcome of retiring one instruction or ordered bundle.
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
    /// Retirement units completed during this invocation, not the branch total.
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
    coherence: Coherence,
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

    fn overhead(&self) -> usize {
        // Include sparse tree roots even when no status bits are invalid.
        let slots = self.validity.invalid_slots().len();
        let validity = if slots == 0 { 0 } else { 512 + slots * 128 };
        self.coherence
            .retained_bytes()
            .saturating_add(size_of::<Self>() + 1024 + self.registers.len() * 256 + validity)
    }

    fn set_pc(&mut self, pc: u64) -> Result<()> {
        let target = self.target();
        target
            .pc(self.context(), pc)
            .map_err(|_| RuntimeError::InvalidAddress(pc))?;
        let width = target.profile().register_pointer_width();
        self.registers
            .insert(target.bank().pc, Bits::from_u64(width, pc));
        self.coherence.flush_pipeline();
        Ok(())
    }

    fn map(
        &mut self,
        start: u64,
        bytes: Vec<u8>,
        permissions: Permissions,
        replace: bool,
    ) -> Result<()> {
        let span = self.span(start, bytes.len())?;
        self.coherence.check_remap(span)?;
        self.ram.map(span, bytes, permissions, replace)?;
        self.coherence.remapped(span);
        Ok(())
    }

    fn change(
        &mut self,
        base: u64,
        len: Option<usize>,
        permissions: Option<Permissions>,
    ) -> Result<()> {
        let span = match len {
            Some(len) => self.span(base, len)?,
            None => self.ram.extent(self.span(base, 1)?.start)?,
        };
        if permissions.is_none() {
            self.coherence.check_remap(span)?;
        }
        self.ram.change(span, permissions)?;
        if permissions.is_none() {
            self.coherence.remapped(span);
        }
        Ok(())
    }

    fn x86_only(&self, address: u64) -> Result<()> {
        if !matches!(self.coherence, Coherence::X86) {
            return Err(DynamicExecError::unknown(
                address,
                UnknownVisibility::UnsupportedTransition,
            ));
        }
        Ok(())
    }
}

/// Initial, explicitly supplied register cells and disjoint RAM mappings.
/// Unbound registers are not silently initialized to zero.
pub struct DynamicConfig {
    entry: u64,
    initial: Execution,
    delay_slot: Option<DelaySlot>,
    pub fetch_mode: FetchMode,
    /// Match an ordinary near RET from the initial RSP to this target only.
    pub return_to: Option<u64>,
    pub limits: DynamicLimits,
}

impl DynamicConfig {
    pub fn new(entry: u64) -> Self {
        Self {
            entry,
            initial: Execution::default(),
            delay_slot: None,
            fetch_mode: FetchMode::Refetch,
            return_to: None,
            limits: DynamicLimits::default(),
        }
    }

    pub fn gba(entry: u64, mode: GbaMode) -> Self {
        let mut config = Self::new(entry);
        config.initial.coherence = Coherence::Gba(Box::default());
        config.initial.registers.insert(
            gba::T,
            Bits::from_u64(Width::B1, u64::from(mode == GbaMode::Thumb)),
        );
        config
    }

    /// The decoder supplies its own branch classifier; do not speculate a
    /// second word for scalar instructions or decode the slot from raw RAM.
    pub fn n64(entry: u64, delay_slot: DelaySlot) -> Self {
        let mut config = Self::new(entry);
        config.initial.coherence = Coherence::N64(Default::default());
        config
            .initial
            .registers
            .insert(RegId(0), Bits::from_u64(Width::B64, 0));
        config.delay_slot = Some(delay_slot);
        config
    }

    pub fn profile(&self) -> CoherenceProfile {
        self.initial.coherence.profile()
    }

    pub fn map(&mut self, start: u64, bytes: Vec<u8>, permissions: Permissions) -> Result<()> {
        self.initial.map(start, bytes, permissions, false)
    }

    pub fn register(&mut self, reg: RegId, value: Bits) -> Result<()> {
        let target = self.initial.target();
        contract::validate_reg(target, reg, &value)?;
        if reg == target.bank().pc || self.initial.registers.contains_key(&reg) {
            return Err(DynamicExecError::InvalidRegister {
                reg,
                detail: "reserved or duplicate initial binding",
            });
        }
        self.initial.registers.insert(reg, value);
        Ok(())
    }
}

/// One interpreted instruction or ordered bundle at a time. No program or
/// decoded IR is borrowed, and snapshots never retain the unit cache.
pub struct DynamicMachine {
    lifter: &'static dyn Lifter,
    replay: Option<DynamicReplay>,
    delay_slot: Option<DelaySlot>,
    cache: Option<FetchCache>,
    return_slot: Option<(u64, u64)>,
    limits: DynamicLimits,
    state: Execution,
    journal: InstructionJournal,
    owner: Arc<()>,
    checkpoints: CheckpointStore<Execution>,
    // CheckpointStore owns per-snapshot metadata charges. Page charges are
    // shared, and reclaimed only when the last referencing snapshot is gone.
    page_refs: BTreeMap<usize, usize>,
    page_bytes: usize,
    // Like the runtime observation journal's clock, never rewound by restore.
    epoch: Epoch,
}

impl DynamicMachine {
    /// Use a lossless target lifter. Mappings are checked at fetch time,
    /// including the first fetch, not assumed from the entry coordinate.
    pub fn new(
        config: DynamicConfig,
        lifter: &'static dyn Lifter,
        replay: Option<DynamicReplay>,
    ) -> Result<Self> {
        let DynamicConfig {
            entry,
            initial: mut state,
            delay_slot,
            fetch_mode,
            return_to,
            limits,
        } = config;
        state.set_pc(entry)?;
        if lifter.specialized() {
            return Err(DynamicExecError::InvalidUnit {
                pc: entry,
                detail: "specialized lifter is not a lossless decoder".into(),
            });
        }
        contract::validate_regs(state.target(), &state.registers)?;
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
        let return_slot = if let Some(target) = return_to {
            state.x86_only(target)?;
            state
                .target()
                .pc(x86::LONG, target)
                .map_err(|_| RuntimeError::InvalidAddress(target))?;
            let slot = state.read(x86::RSP, None)?.low_u64();
            Span::new(slot, 8)?;
            Some((slot, target))
        } else {
            None
        };
        Ok(Self {
            lifter,
            replay,
            delay_slot,
            cache: (fetch_mode == FetchMode::Cached).then(FetchCache::default),
            return_slot,
            limits,
            state,
            journal: InstructionJournal::default(),
            owner: Arc::new(()),
            checkpoints: CheckpointStore::new(limits.checkpoints),
            page_refs: BTreeMap::new(),
            page_bytes: 0,
            epoch: Epoch::default(),
        })
    }

    pub fn cursor(&self) -> DynamicCursor {
        DynamicCursor {
            pc: self.state.registers[&self.state.target().bank().pc].low_u64(),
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
        self.state.peek(start, len)
    }

    pub fn permissions(&self, address: u64) -> Option<Permissions> {
        self.state
            .ram
            .permissions(self.state.span(address, 1).ok()?.start)
    }

    /// All current extents in increasing bus-address order. No memory access
    /// or cache line fill is performed by enumeration.
    pub fn mappings(&self) -> impl Iterator<Item = DynamicMapping> + '_ {
        self.state.ram.mappings()
    }

    /// Host storage, not a guest access. See [`Self::mappings`] for the
    /// corresponding permissions and mapping order.
    pub fn mapped_storage(&self) -> impl Iterator<Item = (PhysicalAddress, &[u8])> {
        self.state.ram.mapped_storage()
    }

    pub fn physical_address(&self, address: u64) -> Option<PhysicalAddress> {
        self.state
            .ram
            .physical(self.state.span(address, 1).ok()?.start)
    }

    pub fn profile(&self) -> CoherenceProfile {
        self.state.coherence.profile()
    }

    pub fn cache_hits(&self) -> u64 {
        self.cache.as_ref().map_or(0, |cache| cache.hits)
    }

    /// Estimated cost of retaining this branch by itself, excluding reusable
    /// execution scratch, other snapshots and the optional decoded cache.
    pub fn retained_bytes(&self) -> usize {
        self.state
            .overhead()
            .saturating_add(self.state.ram.retained_bytes())
    }

    fn mutate(
        &mut self,
        apply: impl FnOnce(&mut Execution, &mut InstructionJournal) -> Result<()>,
    ) -> Result<()> {
        let mut next = self.epoch;
        next.advance()?;
        if let Err(error) = apply(&mut self.state, &mut self.journal) {
            self.journal.rollback(&mut self.state);
            return Err(error);
        }
        self.journal.clear();
        self.epoch = next;
        Ok(())
    }

    pub fn map(&mut self, start: u64, bytes: Vec<u8>, permissions: Permissions) -> Result<()> {
        self.mutate(|s, _| s.map(start, bytes, permissions, false))
    }

    pub fn replace(&mut self, start: u64, bytes: Vec<u8>, permissions: Permissions) -> Result<()> {
        self.mutate(|s, _| s.map(start, bytes, permissions, true))
    }

    pub fn alias(
        &mut self,
        source: u64,
        dest: u64,
        len: usize,
        permissions: Permissions,
    ) -> Result<()> {
        self.map_view(source, dest, len, permissions, false)
    }

    pub fn fork_mapping(
        &mut self,
        source: u64,
        dest: u64,
        len: usize,
        permissions: Permissions,
    ) -> Result<()> {
        self.map_view(source, dest, len, permissions, true)
    }

    fn map_view(
        &mut self,
        source: u64,
        dest: u64,
        len: usize,
        permissions: Permissions,
        fork: bool,
    ) -> Result<()> {
        self.mutate(|s, _| {
            s.x86_only(source)?;
            s.ram.alias(
                Span::new(source, len)?,
                Span::new(dest, len)?,
                permissions,
                fork,
            )
        })
    }

    /// Remove exactly one mapping extent, identified by its current base.
    pub fn unmap(&mut self, base: u64) -> Result<()> {
        self.mutate(|s, _| s.change(base, None, None))
    }

    pub fn unmap_range(&mut self, start: u64, len: usize) -> Result<()> {
        self.mutate(|s, _| s.change(start, Some(len), None))
    }

    pub fn protect(&mut self, base: u64, permissions: Permissions) -> Result<()> {
        self.mutate(|s, _| s.change(base, None, Some(permissions)))
    }

    pub fn protect_range(
        &mut self,
        start: u64,
        len: usize,
        permissions: Permissions,
    ) -> Result<()> {
        self.mutate(|s, _| s.change(start, Some(len), Some(permissions)))
    }

    /// A patch uses the target's CPU data path, including a cached D store.
    pub fn patch(&mut self, start: u64, bytes: &[u8]) -> Result<()> {
        self.mutate(|s, log| s.write(start, bytes, log))
    }

    pub fn patch_cross_agent(&mut self, start: u64, bytes: &[u8]) -> Result<()> {
        self.mutate(|s, log| {
            s.x86_only(start)?;
            let span = s.span(start, bytes.len())?;
            s.ram.write(span, bytes, &mut log.stores)?;
            s.ram.mark_unpublished(span);
            Ok(())
        })
    }

    pub fn publish_and_serialize(&mut self) -> Result<()> {
        self.mutate(|s, _| {
            s.x86_only(s.registers[&s.target().bank().pc].low_u64())?;
            s.ram.serialize();
            Ok(())
        })
    }

    pub fn dma_write(&mut self, start: u64, bytes: &[u8], timing: DmaTiming) -> Result<()> {
        self.mutate(|s, log| s.dma_write(start, bytes, timing, log))
    }

    pub fn cache_op(&mut self, address: u64, op: CacheOp) -> Result<()> {
        self.mutate(|s, log| s.maintain(address, op, log))
    }

    /// Redirect the next fetch without modifying the guest stack.
    pub fn set_pc(&mut self, pc: u64) -> Result<()> {
        self.mutate(|s, _| s.set_pc(pc))
    }

    /// Stop at a matching return or after `budget` retirement units.
    /// A VR4300 branch and its delay slot count as one unit.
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
        let ram = &self.state.ram;
        let metadata = self.state.overhead().saturating_add(ram.metadata_bytes());
        let pages: BTreeMap<_, _> = ram.pages().collect();
        let extra = pages
            .iter()
            .filter(|(id, _)| !self.page_refs.contains_key(id))
            .fold(0usize, |n, (_, &size)| n.saturating_add(size));
        let requested = metadata.saturating_add(extra);
        let active = self
            .checkpoints
            .active_bytes()
            .saturating_add(self.page_bytes);
        let budget = self.checkpoints.budget();
        if self.checkpoints.active_count() >= budget.max_checkpoints
            || active
                .checked_add(requested)
                .is_none_or(|n| n > budget.max_total_bytes)
        {
            return Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: budget.max_checkpoints as u64,
                limit_bytes: budget.max_total_bytes as u64,
                active_checkpoints: self.checkpoints.active_count() as u64,
                active_bytes: active as u64,
                requested_bytes: requested as u64,
            }
            .into());
        }
        let id = self
            .checkpoints
            .insert_with(metadata, || self.state.clone())?;
        for page in pages.into_keys() {
            *self.page_refs.entry(page).or_default() += 1;
        }
        self.page_bytes += extra;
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
        self.state.registers.clone_from(&saved.registers);
        self.state.validity.clone_from(&saved.validity);
        self.state.ram.restore(&saved.ram);
        self.state.coherence.clone_from(&saved.coherence);
        self.state.instructions = saved.instructions;
        Ok(())
    }

    pub fn release_checkpoint(&mut self, checkpoint: &DynamicCheckpoint) -> Result<()> {
        let saved = self.checkpoints.remove(self.id(checkpoint)?)?;
        for (page, size) in saved.ram.pages().collect::<BTreeMap<_, _>>() {
            let count = self.page_refs.get_mut(&page).expect("retained page");
            *count -= 1;
            if *count == 0 {
                self.page_refs.remove(&page);
                self.page_bytes -= size;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
