//! Acquisition and retirement. A cached unit is usable only for the *exact*
//! visible version, after permission and visibility checks, including on RET.

use std::collections::{BTreeMap, btree_map::Entry};

use arch_common::{
    Lifted, Lifter, Window,
    registers::{gba, x86},
};
use ir_core::{
    ast::{Access, Bits, Endian, RegId},
    observation::ReplayLayout,
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, MachineEnv, ObservationState, Step};
use ir_protocol::{RuntimeError, contract};

use super::{
    Coherence, CoherenceProfile, DynamicExecError, DynamicMachine, DynamicReplay, DynamicStep,
    Execution, MemoryAccess, MemoryError, PhysicalAddress, Result, UnknownVisibility,
    memory::{Span, StoreJournal},
    n64::{self, CacheJournal},
};

const MAX_INSTRUCTION_BYTES: usize = 15;

/// The optional accelerator caches only complete decoded units. The hardware
/// visibility model is always active, including in the reference mode.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum FetchMode {
    #[default]
    Refetch,
    Cached,
}

/// One owned instruction or ordered bundle, including the lift, exits and byte
/// provenance. Inspection is detached: there is no execute-this-unit API.
#[derive(Debug)]
pub struct OwnedUnit {
    pub address: Address,
    /// Physical coordinate of the first byte of this fetch.
    pub physical: PhysicalAddress,
    pub lifted: Lifted,
    ordinary_return: bool,
}

/// At most 15 bytes: comparing the exact coherence version is cheaper and
/// safer than hashing or tracking every overlapping virtual start. Include
/// length so loss of execute permission cannot masquerade as zero padding.
#[derive(Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
struct Version {
    bytes: [u8; MAX_INSTRUCTION_BYTES],
    len: usize,
}

struct VisibleWindow {
    address: Address,
    physical: PhysicalAddress,
    version: Version,
    boundary: Option<DynamicExecError>,
}

impl VisibleWindow {
    fn lift(
        self,
        lifter: &dyn Lifter,
        replay: Option<DynamicReplay>,
        profile: CoherenceProfile,
        returns: bool,
    ) -> Result<OwnedUnit> {
        let address = self.address;
        let pc = address.pc;
        let bytes = &self.version.bytes[..self.version.len];
        let window = Window { address, bytes };
        let decoded = match profile {
            CoherenceProfile::N64Coherence => n64::lift(lifter, window),
            CoherenceProfile::X86Coherent | CoherenceProfile::GbaCoherence => lifter.lift(window),
        };
        let mut lifted = decoded.map_err(|detail| {
            let boundary = match self.boundary {
                Some(DynamicExecError::Memory(error)) => Some(error),
                Some(other) => return other,
                None => None,
            };
            DynamicExecError::Decode {
                pc,
                detail,
                boundary,
            }
        })?;
        let invalid = |detail| DynamicExecError::InvalidUnit { pc, detail };
        let Some(instruction) = bytes.get(..lifted.len).filter(|b| !b.is_empty()) else {
            return Err(invalid(
                "decoder consumed outside the executable window".into(),
            ));
        };
        if let Some(replay) = replay {
            (replay.prepare)(&mut lifted).map_err(invalid)?;
        }
        Ok(OwnedUnit {
            address,
            physical: self.physical,
            lifted,
            ordinary_return: returns && lifter.is_ordinary_near_return(instruction),
        })
    }
}

#[derive(Default)]
pub(super) struct FetchCache {
    // PC and context matter for relative transfers even at identical physical
    // bytes. A restore can reuse an entry only if its visible version matches.
    units: BTreeMap<(Address, PhysicalAddress, Version), OwnedUnit>,
    pub hits: u64,
}

impl FetchCache {
    fn acquire(
        &mut self,
        window: VisibleWindow,
        lifter: &dyn Lifter,
        replay: Option<DynamicReplay>,
        profile: CoherenceProfile,
        returns: bool,
    ) -> Result<&OwnedUnit> {
        let key = (window.address, window.physical, window.version);
        if self.units.len() == 256 && !self.units.contains_key(&key) {
            self.units.pop_first();
        }
        Ok(match self.units.entry(key) {
            Entry::Occupied(entry) => {
                self.hits = self.hits.saturating_add(1);
                entry.into_mut()
            }
            Entry::Vacant(entry) => entry.insert(window.lift(lifter, replay, profile, returns)?),
        })
    }
}

impl DynamicMachine {
    fn window(&self) -> Result<VisibleWindow> {
        let pc = self.cursor().pc;
        let address = Address {
            context: self.state.context(),
            pc,
        };
        let mut version = Version::default();
        let mut boundary = None;
        let (physical, first) = self.state.fetch_byte(pc)?;
        version.bytes[0] = first;
        version.len = 1;
        match self.profile() {
            CoherenceProfile::X86Coherent => {
                // Coherent single-agent RAM can be consumed a page fragment
                // at a time. Stop lookahead at the first access/visibility fault.
                while version.len < MAX_INSTRUCTION_BYTES {
                    let Some(next) = pc.checked_add(version.len as u64) else {
                        boundary = Some(
                            MemoryError::InvalidSpan {
                                start: pc,
                                len: version.len + 1,
                            }
                            .into(),
                        );
                        break;
                    };
                    match self.state.coherent_prefix(next) {
                        Ok(bytes) => {
                            let count = bytes.len().min(MAX_INSTRUCTION_BYTES - version.len);
                            version.bytes[version.len..][..count].copy_from_slice(&bytes[..count]);
                            version.len += count;
                        }
                        Err(error) => {
                            boundary = Some(error);
                            break;
                        }
                    }
                }
            }
            CoherenceProfile::GbaCoherence | CoherenceProfile::N64Coherence => {
                // Thumb BL halves are separately executable pipeline stages.
                let mut len = if address.context == gba::THUMB { 2 } else { 4 };
                while version.len < len {
                    let next = pc
                        .checked_add(version.len as u64)
                        .ok_or(MemoryError::InvalidSpan { start: pc, len })?;
                    version.bytes[version.len] = self.state.fetch_byte(next)?.1;
                    version.len += 1;
                    if version.len == 4
                        && let Some(delay_slot) = self.delay_slot
                        && delay_slot(address, &version.bytes[..4]).is_some()
                    {
                        len = 8;
                    }
                }
            }
        }
        Ok(VisibleWindow {
            address,
            physical,
            version,
            boundary,
        })
    }

    /// Inspect the current coherent window without retiring it or changing
    /// hardware state. A valid x86 prefix need not map its lookahead bytes.
    pub fn fetch(&self) -> Result<OwnedUnit> {
        self.window()?.lift(
            self.lifter,
            self.replay,
            self.profile(),
            self.return_slot.is_some(),
        )
    }

    /// Acquire from the current view even on fallthrough and native return.
    /// A host error, trap or IR limit rolls back the entire unit.
    pub fn step(&mut self) -> Result<DynamicStep> {
        let window = self.window()?;
        let profile = self.profile();
        let returns = self.return_slot.is_some();
        let fresh;
        let unit = if let Some(cache) = &mut self.cache {
            cache.acquire(window, self.lifter, self.replay, profile, returns)?
        } else {
            fresh = window.lift(self.lifter, self.replay, profile, returns)?;
            &fresh
        };
        let instructions = self
            .state
            .instructions
            .checked_add(1)
            .ok_or(RuntimeError::EpochExhausted)?;
        let mut next_epoch = self.epoch;
        next_epoch.advance()?;
        let return_target = self.return_slot.and_then(|(slot, target)| {
            (unit.ordinary_return && self.state.registers[&x86::RSP].low_u64() == slot)
                .then_some(target)
        });
        let pipeline = self
            .state
            .begin_fetch(unit.address, unit.lifted.len, &mut self.journal)?;
        let mut env = Env {
            pc: unit.address.pc,
            state: &mut self.state,
            journal: &mut self.journal,
            layout: self.replay.map(|r| r.layout),
            failure: None,
        };
        let (target, sequential) =
            match unit.execute(&mut env, self.limits.ir_steps_per_instruction) {
                Ok(target) => target,
                Err(error) => {
                    self.journal.rollback(&mut self.state);
                    return Err(error);
                }
            };
        self.journal.clear();
        self.state.retire_fetch(pipeline, sequential);
        self.state.instructions = instructions;
        self.epoch = next_epoch;
        Ok(if return_target == Some(target) {
            DynamicStep::Returned
        } else {
            DynamicStep::Advanced
        })
    }
}

impl Execution {
    fn coherent_prefix(&self, address: u64) -> Result<&[u8]> {
        Span::new(address, 1)?;
        Ok(self.ram.resolve(address, MemoryAccess::Execute)?.1)
    }
}

impl OwnedUnit {
    fn execute(&self, env: &mut Env<'_>, limit: usize) -> Result<(u64, bool)> {
        let pc = self.address.pc;
        let invalid = |detail| DynamicExecError::InvalidUnit { pc, detail };
        let exec = Executable::bind(&self.lifted.function, env.layout).map_err(invalid)?;
        let mut machine = exec.start(&[]).map_err(invalid)?;
        for _ in 0..limit {
            let site = machine.site();
            match machine
                .step(env)
                .map_err(|message| env.failure.take().unwrap_or_else(|| invalid(message)))?
            {
                Step::Advanced(_) => {}
                Step::Exit(Exit::IndirectJump(next)) => {
                    let target = env.state.target();
                    target
                        .pc(next.context, next.pc)
                        .map_err(|_| RuntimeError::InvalidAddress(next.pc))?;
                    if next.context != env.state.context()
                        || env.state.registers[&target.bank().pc].low_u64() != next.pc
                    {
                        return Err(invalid("inconsistent transfer, mode and PC".into()));
                    }
                    // A taken branch to the very next instruction still flushes
                    // the GBA pipeline. Destination comparison cannot tell.
                    let sequential = matches!(site, Some(Site::Term(block)) if self.lifted.exits.is_fallthrough(block));
                    return Ok((next.pc, sequential));
                }
                Step::Exit(Exit::Trap(reason)) => {
                    return Err(DynamicExecError::Trap { pc, reason });
                }
                Step::Exit(Exit::Call(_) | Exit::Return(_)) => {
                    return Err(invalid(
                        "abstract control exit in a native instruction".into(),
                    ));
                }
            }
        }
        Err(DynamicExecError::IrStepLimit { pc, limit })
    }
}

/// Scratch survives retirement for reuse, but never holds a committed effect.
#[derive(Default)]
pub(super) struct InstructionJournal {
    registers: Vec<(RegId, Option<Bits>)>,
    validity: Option<ObservationState>,
    pub stores: StoreJournal,
    pub caches: CacheJournal,
}

impl InstructionJournal {
    pub fn clear(&mut self) {
        self.registers.clear();
        self.validity = None;
        self.stores.clear();
        self.caches.clear();
    }

    pub fn rollback(&mut self, state: &mut Execution) {
        for (reg, old) in self.registers.drain(..).rev() {
            if let Some(value) = old {
                state.registers.insert(reg, value);
            } else {
                state.registers.remove(&reg);
            }
        }
        if let Some(validity) = self.validity.take() {
            state.validity = validity;
        }
        if let Coherence::N64(caches) = &mut state.coherence {
            caches.rollback(&mut self.caches);
        }
        self.stores.rollback(&mut state.ram);
    }
}

struct Env<'a> {
    pc: u64,
    state: &'a mut Execution,
    layout: Option<&'a ReplayLayout>,
    journal: &'a mut InstructionJournal,
    failure: Option<DynamicExecError>,
}

fn access_len(address: u64, access: Access) -> Result<usize> {
    if !access.align.is_power_of_two() || !address.is_multiple_of(u64::from(access.align)) {
        return Err(MemoryError::Misaligned {
            address,
            align: access.align,
        }
        .into());
    }
    Ok(usize::from(access.width.bits().div_ceil(8)))
}

impl Env<'_> {
    fn apply(&mut self, event: Event<'_>) -> Result<Option<Bits>> {
        match event {
            Event::ReadReg(reg, _) => return self.state.read(reg, self.layout).map(Some),
            Event::WriteReg(reg, value) => {
                contract::validate_reg(self.state.target(), reg, value)?;
                if reg == x86::RFLAGS {
                    return Err(DynamicExecError::InvalidRegister {
                        reg,
                        detail: "aggregate is not a physical cell",
                    });
                }
                let old = self.state.registers.insert(reg, value.clone());
                self.journal.registers.push((reg, old));
            }
            Event::ReadMem(address, access) => {
                let len = access_len(address, access)?;
                let address = self.state.data_address(address, len)?;
                let bytes = self.state.load(address, len, self.journal)?;
                return Ok(Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                }));
            }
            Event::WriteMem(address, access, value) => {
                let len = access_len(address, access)?;
                let address = self.state.data_address(address, len)?;
                let narrow;
                let mut wide;
                let bytes = if len <= 8 {
                    match access.endian {
                        Endian::Little => {
                            narrow = value.low_u64().to_le_bytes();
                            &narrow[..len]
                        }
                        Endian::Big => {
                            narrow = value.low_u64().to_be_bytes();
                            &narrow[8 - len..]
                        }
                    }
                } else {
                    wide = value.to_le_bytes();
                    if access.endian == Endian::Big {
                        wide.reverse();
                    }
                    wide.as_slice()
                };
                self.state.write(address, bytes, self.journal)?;
            }
            Event::Trap(reason) => {
                return Err(DynamicExecError::Trap {
                    pc: self.pc,
                    reason,
                });
            }
            Event::Barrier(reason) => self.state.barrier(self.pc, reason, self.journal)?,
            Event::DeviceRead(..) | Event::DeviceWrite(..) => {
                return Err(DynamicExecError::unknown(
                    self.pc,
                    UnknownVisibility::UnsupportedBus,
                ));
            }
            Event::ReadInput(..) => {
                return Err(DynamicExecError::UnsupportedHostOperation {
                    pc: self.pc,
                    operation: format!("{event:?}"),
                });
            }
        }
        Ok(None)
    }
}

impl MachineEnv for Env<'_> {
    fn observations(&mut self) -> Option<&mut ObservationState> {
        self.journal
            .validity
            .get_or_insert_with(|| self.state.validity.clone());
        Some(&mut self.state.validity)
    }

    fn event(&mut self, event: Event<'_>) -> std::result::Result<Option<Bits>, String> {
        self.apply(event).map_err(|error| {
            self.failure = Some(error);
            "dynamic guest operation stopped".into()
        })
    }
}
