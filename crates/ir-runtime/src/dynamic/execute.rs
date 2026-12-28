//! Acquisition and retirement. A cached unit is usable only for the *exact*
//! visible version, after permission and visibility checks, including on RET.

use std::collections::BTreeMap;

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
    Execution, MemoryAccess, MemoryError, PhysicalAddress, PhysicalExtent, Result,
    UnknownVisibility,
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
    /// First byte. Use [`Self::physical_extents`] for the entire instruction.
    pub physical: PhysicalAddress,
    pub lifted: Lifted,
    /// An inaccessible VR4300 likely slot faults only on the executing path.
    /// In that case the lift guards an instruction address error, and only
    /// the branch word has physical coverage.
    pub slot_fault: Option<MemoryError>,
    first_len: usize,
    tail: Box<[PhysicalExtent]>,
    ordinary_return: bool,
}

impl OwnedUnit {
    /// Physical coverage in decode order, including a delay slot but never
    /// unused lookahead. Adjacent bytes coalesce only within one incarnation
    /// and only when their physical offsets are consecutive.
    pub fn physical_extents(&self) -> impl Iterator<Item = PhysicalExtent> + '_ {
        std::iter::once(PhysicalExtent {
            start: self.physical,
            len: self.first_len,
        })
        .chain(self.tail.iter().copied())
    }
}

/// At most 15 bytes: comparing the exact coherence version is cheaper and
/// safer than hashing or tracking every overlapping virtual start. Include
/// length so loss of execute permission cannot masquerade as zero padding.
#[derive(Default)]
struct Version {
    bytes: [u8; MAX_INSTRUCTION_BYTES],
    len: usize,
}

/// Keep the usual single-backing window inline. Fragment boundaries must be
/// in the key even when replacing a backing leaves its visible bytes intact.
struct FetchKey {
    address: Address,
    first: PhysicalExtent,
    tail: Vec<PhysicalExtent>,
    version: Version,
}

impl FetchKey {
    fn extend(&mut self, at: PhysicalAddress, bytes: &[u8]) {
        let last = self.tail.last_mut().unwrap_or(&mut self.first);
        if last.start.backing_id == at.backing_id
            && last.start.incarnation == at.incarnation
            && last.start.offset.checked_add(last.len) == Some(at.offset)
        {
            last.len += bytes.len();
        } else {
            self.tail.push(PhysicalExtent {
                start: at,
                len: bytes.len(),
            });
        }
        let version = &mut self.version;
        version.bytes[version.len..][..bytes.len()].copy_from_slice(bytes);
        version.len += bytes.len();
    }

    fn extents(&self, mut len: usize) -> impl Iterator<Item = PhysicalExtent> + '_ {
        std::iter::once(self.first)
            .chain(self.tail.iter().copied())
            .map_while(move |extent| {
                let take = len.min(extent.len);
                len -= take;
                (take != 0).then_some(PhysicalExtent {
                    len: take,
                    ..extent
                })
            })
    }

    fn lift(
        &self,
        boundary: Option<DynamicExecError>,
        lifter: &dyn Lifter,
        replay: Option<DynamicReplay>,
        profile: CoherenceProfile,
        returns: bool,
    ) -> Result<OwnedUnit> {
        let address = self.address;
        let pc = address.pc;
        let bytes = &self.version.bytes[..self.version.len];
        let window = Window { address, bytes };
        let slot_fault = match (profile, &boundary) {
            (CoherenceProfile::N64Coherence, Some(DynamicExecError::Memory(error))) => Some(*error),
            _ => None,
        };
        let decoded = match profile {
            CoherenceProfile::N64Coherence if slot_fault.is_some() => {
                n64::lift_slot_fault(lifter, window)
            }
            CoherenceProfile::N64Coherence => n64::lift(lifter, window),
            CoherenceProfile::X86Coherent | CoherenceProfile::GbaCoherence => lifter.lift(window),
        };
        let mut lifted = decoded.map_err(|detail| {
            let boundary = match boundary {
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
            let decoded_len = lifted.len;
            (replay.prepare)(&mut lifted).map_err(invalid)?;
            if lifted.len != decoded_len {
                return Err(invalid(
                    "replay preparation changed the decoded length".into(),
                ));
            }
        }
        let mut extents = self.extents(instruction.len());
        let first = extents.next().expect("nonempty instruction");
        Ok(OwnedUnit {
            address,
            physical: first.start,
            first_len: first.len,
            tail: extents.collect(),
            lifted,
            slot_fault,
            ordinary_return: returns && lifter.is_ordinary_near_return(instruction),
        })
    }
}

/// Candidate lengths come from prior decodes, never from the current amount
/// of readable lookahead. Both the bytes and physical extents must match up
/// to the same consumed length, including a split final extent.
struct CachedUnit {
    bytes: [u8; MAX_INSTRUCTION_BYTES],
    unit: OwnedUnit,
}

impl CachedUnit {
    fn matches(&self, key: &FetchKey) -> bool {
        let len = self.unit.lifted.len;
        key.version.len >= len
            && self.bytes[..len] == key.version.bytes[..len]
            && self.unit.physical_extents().eq(key.extents(len))
    }
}

#[derive(Default)]
pub(super) struct FetchCache {
    // Index versions by PC, context and physical start. Distinct consumed
    // prefixes at a start can be reused after a restore or a coherence change.
    units: BTreeMap<(Address, PhysicalAddress), Vec<CachedUnit>>,
    count: usize,
    pub hits: u64,
}

impl FetchCache {
    fn acquire(
        &mut self,
        (key, boundary): (FetchKey, Option<DynamicExecError>),
        lifter: &dyn Lifter,
        replay: Option<DynamicReplay>,
        profile: CoherenceProfile,
        returns: bool,
    ) -> Result<&OwnedUnit> {
        let start = (key.address, key.first.start);
        if let Some(index) = self
            .units
            .get(&start)
            .and_then(|versions| versions.iter().position(|v| v.matches(&key)))
        {
            self.hits = self.hits.saturating_add(1);
            return Ok(&self.units[&start][index].unit);
        }

        let unit = key.lift(boundary, lifter, replay, profile, returns)?;
        let mut bytes = [0; MAX_INSTRUCTION_BYTES];
        let len = unit.lifted.len;
        bytes[..len].copy_from_slice(&key.version.bytes[..len]);
        if self.count == 256 {
            let (_, evicted) = self.units.pop_first().expect("full cache");
            self.count -= evicted.len();
        }
        let versions = self
            .units
            .entry(start)
            .or_insert_with(|| Vec::with_capacity(1));
        versions.push(CachedUnit { bytes, unit });
        self.count += 1;
        Ok(&versions.last().expect("just inserted").unit)
    }
}

impl DynamicMachine {
    fn window(&self) -> Result<(FetchKey, Option<DynamicExecError>)> {
        let pc = self.cursor().pc;
        let address = Address {
            context: self.state.context(),
            pc,
        };
        let mut boundary = None;
        let (physical, first) = self.state.fetch_byte(pc)?;
        let mut key = FetchKey {
            address,
            first: PhysicalExtent {
                start: physical,
                len: 1,
            },
            tail: Vec::new(),
            version: Version {
                len: 1,
                ..Version::default()
            },
        };
        key.version.bytes[0] = first;
        match self.profile() {
            CoherenceProfile::X86Coherent => {
                // Coherent single-agent RAM can be consumed a page fragment
                // at a time. Stop lookahead at the first access/visibility fault.
                while key.version.len < MAX_INSTRUCTION_BYTES {
                    let Some(next) = pc.checked_add(key.version.len as u64) else {
                        boundary = Some(
                            MemoryError::InvalidSpan {
                                start: pc,
                                len: key.version.len + 1,
                            }
                            .into(),
                        );
                        break;
                    };
                    match self.state.coherent_prefix(next) {
                        Ok((at, bytes)) => {
                            let count = bytes.len().min(MAX_INSTRUCTION_BYTES - key.version.len);
                            key.extend(at, &bytes[..count]);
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
                let mut likely = false;
                while key.version.len < len {
                    let next = pc
                        .checked_add(key.version.len as u64)
                        .ok_or(MemoryError::InvalidSpan { start: pc, len })?;
                    let (at, byte) = match self.state.fetch_byte(next) {
                        Ok(lane) => lane,
                        Err(error @ DynamicExecError::Memory(_)) if likely => {
                            // The lifter guards this fault with the pre-slot
                            // predicate. Do not retain any partial slot.
                            boundary = Some(error);
                            break;
                        }
                        Err(error) => return Err(error),
                    };
                    key.extend(at, &[byte]);
                    if key.version.len == 4
                        && let Some(delay_slot) = self.delay_slot
                        && let Some(annullable) = delay_slot(address, &key.version.bytes[..4])
                    {
                        likely = annullable;
                        len = 8;
                        // Reject a segment change before inspecting the slot
                        // or admitting a mixed cached/uncached bundle.
                        self.state.span(pc, len)?;
                    }
                }
            }
        }
        Ok((key, boundary))
    }

    /// Inspect the current coherent window without retiring it or changing
    /// hardware state. A valid x86 prefix need not map its lookahead bytes.
    pub fn fetch(&self) -> Result<OwnedUnit> {
        let (key, boundary) = self.window()?;
        key.lift(
            boundary,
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
        // A guarded slot fault is an access result, not a decoded bundle.
        let unit = if let Some(cache) = &mut self.cache
            && !(profile == CoherenceProfile::N64Coherence && window.1.is_some())
        {
            cache.acquire(window, self.lifter, self.replay, profile, returns)?
        } else {
            let (key, boundary) = window;
            fresh = key.lift(boundary, self.lifter, self.replay, profile, returns)?;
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
            slot_fault: unit.slot_fault,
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
    fn coherent_prefix(&self, address: u64) -> Result<(PhysicalAddress, &[u8])> {
        Span::new(address, 1)?;
        self.ram.resolve(address, MemoryAccess::Execute)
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
    slot_fault: Option<MemoryError>,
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
                if let Some(error) = self.slot_fault {
                    return Err(error.into());
                }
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
