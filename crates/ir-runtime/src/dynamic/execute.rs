//! Acquisition and retirement. The evaluator's verified, borrowing machine
//! never outlives the owned instruction on the stack.

use arch_common::{Lifted, Window, registers::x86};
use ir_core::{
    ast::{Access, BarrierReason, Bits, Endian, RegId},
    observation::ReplayLayout,
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, ObservationState, Step};
use ir_protocol::{RuntimeError, contract};

use super::{
    DynamicExecError, DynamicMachine, DynamicStep, Execution, MemoryAccess, MemoryError, Result,
    TARGET, check_pc,
    memory::{StoreJournal, end},
};

const MAX_INSTRUCTION_BYTES: usize = 15;

/// One owned x86-64 instruction, including the lift, exits and byte provenance.
/// Inspection is detached: there is deliberately no execute-this-unit API.
#[derive(Debug)]
pub struct OwnedUnit {
    pub address: Address,
    pub lifted: Lifted,
    ordinary_return: bool,
}

impl DynamicMachine {
    /// Resolve the current PC and lift only executable bytes from live RAM.
    /// A valid short instruction does not require the *next* page to exist.
    pub fn fetch(&self) -> Result<OwnedUnit> {
        let pc = self.cursor().pc;
        let address = Address {
            context: x86::LONG,
            pc,
        };
        let ram = &self.state.ram;
        let first = ram.resolve(pc, MemoryAccess::Execute)?;
        let mut joined = [0; MAX_INSTRUCTION_BYTES];
        let mut boundary = None;
        let bytes = if let Some(full) = first.get(..MAX_INSTRUCTION_BYTES) {
            full
        } else {
            joined[..first.len()].copy_from_slice(first);
            let mut used = first.len();
            while used < joined.len() {
                let next_pc = end(pc, used)?;
                // Check the next byte itself, not just the executable prefix.
                // A failed lookahead matters only if decoding needs more bytes.
                match end(next_pc, 1).and_then(|_| ram.resolve(next_pc, MemoryAccess::Execute)) {
                    Ok(next) => {
                        let count = next.len().min(joined.len() - used);
                        joined[used..][..count].copy_from_slice(&next[..count]);
                        used += count;
                    }
                    Err(error) => {
                        boundary = Some(error);
                        break;
                    }
                }
            }
            &joined[..used]
        };
        let mut lifted = self
            .lifter
            .lift(Window { address, bytes })
            .map_err(|detail| DynamicExecError::Decode {
                pc,
                detail,
                boundary,
            })?;
        let invalid = |detail| DynamicExecError::InvalidUnit { pc, detail };
        let Some(instruction) = bytes.get(..lifted.len).filter(|b| !b.is_empty()) else {
            return Err(invalid(
                "decoder consumed outside the executable window".into(),
            ));
        };
        if let Some(replay) = self.replay {
            (replay.prepare)(&mut lifted).map_err(invalid)?;
        }
        Ok(OwnedUnit {
            address,
            lifted,
            ordinary_return: self.return_slot.is_some()
                && self.lifter.is_ordinary_near_return(instruction),
        })
    }

    /// Acquire a fresh unit even on fallthrough and native return. Retire it
    /// atomically: a host error, trap or IR limit rolls back the entire unit.
    pub fn step(&mut self) -> Result<DynamicStep> {
        let unit = self.fetch()?;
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
        let mut env = Env {
            pc: unit.address.pc,
            state: &mut self.state,
            journal: &mut self.journal,
            layout: self.replay.map(|r| r.layout),
            failure: None,
        };
        let target = match unit.execute(&mut env, self.limits.ir_steps_per_instruction) {
            Ok(target) => target,
            Err(error) => {
                self.journal.rollback(&mut self.state);
                return Err(error);
            }
        };
        self.journal.clear();
        self.state.instructions = instructions;
        self.epoch = next_epoch;
        Ok(if return_target == Some(target) {
            DynamicStep::Returned
        } else {
            DynamicStep::Advanced
        })
    }
}

impl OwnedUnit {
    fn execute(&self, env: &mut Env<'_>, limit: usize) -> Result<u64> {
        let pc = self.address.pc;
        let invalid = |detail| DynamicExecError::InvalidUnit { pc, detail };
        let exec = Executable::bind(&self.lifted.function, env.layout).map_err(invalid)?;
        let mut machine = exec.start(&[]).map_err(invalid)?;
        for _ in 0..limit {
            match machine
                .step(env)
                .map_err(|message| env.failure.take().unwrap_or_else(|| invalid(message)))?
            {
                Step::Advanced(_) => {}
                Step::Exit(Exit::IndirectJump(next)) => {
                    check_pc(next.pc)?;
                    if next.context != x86::LONG
                        || env.state.registers[&x86::RIP].low_u64() != next.pc
                    {
                        return Err(invalid("inconsistent long-mode transfer and RIP".into()));
                    }
                    return Ok(next.pc);
                }
                Step::Exit(Exit::Trap(reason)) => {
                    return Err(DynamicExecError::Trap { pc, reason });
                }
                // Native calls and returns are indirect IR jumps with explicit
                // stack effects. Abstract IR continuations have no RAM address.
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
    stores: StoreJournal,
}

impl InstructionJournal {
    fn clear(&mut self) {
        self.registers.clear();
        self.validity = None;
        self.stores.clear();
    }

    fn rollback(&mut self, state: &mut Execution) {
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
                contract::validate_reg(TARGET, reg, value)?;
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
                let bytes = self.state.ram.read(address, access_len(address, access)?)?;
                return Ok(Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                }));
            }
            Event::WriteMem(address, access, value) => {
                let len = access_len(address, access)?;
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
                self.state
                    .ram
                    .write(address, bytes, Some(&mut self.journal.stores))?;
            }
            Event::Trap(reason) => {
                return Err(DynamicExecError::Trap {
                    pc: self.pc,
                    reason,
                });
            }
            Event::Barrier(BarrierReason::Fence) => {} // Coherent RAM stores are already visible.
            Event::Barrier(BarrierReason::Arch(_))
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => {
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
