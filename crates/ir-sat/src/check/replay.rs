use std::collections::{HashMap, HashSet};

use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step};
use ir_passes::ReadOnlyImage;

use super::{Scope, Witness};

/// Check a projected model against execution of the original, unsliced function.
pub(crate) fn at(
    scope: &Scope<'_, '_>,
    executable: &Executable<'_>,
    site: Site,
    outputs: &[&Operand],
    witness: &Witness,
) -> Result<(), String> {
    if outputs.len() != witness.values.len() {
        return Err("replay operand count differs from model".into());
    }
    let inputs: HashMap<_, _> = witness.inputs.iter().map(|reply| (reply.site, reply)).collect();
    if inputs.len() != witness.inputs.len() {
        return Err("duplicate modeled input reply site".into());
    }
    let mut host = Host {
        readonly: scope.readonly(),
        witness,
        inputs,
        registers: HashMap::new(),
        ram: HashMap::new(),
        site: Site::Inst(BlockId(0), 0),
        accept_sink: false,
        observed_sink: false,
    };
    for (&address, &byte) in &witness.memory {
        if host.immutable_byte(address).is_some_and(|immutable| immutable != byte) {
            return Err(format!("replay RAM byte conflicts with immutable image at {address:#x}"));
        }
    }
    let mut machine = executable.start(&witness.params)?;
    let mut visited = HashSet::new();
    while let Some(current) = machine.site() {
        let entry = match current {
            Site::Inst(block, 0) => Some(block),
            Site::Inst(..) => None,
            Site::Term(block) => scope.function().blocks[block.0 as usize].insts.is_empty().then_some(block),
        };
        if let Some(block) = entry {
            // A successful acyclic projection visits each block at most once. Limit
            // block entries, not instructions: replay also runs ops outside the slice.
            if visited.len() == scope.limits().max_blocks || !visited.insert(block) {
                return Err(format!("replay exceeded the acyclic block bound before {site:?} at {current:?}"));
            }
        }
        host.site = current;
        let reached = current == site;
        host.accept_sink = matches!((current, site), (Site::Inst(block, i), Site::Term(end))
            if block == end && crate::path::terminal_trap(&scope.function().blocks[block.0 as usize], i));
        host.observed_sink = false;
        let mut expected = None;
        if reached {
            for (i, (&output, bits)) in outputs.iter().zip(&witness.values).enumerate() {
                let actual = value(&machine, output)?;
                if actual != bits {
                    return Err(format!("replay operand {i} at {site:?}: model {bits}, execution {actual}"));
                }
            }
            match site {
                Site::Inst(..) => host.accept_sink = true,
                Site::Term(block) => {
                    let address = |context, target| -> Result<Address, String> {
                        Ok(Address {
                            context: ContextId(value(&machine, context)?.low_u64() as u32),
                            pc: value(&machine, target)?.low_u64(),
                        })
                    };
                    expected = match &scope.function().blocks[block.0 as usize].term {
                        Term::IndirectJump { context, target } => Some(Exit::IndirectJump(address(context, target)?)),
                        Term::Call { context, target, .. } => Some(Exit::Call(address(context, target)?)),
                        Term::TrapExit(reason) => Some(Exit::Trap(*reason)),
                        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => None,
                    };
                }
            }
        }
        let step = machine.step(&mut host).map_err(|error| format!("replay at {current:?}: {error}"))?;
        if reached {
            if host.accept_sink && !host.observed_sink {
                return Err(format!("replay did not observe a sink event at {site:?}"));
            }
            if let Some(exit) = expected && step != Step::Exit(exit) {
                return Err(format!("replay observed an unexpected terminator exit at {site:?}: {step:?}"));
            }
            return Ok(());
        }
        if let Step::Exit(exit) = step {
            // In particular, do not resume a suspended call without callee semantics.
            return Err(format!("replay exited at {current:?} before {site:?}: {exit:?}"));
        }
    }
    Err(format!("replay stopped before reaching {site:?}"))
}

fn value<'a>(machine: &'a Machine<'_>, operand: &'a Operand) -> Result<&'a Bits, String> {
    match operand {
        Operand::Imm(bits) => Ok(bits),
        Operand::Value(id) => machine.value(*id).ok_or_else(|| format!("unbound replay operand {id:?}")),
    }
}

struct Host<'a, 'i> {
    readonly: &'a ReadOnlyImage<'i>,
    witness: &'a Witness,
    inputs: HashMap<(BlockId, usize), &'a super::InputReply>,
    // Record only writes; fall back to the model's initial state, then zero.
    registers: HashMap<RegId, Bits>,
    ram: HashMap<u64, u8>,
    site: Site,
    accept_sink: bool,
    observed_sink: bool,
}

impl Host<'_, '_> {
    fn immutable_byte(&self, address: u64) -> Option<u8> {
        let ranges = self.readonly.ranges();
        let index = ranges.partition_point(|&(base, _)| base <= address).checked_sub(1)?;
        let (base, bytes) = ranges[index];
        bytes.get(usize::try_from(address - base).ok()?).copied()
    }

    fn access_len(address: u64, access: Access) -> Result<usize, String> {
        // Verified IR already guarantees a whole-byte width and power-of-two alignment.
        let len = usize::from(access.width.bits() / 8);
        if !address.is_multiple_of(u64::from(access.align)) || address.checked_add((len - 1) as u64).is_none() {
            return Err(format!("memory fault at {address:#x}"));
        }
        Ok(len)
    }

    fn load(&self, address: u64, access: Access) -> Result<Bits, String> {
        let len = Self::access_len(address, access)?;
        let mut inline = [0; 8];
        let mut wide;
        let bytes = if len <= inline.len() {
            &mut inline[..len]
        } else {
            wide = vec![0; len];
            &mut wide[..]
        };
        for (i, byte) in bytes.iter_mut().enumerate() {
            let addr = address + i as u64;
            *byte = self.immutable_byte(addr)
                .or_else(|| self.ram.get(&addr).or_else(|| self.witness.memory.get(&addr)).copied())
                .unwrap_or(0);
        }
        Ok(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, bytes),
            Endian::Big => Bits::from_be_bytes(access.width, bytes),
        })
    }

    fn store(&mut self, address: u64, access: Access, value: &Bits) -> Result<(), String> {
        let len = Self::access_len(address, access)?;
        let inline;
        let wide;
        let bytes = if len <= 8 {
            inline = value.low_u64().to_le_bytes();
            &inline[..len]
        } else {
            wide = value.to_le_bytes();
            wide.as_slice()
        };
        for i in 0..len {
            let addr = address + i as u64;
            // A successful store must not change immutable bytes.
            if self.immutable_byte(addr).is_none() {
                let j = match access.endian {
                    Endian::Little => i,
                    Endian::Big => len - 1 - i,
                };
                self.ram.insert(addr, bytes[j]);
            }
        }
        Ok(())
    }
}

impl MachineEnv for Host<'_, '_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let zero = |width: Width| Bits::from_u64(width, 0);
        Ok(match event {
            Event::ReadReg(id, width) => {
                let value = self.registers.get(&id).or_else(|| self.witness.registers.get(&id));
                if value.is_some_and(|v| v.width() != width) {
                    return Err(format!("wrong width for replay register {}", id.0));
                }
                Some(value.cloned().unwrap_or_else(|| zero(width)))
            }
            Event::WriteReg(id, value) => {
                self.registers.insert(id, value.clone());
                None
            }
            Event::ReadMem(address, access) => Some(self.load(address, access)?),
            Event::WriteMem(address, access, value) => {
                self.store(address, access, value)?;
                None
            }
            Event::ReadInput(source, width) => {
                let Site::Inst(block, index) = self.site else {
                    return Err("input callback outside an instruction".into());
                };
                // The interpreter defines the event order. Projected replies on other
                // branches need not be consumed; unmatched reads always get zero.
                let reply = self.inputs.get(&(block, index));
                if reply.is_some_and(|r| r.source != source || r.value.width() != width) {
                    return Err(format!("modeled reply does not match input {source} ({width})"));
                }
                Some(reply.map_or_else(|| zero(width), |r| r.value.clone()))
            }
            Event::Trap(_) | Event::DeviceWrite(..) if self.accept_sink => {
                self.observed_sink = true;
                None
            }
            Event::DeviceRead(_, width) if self.accept_sink => {
                self.observed_sink = true;
                Some(zero(width))
            }
            Event::Trap(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) | Event::Barrier(_) => {
                return Err(format!("unmodeled architectural event {event:?}"));
            }
        })
    }
}
