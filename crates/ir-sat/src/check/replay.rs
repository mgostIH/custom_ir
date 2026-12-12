use std::collections::{BTreeMap, HashMap};

use ir_analysis::frame::{Frame, SlotKind, SlotLifetime};

use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step};
use ir_passes::ReadOnlyImage;
use sat_smt::{Model, Term as Expr};

use super::{Scope, Unknown, Witness, entry_witness};
use crate::path::query::Queries;

#[derive(Clone, Copy)]
pub(super) enum Point {
    Before(Site),
    Observe(Site),
    ReturnWithout(Site),
}

pub(crate) struct Observation<'a, 'f, 'i> {
    pub scope: &'a Scope<'f, 'i>,
    pub executable: &'a Executable<'f>,
    pub site: Site,
    pub operands: &'a [&'a Operand],
    pub entry: &'a [(RegId, Expr)],
    pub inputs: &'a [((BlockId, usize), u32, Expr)],
    pub memory: &'a std::collections::BTreeMap<u64, Expr>,
    pub ram_reads: &'a [(Expr, Expr)],
    pub params: &'a [Expr],
    pub words: &'a [Expr],
}

impl Observation<'_, '_, '_> {
    pub(crate) fn validate(&self, q: &Queries, model: &Model) -> Result<Witness, Unknown> {
        self.validate_point(q, model, Point::Observe(self.site))
    }

    pub(super) fn validate_point(&self, q: &Queries, model: &Model, point: Point) -> Result<Witness, Unknown> {
        let mut witness = entry_witness(q, model, self.entry, self.inputs, self.memory, self.params, self.words)
            .map_err(Unknown::Replay)?;
        for &(address, byte) in self.ram_reads {
            let address = q.value(model, address);
            if self.scope.readonly().ranges().iter().all(|&(base, data)| address.wrapping_sub(base) >= data.len() as u64) {
                witness.memory.insert(address, q.value(model, byte) as u8);
            }
        }
        at_point(self.scope, self.executable, point, self.operands, &witness).map_err(Unknown::Replay)?;
        Ok(witness)
    }
}

/// Check a projected model against execution of the original, unsliced function.
pub(crate) fn at(
    scope: &Scope<'_, '_>,
    executable: &Executable<'_>,
    site: Site,
    outputs: &[&Operand],
    witness: &Witness,
) -> Result<(), String> {
    at_point(scope, executable, Point::Observe(site), outputs, witness)
}

/// Replay until an ordinary return, rejecting any visit to the observation.
pub(crate) fn returns_without(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, site: Site, witness: &Witness,
) -> Result<(), String> {
    at_point(scope, executable, Point::ReturnWithout(site), &[], witness)
}

pub(super) fn at_point(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: &[&Operand], witness: &Witness,
) -> Result<(), String> {
    let (Point::Before(site) | Point::Observe(site) | Point::ReturnWithout(site)) = point;
    let ignore_havoc = scope.receipt_projection && !matches!(point, Point::ReturnWithout(_));
    let actual = observe(scope, executable, point, outputs, witness, None, ignore_havoc)?;
    if actual != witness.values {
        return Err(format!("replay at {site:?}: model {:?}, execution {actual:?}", witness.values));
    }
    Ok(())
}

/// One concrete attempt, not a proof by testing. Never resume unknown calls.
pub(super) fn sample(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: &[&Operand], seed: u64, fill: u8,
) -> Option<Witness> {
    let f = scope.function();
    let mut w = Witness { params: f.params.iter().map(|p| Bits::from_u64(p.width, seed)).collect(), ..Witness::default() };
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let ir_core::ast::Op::ReadReg(reg, width) = inst.op {
            let sp = scope.frame().is_some_and(|fr| fr.stack_pointer() == Some(reg));
            let raw = if sp { 1 << (width.bits().clamp(2, 32) - 2) } else { seed };
            w.registers.insert(reg, Bits::from_u64(width, raw));
        }
    }
    let mut initialized = BTreeMap::new();
    let ram = (fill != 0).then_some((fill, &mut initialized));
    w.values = observe(scope, executable, point, outputs, &w, ram, false).ok()?;
    w.memory = initialized;
    Some(w)
}

fn observe(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: &[&Operand],
    witness: &Witness, sampled_ram: Option<(u8, &mut BTreeMap<u64, u8>)>,
    ignore_havoc: bool,
) -> Result<Vec<Bits>, String> {
    let (Point::Before(site) | Point::Observe(site) | Point::ReturnWithout(site)) = point;
    let avoid = matches!(point, Point::ReturnWithout(_));
    let inputs: HashMap<_, _> = witness.inputs.iter().map(|reply| (reply.site, reply)).collect();
    if inputs.len() != witness.inputs.len() {
        return Err("duplicate modeled input reply site".into());
    }
    let mut host = Host {
        readonly: scope.readonly(),
        frame: scope.frame(),
        witness,
        inputs,
        registers: HashMap::new(),
        ram: HashMap::new(),
        sampled_ram,
        ignore_havoc,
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
    let mut entries = 0;
    let mut remaining = scope.replay_steps.unwrap_or(usize::MAX);
    let mut observed = Vec::new();
    while let Some(current) = machine.site() {
        if remaining == 0 { return Err(format!("replay exceeded step budget before {site:?}")); }
        remaining -= 1;
        let entry = match current {
            Site::Inst(block, 0) => Some(block),
            Site::Inst(..) => None,
            Site::Term(block) => scope.function().blocks[block.0 as usize].insts.is_empty().then_some(block),
        };
        if entry.is_some() {
            entries += 1;
            if entries > scope.limits().max_blocks { return Err(format!("replay exceeded block budget before {site:?}")); }
        }
        host.site = current;
        let reached = current == site;
        host.accept_sink = !avoid && matches!((current, site), (Site::Inst(block, i), Site::Term(end))
            if block == end && crate::path::terminal_trap(&scope.function().blocks[block.0 as usize], i));
        host.observed_sink = false;
        let mut expected = None;
        if reached {
            if avoid { return Err(format!("replay reached the observation at {site:?} instead of bypassing it")); }
            for output in outputs { observed.push(value(&machine, output)?.clone()); }
            if matches!(point, Point::Before(_)) { return Ok(observed); }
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
            if let Site::Term(block) = site {
                match (&scope.function().blocks[block.0 as usize].term, &step) {
                    (Term::Return(operands), Step::Exit(Exit::Return(values))) if operands.len() == values.len() => {
                        for (operand, actual) in operands.iter().zip(values) {
                            if value(&machine, operand)? != actual {
                                return Err(format!("replay returned an unexpected value at {site:?}"));
                            }
                        }
                    }
                    (Term::Jump(_) | Term::BranchIf { .. }, Step::Advanced(executed)) if *executed == site => {}
                    (_, Step::Exit(exit)) if expected.as_ref() == Some(exit) => {}
                    _ => return Err(format!("replay observed an unexpected terminator transfer at {site:?}: {step:?}")),
                }
            }
            return Ok(observed);
        }
        if let Step::Exit(exit) = step {
            if avoid && matches!(exit, Exit::Return(_)) {
                return Ok(observed);
            }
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
    frame: Option<&'a Frame>,
    witness: &'a Witness,
    inputs: HashMap<(BlockId, usize), &'a super::InputReply>,
    // Record only writes; fall back to the model's initial state, then zero.
    registers: HashMap<RegId, Bits>,
    ram: HashMap<u64, u8>,
    // Sample a consistent initial RAM image, retaining only the bytes read.
    sampled_ram: Option<(u8, &'a mut BTreeMap<u64, u8>)>,
    ignore_havoc: bool,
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

    fn check_private_ram(&self, address: u64, access: Access) -> Result<(), String> {
        let Some(frame) = self.frame else { return Ok(()) };
        let Some(sp) = frame.stack_pointer().and_then(|reg| self.witness.registers.get(&reg)).map(Bits::low_u64) else {
            return Ok(());
        };
        for slot in frame.slots.values().filter(|s| s.kind == SlotKind::Local && s.lifetime == SlotLifetime::NonEscaping) {
            let base = sp.checked_add_signed(slot.offset).ok_or("private slot wraps the address space")?;
            let last = base.checked_add(u64::from(slot.width.bits() / 8) - 1).ok_or("private slot wraps")?;
            if address <= last && address + (u64::from(access.width.bits() / 8) - 1) >= base
                && !(base == address && slot.width == access.width && (slot.reads.contains(&self.site) || slot.writes.contains(&self.site))) {
                return Err("unrelated access overlaps a private stack slot".into());
            }
        }
        let Some(depth) = sp.checked_sub(address).and_then(|depth| i64::try_from(depth).ok()) else { return Ok(()) };
        let Some(slot) = frame.slots.get(&(-depth, access.width)) else { return Ok(()) };
        if slot.kind != SlotKind::Local || slot.lifetime != SlotLifetime::NonEscaping
            || !(slot.reads.contains(&self.site) || slot.writes.contains(&self.site))
        {
            return Ok(());
        }
        let ranges = self.readonly.ranges();
        if let Some(i) = ranges.partition_point(|&(base, _)| base < sp).checked_sub(1) {
            let (base, bytes) = ranges[i];
            if base + (bytes.len() as u64 - 1) >= address {
                return Err(format!("private stack at {address:#x} overlaps the immutable image"));
            }
        }
        Ok(())
    }

    fn load(&mut self, address: u64, access: Access) -> Result<Bits, String> {
        let len = Self::access_len(address, access)?;
        self.check_private_ram(address, access)?;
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
                .unwrap_or_else(|| {
                    if let Some((fill, initialized)) = &mut self.sampled_ram {
                        initialized.insert(addr, *fill);
                        *fill
                    } else { 0 }
                });
        }
        Ok(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, bytes),
            Endian::Big => Bits::from_be_bytes(access.width, bytes),
        })
    }

    fn store(&mut self, address: u64, access: Access, value: &Bits) -> Result<(), String> {
        let len = Self::access_len(address, access)?;
        self.check_private_ram(address, access)?;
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
    fn havoc(&mut self, width: Width) -> Result<Bits, String> {
        if self.ignore_havoc { Ok(Bits::from_u64(width, 0)) } else { Err("cannot replay an abstract output".into()) }
    }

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
