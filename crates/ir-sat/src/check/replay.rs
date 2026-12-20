use std::collections::{BTreeMap, HashMap};

use ir_analysis::frame::{Frame, FrameContract, Slot, SlotKind, SlotLifetime};

use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Op, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step};
use ir_passes::ReadOnlyImage;
use sat_smt::{Model, Term as Expr};

use super::{Scope, Unknown, Witness, entry_witness};
use crate::{path::query::Queries, receipt::{InvocationStack, Refusal}};

#[derive(Clone, Copy)]
pub(super) enum Point {
    Before(Site),
    Observe(Site),
    ReturnWithout(Site),
}

impl Point {
    pub(super) fn site(self) -> Site {
        match self { Self::Before(site) | Self::Observe(site) | Self::ReturnWithout(site) => site }
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct Outputs<'a> {
    pub operands: &'a [&'a Operand],
    pub registers: &'a [(RegId, Width)],
}

pub(crate) struct Observation<'a, 'f, 'i> {
    pub scope: &'a Scope<'f, 'i>,
    pub executable: &'a Executable<'f>,
    pub site: Site,
    pub operands: &'a [&'a Operand],
    pub entry: &'a [(RegId, Expr)],
    pub inputs: &'a [crate::path::InputTerm],
    pub memory: &'a std::collections::BTreeMap<u64, Expr>,
    pub ram_reads: &'a [(Expr, Expr)],
    pub params: &'a [Expr],
    pub words: &'a [Expr],
}

impl Observation<'_, '_, '_> {
    pub(crate) fn validate(&self, q: &Queries, model: &Model) -> Result<Witness, Unknown> {
        self.validate_point(q, model, Point::Observe(self.site), &[])
    }

    pub(super) fn validate_point(
        &self, q: &Queries, model: &Model, point: Point, registers: &[(RegId, Width)],
    ) -> Result<Witness, Unknown> {
        let mut witness = entry_witness(q, model, self.entry, self.inputs, self.memory, self.params, self.words)
            .map_err(Unknown::Replay)?;
        for &(address, byte) in self.ram_reads {
            let address = q.value(model, address);
            if mutable_byte(self.scope, address) {
                witness.memory.insert(address, q.value(model, byte) as u8);
            }
        }
        complete_stack(self.scope, &mut witness);
        capture(self.scope, self.executable, point, Outputs { operands: self.operands, registers }, &mut witness, Completion::Host)
            .map_err(Unknown::Replay)?;
        Ok(witness)
    }
}

pub(crate) fn mutable_byte(scope: &Scope<'_, '_>, address: u64) -> bool {
    scope.readonly().ranges().iter().all(|&(base, data)| address.wrapping_sub(base) >= data.len() as u64)
}

/// Publish a pair only after both observations have survived the common
/// entry completion. The supplied entry is replayed without further choices.
pub(crate) fn validated_pair(scope: &Scope<'_, '_>, executable: &Executable<'_>, site: Site,
    output: &Operand, first: Witness, second: Witness, value_pair: bool) -> Result<(super::ReplayedWitness,super::ReplayedWitness),Unknown> {
    let observes = Outputs { operands: &[output], registers: &[] };
    check_point(scope,executable,Point::Observe(site),observes,&first,Initial::Recorded).map_err(Unknown::Replay)?;
    let (point, outputs) = if value_pair { (Point::Observe(site), observes) } else { (Point::ReturnWithout(site),Outputs::default()) };
    check_point(scope,executable,point,outputs,&second,Initial::Recorded).map_err(Unknown::Replay)?;
    Ok((super::ReplayedWitness(first),super::ReplayedWitness(second)))
}

/// Check a projected model against execution of the original, unsliced function.
pub(crate) fn at(
    scope: &Scope<'_, '_>,
    executable: &Executable<'_>,
    site: Site,
    outputs: &[&Operand],
    witness: &mut Witness,
    complete_ram: bool,
) -> Result<(), String> {
    let completion = if complete_ram && (scope.ordinary_ram() || private_frame(scope).is_some()) {
        Completion::Ram
    } else { Completion::Registers };
    capture(scope, executable, Point::Observe(site), Outputs { operands: outputs, registers: &[] }, witness, completion)
}

/// Replay until an ordinary return, rejecting any visit to the observation.
pub(crate) fn returns_without(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, site: Site, witness: &mut Witness,
) -> Result<(), String> {
    capture(scope, executable, Point::ReturnWithout(site), Outputs::default(), witness, Completion::Registers)
}

enum Completion {
    Registers,
    Ram,
    Host,
}

fn capture(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: Outputs<'_>, witness: &mut Witness,
    completion: Completion,
) -> Result<(), String> {
    let mut registers = BTreeMap::new();
    let mut memory = BTreeMap::new();
    let initial = Initial::Complete {
        registers: &mut registers,
        memory: matches!(completion, Completion::Ram | Completion::Host).then_some(&mut memory),
    };
    check_point(scope, executable, point, outputs, witness, initial)?;
    witness.registers.extend(registers);
    witness.memory.extend(memory);
    Ok(())
}

pub(super) fn recorded_reach(scope: &Scope<'_, '_>, site: Site, witness: &Witness) -> Result<(), String> {
    let executable = Executable::new(scope.function())?;
    check_point(scope, &executable, super::observation_point(site), Outputs::default(), witness, Initial::Recorded)
}

fn check_point(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: Outputs<'_>, witness: &Witness,
    initial: Initial<'_>,
) -> Result<(), String> {
    let site = point.site();
    let entry = (witness, private_slots(scope, witness)?);
    let actual = observe(scope, executable, point, outputs, entry, initial, |_: &[Bits]| true)?;
    if actual != witness.values {
        return Err(format!("replay at {site:?}: model {:?}, execution {actual:?}", witness.values));
    }
    Ok(())
}

fn private_frame<'a>(scope: &Scope<'a, '_>) -> Option<&'a Frame> {
    scope.frame().filter(|frame| frame.contract() == FrameContract::AbiPrivateLocals)
}

/// Record an aligned, canonical entry SP when the projection doesn't use it.
pub(crate) fn complete_stack(scope: &Scope<'_, '_>, witness: &mut Witness) {
    if let Some(plan) = scope.calls { plan.complete_stack(witness); }
    let Some(frame) = private_frame(scope) else { return };
    let (Some(reg), Some(width), Some(align)) =
        (frame.stack_pointer(), frame.stack_pointer_width(), frame.stack_alignment())
    else { return };
    witness.registers.entry(reg).or_insert_with(|| {
        let word = frame.stack_word_width().unwrap_or(width);
        let preferred = 1u64 << (word.bits().min(32).saturating_sub(2));
        let limit = if word < width { word.bits() - 1 } else { word.bits() };
        let raw = preferred.max(u64::from(align));
        // With a very large alignment, zero may be the only nonnegative SP.
        let raw = if limit == 64 || raw < (1u64 << limit) { raw } else { 0 };
        Bits::from_u64(width, raw)
    });
}

/// One concrete attempt, not a proof by testing. Never resume unknown calls.
pub(super) fn sample(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: Outputs<'_>, seed: u64, fill: u8,
) -> Option<Witness> {
    let f = scope.function();
    let mut w = Witness { params: f.params.iter().map(|p| Bits::from_u64(p.width, seed)).collect(), ..Witness::default() };
    for &(reg, range) in scope.entry_ranges {
        w.registers.insert(reg, Bits::from_u64(range.width(), seed));
    }
    complete_stack(scope, &mut w);
    if let Some(plan) = scope.calls {
        for (reg,width) in plan.registers() { w.registers.entry(reg).or_insert_with(|| Bits::from_u64(width,seed)); }
    }
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let ir_core::ast::Op::ReadReg(reg, width) = inst.op {
            w.registers.entry(reg).or_insert_with(|| Bits::from_u64(width, seed));
        }
    }
    for &(reg, width) in outputs.registers {
        w.registers.entry(reg).or_insert_with(|| Bits::from_u64(width, seed));
    }
    let mut initialized = BTreeMap::new();
    let initial = if scope.calls.is_some() || scope.ordinary_ram() || private_frame(scope).is_some() {
        Initial::SampleRam(fill, &mut initialized)
    } else {
        Initial::Recorded
    };
    let slots = private_slots(scope, &w).ok()?;
    w.values = observe(scope, executable, point, outputs, (&w, slots), initial, |_: &[Bits]| true).ok()?;
    w.memory = initialized;
    Some(w)
}

/// An inductive model suggests only entry inputs. Observe the actual machine at
/// every visit, including later iterations. A limit or failed execution proves nothing.
pub(super) fn from_cut_model(
    scope: &Scope<'_, '_>, point: Point, operands: &[&Operand], mut witness: Witness,
    accept: impl Fn(&[Bits]) -> bool,
) -> Option<Witness> {
    let executable = Executable::new(scope.function()).ok()?;
    complete_stack(scope, &mut witness);
    // Cut models do not encode the frame contract. Keep a usable hint,
    // otherwise complete just SP and validate the replacement before replay.
    let slots = private_slots(scope, &witness).ok().or_else(|| {
        let sp = private_frame(scope)?.stack_pointer()?;
        witness.registers.remove(&sp);
        complete_stack(scope, &mut witness);
        private_slots(scope, &witness).ok()
    })?;
    let mut registers = BTreeMap::new();
    let mut memory = BTreeMap::new();
    let initial = Initial::Complete {
        registers: &mut registers,
        memory: (scope.ordinary_ram() || private_frame(scope).is_some()).then_some(&mut memory),
    };
    let outputs = Outputs { operands, registers: &[] };
    witness.values = observe(scope, &executable, point, outputs, (&witness, slots), initial, accept).ok()?;
    witness.registers.extend(registers);
    witness.memory = memory;
    Some(witness)
}

enum Initial<'a> {
    Recorded,
    Complete {
        registers: &'a mut BTreeMap<RegId, Bits>,
        memory: Option<&'a mut BTreeMap<u64, u8>>,
    },
    // Under an ordinary-RAM contract, sample a consistent initial image.
    SampleRam(u8, &'a mut BTreeMap<u64, u8>),
}

fn check_entry_ranges(scope: &Scope<'_, '_>, witness: &Witness) -> Result<(), String> {
    for &(reg, range) in scope.entry_ranges {
        let value = witness.registers.get(&reg).ok_or_else(|| format!("unrecorded entry premise register {}", reg.0))?;
        if value.width() != range.width() || !range.contains(value.low_u64()) {
            return Err(format!("replay register {} does not satisfy its entry premise", reg.0));
        }
    }
    Ok(())
}

fn observe(
    scope: &Scope<'_, '_>, executable: &Executable<'_>, point: Point, outputs: Outputs<'_>,
    (witness, private_slots): (&Witness, Vec<PrivateSlot<'_>>), initial: Initial<'_>,
    accept: impl Fn(&[Bits]) -> bool,
) -> Result<Vec<Bits>, String> {
    check_entry_ranges(scope, witness)?;
    let site = point.site();
    let avoid = matches!(point, Point::ReturnWithout(_));
    let mut host = Host {
        readonly: scope.readonly(),
        private_slots,
        witness,
        cursor: 0,
        path: Vec::new(),
        machine: scope.calls.map(|plan| plan.machine()),
        calls: scope.calls,
        registers: HashMap::new(),
        ram: HashMap::new(),
        initial,
        site: Site::Inst(BlockId(0), 0),
        accept_sink: false,
        observed_sink: false,
    };
    for (&address, &byte) in &witness.memory {
        if host.immutable_byte(address).is_some_and(|immutable| immutable != byte) {
            return Err(format!("replay RAM byte conflicts with immutable image at {address:#x}"));
        }
    }
    let original = scope.calls.filter(|plan| plan.original() != scope.function()).map(|plan|Executable::new(plan.original())).transpose()?;
    let mut machine = original.as_ref().unwrap_or(executable).start(&witness.params)?;
    let mut stack = scope.calls.map(|p| InvocationStack::new(&p.bodies, crate::receipt::ReplayLimits::default().depth));
    let mut entries = 0;
    let mut remaining = scope.replay_steps.unwrap_or(usize::MAX);
    let mut observed = Vec::new();
    while let Some(current) = machine.site() {
        if remaining == 0 { return Err(format!("replay exceeded step budget before {site:?}")); }
        remaining -= 1;
        let nested = stack.as_ref().is_some_and(InvocationStack::nested);
        let function = stack.as_ref().map_or_else(|| scope.function(), InvocationStack::function);
        let entry = match current {
            Site::Inst(block, 0) => Some(block),
            Site::Inst(..) => None,
            Site::Term(block) => function.blocks[block.0 as usize].insts.is_empty().then_some(block),
        };
        if entry.is_some() {
            entries += 1;
            if entries > scope.limits().max_blocks { return Err(format!("replay exceeded block budget before {site:?}")); }
        }
        host.site = current;
        let reached = !nested && current == site;
        host.accept_sink = !nested && !avoid && matches!((current, site), (Site::Inst(block, i), Site::Term(end))
            if block == end && crate::path::terminal_trap(&scope.function().blocks[block.0 as usize], i));
        host.observed_sink = false;
        let mut expected = None;
        if reached {
            if avoid { return Err(format!("replay reached the observation at {site:?} instead of bypassing it")); }
            for output in outputs.operands {
                if let (Some(_), Site::Term(block), Operand::Value(id)) = (&original,site,output)
                    && let Some(probe) = scope.function().blocks[block.0 as usize].insts[function.blocks[block.0 as usize].insts.len()..]
                        .iter().find(|i|i.results[0].id == *id)
                    && let Op::ReadReg(reg,width) = probe.op {
                    observed.push(host.register(reg,width)?);
                } else { observed.push(value(&machine, output)?.clone()); }
            }
            for &(reg, width) in outputs.registers { observed.push(host.register(reg, width)?); }
            if matches!(point, Point::Before(_)) { return host.finish(observed); }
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
            if accept(&observed) { return host.finish(observed); }
            observed.clear();
        }
        if let Step::Exit(exit) = step {
            if let Some(stack) = &mut stack
                && stack.advance(&mut machine, current, &exit, &mut host).map_err(|why| why.to_string())? {
                continue;
            }
            if avoid && !nested && (matches!(exit, Exit::Return(_)) || matches!((exit.clone(), current), (Exit::IndirectJump(_),Site::Term(b)) if crate::path::machine_return(scope.frame(),b))) {
                return host.finish(observed);
            }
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

struct PrivateSlot<'a> {
    base: u64,
    last: u64,
    slot: &'a Slot,
}

fn private_slots<'a>(scope: &Scope<'a, '_>, witness: &Witness) -> Result<Vec<PrivateSlot<'a>>, String> {
    let Some(frame) = private_frame(scope) else { return Ok(Vec::new()) };
    let (Some(reg), Some(width), Some(align)) =
        (frame.stack_pointer(), frame.stack_pointer_width(), frame.stack_alignment())
    else { return Err("missing private frame entry stack contract".into()) };
    let sp = witness.registers.get(&reg).ok_or("missing replay entry stack pointer")?;
    if sp.width() != width || !sp.low_u64().is_multiple_of(u64::from(align)) {
        return Err("replay entry stack pointer has wrong width or alignment".into());
    }
    let sp = sp.low_u64();
    let max = u64::MAX >> (64 - width.bits());
    let (low, high) = if let Some(word) = frame.stack_word_width() {
        let half = 1 << (word.bits() - 1);
        let upper = max - (half - 1);
        if sp < half { (0, half - 1) }
        else if sp >= upper { (upper, max) }
        else { return Err("replay entry stack pointer is not sign-extended".into()); }
    } else {
        (0, max)
    };
    let slots = |anchor, slots: &'a BTreeMap<_, Slot>| {
        slots.values().filter(|s| s.kind == SlotKind::Local && s.lifetime == SlotLifetime::NonEscaping)
            .map(move |slot| (anchor, slot))
    };
    let realigned = if let Some(anchor) = frame.realigned_anchor() {
        let unaligned = sp.checked_add_signed(anchor.entry_offset).filter(|x| (low..=high).contains(x))
            .ok_or("realigned private stack crosses the entry stack address range")?;
        Some(unaligned & !(anchor.alignment - 1))
    } else { None };
    let mut checked = Vec::new();
    for (anchor, slot) in slots(sp, &frame.slots)
        .chain(realigned.into_iter().flat_map(|base| slots(base, &frame.realigned_slots)))
    {
        let bytes = u64::from(slot.width.bits().div_ceil(8));
        let base = anchor.checked_add_signed(slot.offset).filter(|&x| x >= low)
            .ok_or("private slot crosses the entry stack address range")?;
        let last = base.checked_add(bytes - 1).filter(|&x| x <= high)
            .ok_or("private slot crosses the entry stack address range")?;
        let ranges = scope.readonly().ranges();
        if let Some(i) = ranges.partition_point(|&(start, _)| start <= last).checked_sub(1) {
            let (start, data) = ranges[i];
            if start + (data.len() as u64 - 1) >= base {
                return Err(format!("private stack at {base:#x} overlaps the immutable image"));
            }
        }
        checked.push(PrivateSlot { base, last, slot });
    }
    Ok(checked)
}

struct Host<'a, 'i> {
    readonly: &'a ReadOnlyImage<'i>,
    private_slots: Vec<PrivateSlot<'a>>,
    witness: &'a Witness,
    cursor: usize,
    path: Vec<crate::receipt::CallOccurrence>,
    machine: Option<crate::receipt::MachineKind>,
    calls: Option<&'a crate::receipt::PathPlan>,
    // Record only writes; fall back to explicitly recorded entry state.
    registers: HashMap<RegId, Bits>,
    ram: HashMap<u64, u8>,
    initial: Initial<'a>,
    site: Site,
    accept_sink: bool,
    observed_sink: bool,
}

impl Host<'_, '_> {
    fn finish(&self, values: Vec<Bits>) -> Result<Vec<Bits>,String> {
        if self.cursor != self.witness.inputs.len() { return Err("surplus modeled input replies".into()); }
        Ok(values)
    }
    fn register(&mut self, id: RegId, width: Width) -> Result<Bits, String> {
        let value = if let Some(value) = self.registers.get(&id).or_else(|| self.witness.registers.get(&id)) {
            value
        } else if let Initial::Complete { registers, .. } = &mut self.initial {
            registers.entry(id).or_insert_with(|| Bits::from_u64(width, 0))
        } else {
            return Err(format!("unrecorded replay register {}", id.0));
        };
        if value.width() != width {
            return Err(format!("wrong width for replay register {}", id.0));
        }
        Ok(value.clone())
    }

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

    fn check_private_ram(&self, address: u64, len: usize, write: bool) -> Result<(), String> {
        let end = address + (len - 1) as u64;
        for &PrivateSlot { base, last, slot } in &self.private_slots {
            let sites = if write { &slot.writes } else { &slot.reads };
            if self.path.is_empty() && sites.contains(&self.site) {
                if address != base || end != last {
                    return Err("replay access does not match the private stack slot".into());
                }
            } else if address <= last && end >= base {
                return Err("unrelated access overlaps a private stack slot".into());
            }
        }
        Ok(())
    }

    fn load(&mut self, address: u64, access: Access) -> Result<Bits, String> {
        let len = Self::access_len(address, access)?;
        self.check_private_ram(address, len, false)?;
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
            *byte = if let Some(value) = self.immutable_byte(addr)
                .or_else(|| self.ram.get(&addr).or_else(|| self.witness.memory.get(&addr)).copied())
            {
                value
            } else if let Initial::SampleRam(fill, initialized) = &mut self.initial {
                *initialized.entry(addr).or_insert(*fill)
            } else if let Initial::Complete { memory: Some(memory), .. } = &mut self.initial {
                *memory.entry(addr).or_insert(0)
            } else {
                return Err(format!("unrecorded replay RAM byte at {addr:#x}"));
            };
        }
        Ok(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, bytes),
            Endian::Big => Bits::from_be_bytes(access.width, bytes),
        })
    }

    fn store(&mut self, address: u64, access: Access, value: &Bits) -> Result<(), String> {
        let len = Self::access_len(address, access)?;
        self.check_private_ram(address, len, true)?;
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

impl crate::receipt::BoundaryHost for Host<'_, '_> {
    fn register_value(&mut self, reg: RegId, width: Width) -> Result<u64, Refusal> {
        Ok(self.register(reg, width)?.low_u64())
    }
    fn internal_link(&self) -> bool {
        self.calls.is_some()
    }
    fn check_pointer(&self, a: u64) -> Result<(), Refusal> {
        use crate::receipt::MachineKind::*;
        match self.machine {
            Some(X86SysVElf64 | X86Win64Pe32Plus) if ((a << 16) as i64 >> 16) as u64 != a => Err(Refusal::AbiMismatch),
            Some(MipsO32N64) if a as u32 as i32 as u64 != a => Err(Refusal::AbiMismatch),
            _ => Ok(()),
        }
    }
    fn stack_range(&self, sp: u64, len: u64) -> Result<(), Refusal> {
        self.check_pointer(sp.checked_add(len-1).ok_or(Refusal::AbiMismatch)?)?;
        if (0..len).any(|i| self.immutable_byte(sp+i).is_some()) { return Err(Refusal::MappingMismatch); }
        Ok(())
    }
    fn slot(&mut self, sp: u64) -> Result<u64, Refusal> {
        Ok(self.load(sp, Access { width: Width::B64, endian: Endian::Little, align: 1 })?.low_u64())
    }
    fn path(&mut self) -> &mut Vec<crate::receipt::CallOccurrence> { &mut self.path }
}

impl MachineEnv for Host<'_, '_> {
    fn havoc(&mut self, _width: Width) -> Result<Bits, String> {
        Err("cannot replay an abstract output".into())
    }

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Ok(match event {
            Event::ReadReg(id, width) => Some(self.register(id, width)?),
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
                let reply = self.witness.inputs.get(self.cursor).ok_or_else(|| format!("unrecorded replay input {source} ({width})"))?;
                if reply.site != (block,index) || reply.source != source || reply.value.width() != width || reply.invocation.0.as_ref() != self.path {
                    return Err(format!("modeled reply does not match input {source} ({width}) at ordinal {}", self.cursor));
                }
                self.cursor += 1;
                Some(reply.value.clone())
            }
            Event::Trap(_) | Event::DeviceWrite(..) if self.accept_sink => {
                self.observed_sink = true;
                None
            }
            Event::Trap(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) | Event::Barrier(_) => {
                return Err(format!("unmodeled architectural event {event:?}"));
            }
        })
    }
}
