use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap},
    rc::Rc,
};

use ir_core::ast::{Access, Binary, Bits, Edge, Endian, Function, Op, Operand, RegId, Term, ValueId};

use crate::{Aig, Lit, Model, Word, blast, blast::{not_equal, ordered}};

use super::{
    BinaryExit, Bus, Case, Contract, Counterexample, ExactLimits, MemoryWord, Output, RegionKind,
    Source, Verdict, native::replay, proof::{Certified, query},
};

// A node limit alone doesn't bound scans or constant-folded, wide bitvector operations.
const MAX_SYMBOLIC_WORK: usize = 32_000_000;
type Value = Rc<[Lit]>;
type Byte = [Lit; 8];
type Memory = Vec<Rc<[Byte]>>;
type Registers = BTreeMap<RegId, Value>;

/// Check whether every contract input completes on both sides with equal observations.
/// `max_blocks` counts block entries along a path; `max_states` bounds exploration per side.
/// Unexplored exits are not successful exits, even when both sides hit the same limit.
pub fn exact(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
) -> Result<Verdict, String> {
    if contract.regions.iter().try_fold(0_usize, |sum, r| sum.checked_add(r.bytes.len()))
        .is_none_or(|bytes| bytes > limits.max_bytes)
    {
        return Err("exact mapped byte budget exhausted".into());
    }
    contract.validate(binary, spec)?;
    let mut engine = Engine { aig: Aig::bounded(limits.max_gates), contract, work: MAX_SYMBOLIC_WORK };
    let (entry, domain) = engine.entry()?;
    let binary_summary = engine.run(binary, &entry, Side::Binary, limits)?;
    let spec_summary = engine.run(spec, &entry, Side::Spec, limits)?;
    // The complement of successful coverage includes all bad and incomplete paths.
    let both_succeeded = engine.aig.and(binary_summary.success, spec_summary.success);
    let different = binary_summary.different(&mut engine.aig, &spec_summary);
    let miter = engine.aig.or(!both_succeeded, different);
    engine.check_gates()?;
    match query(&engine.aig, &[domain, miter], limits.max_conflicts)? {
        Certified::Unsat(proof) => Ok(Verdict::ProvedEquivalent { proof }),
        Certified::Sat(model) => {
            // A witness for a resource cutoff is not necessarily a behavior difference.
            if model.get(binary_summary.clipped) || model.get(spec_summary.clipped) {
                return Err("exact verification incomplete: block or path-state budget exhausted".into());
            }
            let inputs = entry.decode(&model);
            let budget = u64::try_from(limits.max_blocks).unwrap_or(u64::MAX);
            let (binary_outputs, spec_outputs) = replay(binary, spec, contract, &inputs, budget)
                .map_err(|error| format!("exact SAT input does not complete the contract: {error}"))?;
            if !model.get(both_succeeded) {
                return Err("exact SAT input reaches an unsupported symbolic path".into());
            }
            if binary_outputs == spec_outputs {
                return Err("exact SAT input did not reproduce a contract difference in concrete replay".into());
            }
            Ok(Verdict::Counterexample(Box::new(Counterexample {
                inputs, binary_outputs, spec_outputs, case: None,
            })))
        }
    }
}

struct Entry {
    registers: Registers,
    memory: Memory,
}

impl Entry {
    fn decode(&self, model: &Model) -> Case {
        Case {
            registers: self.registers.iter().map(|(&id, word)| (id, model.bits(word))).collect(),
            memory: self.memory.iter().map(|region| {
                region.iter().map(|byte| model.bits(byte).low_u64() as u8).collect()
            }).collect(),
        }
    }
}

#[derive(Clone)]
struct State {
    path: Lit,
    values: HashMap<ValueId, Value>,
    registers: Registers,
    memory: Memory,
    stores: Vec<Event>,
}

impl State {
    fn operand(&self, op: &Operand) -> Value {
        match op {
            Operand::Imm(bits) => Aig::constant(bits).into(),
            Operand::Value(id) => self.values[id].clone(),
        }
    }
}

struct Cursor {
    state: State,
    block: usize,
    depth: usize,
    next_inst: usize,
}

struct Paths {
    pending: Vec<Cursor>,
    clipped: Lit,
    max_blocks: usize,
    remaining: usize,
}

impl Paths {
    fn push(&mut self, aig: &mut Aig, cursor: Cursor) {
        if cursor.state.path == Lit::FALSE {
            return;
        }
        if cursor.depth > self.max_blocks || self.remaining == 0 {
            self.clipped = aig.or(self.clipped, cursor.state.path);
        } else {
            self.remaining -= 1;
            self.pending.push(cursor);
        }
    }

    fn edge(&mut self, aig: &mut Aig, f: &Function, depth: usize, mut state: State, edge: &Edge) {
        if state.path == Lit::FALSE {
            return;
        }
        let block = edge.block.0 as usize;
        // Evaluate all incoming values before replacing any parameter (including loop phis).
        let args: Vec<_> = edge.args.iter().map(|arg| state.operand(arg)).collect();
        state.values.extend(f.blocks[block].params.iter().map(|p| p.id).zip(args));
        self.push(aig, Cursor { state, depth: depth.saturating_add(1), block, next_inst: 0 });
    }
}

#[derive(Clone)]
struct Event {
    access: Access,
    address: Value,
    value: Value,
}

struct Transfer<'a> {
    access: Access,
    valid: Lit,
    observed: Lit,
    write: Option<&'a [Lit]>,
    read: Word,
}

impl<'a> Transfer<'a> {
    fn new(access: Access, write: Option<&'a [Lit]>) -> Self {
        let read = if write.is_none() { vec![Lit::FALSE; usize::from(access.width.bits())] } else { Vec::new() };
        Self { access, valid: Lit::FALSE, observed: Lit::FALSE, write, read }
    }

    fn permits(&self, kind: RegionKind) -> bool {
        match kind {
            RegionKind::Ram | RegionKind::ObservedRam => true,
            RegionKind::ReadOnly => self.write.is_none(),
            RegionKind::MmioWrite => self.write.is_some(),
        }
    }

    fn copy_work(&self, bytes: &Rc<[Byte]>, kind: RegionKind) -> usize {
        if self.write.is_some() && kind != RegionKind::MmioWrite && Rc::strong_count(bytes) > 1 {
            bytes.len().saturating_mul(8)
        } else {
            0
        }
    }

    fn at(&mut self, aig: &mut Aig, bytes: &mut Rc<[Byte]>, kind: RegionKind, offset: usize, hit: Lit) {
        self.valid = aig.or(self.valid, hit);
        let len = usize::from(self.access.width.bits() / 8);
        if let Some(value) = self.write {
            if matches!(kind, RegionKind::ObservedRam | RegionKind::MmioWrite) {
                self.observed = aig.or(self.observed, hit);
            }
            if kind == RegionKind::MmioWrite {
                return;
            }
            for (i, byte) in Rc::make_mut(bytes)[offset..offset + len].iter_mut().enumerate() {
                let shift = byte_shift(self.access.endian, len, i);
                for (old, &new) in byte.iter_mut().zip(&value[shift..shift + 8]) {
                    *old = aig.mux(hit, new, *old);
                }
            }
        } else {
            for (i, byte) in bytes[offset..offset + len].iter().enumerate() {
                let shift = byte_shift(self.access.endian, len, i);
                for (out, &new) in self.read[shift..shift + 8].iter_mut().zip(byte) {
                    *out = aig.mux(hit, new, *out);
                }
            }
        }
    }
}

fn byte_shift(endian: Endian, len: usize, i: usize) -> usize {
    8 * match endian { Endian::Little => i, Endian::Big => len - i - 1 }
}

fn raw_word(contract: &Contract, memory: &Memory, word: MemoryWord) -> Value {
    let len = usize::from(word.width.bits() / 8);
    let (region, offset) = contract.locate(word.address, len).expect("validated raw location");
    let bytes = &memory[region][offset..offset + len];
    match word.endian {
        Endian::Little => bytes.iter().flatten().copied().collect(),
        Endian::Big => bytes.iter().rev().flatten().copied().collect(),
    }
}

struct Engine<'a> {
    aig: Aig,
    contract: &'a Contract,
    work: usize,
}

impl Engine<'_> {
    fn spend(&mut self, amount: usize) -> Result<(), String> {
        self.work = self.work.checked_sub(amount).ok_or("exact symbolic work budget exhausted")?;
        Ok(())
    }

    fn check_gates(&self) -> Result<(), String> {
        if self.aig.exhausted() { Err("exact AIG gate budget exhausted".into()) } else { Ok(()) }
    }

    fn entry(&mut self) -> Result<(Entry, Lit), String> {
        let mut registers = Registers::new();
        let mut domain = Lit::TRUE;
        for (&reg, init) in &self.contract.registers {
            self.spend(usize::from(init.width().bits()))?;
            use super::WordInit::{Fixed, Range};
            let value: Word = match init {
                Fixed(bits) => Aig::constant(bits),
                &Range { width, lo, hi } => {
                    let varying = u64::BITS - (lo ^ hi).leading_zeros();
                    let word: Word = (0..u32::from(width.bits())).map(|i| {
                        if i < varying { self.aig.input() } else { Lit::constant(lo >> i & 1 != 0) }
                    }).collect();
                    let lo = Aig::constant(&Bits::from_u64(width, lo));
                    let hi = Aig::constant(&Bits::from_u64(width, hi));
                    let lower = ordered(&mut self.aig, &lo, &word, false, true);
                    let upper = ordered(&mut self.aig, &word, &hi, false, true);
                    let range = self.aig.and(lower, upper);
                    domain = self.aig.and(domain, range);
                    word
                }
            };
            registers.insert(reg, value.into());
            self.check_gates()?;
        }
        for region in &self.contract.regions {
            self.spend(region.bytes.len().saturating_mul(8))?;
        }
        let memory = self.contract.regions.iter().map(|region| {
            region.bytes.iter().map(|byte| std::array::from_fn(|i| {
                if byte.free >> i & 1 != 0 { self.aig.input() } else { Lit::constant(byte.value >> i & 1 != 0) }
            })).collect()
        }).collect();
        self.check_gates()?;
        Ok((Entry { registers, memory }, domain))
    }

    fn run(
        &mut self,
        function: &Function,
        entry: &Entry,
        side: Side,
        limits: ExactLimits,
    ) -> Result<Summary, String> {
        let c = self.contract;
        let (args, bus, exit) = match side {
            Side::Binary => (&c.binary_args, c.binary_bus, c.binary_exit),
            Side::Spec => (&c.spec_args, c.spec_bus, BinaryExit::Return),
        };
        let values = function.params.iter().zip(args).map(|(param, source)| {
            let value = match source {
                Source::Constant(bits) => Aig::constant(bits).into(),
                Source::Register(id) => entry.registers[id].clone(),
                Source::Memory(word) => raw_word(self.contract, &entry.memory, *word),
            };
            (param.id, value)
        }).collect();
        let state = State {
            path: Lit::TRUE, values, registers: entry.registers.clone(),
            memory: entry.memory.clone(), stores: Vec::new(),
        };
        let mut paths = Paths {
            pending: Vec::new(), clipped: Lit::FALSE, max_blocks: limits.max_blocks, remaining: limits.max_states,
        };
        paths.push(&mut self.aig, Cursor { state, block: 0, depth: 1, next_inst: 0 });
        let mut result = Summary::new();
        'path: while let Some(Cursor { mut state, block, depth, next_inst }) = paths.pending.pop() {
            let body = &function.blocks[block];
            for (index, inst) in body.insts.iter().enumerate().skip(next_inst) {
                self.spend(1)?;
                match &inst.op {
                    Op::ReadReg(id, _) => {
                        let Some(value) = state.registers.get(id) else { continue 'path };
                        state.values.insert(inst.results[0].id, value.clone());
                    }
                    Op::WriteReg(id, _) => {
                        state.registers.insert(*id, state.operand(&inst.args[0]));
                    }
                    Op::ReadMem(access) => {
                        let address = state.operand(&inst.args[0]);
                        let transfer = self.transfer(&mut state.memory, bus, *access, &address, None)?;
                        state.path = self.aig.and(state.path, transfer.valid);
                        state.values.insert(inst.results[0].id, transfer.read.into());
                    }
                    Op::WriteMem(access) => {
                        let address = state.operand(&inst.args[0]);
                        let value = state.operand(&inst.args[1]);
                        let transfer = self.transfer(&mut state.memory, bus, *access, &address, Some(&value))?;
                        state.path = self.aig.and(state.path, transfer.valid);
                        let taken = self.aig.and(state.path, transfer.observed);
                        if taken != Lit::FALSE {
                            let skipped = self.aig.and(state.path, !transfer.observed);
                            if skipped != Lit::FALSE {
                                // Events advance ordinals only on paths where this store is observable.
                                let mut other = self.fork(&state)?;
                                other.path = skipped;
                                paths.push(&mut self.aig, Cursor { state: other, block, depth, next_inst: index + 1 });
                            }
                            state.path = taken;
                            state.stores.push(Event { access: *access, address, value });
                        }
                    }
                    Op::Fp(_) | Op::ReadInput(..) | Op::Trap(_) | Op::Barrier(_)
                    | Op::DeviceRead(..) | Op::DeviceWrite(..) => continue 'path,
                    pure @ (Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                    | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect) => {
                        let operands: [Cow<'_, [Lit]>; 3] = std::array::from_fn(|i| {
                            match inst.args.get(i) {
                                Some(Operand::Value(id)) => Cow::Borrowed(state.values[id].as_ref()),
                                Some(Operand::Imm(value)) => Cow::Owned(Aig::constant(value)),
                                None => Cow::Borrowed(&[][..]),
                            }
                        });
                        let args = operands.each_ref().map(AsRef::as_ref);
                        let args = &args[..inst.args.len()];
                        let bits = args.iter().map(|a| a.len()).sum::<usize>()
                            + inst.results.iter().map(|r| usize::from(r.width.bits())).sum::<usize>();
                        let factor = operation_factor(pure, args);
                        self.spend(bits.saturating_mul(factor))?;
                        let values = blast(&mut self.aig, pure, args)?;
                        state.values.extend(inst.results.iter().map(|r| r.id).zip(values.into_iter().map(Value::from)));
                    }
                }
                self.check_gates()?;
                if state.path == Lit::FALSE {
                    continue 'path;
                }
            }
            match (&body.term, exit) {
                (Term::Jump(edge), _) => paths.edge(&mut self.aig, function, depth, state, edge),
                (Term::BranchIf { cond, yes, no }, _) => {
                    let cond = state.operand(cond)[0];
                    let taken = self.aig.and(state.path, cond);
                    let skipped = self.aig.and(state.path, !cond);
                    if taken == Lit::FALSE {
                        state.path = skipped;
                        paths.edge(&mut self.aig, function, depth, state, no);
                    } else {
                        if skipped != Lit::FALSE {
                            let mut other = self.fork(&state)?;
                            other.path = skipped;
                            paths.edge(&mut self.aig, function, depth, other, no);
                        }
                        state.path = taken;
                        paths.edge(&mut self.aig, function, depth, state, yes);
                    }
                }
                (Term::Return(returns), BinaryExit::Return) => {
                    self.finish(&mut result, state, returns, entry, side)?;
                }
                (Term::IndirectJump { context, target }, BinaryExit::Indirect(expected)) => {
                    let context = state.operand(context);
                    let target = state.operand(target);
                    let context_ok = equal_u64(&mut self.aig, &context, u64::from(expected.context.0), 0);
                    let target_ok = equal_u64(&mut self.aig, &target, expected.pc, 0);
                    let exit_ok = self.aig.and(context_ok, target_ok);
                    state.path = self.aig.and(state.path, exit_ok);
                    self.finish(&mut result, state, &[], entry, side)?;
                }
                (Term::Return(_), BinaryExit::Indirect(_)) | (Term::IndirectJump { .. }, BinaryExit::Return)
                | (Term::TrapExit(_) | Term::Call { .. }, _) => {}
            }
            self.check_gates()?;
        }
        result.clipped = paths.clipped;
        Ok(result)
    }

    fn fork(&mut self, state: &State) -> Result<State, String> {
        self.spend(state.values.len() + state.registers.len() + state.memory.len() + state.stores.len())?;
        Ok(state.clone())
    }

    fn transfer<'a>(
        &mut self,
        memory: &mut Memory,
        bus: Bus,
        access: Access,
        address: &[Lit],
        write: Option<&'a [Lit]>,
    ) -> Result<Transfer<'a>, String> {
        let mut transfer = Transfer::new(access, write);
        let len = usize::from(access.width.bits() / 8);
        self.spend(self.contract.regions.len() + len * 8)?;
        let (known, constant) = known_bits(address);
        if known == u64::MAX {
            if let Ok(physical) = bus.physical(constant, access)
                && let Some((region, offset)) = self.contract.locate(physical, len)
                && transfer.permits(self.contract.regions[region].kind)
            {
                self.spend(transfer.copy_work(&memory[region], self.contract.regions[region].kind))?;
                transfer.at(&mut self.aig, &mut memory[region], self.contract.regions[region].kind, offset, Lit::TRUE);
            }
            return Ok(transfer);
        }
        if bus.physical(0, access).is_err() {
            return Ok(transfer);
        }
        let align = usize::from(access.align);
        let stride = match bus { Bus::Flat => align, Bus::Gba => len };
        let ignore = match bus { Bus::Flat => 0, Bus::Gba => (len - 1) as u64 };
        let known = known | ignore;
        let constant = constant & !ignore;
        for (region, bytes) in self.contract.regions.iter().zip(memory) {
            if !transfer.permits(region.kind) {
                continue;
            }
            let Some(last) = region.bytes.len().checked_sub(len) else { continue };
            let offset = (region.base.wrapping_neg() & (stride - 1) as u64) as usize;
            for offset in (offset..=last).step_by(stride) {
                self.spend(1)?;
                let physical = region.base + offset as u64;
                if physical & known != constant {
                    continue;
                }
                self.spend(address.len() + len * 8)?;
                let hit = equal_u64(&mut self.aig, address, physical, ignore);
                if hit != Lit::FALSE {
                    self.spend(transfer.copy_work(bytes, region.kind))?;
                    transfer.at(&mut self.aig, bytes, region.kind, offset, hit);
                }
                self.check_gates()?;
            }
        }
        // Flat candidates are already aligned. GBA must also check the original CPU address.
        if bus == Bus::Gba {
            for &bit in address.iter().take(align.trailing_zeros() as usize) {
                transfer.valid = self.aig.and(transfer.valid, !bit);
            }
        }
        Ok(transfer)
    }

    fn finish(
        &mut self, summary: &mut Summary, state: State, returns: &[Operand], entry: &Entry, side: Side,
    ) -> Result<(), String> {
        if state.path == Lit::FALSE {
            return Ok(());
        }
        let outputs = self.contract.outputs.iter().map(|(left, right)| {
            match match side { Side::Binary => left, Side::Spec => right } {
                Output::Return(index) => returns.get(*index).map(|operand| state.operand(operand)),
                Output::Register(id) => state.registers.get(id).cloned(),
                Output::Memory(word) => Some(raw_word(self.contract, &state.memory, *word)),
            }
        });
        let registers = match side { Side::Binary => &state.registers, Side::Spec => &entry.registers };
        let preserved = self.contract.preserved.iter().map(|id| registers.get(id).cloned());
        let Some(values) = outputs.chain(preserved).collect::<Option<Vec<_>>>() else { return Ok(()) };
        let bits = values.iter().map(|v| v.len()).sum::<usize>()
            + state.stores.iter().map(|s| s.address.len() + s.value.len() + 33).sum::<usize>();
        self.spend(bits)?;
        summary.finish(&mut self.aig, state.path, values, state.stores);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Side {
    Binary,
    Spec,
}

fn operation_factor(op: &Op, args: &[&[Lit]]) -> usize {
    match op {
        Op::Binary(Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem) => args[0].len(),
        Op::LaneMap { lane, op: Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem } => usize::from(lane.bits()),
        Op::ByteSelect => 256.min(args[0].len() / 8),
        Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
        | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::Fp(_)
        | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
        | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => 1,
    }
}

fn known_bits(word: &[Lit]) -> (u64, u64) {
    let mut known = u64::MAX;
    let mut value = 0;
    for (i, bit) in word.iter().enumerate() {
        match bit.as_const() {
            Some(true) => value |= 1 << i,
            Some(false) => {}
            None => known &= !(1 << i),
        }
    }
    (known, value)
}

fn equal_u64(aig: &mut Aig, word: &[Lit], value: u64, ignore: u64) -> Lit {
    if word.len() < 64 && value >> word.len() != 0 {
        return Lit::FALSE;
    }
    word.iter().enumerate().fold(Lit::TRUE, |eq, (i, &bit)| {
        if ignore >> i & 1 != 0 { eq } else {
            aig.and(eq, if value >> i & 1 == 0 { !bit } else { bit })
        }
    })
}

struct Slot {
    present: Lit,
    address: Value,
    access: [Lit; 33],
    value: Value,
}

struct Summary {
    success: Lit,
    clipped: Lit,
    values: Vec<Value>,
    stores: Vec<Slot>,
}

impl Summary {
    fn new() -> Self {
        Self { success: Lit::FALSE, clipped: Lit::FALSE, values: Vec::new(), stores: Vec::new() }
    }

    fn finish(&mut self, aig: &mut Aig, path: Lit, values: Vec<Value>, stores: Vec<Event>) {
        if self.success == Lit::FALSE {
            self.values = values;
        } else {
            for (out, value) in self.values.iter_mut().zip(values) {
                merge(aig, path, out, value);
            }
        }
        self.success = aig.or(self.success, path);
        for (i, event) in stores.into_iter().enumerate() {
            let tag = u64::from(event.access.width.bits()) | (u64::from(event.access.align) << 16)
                | (u64::from(event.access.endian == Endian::Big) << 32);
            let access = std::array::from_fn(|i| Lit::constant(tag >> i & 1 != 0));
            if let Some(slot) = self.stores.get_mut(i) {
                slot.present = aig.or(slot.present, path);
                merge(aig, path, &mut slot.address, event.address);
                for (out, next) in slot.access.iter_mut().zip(access) {
                    *out = aig.mux(path, next, *out);
                }
                merge(aig, path, &mut slot.value, event.value);
            } else {
                self.stores.push(Slot { present: path, address: event.address, access, value: event.value });
            }
        }
    }

    fn different(&self, aig: &mut Aig, other: &Self) -> Lit {
        let mut different = Lit::FALSE;
        for (a, b) in self.values.iter().zip(&other.values) {
            let unequal = not_equal(aig, a, b);
            different = aig.or(different, unequal);
        }
        for (a, b) in self.stores.iter().zip(&other.stores) {
            let presence = aig.xor(a.present, b.present);
            let address = unequal_unsigned(aig, &a.address, &b.address);
            let access = not_equal(aig, &a.access, &b.access);
            let value = unequal_unsigned(aig, &a.value, &b.value);
            let changed = aig.or(address, access);
            let changed = aig.or(changed, value);
            let changed = aig.and(a.present, changed);
            let unequal = aig.or(presence, changed);
            different = aig.or(different, unequal);
        }
        let (long, short) = if self.stores.len() >= other.stores.len() { (&self.stores, &other.stores) } else { (&other.stores, &self.stores) };
        if let Some(extra) = long.get(short.len()) {
            different = aig.or(different, extra.present);
        }
        different
    }
}

fn merge(aig: &mut Aig, path: Lit, out: &mut Value, value: Value) {
    if *out != value {
        *out = (0..out.len().max(value.len())).map(|i| {
            aig.mux(path, value.get(i).copied().unwrap_or(Lit::FALSE), out.get(i).copied().unwrap_or(Lit::FALSE))
        }).collect();
    }
}

fn unequal_unsigned(aig: &mut Aig, a: &[Lit], b: &[Lit]) -> Lit {
    let (short, long) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    long[short.len()..].iter().fold(not_equal(aig, short, long), |neq, &bit| aig.or(neq, bit))
}
