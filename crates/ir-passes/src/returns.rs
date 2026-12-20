//! A static proof that an L1 `indirect_jump` matches the ABI return transfer
//! of the entry return address. ARM/Thumb interworking and fixed link
//! registers, x86-64 stack returns and MIPS O32 (sign-extended 32-bit stack
//! arithmetic, `sw $ra` word spills) share one forward must-analysis.
//!
//! This assumes an ABI-private frame: stores through pointers the function did
//! not derive from SP (or reload from where it stored one) do not alias its
//! frame, and callees do not write the caller's return-address slot.
use std::collections::{BTreeSet, HashMap, VecDeque};

use arch_common::{Abi, PointerDisplacement, ReturnAddress};
use ir_core::ast::{Access, Binary, Bits, ContextId, Endian, Function, Inst, Op, Operand, RegId, Term, ValueId, Width};
use ir_core::memory::{MemoryContract, RegisterEffect};

/// Recognize the ARMv4T interworking transfer as a pair: `mode = link[0]`
/// and `target = link & (mode ? ~1 : ~3)`. A dependency on LR alone proves neither.
pub fn interwork_token<'a>(
    context: &Operand, target: &Operand, def: impl Fn(&Operand) -> Option<&'a Inst>,
) -> Option<&'a Operand> {
    let mode_ext = def(context)?;
    if mode_ext.op != Op::ZExt(Width::B32) { return None; }
    let [mode] = mode_ext.args.as_slice() else { return None };
    let bit = def(mode)?;
    if !matches!(bit.op, Op::Extract { lo: 0, width: Width::B1 } | Op::Trunc(Width::B1)) { return None; }
    let [raw] = bit.args.as_slice() else { return None };
    let and = def(target)?;
    let [a, b] = and.args.as_slice() else { return None };
    if and.op != Op::Binary(Binary::And) { return None; }
    let mask = def(if a == raw { b } else if b == raw { a } else { return None })?;
    let [cond, thumb, arm] = mask.args.as_slice() else { return None };
    let matches_mask = |operand: &Operand, value: u32| {
        let bits = match operand {
            Operand::Imm(bits) => Some(bits),
            Operand::Value(_) => def(operand).and_then(|i| if let Op::Const(k) = &i.op { Some(k) } else { None }),
        };
        bits.is_some_and(|k| k.width() == Width::B32 && k.low_u64() == u64::from(value))
    };
    (mask.op == Op::Select && cond == mode && matches_mask(thumb, !1) && matches_mask(arm, !3)).then_some(raw)
}

/// First indirect exit not proved equal to the ABI-normalized entry return
/// address and context. Jump tables, tail calls and unlinked fallthroughs
/// leave the intraprocedural CFG partial.
pub fn residual_register_branch(f: &Function, abi: &Abi<'_>, context: ContextId) -> Option<usize> {
    // O32: 32-bit stack arithmetic on sign-extended 64-bit registers.
    let words32 = abi.pointer_width == Width::B64
        && abi.pointer_displacement == PointerDisplacement::SignExtended(Width::B32);
    let slots = ReturnSlots::new(f, abi, words32);
    let def = |operand: &Operand| {
        let Operand::Value(id) = operand else { return None };
        let &(block, index) = slots.defs.get(id)?;
        Some(&f.blocks[block].insts[index])
    };
    let entry_token = |target: &Operand| {
        let mut work = vec![target];
        let mut seen = BTreeSet::new();
        let mut rooted = false;
        while let Some(operand) = work.pop() {
            let Operand::Value(id) = operand else { return false };
            if !seen.insert(*id) {
                continue;
            }
            if let Some(args) = slots.incoming.get(id) {
                work.extend(args.iter().copied());
                continue;
            }
            let Some(&(block, index)) = slots.defs.get(id) else { return false };
            let inst = &f.blocks[block].insts[index];
            match inst.op {
                Op::ReadReg(reg, width) if width == slots.word && Some(reg) == slots.link && slots.entry_read(*id, reg) => (),
                Op::ReadMem(access) if access.width == slots.word && slots.holds_return(block, index, access) => (),
                Op::SExt(Width::B64) if slots.sign_extended_reload(&inst.args) => (),
                Op::Const(_) | Op::ReadReg(..) | Op::ReadMem(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::WriteReg(..)
                | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_)
                | Op::DeviceRead(..) | Op::DeviceWrite(..) => return false,
            }
            rooted = true;
        }
        rooted
    };
    f.blocks.iter().position(|block| match &block.term {
        Term::IndirectJump { target, context: mode } => {
            let fixed = |expected: ContextId| context == expected && matches!(mode, Operand::Imm(k)
                if k.width() == Width::B32 && k.low_u64() == u64::from(expected.0));
            !match abi.return_address {
                ReturnAddress::None => false,
                ReturnAddress::Stack { context, .. } => fixed(context) && entry_token(target),
                ReturnAddress::Link { contexts, .. } => contexts.contains(&context) && fixed(context) && entry_token(target),
                ReturnAddress::Interwork { .. } => abi.pointer_width == Width::B32
                    && interwork_token(mode, target, def).is_some_and(entry_token),
            }
        }
        Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => false,
    })
}

/// An entry-SP-relative slot holding the entry return address: byte offset
/// (modulo the pointer width), byte size, and whether it is big-endian.
type Slot = (u64, u32, bool);

/// The offset of an SSA value from the entry SP: not yet constrained, one
/// constant on every path, or anything else.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SpOffset {
    Unknown,
    At(u64),
    Varying,
}

impl SpOffset {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, x) | (x, Self::Unknown) => x,
            (Self::At(a), Self::At(b)) if a == b => self,
            (Self::At(_) | Self::Varying, _) => Self::Varying,
        }
    }
}

/// A forward must-analysis of the entry-SP slots that hold the entry return
/// address: the entry SP slot of a stack-return ABI, or a slot stored from the
/// entry link register, whole or truncated to the store width (O32 `sw $ra`).
/// Under the ABI-private frame contract only addresses this function derives
/// from SP reach its frame, including SP-derived values it stored to memory and
/// may load back. A store at entry SP plus a constant forgets the slots it may
/// overlap, any other possibly SP-derived store forgets every slot, and a store
/// through any other pointer is assumed not to alias the frame (callees given
/// an SP-derived register never write the caller's return-address slot). A slot
/// survives a join only if it holds on every incoming path.
struct ReturnSlots<'f> {
    f: &'f Function,
    link: Option<RegId>,
    stack: RegId,
    word: Width,
    /// O32: 32-bit stack arithmetic on sign-extended 64-bit registers.
    words32: bool,
    defs: HashMap<ValueId, (usize, usize)>,
    incoming: HashMap<ValueId, Vec<&'f Operand>>,
    /// Registers written on some path from the entry to each block.
    written_before: Vec<BTreeSet<RegId>>,
    /// Values at one constant offset from the entry SP on every path.
    offsets: HashMap<ValueId, u64>,
    /// Entry-SP slots that may hold an SP-derived value this function stored.
    spilled: BTreeSet<Slot>,
    /// An SP-derived value may have been stored outside the known frame slots.
    escaped: bool,
    /// Slots at each block entry; `None` if the block is unreachable.
    entry: Vec<Option<BTreeSet<Slot>>>,
}

impl<'f> ReturnSlots<'f> {
    fn new(f: &'f Function, abi: &Abi<'_>, words32: bool) -> Self {
        let (link, initial) = match abi.return_address {
            ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => (Some(reg), BTreeSet::new()),
            ReturnAddress::Stack { endian, .. } => {
                (None, BTreeSet::from([(0, u32::from(abi.pointer_width.bits() / 8), endian == Endian::Big)]))
            }
            ReturnAddress::None => (None, BTreeSet::new()),
        };
        let mut defs = HashMap::new();
        let mut incoming: HashMap<_, Vec<_>> = HashMap::new();
        for (b, block) in f.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                defs.extend(inst.results.iter().map(|binding| (binding.id, (b, i))));
            }
            for edge in block.term.edges() {
                let params = &f.blocks[edge.block.0 as usize].params;
                for (param, arg) in params.iter().zip(&edge.args) {
                    incoming.entry(param.id).or_default().push(arg);
                }
            }
        }
        let mut written_before = vec![BTreeSet::new(); f.blocks.len()];
        let mut visited = vec![false; f.blocks.len()];
        let mut work = VecDeque::new();
        if !f.blocks.is_empty() {
            visited[0] = true;
            work.push_back(0);
        }
        while let Some(b) = work.pop_front() {
            let mut out = written_before[b].clone();
            out.extend(f.blocks[b].insts.iter().filter_map(|inst| {
                if let Op::WriteReg(reg, _) = inst.op { Some(reg) } else { None }
            }));
            if matches!(f.blocks[b].term, Term::Call { .. }) || f.blocks[b].insts.iter().any(host_clobber) {
                out.insert(abi.stack_pointer);
                out.extend(link);
            }
            for edge in f.blocks[b].term.edges() {
                let next = edge.block.0 as usize;
                if !visited[next] || !out.is_subset(&written_before[next]) {
                    visited[next] = true;
                    written_before[next].extend(&out);
                    work.push_back(next);
                }
            }
        }
        let mut slots = Self {
            f, link, stack: abi.stack_pointer, word: abi.pointer_width, words32, defs, incoming, written_before,
            offsets: HashMap::new(), spilled: BTreeSet::new(), escaped: false,
            entry: vec![None; f.blocks.len()],
        };
        if f.blocks.is_empty() {
            return slots;
        }
        slots.offsets = slots.sp_offsets();
        slots.find_escapes();
        slots.entry[0] = Some(initial);
        let mut work = VecDeque::from([0]);
        while let Some(b) = work.pop_front() {
            let mut state = slots.entry[b].clone().expect("queued blocks are reachable");
            for inst in &f.blocks[b].insts {
                slots.transfer(&mut state, inst);
            }
            for edge in f.blocks[b].term.edges() {
                let next = edge.block.0 as usize;
                let merged = match &slots.entry[next] {
                    Some(old) => old.intersection(&state).copied().collect(),
                    None => state.clone(),
                };
                if slots.entry[next].as_ref() != Some(&merged) {
                    slots.entry[next] = Some(merged);
                    work.push_back(next);
                }
            }
        }
        slots
    }

    /// Offsets from the entry SP, by an optimistic fixpoint over constant adds
    /// and subtracts, block arguments that agree on every incoming edge, and
    /// (O32) the 32/64-bit conversions of sign-extended stack addresses.
    fn sp_offsets(&self) -> HashMap<ValueId, u64> {
        let get = |known: &HashMap<ValueId, SpOffset>, operand: &Operand| match operand {
            Operand::Value(id) => known.get(id).copied().unwrap_or(SpOffset::Unknown),
            Operand::Imm(_) => SpOffset::Varying,
        };
        // O32 code runs with 32-bit effective addresses: two addresses equal
        // modulo 2^32 name the same byte (a non-canonical one faults), whatever
        // mix of 32-bit and 64-bit arithmetic computed them. Offsets are kept
        // modulo the address width, so wraparound is modelled exactly.
        let mask = u64::MAX >> (64 - self.address_bits());
        let shift = |base: SpOffset, k: &Bits, negate: bool| match base {
            SpOffset::At(at) if k.width().bits() <= 64 => {
                let unused = 64 - u32::from(k.width().bits());
                let delta = ((k.low_u64() << unused) as i64 >> unused) as u64;
                SpOffset::At(at.wrapping_add(if negate { delta.wrapping_neg() } else { delta }) & mask)
            }
            SpOffset::At(_) | SpOffset::Varying => SpOffset::Varying,
            SpOffset::Unknown => SpOffset::Unknown,
        };
        let mut known: HashMap<ValueId, SpOffset> = self.f.params.iter().map(|p| (p.id, SpOffset::Varying)).collect();
        loop {
            let mut changed = false;
            let mut update = |known: &mut HashMap<ValueId, SpOffset>, id: ValueId, value: SpOffset| {
                let old = known.get(&id).copied().unwrap_or(SpOffset::Unknown);
                let new = old.meet(value);
                if new != old {
                    known.insert(id, new);
                    changed = true;
                }
            };
            for block in &self.f.blocks {
                for param in &block.params {
                    let value = self.incoming.get(&param.id).map_or(SpOffset::Varying, |args| {
                        args.iter().fold(SpOffset::Unknown, |acc, arg| acc.meet(get(&known, arg)))
                    });
                    update(&mut known, param.id, value);
                }
                for inst in &block.insts {
                    let [result] = inst.results.as_slice() else {
                        for result in &inst.results {
                            update(&mut known, result.id, SpOffset::Varying);
                        }
                        continue;
                    };
                    let value = match (&inst.op, inst.args.as_slice()) {
                        (Op::ReadReg(reg, width), _) if *reg == self.stack && *width == self.word
                            && self.entry_read(result.id, *reg) => SpOffset::At(0),
                        (Op::Binary(Binary::Add), [base, Operand::Imm(k)] | [Operand::Imm(k), base]) => {
                            shift(get(&known, base), k, false)
                        }
                        (Op::Binary(Binary::Sub), [base, Operand::Imm(k)]) => shift(get(&known, base), k, true),
                        // The low word, which is all an O32 address compares on, is unchanged.
                        (Op::Trunc(Width::B32) | Op::SExt(Width::B64), [base]) if self.words32 => get(&known, base),
                        _ => SpOffset::Varying,
                    };
                    update(&mut known, result.id, value);
                }
            }
            if !changed {
                break;
            }
        }
        known.into_iter().filter_map(|(id, offset)| match offset {
            SpOffset::At(at) => Some((id, at)),
            SpOffset::Unknown | SpOffset::Varying => None,
        }).collect()
    }

    /// Where this function stores SP-derived values, to a fixpoint: a reload of
    /// such a value is itself SP-derived.
    fn find_escapes(&mut self) {
        loop {
            let mut found = Vec::new();
            let mut escaped = false;
            for inst in self.f.blocks.iter().flat_map(|b| &b.insts) {
                let Op::WriteMem(access) = inst.op else { continue };
                if !self.stack_derived(&inst.args[1]) {
                    continue;
                }
                match self.offset(&inst.args[0]) {
                    Some(at) => found.push((at, u32::from(access.width.bits() / 8), false)),
                    None => escaped = true,
                }
            }
            let before = (self.spilled.len(), self.escaped);
            self.spilled.extend(found);
            self.escaped |= escaped;
            if (self.spilled.len(), self.escaped) == before {
                return;
            }
        }
    }

    /// A read of `reg` that no write to it can precede on any path from the entry.
    fn entry_read(&self, id: ValueId, reg: RegId) -> bool {
        let Some(&(block, index)) = self.defs.get(&id) else { return false };
        let insts = &self.f.blocks[block].insts;
        matches!(insts[index].op, Op::ReadReg(r, _) if r == reg)
            && !self.written_before[block].contains(&reg)
            && !insts[..index].iter().any(|inst| matches!(inst.op, Op::WriteReg(r, _) if r == reg) || host_clobber(inst))
    }

    /// The entry link register, whole, or (O32 `sw $ra`) truncated to its low word.
    fn link_value(&self, operand: &Operand, width: Width) -> bool {
        let (Some(link), Operand::Value(id)) = (self.link, operand) else { return false };
        let Some(&(block, index)) = self.defs.get(id) else { return false };
        let inst = &self.f.blocks[block].insts[index];
        match (&inst.op, inst.args.as_slice()) {
            (Op::ReadReg(reg, read), _) => *reg == link && *read == width && self.entry_read(*id, link),
            (Op::Trunc(Width::B32), [Operand::Value(read)]) => {
                self.words32 && width == Width::B32 && self.entry_read(*read, link)
            }
            _ => false,
        }
    }

    /// `sext64(lw slot)` of an O32 word slot holding the truncated entry `$ra`:
    /// the canonical return address again (a zero-extending `lwu` is not).
    fn sign_extended_reload(&self, args: &[Operand]) -> bool {
        let [Operand::Value(id)] = args else { return false };
        let Some(&(block, index)) = self.defs.get(id) else { return false };
        let Op::ReadMem(access) = self.f.blocks[block].insts[index].op else { return false };
        self.words32 && access.width == Width::B32 && self.holds_return(block, index, access)
    }

    /// Whether any value the operand depends on (through pure operations, block
    /// arguments, and reloads of SP-derived values this function stored) is a read of SP.
    fn stack_derived(&self, operand: &Operand) -> bool {
        let mut work = vec![operand];
        let mut seen = BTreeSet::new();
        while let Some(operand) = work.pop() {
            let Operand::Value(id) = operand else { continue };
            if !seen.insert(*id) {
                continue;
            }
            if let Some(args) = self.incoming.get(id) {
                work.extend(args.iter().copied());
                continue;
            }
            let Some(&(block, index)) = self.defs.get(id) else { continue };
            let inst = &self.f.blocks[block].insts[index];
            if let Op::ReadReg(reg, _) = inst.op && reg == self.stack {
                return true;
            }
            if let Op::ReadMem(access) = inst.op {
                if self.escaped {
                    return true;
                }
                let bytes = u32::from(access.width.bits() / 8);
                match self.offset(&inst.args[0]) {
                    Some(at) if self.spilled.iter().any(|&slot| !self.disjoint(slot, (at, bytes))) => return true,
                    Some(_) => {}
                    // An unknown frame address may read any spilled slot.
                    None if !self.spilled.is_empty() => work.push(&inst.args[0]),
                    None => {}
                }
            } else if inst.op.is_total_pure() {
                work.extend(&inst.args);
            }
        }
        false
    }

    /// The offset of an address from the entry SP, if it is one constant on every path.
    fn offset(&self, address: &Operand) -> Option<u64> {
        let Operand::Value(id) = address else { return None };
        self.offsets.get(id).copied()
    }

    /// Bits that identify a frame byte: 32 under O32 addressing, else the pointer width.
    fn address_bits(&self) -> u32 {
        if self.words32 { 32 } else { u32::from(self.word.bits()) }
    }

    fn disjoint(&self, (at, bytes, _): Slot, (other, size): (u64, u32)) -> bool {
        let shift = 64 - self.address_bits();
        let delta = i128::from((other.wrapping_sub(at) << shift) as i64 >> shift);
        delta >= i128::from(bytes) || -delta >= i128::from(size)
    }

    fn transfer(&self, state: &mut BTreeSet<Slot>, inst: &Inst) {
        if host_clobber(inst) {
            state.clear();
            return;
        }
        let Op::WriteMem(access) = inst.op else { return };
        let bytes = u32::from(access.width.bits() / 8);
        let Some(at) = self.offset(&inst.args[0]) else {
            if self.stack_derived(&inst.args[0]) {
                state.clear();
            }
            return;
        };
        state.retain(|&slot| self.disjoint(slot, (at, bytes)));
        if self.link_value(&inst.args[1], access.width) {
            state.insert((at, bytes, access.endian == Endian::Big));
        }
    }

    /// Whether the load at `(block, index)` reads a whole slot holding the entry return address.
    fn holds_return(&self, block: usize, index: usize, access: Access) -> bool {
        let Some(mut state) = self.entry[block].clone() else { return false };
        let insts = &self.f.blocks[block].insts;
        for inst in &insts[..index] {
            self.transfer(&mut state, inst);
        }
        let bytes = u32::from(access.width.bits() / 8);
        self.offset(&insts[index].args[0])
            .is_some_and(|at| state.contains(&(at, bytes, access.endian == Endian::Big)))
    }
}

fn host_clobber(inst: &Inst) -> bool {
    MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
}
