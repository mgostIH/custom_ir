//! Transient pointer slices of verified L1. A result denotes one definition,
//! not a fresh allocation. Loads retain their program point: a call after a
//! captured vptr cannot change that value by overwriting the object.
use super::*;
use ir_core::provenance::Provenance;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct At {
    pub block: BlockId,
    pub index: usize,
}

impl At {
    pub fn end(block: BlockId) -> Self { Self { block, index: usize::MAX } }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Base {
    Entry(RegId),
    Result(BlockId, RegId),
    Load(At),
    Static(u64),
}

/// Finite scaled subscript, in bytes. Zero stride denotes a scalar.
/// Only used on a memory address, never to identify an object.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
pub struct Subscript {
    pub stride: u16,
    pub last: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Path {
    pub base: Base,
    pub offset: i64,
    pub index: Subscript,
    pub conditions: Conditions,
}

impl Path {
    pub fn new(base: Base) -> Self {
        Self { base, offset: 0, index: Subscript::default(), conditions: Conditions::default() }
    }

    pub fn shift(mut self, by: i64) -> Option<Self> {
        if let Base::Static(base) = self.base {
            self.base = Base::Static(base.checked_add_signed(by)?);
        } else {
            self.offset = self.offset.checked_add(by)?;
        }
        Some(self)
    }
}

pub struct Store {
    pub index: usize,
    pub address: Option<Path>,
    pub value: Option<Path>,
    pub access: Access,
    pub source: Option<Address>,
}

#[derive(Default)]
pub struct Block {
    pub predecessors: Vec<BlockId>,
    pub stores: Vec<Store>,
    pub clobber: Option<usize>,
    pub machine_exit: Option<Address>,
    pub callee: Option<Address>,
    pub arguments: Vec<(RegId, Path)>,
    pub target: Option<Path>,
}

impl Block {
    pub fn argument(&self, reg: RegId) -> Option<Path> {
        self.arguments.iter().find(|(r, _)| *r == reg).map(|&(_, path)| path)
    }
}

#[derive(Default)]
pub struct Body {
    pub assumes_private_frame: bool,
    pub blocks: Vec<Block>,
    pub reads: BTreeMap<At, (Path, Access)>,
    pub exits: Vec<BlockId>,
    pub results: Vec<(BlockId, RegId, Path)>,
}

struct Local<'f> {
    f: &'f Function,
    abi: &'f Abi<'f>,
    defs: Definitions,
    pred: Vec<Vec<BlockId>>,
    params: OnceCell<BTreeMap<ValueId, (BlockId, usize)>>,
}

fn taken(term: &Term, edge: &ir_core::ast::Edge) -> bool {
    let Term::BranchIf { cond: Operand::Imm(k), yes, no } = term else { return true };
    std::ptr::eq(edge, if k.low_u64() == 0 { no } else { yes })
}

// Each block has a constant stack delta or loses the SP proof. A join
// can change from unreached to exact to unknown, never back to exact.
#[derive(Clone, Copy, PartialEq)]
enum Sp { Unreached, Exact(i64), Unknown }

struct Stack {
    entry: Vec<Sp>,
    reads: BTreeMap<ValueId, (BlockId, i64)>,
    outgoing: Vec<i64>,
}

impl Stack {
    fn recover(trace: &Local<'_>, order: &[BlockId]) -> Option<Self> {
        let abi = trace.abi;
        let mut stack = Self {
            entry: vec![Sp::Unreached; trace.f.blocks.len()], reads: BTreeMap::new(), outgoing: Vec::new(),
        };
        // A displacement proves location, not isolation. Once an address
        // leaves this slice, a returned pointer can alias even a local.
        // Reject forwarded block arguments rather than assuming anything
        // about their uses in a later iteration.
        let mut derived = BTreeSet::new();
        // A prologue can span several blocks (e.g. alignment checks).
        // Express each outgoing SP relative to the block that captured
        // it, not necessarily the block that commits the register write.
        // Reachability order visits SSA dominators before their uses.
        let mut users = vec![Vec::new(); trace.f.blocks.len()];
        for &id in order {
            let body = &trace.f.blocks[id.0 as usize];
            let mut delta = Some((id, 0i64));
            for inst in &body.insts {
                let from_stack = |op: &Operand| matches!(op, Operand::Value(v) if derived.contains(v));
                if matches!(inst.op, Op::ReadReg(reg, _) if reg == abi.stack_pointer)
                    || (inst.op.is_pure() && inst.args.iter().any(from_stack)) {
                    // Condition codes from SP arithmetic are not addresses.
                    derived.extend(inst.results.iter().filter(|v| v.width.bits() > 1).map(|v| v.id));
                } else if matches!(inst.op, Op::WriteReg(reg, _) if reg != abi.stack_pointer)
                    && from_stack(&inst.args[0])
                    || matches!(inst.op, Op::WriteMem(_)) && from_stack(&inst.args[1])
                    || matches!(inst.op, Op::DeviceWrite(..)) && inst.args.iter().any(from_stack) {
                    return None;
                }
                if let Op::ReadReg(reg, width) = inst.op && reg == abi.stack_pointer && width == abi.pointer_width
                    && let Some(offset) = delta {
                    stack.reads.insert(inst.results[0].id, offset);
                } else if let Op::WriteReg(reg, width) = inst.op && reg == abi.stack_pointer {
                    delta = if width == abi.pointer_width {
                        trace.stack_address(&inst.args[0], &stack.reads)
                    } else { None };
                } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    delta = None;
                }
            }
            let mut exposed = false;
            body.term.visit_operands(|arg| {
                exposed |= matches!(arg, Operand::Value(v) if derived.contains(v));
            });
            if exposed { return None; }
            let (origin, mut offset) = delta.map_or((id, None), |(block, n)| (block, Some(n)));
            if matches!(body.term, Term::Call { .. }) {
                offset = offset.and_then(|n| n.checked_add(i64::from(abi.call_return_stack_adjust)));
            }
            for edge in body.term.edges().filter(|edge| taken(&body.term, edge)) {
                users[origin.0 as usize].push((edge.block.0 as usize, offset));
            }
        }
        let mut pending = vec![0];
        stack.entry[0] = Sp::Exact(0);
        while let Some(i) = pending.pop() {
            for &(dest, delta) in &users[i] {
                let output = match (stack.entry[i], delta) {
                    (Sp::Exact(n), Some(delta)) => n.checked_add(delta).map_or(Sp::Unknown, Sp::Exact),
                    _ => Sp::Unknown,
                };
                let old = stack.entry[dest];
                if old == output || old == Sp::Unknown { continue; }
                stack.entry[dest] = if old == Sp::Unreached { output } else { Sp::Unknown };
                pending.push(dest);
            }
        }
        // The continuation SP includes call_return_stack_adjust. Even
        // with no explicit address argument, the callee can return a
        // pointer into its home area. A conflicting join loses the proof.
        if abi.call_stack_home != 0 {
            for &id in order {
                let term = &trace.f.blocks[id.0 as usize].term;
                if !matches!(term, Term::Call { .. }) { continue; }
                let next = term.edges().next()?.block;
                let Sp::Exact(sp) = stack.entry[next.0 as usize] else { return None };
                sp.checked_add(i64::from(abi.call_stack_home))?;
                stack.outgoing.push(sp);
            }
            stack.outgoing.sort_unstable();
        }
        Some(stack)
    }

    fn private(&self, trace: &Local<'_>, address: &Operand, width: Width) -> bool {
        let Some((id, displacement)) = trace.stack_address(address, &self.reads) else { return false };
        let Sp::Exact(base) = self.entry[id.0 as usize] else { return false };
        let Some(start) = base.checked_add(displacement) else { return false };
        let Some(end) = start.checked_add(i64::from(width.bits().div_ceil(8))) else { return false };
        if trace.abi.pointer_width == Width::B32 && i32::try_from(start).is_err() { return false; }
        // Equal-length intervals: only the last start before end can
        // extend farther than all the earlier ones.
        let n = self.outgoing.partition_point(|&sp| sp < end);
        if n != 0 && start < self.outgoing[n - 1] + i64::from(trace.abi.call_stack_home) { return false; }
        let home = i64::from(trace.abi.call_return_stack_adjust);
        // The entire access must be local or inside the ABI-owned home
        // area. In particular Win64's first incoming argument is at +40.
        end <= 0 || (home > 0 && start >= home && end <= home + i64::from(trace.abi.call_stack_home))
    }
}

impl Local<'_> {
    fn defining(&self, arg: &Operand) -> Option<&ir_core::ast::Inst> {
        let Operand::Value(id) = arg else { return None };
        let &(block, index) = self.defs.get(id)?;
        let inst = &self.f.blocks[block.0 as usize].insts[index];
        (inst.results.first()?.id == *id).then_some(inst)
    }

    fn stack_address<'a>(&'a self, mut arg: &'a Operand, reads: &BTreeMap<ValueId, (BlockId, i64)>) -> Option<(BlockId, i64)> {
        let mut offset = 0i64;
        for _ in 0..16 {
            let inst = self.defining(arg)?;
            let (base, imm) = match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(..), []) => {
                    let &(origin, base) = reads.get(&inst.results[0].id)?;
                    return Some((origin, base.checked_add(offset)?));
                }
                (Op::Binary(Binary::Add | Binary::Sub), [base, Operand::Imm(k)])
                | (Op::Binary(Binary::Add), [Operand::Imm(k), base]) => (base, k),
                (Op::Adc | Op::Sbb, [base, Operand::Imm(k), Operand::Imm(carry)])
                    if carry.low_u64() == 0 => (base, k),
                _ => return None,
            };
            if imm.width() != self.abi.pointer_width { return None; }
            let shift = 64 - imm.width().bits();
            let delta = ((imm.low_u64() << shift) as i64) >> shift;
            offset = if matches!(inst.op, Op::Binary(Binary::Sub) | Op::Sbb) {
                offset.checked_sub(delta)?
            } else { offset.checked_add(delta)? };
            arg = base;
        }
        None
    }

    fn subscript(&self, scaled: &Operand) -> Option<Subscript> {
        let inst = self.defining(scaled)?;
        let [index, Operand::Imm(scale)] = inst.args.as_slice() else { return None };
        let stride = match (&inst.op, scale.low_u64()) {
            (Op::Binary(Binary::Shl), k @ 0..=12) => 1u16 << k,
            (Op::Binary(Binary::Mul), k @ 1..=4096) => k as u16,
            _ => return None,
        };
        if !stride.is_multiple_of(self.abi.pointer_width.bits() / 8) { return None; }
        let index = self.defining(index)?;
        let last = match (&index.op, index.args.as_slice()) {
            (Op::Binary(Binary::And), [_, Operand::Imm(mask)]) if mask.low_u64() <= 255
                && (mask.low_u64() + 1).is_power_of_two() => mask.low_u64() as u16,
            (Op::ZExt(_), [arg]) => {
                let bits = self.defining(arg)?.results[0].width.bits();
                if bits > 8 { return None; }
                (1u16 << bits) - 1
            }
            _ => return None,
        };
        (last != 0).then_some(Subscript { stride, last })
    }
}

struct Slice<'s, 'f> {
    trace: &'s Local<'f>,
    reads: BTreeMap<At, (Path, Access)>,
    work: usize,
}

impl Slice<'_, '_> {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.work = self.work.saturating_sub(n);
        (self.work != 0).then_some(())
    }

    fn register(&mut self, at: At, reg: RegId, depth: u8, nullable: bool) -> Option<Path> {
        let t = self.trace;
        if depth == 0 || reg == t.abi.stack_pointer { return None; }
        let mut pending = [at; MAX_TRACE_STEPS];
        let (mut cursor, mut count) = (0, 1);
        let mut found = None;
        let mut conditions = Conditions::default();
        while cursor < count {
            let At { block, index } = pending[cursor];
            cursor += 1;
            let body = &t.f.blocks[block.0 as usize];
            let mut written = None;
            for inst in body.insts[..index.min(body.insts.len())].iter().rev() {
                self.spend(1)?;
                if let Op::WriteReg(r, w) = inst.op && reg == r {
                    if w != t.abi.pointer_width { return None; }
                    written = Some(self.operand(&inst.args[0], block, depth - 1, nullable)?);
                    break;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
            }
            if let Some(value) = written {
                combine(&mut found, value, nullable)?;
            } else if block == BlockId(0) {
                if !t.pred[0].is_empty() { return None; }
                combine(&mut found, Path::new(Base::Entry(reg)), nullable)?;
            } else {
                for &prev in &t.pred[block.0 as usize] {
                    self.spend(1)?;
                    let term = &t.f.blocks[prev.0 as usize].term;
                    if matches!(term, Term::Call { .. }) {
                        if t.abi.results.contains(&reg) {
                            combine(&mut found, Path::new(Base::Result(prev, reg)), nullable)?;
                            continue;
                        }
                        if !t.abi.callee_saved.contains(&reg) { return None; }
                        conditions.open_call_preservation = true;
                    }
                    if !pending[..count].contains(&At::end(prev)) {
                        *pending.get_mut(count)? = At::end(prev);
                        count += 1;
                    }
                }
            }
        }
        let mut out = found?;
        out.conditions.include(conditions);
        Some(out)
    }

    fn operand(&mut self, value: &Operand, _block: BlockId, depth: u8, nullable: bool) -> Option<Path> {
        self.spend(1)?;
        let t = self.trace;
        let width = t.abi.pointer_width;
        if depth == 0 { return None; }
        if let Operand::Imm(k) = value {
            return (k.width() == width).then(|| Path::new(Base::Static(k.low_u64())));
        }
        let Operand::Value(id) = value else { return None };
        let Some(&(block, index)) = t.defs.get(id) else {
            let params = t.params.get_or_init(|| t.f.blocks.iter().enumerate().flat_map(|(n, b)| {
                b.params.iter().enumerate().map(move |(i, v)| (v.id, (BlockId(n as u32), i)))
            }).collect());
            let &(at, i) = params.get(id)?;
            let mut found = None;
            for &prev in &t.pred[at.0 as usize] {
                let term = &t.f.blocks[prev.0 as usize].term;
                for edge in term.edges() {
                    if edge.block != at || !taken(term, edge) { continue; }
                    combine(&mut found, self.operand(&edge.args[i], prev, depth - 1, nullable)?, nullable)?;
                }
            }
            return found;
        };
        let at = At { block, index };
        let inst = &t.f.blocks[block.0 as usize].insts[index];
        if inst.results.first()?.id != *id || inst.results[0].width != width { return None; }
        match (&inst.op, inst.args.as_slice()) {
            (Op::ReadReg(reg, _), []) => self.register(at, *reg, depth - 1, nullable),
            (Op::ReadMem(access), [address]) => {
                if access.endian != Endian::Little || access.width != width { return None; }
                if !self.reads.contains_key(&at) {
                    let path = self.address(address, block, depth - 1)?;
                    self.reads.insert(at, (path, *access));
                }
                Some(Path::new(Base::Load(at)))
            }
            (Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb, [base, Operand::Imm(k), carry @ ..])
            | (Op::Binary(Binary::Add) | Op::Adc, [Operand::Imm(k), base, carry @ ..])
                if k.width() == width && (carry.is_empty() || matches!(carry, [Operand::Imm(c)] if c.low_u64() == 0)) => {
                let shift = 64 - width.bits();
                let delta = ((k.low_u64() << shift) as i64) >> shift;
                let delta = if matches!(inst.op, Op::Binary(Binary::Sub) | Op::Sbb) { delta.checked_neg()? } else { delta };
                self.operand(base, block, depth - 1, false)?.shift(delta)
            }
            _ => None,
        }
    }

    fn address(&mut self, value: &Operand, block: BlockId, depth: u8) -> Option<Path> {
        if let Some(path) = self.operand(value, block, depth, false) { return Some(path); }
        if depth == 0 { return None; }
        let inst = self.trace.defining(value)?;
        let (Op::Binary(Binary::Add), [a, b]) = (&inst.op, inst.args.as_slice()) else { return None };
        let (base, index) = match self.trace.subscript(b) {
            Some(index) => (a, index),
            None => (b, self.trace.subscript(a)?),
        };
        Some(Path { index, ..self.operand(base, block, depth - 1, false)? })
    }
}

// A factory returning null on failure still witnesses a non-null result on
// its success arm. Never use that exception for a store or receiver identity.
fn combine(found: &mut Option<Path>, value: Path, nullable: bool) -> Option<()> {
    if nullable && value.base == Base::Static(0) { return Some(()); }
    if let Some(old) = found {
        if old.base != value.base || old.offset != value.offset || old.index != value.index { return None; }
        old.conditions.include(value.conditions);
    } else { *found = Some(value); }
    Some(())
}

/// Syntactic alternatives only. The catalog is shared by cold analysis and
/// replay. Do not solve frame/value analysis again: ordinary returns are L1
/// terms; machine exits must subsequently match the SCC's verified sites.
pub fn collect(f: &Function, abi: &Abi<'_>, contract: FrameContract, sources: &Provenance) -> Option<Body> {
    if !matches!(abi.pointer_width.bits(), 32 | 64) || f.blocks.len() > 4096 || reentered(f) { return None; }
    let mut pred = vec![Vec::new(); f.blocks.len()];
    let mut reached = vec![false; f.blocks.len()];
    let mut order = vec![BlockId(0)];
    let mut cursor = 0;
    reached[0] = true;
    while let Some(&id) = order.get(cursor) {
        cursor += 1;
        let term = &f.blocks[id.0 as usize].term;
        for edge in term.edges() {
            if !taken(term, edge) { continue; }
            let i = edge.block.0 as usize;
            if pred[i].last() != Some(&id) { pred[i].push(id); }
            if !reached[i] { reached[i] = true; order.push(edge.block); }
        }
    }
    let trace = Local { f, abi, defs: definitions(f), pred, params: OnceCell::new() };
    let stack = if contract == FrameContract::AbiPrivateLocals { Stack::recover(&trace, &order) } else { None };
    let mut slice = Slice { trace: &trace, reads: BTreeMap::new(), work: 1 << 19 };
    let mut out = Body::default();
    out.blocks.resize_with(f.blocks.len(), Block::default);
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !reached[n] { continue; }
        let block = &mut out.blocks[n];
        for (index, inst) in b.insts.iter().enumerate() {
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { block.clobber.get_or_insert(index); }
            let Op::WriteMem(access) = inst.op else { continue };
            let site = Site::Inst(id, index);
            if stack.as_ref().is_some_and(|s| s.private(&trace, &inst.args[0], access.width)) {
                out.assumes_private_frame = true;
                continue;
            }
            let address = slice.address(&inst.args[0], id, 24);
            let value = if access.width == abi.pointer_width && address.is_some() {
                slice.operand(&inst.args[1], id, 24, false)
            } else { None };
            let source = sources.get(&site).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            block.stores.push(Store { index, address, value, access, source });
        }
        if matches!(b.term, Term::IndirectJump { .. })
            && let Some(bundle) = sources.get(&Site::Term(id))
            && let [single] = bundle.as_ref()
        {
            block.machine_exit = Some(single.address);
        }
        if block.machine_exit.is_some() || matches!(b.term, Term::Return(_)) {
            out.exits.push(id);
            for &reg in abi.results {
                if let Some(result) = slice.register(At::end(id), reg, 24, true) { out.results.push((id, reg, result)); }
            }
        }
        if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &b.term {
            block.callee = destination(&b.term);
            if block.callee.is_none() { block.target = slice.operand(target, id, 24, false); }
            if block.callee.is_some() {
                for &reg in abi.args {
                    if let Some(arg) = slice.register(At::end(id), reg, 24, false) { block.arguments.push((reg, arg)); }
                }
            }
        }
        if slice.work == 0 { return None; }
    }
    out.reads = slice.reads;
    for (b, parents) in out.blocks.iter_mut().zip(trace.pred) { b.predecessors = parents; }
    Some(out)
}
