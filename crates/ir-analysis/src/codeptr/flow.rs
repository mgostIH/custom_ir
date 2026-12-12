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

impl Local<'_> {
    fn defining(&self, arg: &Operand) -> Option<&ir_core::ast::Inst> {
        let Operand::Value(id) = arg else { return None };
        let &(block, index) = self.defs.get(id)?;
        let inst = &self.f.blocks[block.0 as usize].insts[index];
        (inst.results.first()?.id == *id).then_some(inst)
    }

    // Not arbitrary stack taint: e.g. a sum of SP and a data pointer
    // cannot be dropped as a private spill.
    fn stack_address<'a>(&'a self, mut arg: &'a Operand) -> bool {
        for _ in 0..8 {
            let Some(inst) = self.defining(arg) else { break };
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, _), []) => return *reg == self.abi.stack_pointer,
                (Op::Binary(Binary::Add | Binary::Sub), [base, Operand::Imm(_)])
                | (Op::Binary(Binary::Add), [Operand::Imm(_), base]) => arg = base,
                // Flag-setting prologues can feed a call's return push
                // before canonical folding turns SBB/ADC into SUB/ADD.
                (Op::Adc | Op::Sbb, [base, Operand::Imm(_), Operand::Imm(carry)])
                    if carry.low_u64() == 0 => arg = base,
                _ => break,
            }
        }
        false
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
                for edge in t.f.blocks[prev.0 as usize].term.edges() {
                    if edge.block != at { continue; }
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
    let mut pending = vec![BlockId(0)];
    reached[0] = true;
    while let Some(id) = pending.pop() {
        let term = &f.blocks[id.0 as usize].term;
        for edge in term.edges() {
            if let Term::BranchIf { cond: Operand::Imm(k), yes, no } = term
                && !std::ptr::eq(edge, if k.low_u64() == 0 { no } else { yes }) { continue; }
            let i = edge.block.0 as usize;
            if pred[i].last() != Some(&id) { pred[i].push(id); }
            if !reached[i] { reached[i] = true; pending.push(edge.block); }
        }
    }
    let trace = Local { f, abi, defs: definitions(f), pred, params: OnceCell::new() };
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
            if contract == FrameContract::AbiPrivateLocals && trace.stack_address(&inst.args[0]) {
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
