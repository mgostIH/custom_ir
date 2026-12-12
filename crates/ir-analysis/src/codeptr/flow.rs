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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Path {
    pub base: Base,
    pub offset: i64,
    pub conditions: Conditions,
}

impl Path {
    pub fn new(base: Base) -> Self { Self { base, offset: 0, conditions: Conditions::default() } }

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

struct Slice<'s, 'f, 'a, 'i> {
    trace: &'s Trace<'f, 'a, 'i>,
    reads: BTreeMap<At, (Path, Access)>,
    work: usize,
}

impl Slice<'_, '_, '_, '_> {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.work = self.work.saturating_sub(n);
        (self.work != 0).then_some(())
    }

    fn register(&mut self, at: At, reg: RegId, depth: u8, nullable: bool) -> Option<Path> {
        let t = self.trace;
        if depth == 0 || reg == t.cx.abi.stack_pointer { return None; }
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
                    if w != t.cx.abi.pointer_width { return None; }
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
                        if t.cx.abi.results.contains(&reg) {
                            combine(&mut found, Path::new(Base::Result(prev, reg)), nullable)?;
                            continue;
                        }
                        conditions.open_call_preservation |= t.call_preservation(term, reg, true)?;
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

    fn operand(&mut self, value: &Operand, block: BlockId, depth: u8, nullable: bool) -> Option<Path> {
        self.spend(1)?;
        let t = self.trace;
        let width = t.cx.abi.pointer_width;
        if depth == 0 { return None; }
        if let Some(c) = t.constant(block, value) { return Some(Path::new(Base::Static(c))); }
        let Operand::Value(id) = value else { return None };
        let Some(&(block, index)) = t.defs.get(id) else {
            let params = t.params.get_or_init(|| t.f.blocks.iter().enumerate().flat_map(|(n, b)| {
                b.params.iter().enumerate().map(move |(i, v)| (v.id, (BlockId(n as u32), i)))
            }).collect());
            let &(at, i) = params.get(id)?;
            let mut found = None;
            for &prev in &t.pred[at.0 as usize] {
                for (n, edge) in t.f.blocks[prev.0 as usize].term.edges().enumerate() {
                    if edge.block != at || !t.ranges.reachable_edge(t.f, prev, n) { continue; }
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
                if let Some((Site::Inst(from, write), offset)) = t.reload(Site::Inst(block, index), *access)
                    && t.ranges.dominates(from.0 as usize, block.0 as usize) && (from != block || write < index)
                {
                    let store = &t.f.blocks[from.0 as usize].insts[write];
                    let Op::WriteMem(stored) = store.op else { return None };
                    let align = stored.align.max(access.align).max(width.bits() / 8);
                    if stored.width != width || stored.endian != access.endian || align > t.cx.abi.stack_alignment
                        || offset.rem_euclid(i64::from(align)) != 0 { return None; }
                    let mut path = self.operand(&store.args[1], from, depth - 1, nullable)?;
                    path.conditions.stack_frame = true;
                    return Some(path);
                }
                if t.is_frame_site(Site::Inst(block, index)) { return None; }
                if !self.reads.contains_key(&at) {
                    let path = self.operand(address, block, depth - 1, false)?;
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
}

// A factory returning null on failure still witnesses a non-null result on
// its success arm. Never use that exception for a store or receiver identity.
fn combine(found: &mut Option<Path>, value: Path, nullable: bool) -> Option<()> {
    if nullable && value.base == Base::Static(0) { return Some(()); }
    if let Some(old) = found {
        if old.base != value.base || old.offset != value.offset { return None; }
        old.conditions.include(value.conditions);
    } else { *found = Some(value); }
    Some(())
}

/// The same catalog pass runs on SCC hits and misses. No callee proofs or
/// mutable initializer bytes are imported into local abstract interpretation.
pub fn collect(f: &Function, entry: Address, abi: &Abi<'_>, image: &ReadOnlyImage<'_>,
    contract: FrameContract, sources: &Provenance) -> Option<Body> {
    if !matches!(abi.pointer_width.bits(), 32 | 64) || f.blocks.len() > 4096 { return None; }
    let frame = frame::recover_verified(f, abi, contract, Some(entry.context)).ok()?;
    let ranges = value::analyze_registers(f, Some(image), None, value::CallFacts::default()).ok()?;
    let mut pred = vec![Vec::new(); f.blocks.len()];
    for (i, b) in f.blocks.iter().enumerate() {
        let id = BlockId(i as u32);
        if !ranges.reachable(id) { continue; }
        for (n, edge) in b.term.edges().enumerate() {
            let parents = &mut pred[edge.block.0 as usize];
            if parents.last() != Some(&id) && ranges.reachable_edge(f, id, n) { parents.push(id); }
        }
    }
    let empty = BTreeMap::new();
    let cx = Context { abi, image: Some(image), frame: Some(&frame), entry: &|_| false, entry_pc: &|_| false,
        trampolines: &Evaluations::new(&empty, 0), closed_writes: &BTreeMap::new(), returns: &|_| None,
        constant: &|_| None, indexed: &|_| None, dispatch_loads: None };
    let defs = definitions(f);
    let trace = Trace::new(f, &ranges, &cx, &defs, &pred, None);
    let mut slice = Slice { trace: &trace, reads: BTreeMap::new(), work: 1 << 19 };
    let mut out = Body::default();
    out.blocks.resize_with(f.blocks.len(), Block::default);
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !ranges.reachable(id) { continue; }
        let block = &mut out.blocks[n];
        let push = matches!(b.term, Term::Call { .. }).then(|| trace.return_push(id, sources)).flatten();
        for (index, inst) in b.insts.iter().enumerate() {
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { block.clobber = Some(index); }
            let Op::WriteMem(access) = inst.op else { continue };
            let site = Site::Inst(id, index);
            if trace.is_private_write(site) || push == Some(site) {
                out.assumes_private_frame = true;
                continue;
            }
            let address = slice.operand(&inst.args[0], id, 24, false);
            let value = if access.width == abi.pointer_width && address.is_some() {
                slice.operand(&inst.args[1], id, 24, false)
            } else { None };
            let source = sources.get(&site).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            block.stores.push(Store { index, address, value, access, source });
        }
        let ret = frame.machine_returns.contains_key(&id) || matches!(b.term, Term::Return(_));
        if ret {
            out.exits.push(id);
            for &reg in abi.results {
                if let Some(result) = slice.register(At::end(id), reg, 24, true) { out.results.push((id, reg, result)); }
            }
        } else if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &b.term {
            block.callee = destination(&b.term);
            if block.callee.is_none() { block.target = slice.operand(target, id, 24, false); }
            for &reg in abi.args {
                if let Some(arg) = slice.register(At::end(id), reg, 24, false) { block.arguments.push((reg, arg)); }
            }
        }
        if slice.work == 0 { return None; }
    }
    out.reads = slice.reads;
    for (b, parents) in out.blocks.iter_mut().zip(pred) { b.predecessors = parents; }
    Some(out)
}
