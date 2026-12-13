//! A proof starts at a single dynamic birth and ends at the *load*, not
//! the transfer. Losing the proof is absorbing; an SSA slice alone is never
//! evidence that there were no other uses of the same value.
use super::*;
use crate::{memory::Freshness, project::Allocation};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObjectState {
    pub origin: Freshness,
    pub stamp: Option<Stamp>,
    /// Import whose placed stamp is being observed. Not re-exportable.
    pub binding: Option<Address>,
}

#[derive(Clone, Copy)]
pub enum Source {
    Declared(Allocation),
    Factory(ObjectState),
}

#[derive(Default)]
pub struct Certificates {
    pub returned: Option<ObjectState>,
    pub reads: BTreeMap<At, ObjectState>,
}

/// An argument can be lent only to an all-use-checked leaf. Its register
/// footprint must include *all* reads, not just inferred formal arguments.
pub struct Leaf<'a> {
    pub body: &'a Body,
    pub inputs: &'a [u16],
    pub kills: &'a [u16],
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Value {
    Pointer(i64),
    Derived,
    Status,
    ZeroTest(bool),
}

impl Value {
    fn alias(self) -> bool { matches!(self, Self::Pointer(_) | Self::Derived) }
}

#[derive(Clone)]
struct State {
    object: ObjectState,
    registers: BTreeMap<RegId, Value>,
    values: BTreeMap<ValueId, Value>,
    // An aligned out-parameter must be read on the zero-status arm and
    // cleared before another call or return. Never generalize it to a spill.
    slot: Option<Interval>,
    success: bool,
}

impl State {
    fn value(&self, arg: &Operand) -> Option<Value> {
        match arg { Operand::Value(id) => self.values.get(id).copied(), Operand::Imm(_) => None }
    }

    fn access(&self, offset: i64, size: u16) -> Option<Interval> {
        let origin = self.object.origin;
        let region = Interval::new(offset, size, Width::new(origin.bits)?)?;
        (self.success && offset >= 0 && region.end() as u64 <= origin.min_bytes).then_some(region)
    }

    fn store(&mut self, owner: Address, block: &Block, index: usize, offset: i64, access: Access) -> Option<()> {
        let width = self.object.origin.bits;
        let write = self.access(offset, access.width.bits().div_ceil(8))?;
        if !write.overlaps(self.access(0, width / 8)?) { return Some(()); }
        // A second overlapping writer cannot preserve the first stamp.
        if self.object.stamp.is_some() || offset != 0 || access.width.bits() != width || access.endian != Endian::Little {
            return None;
        }
        let store = &block.stores[block.stores.binary_search_by_key(&index, |s| s.index).ok()?];
        let value = store.value?;
        let Base::Static(table) = value.base else { return None };
        if table == 0 || value.index.stride != 0 || value.conditions.open_call_preservation { return None; }
        self.object.stamp = Some(Stamp { returned: true, register: self.object.origin.register, offset: 0,
            table, writer: owner.into(), store: store.source?.into(), stack_frame: value.conditions.stack_frame,
            open_call_preservation: false });
        Some(())
    }

    fn call(&mut self, callee: Address, leaf: Option<Leaf<'_>>, abi: &Abi<'_>) -> Option<()> {
        if self.slot.is_some() { return None; }
        let mut borrowed = None;
        for (&reg, &value) in &self.registers {
            if !value.alias() { continue; }
            // Even a preserved register may be read. An opaque callee
            // cannot be crossed with a live alias in any machine register.
            let leaf = leaf.as_ref()?;
            if reg.0 >= 64 { return None; }
            if leaf.body.leaf_reads & (1 << reg.0) == 0 && !leaf.inputs.contains(&reg.0) { continue; }
            let Value::Pointer(offset) = value else { return None };
            if borrowed.is_some() { return None; }
            let extent = leaf.body.extents.iter().find(|e| e.register == reg.0)?;
            self.access(offset, extent.bytes)?;
            borrowed = Some((reg, offset, extent.alias));
        }
        if let Some((reg, origin, _)) = borrowed {
            let [block] = leaf.as_ref()?.body.blocks.as_slice() else { return None };
            for write in &block.stores {
                let address = write.address?;
                if address.base != Base::Entry(reg) || address.index.stride != 0 { return None; }
                self.store(callee, block, write.index, origin.checked_add(address.offset)?, write.access)?;
            }
        }
        self.registers.retain(|reg, value| {
            if leaf.as_ref().is_some_and(|l| l.kills.contains(&reg.0)) { return false; }
            if abi.callee_saved.contains(reg) && reg.0 < 64
                && leaf.as_ref().is_some_and(|l| l.body.leaf_writes & (1 << reg.0) == 0) { return true; }
            // A may-write is not a kill. Keep possible stale copies, but
            // never read one back as an exact object coordinate.
            if !value.alias() { return false; }
            *value = Value::Derived;
            true
        });
        if let Some((_, _, Some(alias))) = borrowed { self.registers.insert(RegId(alias), Value::Derived); }
        if let Some(stamp) = &mut self.object.stamp { stamp.open_call_preservation = true; }
        Some(())
    }
}

fn test(op: &Op, args: &[Operand], state: &State) -> Option<Value> {
    let Op::Binary(Binary::Eq | Binary::Ne) = op else { return None };
    let arg = match args {
        [a, Operand::Imm(k)] | [Operand::Imm(k), a] if k.low_u64() == 0 => a,
        _ => return None,
    };
    let eq = matches!(op, Op::Binary(Binary::Eq));
    match state.value(arg)? {
        Value::Pointer(0) if state.slot.is_none() => Some(Value::ZeroTest(!eq)),
        Value::Status if state.slot.is_some() => Some(Value::ZeroTest(eq)),
        Value::Pointer(_) | Value::Derived | Value::Status | Value::ZeroTest(_) => None,
    }
}

struct Walk<'a> {
    owner: Address,
    trace: Local<'a>,
    body: &'a Body,
    stack: Option<Stack>,
    work: usize,
}

impl Walk<'_> {
    fn start(&mut self, id: BlockId, callee: Address, source: Source) -> Option<State> {
        let width = self.trace.abi.pointer_width;
        let block = &self.body.blocks[id.0 as usize];
        let mut registers = BTreeMap::new();
        let mut slot = None;
        let object = match source {
            Source::Factory(object) => {
                for bit in 0..64 {
                    if object.origin.aliases & (1u64 << bit) != 0 { registers.insert(RegId(bit), Value::Derived); }
                }
                object
            }
            Source::Declared(op) => {
                let (register, nullable) = match op {
                    Allocation::Allocate { result, nullable, .. } => (result, nullable),
                    Allocation::AlignedOut { slot: port, status, .. } => {
                        let insts = &self.trace.f.blocks[id.0 as usize].insts;
                        let (i, write) = insts.iter().enumerate().rev().find(|(_, inst)| matches!(inst.op, Op::WriteReg(r, _) if r.0 == port))?;
                        if !matches!(write.op, Op::WriteReg(_, w) if w == width) { return None; }
                        let stack = self.stack.as_ref()?;
                        let cell = stack.interval(&self.trace, &write.args[0], width)?;
                        let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
                        let next = continuation.block.0 as usize;
                        let Sp::Exact(sp) = stack.entry[next] else { return None };
                        if cell.end() > 0 || cell.start() < sp || stack.outgoing[next].intersects(cell)
                            || stack.exposed[id.0 as usize] != i
                            || insts[i + 1..].iter().any(|inst| !inst.op.is_total_pure()) { return None; }
                        slot = Some(cell);
                        registers.insert(RegId(status), Value::Status);
                        (self.trace.abi.results.first()?.0, false)
                    }
                    Allocation::Release { .. } | Allocation::Resize { .. } => return None,
                };
                let min_bytes = op.requested_extent(width, |r| {
                    let arg = block.argument(RegId(r))?;
                    if let Base::Static(n) = arg.base && arg.index.stride == 0 { Some(n) } else { None }
                })?;
                let origin = Freshness { allocator: callee.into(), bits: width.bits(), min_bytes, register, nullable, aliases: 0, depth: 0 };
                ObjectState { origin, stamp: None, binding: None }
            }
        };
        if !object.origin.valid_for(self.trace.abi) { return None; }
        if slot.is_none() { registers.insert(RegId(object.origin.register), Value::Pointer(0)); }
        Some(State { object, registers, values: BTreeMap::new(), slot, success: !object.origin.nullable && slot.is_none() })
    }

    fn block(&mut self, id: BlockId, state: &mut State, out: &mut Certificates) -> Option<()> {
        let width = self.trace.abi.pointer_width;
        let b = &self.trace.f.blocks[id.0 as usize];
        self.work = self.work.checked_sub(1 + b.insts.len())?;
        for (index, inst) in b.insts.iter().enumerate() {
            let at = At { block: id, index };
            let arg = |i| inst.args.get(i).and_then(|a| state.value(a));
            let derived = || inst.args.iter().any(|a| state.value(a).is_some_and(Value::alias));
            let result = match inst.op {
                Op::ReadReg(r, w) => match state.registers.get(&r).copied() {
                    Some(value) if w != width && value.alias() => Some(Value::Derived),
                    Some(Value::Status) if w != width => return None,
                    value => value,
                },
                Op::WriteReg(r, w) => {
                    let value = arg(0);
                    if value.is_some_and(Value::alias) && (r == self.trace.abi.stack_pointer || Some(r) == self.trace.abi.program_counter) { return None; }
                    if w != width && (value.is_some_and(Value::alias) || state.registers.get(&r).is_some_and(|v| v.alias())) {
                        state.registers.insert(r, Value::Derived);
                    } else if let Some(value) = value { state.registers.insert(r, value); }
                    else { state.registers.remove(&r); }
                    None
                }
                Op::WriteMem(access) => {
                    // Includes private spills: they might become stack arguments later.
                    if arg(1).is_some_and(Value::alias) { return None; }
                    if let Some(slot) = state.slot {
                        let region = self.stack.as_ref()?.interval(&self.trace, &inst.args[0], access.width)?;
                        if slot != region || !state.success || access.width != width { return None; }
                        state.slot = None;
                    } else if let Some(value) = arg(0) {
                        let Value::Pointer(offset) = value else { return None };
                        state.store(self.owner, &self.body.blocks[id.0 as usize], index, offset, access)?;
                    }
                    None
                }
                Op::ReadMem(access) => {
                    if let Some(slot) = state.slot {
                        let region = self.stack.as_ref()?.interval(&self.trace, &inst.args[0], access.width)?;
                        if slot != region || !state.success || access.width != width || access.endian != Endian::Little { return None; }
                        Some(Value::Pointer(0))
                    } else {
                        if let Some(value) = arg(0) {
                            let Value::Pointer(offset) = value else { return None };
                            state.access(offset, access.width.bits().div_ceil(8))?;
                            if offset == 0 && access.width == width && access.endian == Endian::Little && state.object.stamp.is_some() {
                                out.reads.insert(at, state.object);
                            }
                        }
                        None
                    }
                }
                // Ordinary inputs cannot observe the register bank or SSA
                // temporaries. A live out-cell, in contrast, is in RAM.
                Op::ReadInput(..) | Op::Havoc(_) if inst.args.is_empty() && state.slot.is_none() => None,
                _ if inst.op.is_total_pure() => {
                    if let Some(value) = test(&inst.op, &inst.args, state) { Some(value) }
                    else if !derived() { None }
                    else if matches!(inst.op, Op::Binary(Binary::And | Binary::Or))
                        && arg(0) == arg(1) && matches!(arg(0), Some(Value::Pointer(_))) { arg(0) }
                    else if let (Op::Binary(Binary::Add | Binary::Sub), [base, Operand::Imm(k)]) = (&inst.op, inst.args.as_slice())
                        && k.width() == width && let Some(Value::Pointer(offset)) = state.value(base) {
                        let shift = 64 - width.bits();
                        let delta = ((k.low_u64() << shift) as i64) >> shift;
                        Some(Value::Pointer(if matches!(inst.op, Op::Binary(Binary::Sub)) { offset.checked_sub(delta)? } else { offset.checked_add(delta)? }))
                    } else if matches!(inst.op, Op::Select) { return None; }
                    else { Some(Value::Derived) }
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
                | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => return None,
            };
            if let Some(value) = result {
                for result in &inst.results { state.values.insert(result.id, value); }
            }
        }
        Some(())
    }
}

/// Every successful exit must return the same unescaped generation. A
/// separate, explicit null return does not certify any storage.
pub fn analyze<'a>(owner: Address, f: &Function, body: &Body, abi: &Abi<'_>, frame: FrameContract,
    source: impl Fn(Address) -> Option<Source>, leaf: impl Fn(Address) -> Option<Leaf<'a>>) -> Certificates {
    let mut out = Certificates::default();
    if f.blocks.len() != body.blocks.len() || f.blocks.len() > 512 { return out; }
    let trace = Local { f, abi, defs: definitions(f), pred: Vec::new(), params: OnceCell::new() };
    let mut walk = Walk { owner, trace, body, stack: None, work: 32768 };
    let mut exits = BTreeMap::new();
    let edges: Vec<Vec<_>> = body.blocks.iter().map(|b| b.predecessors.iter().map(|p| p.0 as usize).collect()).collect();
    let repeated: BTreeSet<_> = crate::module::components::callee_first(&edges).into_iter()
        .filter(|scc| scc.len() > 1 || edges[scc[0]].contains(&scc[0])).flatten().collect();
    for (n, block) in body.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        let Term::Call { continuation, .. } = &f.blocks[n].term else { continue };
        let Some(callee) = block.callee else { continue };
        let Some(birth) = source(callee) else { continue };
        if repeated.contains(&n) { continue; }
        if matches!(birth, Source::Declared(Allocation::AlignedOut { .. })) && frame == FrameContract::AbiPrivateLocals {
            let order: Vec<_> = (0..body.blocks.len()).map(|i| BlockId(i as u32)).collect();
            if walk.stack.is_none() {
                walk.trace.pred = body.blocks.iter().map(|b| b.predecessors.clone()).collect();
                walk.stack = Stack::recover(&walk.trace, &order, &|_, _| None);
            }
        }
        let Some(state) = walk.start(id, callee, birth) else { continue };
        let mut paths = vec![(id, continuation, state)];
        while let Some((prev, edge, mut state)) = paths.pop() {
            let id = edge.block;
            let b = &f.blocks[id.0 as usize];
            if body.blocks[id.0 as usize].predecessors.as_slice() != [prev] || !b.params.is_empty() { continue; }
            if walk.block(id, &mut state, &mut out).is_none() { continue; }
            if body.exits.contains(&id) {
                let Some(&reg) = abi.results.first() else { continue };
                if state.slot.is_some() || state.registers.get(&reg) != Some(&Value::Pointer(0)) { continue; }
                let mut object = state.object;
                let Some(aliases) = state.registers.iter().filter(|(r, v)| **r != reg && v.alias())
                    .try_fold(0u64, |mask, (r, _)| Some(mask | 1u64.checked_shl(r.0.into())?)) else { continue };
                object.origin.aliases = aliases;
                object.origin.register = reg.0;
                object.origin.depth += 1;
                if let Some(stamp) = &mut object.stamp { stamp.register = reg.0; }
                exits.insert(id, object);
                continue;
            }
            match &b.term {
                Term::Call { continuation, .. } => {
                    let Some(callee) = body.blocks[id.0 as usize].callee else { continue };
                    if state.call(callee, leaf(callee), abi).is_some() { paths.push((id, continuation, state)); }
                }
                Term::Jump(edge) => paths.push((id, edge, state)),
                Term::BranchIf { cond, yes, no } if yes.block != no.block => {
                    let guard = state.value(cond);
                    if taken(&b.term, yes) {
                        let mut next = state.clone();
                        next.success |= guard == Some(Value::ZeroTest(true));
                        paths.push((id, yes, next));
                    }
                    if taken(&b.term, no) {
                        state.success |= guard == Some(Value::ZeroTest(false));
                        paths.push((id, no, state));
                    }
                }
                Term::BranchIf { .. } | Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {}
            }
        }
    }
    let Some(mut object) = exits.values().next().copied() else { return out };
    if !object.origin.valid_for(abi) || exits.values().any(|&value| value != object)
        || body.blocks.iter().enumerate().any(|(i, b)| b.unresolved_tail
            || matches!(f.blocks[i].term, Term::IndirectJump { .. }) && !body.exits.contains(&BlockId(i as u32))) { return out; }
    for &exit in &body.exits {
        if exits.contains_key(&exit) { continue; }
        let zero = f.blocks[exit.0 as usize].insts.iter().rev().find(|inst| matches!(inst.op, Op::WriteReg(r, _) if r.0 == object.origin.register));
        if !zero.is_some_and(|inst| matches!(inst.op, Op::WriteReg(_, w) if w == abi.pointer_width)
            && matches!(&inst.args[0], Operand::Imm(k) if k.low_u64() == 0)) { return out; }
        object.origin.nullable = true;
    }
    out.returned = Some(object);
    out
}
