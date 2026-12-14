//! Transient pointer slices of verified L1. A result denotes one definition,
//! not a fresh allocation. Loads retain their program point: a call after a
//! captured vptr cannot change that value by overwriting the object.
use super::*;
use ir_core::provenance::Provenance;
use crate::memory::{Exposures, Interval, Object, Root};

mod alternatives;
mod extent;
pub mod fresh;
mod parameters;
mod stack;

/// Non-excluding object observations, separate from semantic out-writes.
/// Coordinates are native to the exporter until a checked binding places them.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExportFlow {
    pub entry: crate::Pc,
    pub extents: Vec<crate::memory::AccessExtent>,
    pub stamps: Vec<Stamp>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fresh: Option<crate::memory::Freshness>,
}

impl ExportFlow {
    /// Leaf admission can remove a provisional table after the ownership pass.
    pub fn sync_preserved_slots(&mut self) {
        if let Some(e) = self.fresh.as_mut().and_then(|o| o.fresh_except_escaped_to.as_mut()) {
            e.slots_preserved.retain(|off| self.stamps.iter().any(|s| s.offset == *off));
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stamp {
    pub returned: bool,
    pub register: u16,
    pub offset: i64,
    pub table: u64,
    pub writer: crate::Pc,
    pub store: crate::Pc,
    pub stack_frame: bool,
    pub open_call_preservation: bool,
}

/// Missing premises of the conditional value-flow analysis, not target exclusions.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Blocker {
    StackEscapeVeto, UnknownStackExtent, UnknownAddressStore, UnresolvedReceiver,
    MissingCallerBinding, IncompatibleBranchAlternatives, LoopCarriedSummary,
    InterveningCallClobber, UnresolvedParentIdentity, UnmatchedContainerPublication,
    MutableRegistrationLookup, UnvalidatedTablePrefix, ExternalBoundary, BudgetExhausted,
    PartialStackOverwrite, CallbackSlotOverwrite,
}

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

    pub fn shift(mut self, by: i64, width: Width) -> Option<Self> {
        if let Base::Static(base) = self.base {
            // Static coordinates name native addresses, not host integers.
            self.base = Base::Static(if width == Width::B32 {
                u64::from((base as u32).wrapping_add(by as u32))
            } else { base.checked_add_signed(by)? });
        } else if width == Width::B32 {
            self.offset = i64::from((self.offset as i32).wrapping_add(by as i32));
        } else {
            self.offset = self.offset.checked_add(by)?;
        }
        Some(self)
    }
}

pub struct Store {
    pub index: usize,
    pub address: Option<Path>,
    pub address_loss: Option<Blocker>,
    /// Exact local extent even if it is no longer private. This never
    /// establishes a value for a reload through an escaped address.
    pub local: Option<Interval>,
    pub value: Option<Path>,
    /// A narrow ABI pointer word stored from a constant. Not a full-width
    /// register value and therefore never a forwarding or alias proof.
    pub pointer_word: Option<u64>,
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
    pub call_source: Option<Address>,
    pub arguments: Vec<(RegId, Path)>,
    pub target: Option<Path>,
    pub target_loss: Option<(Blocker, At)>,
    pub indirect_call: bool,
    pub unresolved_tail: bool,
    control_word: Option<usize>,
    first_escape: usize,
}

impl Block {
    pub fn argument(&self, reg: RegId) -> Option<Path> {
        self.arguments.iter().find(|(r, _)| *r == reg).map(|&(_, path)| path)
    }

    fn call_setup(&self, trace: &Local<'_>, id: BlockId, start: usize, stack: &Stack, sp: i64) -> bool {
        let abi = trace.abi;
        // Canonical L1 may commit the SP, argument constants, PC and
        // status flags after the memory operation that pushed the PC.
        let pushed = self.control_word.is_some();
        let mut adjusted = false;
        for (i, inst) in trace.f.blocks[id.0 as usize].insts.iter().enumerate().skip(start) {
            if inst.op.is_total_pure() || matches!(inst.op, Op::ReadReg(..)) || self.control_word == Some(i) { continue; }
            let Op::WriteReg(r, w) = inst.op else { return false };
            if r == abi.stack_pointer {
                if adjusted || w != abi.pointer_width || stack.interval(trace, &inst.args[0], w).is_none_or(|cell| cell.end() != sp) {
                    return false;
                }
                adjusted = true;
            } else if (w.bits() != 1 || abi.is_arg_register(r)) && !matches!(inst.args[0], Operand::Imm(_)) {
                return false;
            }
        }
        pushed == adjusted
    }
}

/// Same-width static copy before or after immutable-load folding.
#[derive(Eq, PartialEq)]
pub enum CopySource {
    Memory(u64),
    Literal(u128),
}

/// Absent when the payload is unsupported; overflow is absorbing for the
/// entire destination, including other independently extracted stores.
pub enum Alternatives {
    Complete(Vec<CopySource>),
    Overflow,
}

#[derive(Default)]
pub struct Body {
    pub assumes_private_frame: bool,
    pub extents: Vec<crate::memory::AccessExtent>,
    pub requests: BTreeSet<(Address, RegId)>,
    pub bounded: Vec<(BlockId, RegId, Interval)>,
    pub blocks: Vec<Block>,
    /// Raw load pair per transfer, independent of receiver reconstruction.
    pub dispatches: BTreeMap<BlockId, DispatchRead>,
    pub may_return_pointer: bool,
    pub reads: BTreeMap<At, (Path, Access)>,
    /// The consumer must check the entire source lane is stable.
    pub copies: BTreeMap<At, CopySource>,
    pub alternatives: BTreeMap<At, Alternatives>,
    /// Function-local SSA operands of a scaled address addition. Absent
    /// for loop cursors: a repeated cursor may name a different element.
    pub indexed_addresses: BTreeMap<At, [ValueId; 2]>,
    pub exits: Vec<BlockId>,
    pub results: Vec<(BlockId, RegId, Path)>,
    pub partial_writes: BTreeMap<At, (Option<Address>, Interval)>,
}

#[derive(Clone, Copy)]
pub struct DispatchRead {
    /// A data lane forwarded from the very same SSA cursor as the table
    /// load. This identifies the pair even when the cursor is loop-carried.
    pub data_lane: Option<(RegId, i64, Conditions)>,
    pub target: At,
    pub table: At,
    pub offset: i64,
    pub access: Access,
    pub conditions: Conditions,
}

impl Body {
    /// A later publication cannot turn a previously captured non-frame
    /// object into an alias of a fresh local. In contrast a call result
    /// or load *after* publication could point anywhere in the frame.
    pub fn disjoint_local(&self, store: &Store, base: Base) -> bool {
        store.local.is_some() && match base {
            Base::Entry(_) | Base::Static(_) => true,
            Base::Result(block, _) => self.blocks[block.0 as usize].first_escape == usize::MAX,
            Base::Load(at) => self.blocks[at.block.0 as usize].first_escape > at.index,
        }
    }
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
    reads: BTreeMap<ValueId, (usize, i64)>,
    outgoing: Vec<Exposures>,
    // First unbounded escape in each block. Zero on entry if any path
    // has already exposed an address. Never guess a pointee size.
    exposed: Vec<usize>,
    requests: BTreeSet<(Address, RegId)>,
    bounded: BTreeMap<(BlockId, RegId), Interval>,
}

impl Stack {
    fn recover(trace: &Local<'_>, order: &[BlockId], lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Option<Self> {
        let abi = trace.abi;
        let n = trace.f.blocks.len();
        let mut stack = Self {
            entry: vec![Sp::Unreached; n], reads: BTreeMap::new(),
            outgoing: (0..n).map(|_| Exposures::default()).collect(),
            exposed: vec![usize::MAX; n],
            requests: BTreeSet::new(), bounded: BTreeMap::new(),
        };
        // A forwarded SSA parameter is an equation, not an escape.
        // Its sources must agree, including at a loop fixed point.
        for &id in order {
            for param in &trace.f.blocks[id.0 as usize].params {
                if param.width != abi.pointer_width { continue; }
                stack.reads.insert(param.id, (stack.entry.len(), 0));
                stack.entry.push(Sp::Unreached);
            }
        }
        let mut users = vec![Vec::new(); stack.entry.len()];
        for &id in order {
            let body = &trace.f.blocks[id.0 as usize];
            let mut delta = Some((id.0 as usize, 0i64));
            for inst in &body.insts {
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
            let (origin, mut offset) = delta.map_or((id.0 as usize, None), |(block, n)| (block, Some(n)));
            if matches!(body.term, Term::Call { .. }) {
                offset = offset.and_then(|n| n.checked_add(i64::from(abi.call_return_stack_adjust)));
            }
            for edge in body.term.edges().filter(|edge| taken(&body.term, edge)) {
                users[origin].push((edge.block.0 as usize, offset));
                for (param, arg) in trace.f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                    if let Some(&(dest, _)) = stack.reads.get(&param.id) {
                        if let Some((source, delta)) = trace.stack_address(arg, &stack.reads) {
                            users[source].push((dest, Some(delta)));
                        } else { users[0].push((dest, None)); }
                    }
                }
            }
        }
        let mut pending = vec![0];
        stack.entry[0] = Sp::Exact(0);
        while let Some(i) = pending.pop() {
            for &(dest, delta) in &users[i] {
                let output = match (stack.entry[i], delta) {
                    (Sp::Exact(n), Some(delta)) => n.checked_add(delta)
                        .filter(|&v| abi.pointer_width != Width::B32 || i32::try_from(v).is_ok())
                        .map_or(Sp::Unknown, Sp::Exact),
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
        stack.escapes(trace, order, lookup)?;
        if abi.call_stack_home != 0 || !stack.bounded.is_empty() {
            stack.call_exposures(trace, order)?;
        }
        stack.propagate(trace, order);
        Some(stack)
    }

    fn exit_sp(&self, trace: &Local<'_>, id: BlockId) -> Option<i64> {
        let block = &trace.f.blocks[id.0 as usize];
        let mut end = (id.0 as usize, 0);
        for inst in block.insts.iter().rev() {
            if let Op::WriteReg(reg, width) = inst.op && reg == trace.abi.stack_pointer {
                if width != trace.abi.pointer_width { return None; }
                end = trace.stack_address(&inst.args[0], &self.reads)?;
                break;
            }
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
        }
        let Sp::Exact(sp) = self.entry[end.0] else { return None };
        sp.checked_add(end.1)
    }

    fn interval(&self, trace: &Local<'_>, address: &Operand, width: Width) -> Option<Interval> {
        let (id, displacement) = trace.stack_address(address, &self.reads)?;
        let Sp::Exact(base) = self.entry[id] else { return None };
        Interval::new(base.checked_add(displacement)?, width.bits().div_ceil(8), trace.abi.pointer_width)
    }

    fn frame_region(abi: &Abi<'_>, region: Interval) -> bool {
        let home = i64::from(abi.call_return_stack_adjust);
        region.end() <= 0 || (home > 0 && region.start() >= home && region.end() <= home + i64::from(abi.call_stack_home))
    }

    // The control word of a machine call is not a data publication.
    // Require the fall-through PC, same machine instruction, exact native
    // width and position immediately below the post-return frame floor.
    // This says nothing about accessible extents of arguments; reload()
    // still visits the actual store and never forwards across an escape.
    fn control_word(&self, trace: &Local<'_>, at: At, region: Interval, sources: &Provenance) -> bool {
        let body = &trace.f.blocks[at.block.0 as usize];
        let Term::Call { continuation, .. } = &body.term else { return false };
        let abi = trace.abi;
        if i64::from(abi.call_return_stack_adjust) != i64::from(abi.pointer_width.bits() / 8)
            || self.entry[continuation.block.0 as usize] != Sp::Exact(region.end()) || region.end() > 0 {
            return false;
        }
        let Some(term) = sources.get(&Site::Term(at.block)) else { return false };
        let [call] = term.as_ref() else { return false };
        let Operand::Imm(pc) = &body.insts[at.index].args[1] else { return false };
        !call.bytes.is_empty() && call.address.pc.checked_add(call.bytes.len() as u64) == Some(pc.low_u64())
            && sources.get(&Site::Inst(at.block, at.index)) == Some(term)
    }

    fn private(&self, abi: &Abi<'_>, at: At, region: Interval) -> Result<(), Blocker> {
        if self.outgoing[at.block.0 as usize].intersects(region) { return Err(Blocker::StackEscapeVeto); }
        if at.index >= self.exposed[at.block.0 as usize] { return Err(Blocker::UnknownStackExtent); }
        Self::frame_region(abi, region).then_some(()).ok_or(Blocker::UnknownStackExtent)
    }
}

impl Local<'_> {
    fn defining(&self, arg: &Operand) -> Option<&ir_core::ast::Inst> {
        let Operand::Value(id) = arg else { return None };
        let &(block, index) = self.defs.get(id)?;
        let inst = &self.f.blocks[block.0 as usize].insts[index];
        (inst.results.first()?.id == *id).then_some(inst)
    }

    fn stack_address<'a>(&'a self, mut arg: &'a Operand, reads: &BTreeMap<ValueId, (usize, i64)>) -> Option<(usize, i64)> {
        let mut offset = 0i64;
        for _ in 0..16 {
            if let Operand::Value(id) = arg && let Some(&(origin, base)) = reads.get(id) {
                return Some((origin, base.checked_add(offset)?));
            }
            let inst = self.defining(arg)?;
            let (base, imm) = match (&inst.op, inst.args.as_slice()) {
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

impl Local<'_> {
    /// A pair must have one observation epoch. Check the original IR,
    /// including private stores elided from the sparse catalog. Crossing a
    /// block could cross a call or re-enter a loop with a different cursor.
    fn coherent_lanes(&self, data: At, table: At) -> bool {
        if data.block != table.block || data.index >= table.index { return false; }
        let ops = &self.f.blocks[data.block.0 as usize].insts;
        [data, table].iter().all(|at| matches!(ops[at.index].op, Op::ReadMem(a)
            if a.width == self.abi.pointer_width && a.endian == Endian::Little))
            && ops[data.index+1..table.index].iter().all(|i| i.op.is_total_pure()
                || matches!(i.op, Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_)))
    }
}

struct Slice<'s, 'f> {
    trace: &'s Local<'f>,
    stack: Option<&'s Stack>,
    reads: BTreeMap<At, (Path, Access)>,
    indexed_addresses: BTreeMap<At, [ValueId; 2]>,
    work: usize,
    stop_at_load: bool,
    loss: Option<(Blocker, At)>,
}

impl Slice<'_, '_> {
    /// Stop at each pointer load. Never use these paths in ordinary
    /// resolution: only an exact forward certificate can bind the receiver.
    fn dispatch(&mut self, target: &Operand, id: BlockId) -> Option<DispatchRead> {
        let target = self.operand(target, id, 24, false)?;
        let Base::Load(at) = target.base else { return None };
        if target.offset != 0 || target.index.stride != 0 { return None; }
        let inst = &self.trace.f.blocks[at.block.0 as usize].insts[at.index];
        let Op::ReadMem(access) = inst.op else { return None };
        let address = self.operand(&inst.args[0], at.block, 24, false)?;
        let Base::Load(table) = address.base else { return None };
        if address.index.stride != 0 { return None; }
        let mut conditions = target.conditions;
        conditions.include(address.conditions);
        let data_lane = self.data_lane(table, id);
        Some(DispatchRead { target: at, table, offset: address.offset, access, conditions, data_lane })
    }

    fn data_lane(&mut self, table: At, block: BlockId) -> Option<(RegId, i64, Conditions)> {
        let t = self.trace;
        let width = t.abi.pointer_width;
        let field = |at: At| {
            let inst = &t.f.blocks[at.block.0 as usize].insts[at.index];
            let [Operand::Value(id)] = inst.args.as_slice() else { return None };
            if let Some(add) = t.defining(&inst.args[0]) {
                if matches!(add.op, Op::ReadReg(r, _) if r == t.abi.stack_pointer) { return None; }
                if let (Op::Binary(Binary::Add), [Operand::Value(base), Operand::Imm(k)]) = (&add.op, add.args.as_slice())
                    && k.width() == width {
                    return Some((*base, k.low_u64() as i64));
                }
            }
            Some((*id, 0))
        };
        let (base, offset) = field(table)?;
        let data = offset.checked_sub(i64::from(width.bits()/8))?;
        let &reg = t.abi.args.first()?;
        let path = self.register(At::end(block), reg, 24, false)?;
        let Base::Load(at) = path.base else { return None };
        (path.offset == 0 && path.index.stride == 0 && field(at) == Some((base, data))
            && t.coherent_lanes(at, table)).then_some((reg, data, path.conditions))
    }

    fn spend(&mut self, n: usize) -> Option<()> {
        self.work = self.work.saturating_sub(n);
        (self.work != 0).then_some(())
    }

    fn register(&mut self, at: At, reg: RegId, depth: u8, nullable: bool) -> Option<Path> {
        let t = self.trace;
        if depth == 0 || reg == t.abi.stack_pointer {
            self.loss = Some((if depth == 0 { Blocker::BudgetExhausted } else { Blocker::UnknownStackExtent }, at));
            return None;
        }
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
                if combine(&mut found, value, nullable).is_none() {
                    self.loss = Some((Blocker::IncompatibleBranchAlternatives, at));
                    return None;
                }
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
                        if !t.abi.callee_saved.contains(&reg) {
                            self.loss = Some((Blocker::InterveningCallClobber, At::end(prev)));
                            return None;
                        }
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

    fn operand(&mut self, value: &Operand, use_block: BlockId, depth: u8, nullable: bool) -> Option<Path> {
        self.spend(1)?;
        let t = self.trace;
        let width = t.abi.pointer_width;
        if depth == 0 { self.loss = Some((Blocker::BudgetExhausted, At::end(use_block))); return None; }
        if let Operand::Imm(k) = value {
            return (k.width() == width).then(|| Path::new(Base::Static(k.low_u64())));
        }
        let Operand::Value(id) = value else { return None };
        let Some(&(block, index)) = t.defs.get(id) else {
            return self.parameter(*id, depth - 1, nullable, false);
        };
        let at = At { block, index };
        let inst = &t.f.blocks[block.0 as usize].insts[index];
        if inst.results.first()?.id != *id || inst.results[0].width != width { return None; }
        match (&inst.op, inst.args.as_slice()) {
            (Op::ReadReg(reg, _), []) => self.register(at, *reg, depth - 1, nullable),
            (Op::ReadMem(access), [address]) => {
                if access.endian != Endian::Little || access.width != width { return None; }
                if self.stop_at_load { return Some(Path::new(Base::Load(at))); }
                if let Some(stack) = self.stack && let Some(region) = stack.interval(t, address, width) {
                    if let Err(reason) = stack.private(t.abi, at, region) {
                        self.loss = Some((reason, at));
                        return None;
                    }
                    return self.reload(at, region, depth - 1, nullable);
                }
                if !self.reads.contains_key(&at) {
                    let path = if let Operand::Value(id) = address && !t.defs.contains_key(id) {
                        self.parameter(*id, depth - 1, false, true)?
                    } else { self.address(address, at, depth - 1)? };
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
                self.operand(base, block, depth - 1, false)?.shift(delta, width)
            }
            _ => None,
        }
    }

    fn address(&mut self, value: &Operand, at: At, depth: u8) -> Option<Path> {
        if let Some(path) = self.operand(value, at.block, depth, false) { return Some(path); }
        if depth == 0 { return None; }
        let inst = self.trace.defining(value)?;
        let (Op::Binary(Binary::Add), [a, b]) = (&inst.op, inst.args.as_slice()) else { return None };
        let (base, index) = match self.trace.subscript(b) {
            Some(index) => (a, index),
            None => (b, self.trace.subscript(a)?),
        };
        let path = self.operand(base, at.block, depth - 1, false)?;
        let identity = match (a, b, value) {
            (Operand::Value(x), Operand::Value(y), _) => [*x.min(y), *x.max(y)],
            (_, _, Operand::Value(id)) => [*id, *id],
            _ => return None,
        };
        self.indexed_addresses.insert(at, identity);
        Some(Path { index, ..path })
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
pub fn collect(f: &Function, abi: &Abi<'_>, contract: FrameContract, sources: &Provenance,
    lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Option<Body> {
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
    let stack = if contract == FrameContract::AbiPrivateLocals { Stack::recover(&trace, &order, lookup) } else { None };
    let mut slice = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
        indexed_addresses: BTreeMap::new(), work: 1 << 19, loss: None, stop_at_load: false };
    let mut out = Body { extents: extent::extents(&trace), ..Default::default() };
    let mut alternatives_fuel = 1 << 14;
    out.blocks.resize_with(f.blocks.len(), Block::default);
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !reached[n] { continue; }
        let block = &mut out.blocks[n];
        block.first_escape = stack.as_ref().map_or(0, |s| s.exposed[n]);
        for (index, inst) in b.insts.iter().enumerate() {
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { block.clobber.get_or_insert(index); }
            let Op::WriteMem(access) = inst.op else { continue };
            let site = Site::Inst(id, index);
            let interval = stack.as_ref().and_then(|s| s.interval(&trace, &inst.args[0], access.width));
            let at = At { block: id, index };
            let region = interval.zip(stack.as_ref()).map(|(r, s)| s.private(abi, at, r));
            let control = matches!(region, Some(Ok(()) | Err(Blocker::UnknownStackExtent)))
                && access.width == abi.pointer_width && access.endian == Endian::Little
                && interval.zip(stack.as_ref()).is_some_and(|(r, s)| s.control_word(&trace, at, r, sources));
            if control { block.control_word = Some(index); }
            if region == Some(Ok(())) || control {
                out.assumes_private_frame = true;
                continue;
            }
            slice.loss = None;
            let address = slice.address(&inst.args[0], at, 24);
            let address_loss = region.and_then(Result::err).or_else(|| slice.loss.map(|(reason, _)| reason));
            // A forward proof may identify the destination even when the
            // backward slice stopped at an out-parameter load.
            let value = if access.width == abi.pointer_width
                && (address.is_some() || matches!(inst.args[1], Operand::Imm(_))) {
                slice.operand(&inst.args[1], id, 24, false)
            } else { None };
            let field = matches!(address, Some(Path { base: Base::Static(_) | Base::Entry(_), .. }));
            if field && access.width.bits().is_multiple_of(abi.pointer_width.bits()) && access.endian == Endian::Little {
                if alternatives_fuel == 0 {
                    out.alternatives.insert(at, Alternatives::Overflow);
                } else if value.is_none() && !matches!(inst.args[1], Operand::Imm(_))
                    && let Some(sources) = trace.alternatives(&inst.args[1], access.width, &mut alternatives_fuel) {
                    out.alternatives.insert(at, sources);
                }
            }
            let pointer_word = match abi.pointer_displacement {
                arch_common::PointerDisplacement::SignExtended(word) if access.width == word => {
                    let raw = match &inst.args[1] {
                        Operand::Imm(bits) => Some(bits.low_u64()),
                        operand => trace.defining(operand).and_then(|op| match (&op.op, op.args.as_slice()) {
                            (Op::Trunc(_) | Op::Extract { lo: 0, .. }, [Operand::Imm(bits)]) => Some(bits.low_u64()),
                            _ => None,
                        }),
                    };
                    let shift = 64 - word.bits();
                    raw.map(|v| (((v << shift) as i64) >> shift) as u64)
                }
                arch_common::PointerDisplacement::Native | arch_common::PointerDisplacement::SignExtended(_) => None,
            };
            if field && let Some(read) = trace.defining(&inst.args[1])
                && let Op::ReadMem(src) = read.op && src.width == access.width && src.endian == access.endian
                && let [Operand::Imm(base)] = read.args.as_slice() && base.width() == abi.pointer_width
            {
                out.copies.insert(at, CopySource::Memory(base.low_u64()));
            } else if field && access.width.bits() > abi.pointer_width.bits() && access.width.bits() <= 128
                && let Operand::Imm(bits) = &inst.args[1] && bits.width() == access.width
            {
                let high = bits.as_biguint().and_then(|b| b.iter_u64_digits().nth(1)).unwrap_or_default();
                out.copies.insert(at, CopySource::Literal(u128::from(high) << 64 | u128::from(bits.low_u64())));
            }
            let source = sources.get(&site).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            let local = interval.filter(|&r| Stack::frame_region(abi, r) && region == Some(Err(Blocker::UnknownStackExtent)));
            out.assumes_private_frame |= local.is_some();
            block.stores.push(Store { index, address, address_loss, local, value, pointer_word, access, source });
        }
        if matches!(b.term, Term::IndirectJump { .. })
            && let Some(bundle) = sources.get(&Site::Term(id))
            && let [single] = bundle.as_ref()
        {
            block.machine_exit = Some(single.address);
        }
        if block.machine_exit.is_some() || matches!(b.term, Term::Return(_)) {
            out.exits.push(id);
            if let Some(&reg) = abi.results.first() {
                out.may_return_pointer |= b.insts.iter().rev().find(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg)
                    || MemoryContract::Normal.register_effect(&i.op) == RegisterEffect::Clobber)
                    .is_none_or(|i| matches!(i.op, Op::WriteReg(_, w) if w == abi.pointer_width)
                        && matches!(i.args[0], Operand::Value(_)));
            }
            for &reg in abi.results {
                if let Some(result) = slice.register(At::end(id), reg, 24, true) { out.results.push((id, reg, result)); }
            }
        }
        if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &b.term {
            block.callee = destination(&b.term);
            block.call_source = sources.get(&Site::Term(id)).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            if block.callee.is_none() {
                block.indirect_call = matches!(b.term, Term::Call { .. });
                block.unresolved_tail = matches!(b.term, Term::IndirectJump { .. }) && block.machine_exit.is_none();
                slice.loss = None;
                block.target = slice.operand(target, id, 24, false);
                if block.target.is_none() { block.target_loss = slice.loss; }
                if let Some((Blocker::PartialStackOverwrite, at)) = block.target_loss {
                    let inst = &f.blocks[at.block.0 as usize].insts[at.index];
                    let Op::WriteMem(access) = inst.op else { unreachable!("stack overwrite") };
                    let region = stack.as_ref()?.interval(&trace, &inst.args[0], access.width)?;
                    let source = sources.get(&Site::Inst(at.block, at.index)).and_then(|bundle| match bundle.as_ref() {
                        [single] => Some(single.address), _ => None,
                    });
                    out.partial_writes.insert(at, (source, region));
                }
            }
            // Independent fuel: an unsupported receiver must not change
            // the ordinary slice or consume its remaining budget.
            let mut raw = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
                indexed_addresses: BTreeMap::new(), work: 4096, loss: None, stop_at_load: true };
            if let Some(read) = raw.dispatch(target, id) { out.dispatches.insert(id, read); }
            if block.callee.is_none() && block.target.is_some() && let Some(&first) = abi.args.first()
                && !out.dispatches.get(&id).is_some_and(|r| r.data_lane.is_some()) {
                // Capture the data lane separately. Never let a failed optional
                // slice exhaust the budget for an ordinary transfer.
                let mut lane = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
                    indexed_addresses: BTreeMap::new(), work: 2048, loss: None, stop_at_load: false };
                if let Some(data) = lane.register(At::end(id), first, 24, false) {
                    let coherent = match data.base {
                        Base::Load(d) => block.target.is_some_and(|target| matches!(target.base, Base::Load(at)
                            if slice.reads.get(&at).is_some_and(|(path, _)| matches!(path.base, Base::Load(t) if trace.coherent_lanes(d, t))))),
                        Base::Entry(_) => true,
                        Base::Static(_) | Base::Result(..) => false,
                    };
                    if coherent { block.arguments.push((first, data)); }
                    slice.reads.append(&mut lane.reads);
                    slice.indexed_addresses.append(&mut lane.indexed_addresses);
                }
            }
            if block.callee.is_some() {
                for &reg in abi.args {
                    if let Some(arg) = slice.register(At::end(id), reg, 24, false) { block.arguments.push((reg, arg)); }
                }
            }
        }
        if slice.work == 0 { return None; }
    }
    out.reads = slice.reads;
    out.indexed_addresses = slice.indexed_addresses;
    if let Some(stack) = stack {
        out.requests = stack.requests;
        out.bounded = stack.bounded.into_iter().map(|((id, reg), region)| (id, reg, region)).collect();
        out.assumes_private_frame |= !out.bounded.is_empty();
    }
    for (b, parents) in out.blocks.iter_mut().zip(trace.pred) { b.predecessors = parents; }
    Some(out)
}
