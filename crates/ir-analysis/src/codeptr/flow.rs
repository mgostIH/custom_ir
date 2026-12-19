//! Transient pointer slices of verified L1. A result denotes one definition,
//! not a fresh allocation. Loads retain their program point: a call after a
//! captured vptr cannot change that value by overwriting the object.
use super::*;
use ir_core::provenance::Provenance;
use crate::memory::{Exposures, Interval, Object, Root, checked_coordinate, displaced, may_derive, signed};

mod alternatives;
mod arms;
pub use arms::{InstalledReturn, ReturnArm, Generation, ReturnPath};
mod diagnostic;
pub use diagnostic::{BudgetKind, FactoryRejection, FlowRejection};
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
    /// An observed non-null return path, never a declaration of exclusivity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub installed: Option<InstalledReturn>,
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
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Blocker {
    StackEscapeVeto, UnknownStackExtent, UnknownAddressStore, UnresolvedReceiver,
    MissingCallerBinding, IncompatibleBranchAlternatives, LoopCarriedSummary,
    InterveningCallClobber, UnresolvedParentIdentity, UnmatchedContainerPublication,
    MutableRegistrationLookup, UnvalidatedTablePrefix, ExternalBoundary, BudgetExhausted,
    PartialStackOverwrite, CallbackSlotOverwrite,
    Reentered, UnsupportedWidth, NoBody,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct At {
    pub block: BlockId,
    pub index: usize,
}

impl At {
    pub fn end(block: BlockId) -> Self { Self { block, index: usize::MAX } }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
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

    /// Rebase a returned coordinate in the caller. A load through a static
    /// cursor consumes the one allowed indirection, never a second field.
    /// Both the writer search and independent proof replay use this algebra.
    pub fn returned(self, input: Option<Self>, offset: i64, field: Option<i64>, width: Width) -> Option<(Self, Option<i64>)> {
        match (self.base, input) {
            (Base::Static(_), None) => Some((self.shift(offset, width)?, field)),
            (Base::Entry(_), Some(arg)) => Some((arg.shift(self.offset.checked_add(offset)?, width)?, field)),
            (Base::Load(_), Some(source)) if field.is_none() && matches!(source.base, Base::Static(_)) =>
                Some((source, Some(self.offset.checked_add(offset)?))),
            _ => None,
        }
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

/// Local failure metadata travels with the slice, not the serialized blocker.
#[derive(Clone, Copy, Debug)]
pub enum SliceFailure {
    Blocked(Blocker),
    Budget(BudgetKind),
}

impl From<Blocker> for SliceFailure {
    fn from(reason: Blocker) -> Self { Self::Blocked(reason) }
}

impl SliceFailure {
    pub fn parts(self) -> (Blocker, Option<BudgetKind>) {
        match self {
            Self::Blocked(reason) => (reason, None),
            Self::Budget(tag) => (Blocker::BudgetExhausted, Some(tag)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StackRejection {
    pub reason: FactoryRejection,
    pub interval: Option<Interval>,
    pub seed: Option<Address>,
}

pub struct Store {
    pub index: usize,
    pub address: Option<Path>,
    pub address_loss: Option<(SliceFailure, At)>,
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
    pub target_loss: Option<(SliceFailure, At)>,
    pub indirect_call: bool,
    pub unresolved_tail: bool,
    control_word: Option<usize>,
    first_escape: usize,
}

impl Block {
    /// Store order is instruction order. The observation itself is excluded.
    pub fn stores_before(&self, index: usize) -> &[Store] {
        &self.stores[..self.stores.partition_point(|s| s.index < index)]
    }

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
    /// An actual must place this entire read in aligned immutable memory.
    Parameter { path: Path, read: At, align: u16 },
}

/// Absent when the payload is unsupported; overflow is absorbing for the
/// entire destination, including other independently extracted stores.
pub enum Alternatives {
    Complete(Vec<CopySource>),
    Overflow,
}

#[derive(Default)]
pub struct Body {
    /// Premises of the sparse catalog, including omitted private stores.
    pub frame_conditions: Conditions,
    pub extents: Vec<crate::memory::AccessExtent>,
    pub requests: BTreeSet<(Address, RegId)>,
    pub bounded: Vec<(BlockId, RegId, Interval)>,
    pub blocks: Vec<Block>,
    /// Raw load pair per transfer, independent of receiver reconstruction.
    pub dispatches: BTreeMap<BlockId, DispatchRead>,
    /// Diagnostic projections for nullable receiver loads and guarded returns.
    pub conditional: BTreeMap<At, Path>,
    pub direct_tails: Vec<BlockId>,
    /// ABI argument area, keyed by byte displacement from *callee* entry SP.
    /// These are observations only; never feed them to a private reload.
    pub stack_targets: BTreeMap<BlockId, (i64, Conditions)>,
    pub stack_writers: Vec<StackWriter>,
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
    /// Exact, disjoint incoming paths for potential installed-table returns.
    pub return_paths: Vec<ReturnPath>,
    /// Exact pointer equality on the zero edge, not a fact at the join.
    pub null_edges: BTreeMap<(BlockId,BlockId),Base>,
    pub partial_writes: BTreeMap<At, (Option<Address>, Interval)>,
    pub stack_rejections: BTreeMap<At, StackRejection>,
    pub stack_recovery_failure: Option<FactoryRejection>,
}

pub fn stack_argument(abi: &Abi<'_>, offset: i64) -> bool {
    let start = i64::from(abi.call_return_stack_adjust) + i64::from(abi.call_stack_home);
    let word = i64::from(abi.pointer_width.bits() / 8);
    (start..start + 64 * word).contains(&offset) && (offset - start) % word == 0
}

pub struct StackWriter {
    pub callee: Address,
    pub offset: i64,
    pub at: At,
    pub source: Address,
    pub target: Address,
}

#[derive(Clone, Copy)]
pub struct DispatchRead {
    pub context: Option<ContextId>,
    /// The table address and the actual receiver are the identical SSA
    /// operand, independently of any nullable projection of their value.
    pub same_receiver: bool,
    /// A data lane forwarded from the very same SSA cursor as the table
    /// load. This identifies the pair even when the cursor is loop-carried.
    pub data_lane: Option<(RegId, i64, Conditions)>,
    pub target: At,
    pub table: At,
    pub offset: i64,
    pub access: Access,
    pub conditions: Conditions,
}

impl DispatchRead {
    /// A raw two-load cursor has no extension: Slice::operand accepts only
    /// native reads, copies and unextended pointer arithmetic. Bind the PC
    /// *and* consuming mode, never the PC alone.
    pub fn accepts(&self, table: u64, target: Address, width: Width) -> bool {
        self.context == Some(target.context) && dispatch_word(table, self.offset, self.access, (width.bits(),false)).is_some()
    }
}

/// Common admission for both raw and reconstructed dispatches.
pub fn dispatch_word(table: u64, offset: i64, access: Access, (bits,big_endian): (u16,bool)) -> Option<u64> {
    let slot = table.checked_add_signed(offset)?;
    let bytes = match bits { 32 => 4, 64 => 8, _ => return None };
    (access.width.bits() == bits && (access.endian == Endian::Big) == big_endian && offset >= 0
        && (offset as u64).is_multiple_of(bytes) && slot.is_multiple_of(u64::from(access.align.max(1)))
        && u128::from(slot) + u128::from(bytes) <= 1u128 << bits).then_some(slot)
}

impl Body {
    /// A static result or load may be used as an identity only if there is
    /// no path from the definition back to itself. Loops downstream of the
    /// definition are fine: all iterations then see the very same value.
    pub fn single_instance(&self, def: BlockId, budget: &mut usize) -> Option<()> {
        let mut pending = vec![def];
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) { continue; }
            let parents = &self.blocks[id.0 as usize].predecessors;
            *budget = budget.checked_sub(1 + parents.len())?;
            if parents.contains(&def) { return None; }
            pending.extend_from_slice(parents);
        }
        Some(())
    }

    pub fn returning_paths(&self) -> Option<impl Iterator<Item = BlockId> + '_> {
        (!self.blocks.iter().any(|b| b.unresolved_tail))
            .then(|| self.exits.iter().chain(&self.direct_tails).copied())
    }

    /// A later publication cannot turn a previously captured non-frame
    /// object into an alias of a fresh local. In contrast a call result
    /// or load *after* publication could point anywhere in the frame.
    pub fn disjoint_local(&self, store: &Store, base: Base) -> bool {
        store.local.is_some() && self.frame_disjoint(base)
    }

    pub fn frame_disjoint(&self, base: Base) -> bool {
        match base {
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

// Equal deltas join by unioning the preservation premise. A conflicting
// coordinate loses the proof, even if one arm was unconditional.
#[derive(Clone, Copy, PartialEq)]
enum Sp { Unreached, Exact(i64, bool), Unknown }

struct Stack {
    entry: Vec<Sp>,
    reads: BTreeMap<ValueId, (usize, i64)>,
    outgoing: Vec<Exposures>,
    // First unbounded escape in each block. Zero on entry if any path
    // has already exposed an address. Never guess a pointee size.
    exposed: Vec<usize>,
    exposure_seed: Vec<Option<At>>,
    requests: BTreeSet<(Address, RegId)>,
    bounded: BTreeMap<(BlockId, RegId), Interval>,
}

impl Stack {
    fn recover(trace: &Local<'_>, order: &[BlockId], lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Result<Self, FactoryRejection> {
        let abi = trace.abi;
        let n = trace.f.blocks.len();
        let mut stack = Self {
            entry: vec![Sp::Unreached; n], reads: BTreeMap::new(),
            outgoing: (0..n).map(|_| Exposures::default()).collect(),
            exposed: vec![usize::MAX; n],
            exposure_seed: vec![None; n],
            requests: BTreeSet::new(), bounded: BTreeMap::new(),
        };
        // One equation lane per register that can receive an affine value.
        // Lane zero is SP; all other registers are unknown on function entry.
        let mut lanes = BTreeMap::from([(abi.stack_pointer, 0)]);
        for &id in order {
            let body = &trace.f.blocks[id.0 as usize];
            for inst in &body.insts {
                if let Op::WriteReg(reg, width) = inst.op && width == abi.pointer_width
                    && matches!(inst.args[0], Operand::Value(_)) {
                    let lane = lanes.len();
                    lanes.entry(reg).or_insert(lane);
                }
            }
        }
        let count = n.checked_mul(lanes.len()).filter(|&k| k <= 1 << 18).ok_or(FactoryRejection::StackRegisterFuel)?;
        stack.entry.resize(count, Sp::Unreached);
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
        for lane in 1..lanes.len() { users[0].push((lane * n, None)); }
        for param in &trace.f.blocks[0].params {
            if let Some(&(dest, _)) = stack.reads.get(&param.id) { users[0].push((dest, None)); }
        }
        let mut regs = vec![None; lanes.len()];
        for &id in order {
            let body = &trace.f.blocks[id.0 as usize];
            for (lane, reg) in regs.iter_mut().enumerate() { *reg = Some((lane * n + id.0 as usize, 0)); }
            for inst in &body.insts {
                if let Op::ReadReg(reg, width) = inst.op && width == abi.pointer_width
                    && let Some(&lane) = lanes.get(&reg) && let Some(offset) = regs[lane] {
                    stack.reads.insert(inst.results[0].id, offset);
                } else if let Op::WriteReg(reg, width) = inst.op && let Some(&lane) = lanes.get(&reg) {
                    regs[lane] = if width == abi.pointer_width {
                        trace.stack_address(&inst.args[0], &stack.reads)
                    } else { None };
                } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    regs.fill(None);
                }
            }
            if matches!(body.term, Term::Call { .. }) {
                for (&reg, &lane) in &lanes {
                    if reg == abi.stack_pointer {
                        regs[lane] = regs[lane].and_then(|(src, off)|
                            Some((src, off.checked_add(i64::from(abi.call_return_stack_adjust))?)));
                    } else if !abi.callee_saved.contains(&reg) { regs[lane] = None; }
                }
            }
            for edge in body.term.edges().filter(|edge| taken(&body.term, edge)) {
                for (lane, &source) in regs.iter().enumerate() {
                    let dest = lane * n + edge.block.0 as usize;
                    if let Some((origin, delta)) = source {
                        let saved = lane != 0 && matches!(body.term, Term::Call { .. });
                        users[origin].push((dest, Some((delta, saved))));
                    }
                    else { users[0].push((dest, None)); }
                }
                for (param, arg) in trace.f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                    if let Some(&(dest, _)) = stack.reads.get(&param.id) {
                        if let Some((source, delta)) = trace.stack_address(arg, &stack.reads) {
                            users[source].push((dest, Some((delta, false))));
                        } else { users[0].push((dest, None)); }
                    }
                }
            }
        }
        let mut pending = vec![0];
        stack.entry[0] = Sp::Exact(0, false);
        while let Some(i) = pending.pop() {
            for &(dest, delta) in &users[i] {
                let output = match (stack.entry[i], delta) {
                    (Sp::Exact(n, prior), Some((delta, saved))) => checked_coordinate(n, delta, abi.pointer_width)
                        .map_or(Sp::Unknown, |v| Sp::Exact(v, prior || saved)),
                    _ => Sp::Unknown,
                };
                let old = stack.entry[dest];
                let joined = match (old, output) {
                    (Sp::Unreached, value) => value,
                    (Sp::Exact(a, x), Sp::Exact(b, y)) if a == b => Sp::Exact(a, x || y),
                    _ => Sp::Unknown,
                };
                if old == joined { continue; }
                stack.entry[dest] = joined;
                pending.push(dest);
            }
        }
        stack.reads.retain(|_, (id, _)| matches!(stack.entry[*id], Sp::Exact(..)));
        // The continuation SP includes call_return_stack_adjust. Even
        // with no explicit address argument, the callee can return a
        // pointer into its home area. A conflicting join loses the proof.
        stack.escapes(trace, order, lookup).ok_or(FactoryRejection::StackEscapeFuel)?;
        if abi.call_stack_home != 0 || !stack.bounded.is_empty() {
            stack.call_exposures(trace, order)?;
        }
        stack.propagate(trace, order);
        Ok(stack)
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
        let Sp::Exact(sp, false) = self.entry[end.0] else { return None };
        sp.checked_add(end.1)
    }

    fn coordinate(&self, trace: &Local<'_>, address: &Operand, width: Width) -> Option<(Interval, bool)> {
        let (id, displacement) = trace.stack_address(address, &self.reads)?;
        let Sp::Exact(base, saved) = self.entry[id] else { return None };
        let cell = Interval::slot(base, displacement, width, trace.abi.pointer_width)?;
        Some((cell, saved))
    }

    // Exact proofs (notably freshness) cannot assume an open call saved FP.
    fn interval(&self, trace: &Local<'_>, address: &Operand, width: Width) -> Option<Interval> {
        let (cell, saved) = self.coordinate(trace, address, width)?;
        (!saved).then_some(cell)
    }

    fn argument_offset(abi: &Abi<'_>, region: Interval, sp: i64) -> Option<i64> {
        let offset = region.start().checked_sub(sp)?;
        (region.end() - region.start() == i64::from(abi.pointer_width.bits() / 8)
            && stack_argument(abi,offset)).then_some(offset)
    }

    /// An observation (not a must-value) needs at least one complete path
    /// carrying the entry word. Stop each path at a possible kill, including
    /// partial writes, calls, and writes whose address cannot be placed.
    fn entry_reaches(&self, trace: &Local<'_>, load: At, cell: Interval) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = vec![load];
        let mut fuel = 4096usize;
        'paths: while let Some(at) = pending.pop() {
            if !seen.insert(at) { continue; }
            let b = &trace.f.blocks[at.block.0 as usize];
            if at.index == usize::MAX && matches!(b.term, Term::Call { .. }) { continue; }
            let parents = &trace.pred[at.block.0 as usize];
            let end = at.index.min(b.insts.len());
            let Some(left) = fuel.checked_sub(1 + end + parents.len()) else { return false };
            fuel = left;
            for inst in &b.insts[..end] {
                if let Op::WriteMem(write) = inst.op {
                    if self.interval(trace, &inst.args[0], write.width).is_none_or(|other| cell.overlaps(other)) {
                        continue 'paths;
                    }
                } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    continue 'paths;
                }
            }
            if at.block == BlockId(0) { return true; }
            pending.extend(parents.iter().copied().map(At::end));
        }
        false
    }

    fn frame_region(abi: &Abi<'_>, region: Interval) -> bool {
        region.end() <= 0 || region.incoming_home(abi)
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
            || self.entry[continuation.block.0 as usize] != Sp::Exact(region.end(), false) || region.end() > 0 {
            return false;
        }
        let Some(term) = sources.get(&Site::Term(at.block)) else { return false };
        let [call] = term.as_ref() else { return false };
        let Operand::Imm(pc) = &body.insts[at.index].args[1] else { return false };
        !call.bytes.is_empty() && call.address.pc.checked_add(call.bytes.len() as u64) == Some(pc.low_u64())
            && sources.get(&Site::Inst(at.block, at.index)) == Some(term)
    }

    fn private_failure(&self, abi: &Abi<'_>, at: At, region: Interval) -> Option<(Blocker, FactoryRejection)> {
        if self.outgoing[at.block.0 as usize].intersects(region) { return Some((Blocker::StackEscapeVeto, FactoryRejection::Exposed)); }
        if at.index >= self.exposed[at.block.0 as usize] { return Some((Blocker::UnknownStackExtent, FactoryRejection::Exposed)); }
        (!Self::frame_region(abi, region)).then_some((Blocker::UnknownStackExtent, FactoryRejection::OutsideFrame))
    }

    fn private(&self, abi: &Abi<'_>, at: At, region: Interval) -> Result<(), Blocker> {
        self.private_failure(abi, at, region).map_or(Ok(()), |(blocker, _)| Err(blocker))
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
            offset = displaced(offset, &inst.op, imm.width(), imm.low_u64())?;
            arg = base;
        }
        None
    }

    // A word rotation by the address's low byte offset is the identity
    // only after the actual proves natural alignment. Never strip it in
    // ordinary paths, which can still denote unaligned writable memory.
    fn copied_load(&self, value: &Operand) -> Option<(At, Access, &Operand)> {
        let inst = self.defining(value)?;
        let value = if let (Op::Binary(Binary::Ror), [word, shift]) = (&inst.op, inst.args.as_slice()) {
            let shift = self.defining(shift)?;
            let (Op::Binary(Binary::Shl), [low, Operand::Imm(bits)]) = (&shift.op, shift.args.as_slice()) else { return None };
            let low = self.defining(low)?;
            let (Op::Binary(Binary::And), [addr, Operand::Imm(mask)]) = (&low.op, low.args.as_slice()) else { return None };
            let load = self.defining(word)?;
            if bits.low_u64() != 3 || mask.low_u64() != 3 || load.results[0].width != Width::B32
                || load.args.first() != Some(addr) { return None; }
            word
        } else { value };
        let Operand::Value(id) = value else { return None };
        let &(block, index) = self.defs.get(id)?;
        let load = &self.f.blocks[block.0 as usize].insts[index];
        let Op::ReadMem(access) = load.op else { return None };
        Some((At { block, index }, access, &load.args[0]))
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

#[derive(Clone, Copy, PartialEq)]
enum LoadMode {
    /// A dispatch candidate needs the identity of the raw load pair.
    Raw,
    /// Alias dependencies must forward private spills; a non-stack load is
    /// a distinct root even if its own addressing expression is not bounded.
    Identity,
    Addressed,
}

struct Slice<'s, 'f> {
    trace: &'s Local<'f>,
    stack: Option<&'s Stack>,
    reads: BTreeMap<At, (Path, Access)>,
    indexed_addresses: BTreeMap<At, [ValueId; 2]>,
    work: usize,
    loads: LoadMode,
    guarded_edges: bool,
    route: &'s [BlockId],
    loss: Option<(SliceFailure, At)>,
}

impl Slice<'_, '_> {
    // Limit a single query independently of its siblings. Debit only
    // consumed work, with separate deterministic pools by query class so
    // even a function full of difficult stores cannot starve transfers.
    fn query<T>(&mut self, pool: &mut usize, at: At, run: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let allowance = (*pool).min(1 << 15);
        self.work = allowance;
        self.loss = None;
        let result = if allowance == 0 { None } else { run(self) };
        *pool -= allowance - self.work;
        if self.work == 0 {
            self.loss = Some((SliceFailure::Budget(BudgetKind::SliceFuel), at));
            None
        } else { result }
    }

    /// Stop at each pointer load. Never use these paths in ordinary
    /// resolution: only an exact forward certificate can bind the receiver.
    fn dispatch(&mut self, target: Path, id: BlockId) -> Option<DispatchRead> {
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
        let context = match &self.trace.f.blocks[id.0 as usize].term {
            Term::Call { context: Operand::Imm(c), .. } | Term::IndirectJump { context: Operand::Imm(c), .. } =>
                u32::try_from(c.low_u64()).ok().map(ContextId),
            Term::Jump(_) | Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => None,
        };
        let same_receiver = table.block == id && self.trace.abi.args.first().is_some_and(|&this| {
            let b = &self.trace.f.blocks[id.0 as usize];
            b.insts.iter().rev().find(|i| matches!(i.op, Op::WriteReg(r, _) if r == this)
                || MemoryContract::Normal.register_effect(&i.op) == RegisterEffect::Clobber)
                .is_some_and(|i| matches!(i.op, Op::WriteReg(_,w) if w == self.trace.abi.pointer_width)
                    && i.args == b.insts[table.index].args)
        });
        Some(DispatchRead { context, target: at, table, offset: address.offset, access, conditions, data_lane, same_receiver })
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
            self.loss = Some((if depth == 0 { SliceFailure::Budget(BudgetKind::OperandDepth) } else { Blocker::UnknownStackExtent.into() }, at));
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
                    written = Some(if nullable && self.guarded_edges && self.loads == LoadMode::Addressed {
                        self.projected_address(&inst.args[0],block,depth-1)?
                    } else { self.operand(&inst.args[0],block,depth-1,nullable)? });
                    break;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
            }
            if let Some(value) = written {
                if combine(&mut found, value, nullable).is_none() {
                    self.loss = Some((Blocker::IncompatibleBranchAlternatives.into(), at));
                    return None;
                }
            } else if block == BlockId(0) {
                if !t.pred[0].is_empty() { return None; }
                combine(&mut found, Path::new(Base::Entry(reg)), nullable)?;
            } else {
                for &prev in arms::parents(t, block, self.route) {
                    self.spend(1)?;
                    let term = &t.f.blocks[prev.0 as usize].term;
                    if matches!(term, Term::Call { .. }) {
                        if t.abi.results.contains(&reg) {
                            combine(&mut found, Path::new(Base::Result(prev, reg)), nullable)?;
                            continue;
                        }
                        if !t.abi.callee_saved.contains(&reg) {
                            self.loss = Some((Blocker::InterveningCallClobber.into(), At::end(prev)));
                            return None;
                        }
                        conditions.open_call_preservation = true;
                    }
                    if !pending[..count].contains(&At::end(prev)) {
                        let Some(next) = pending.get_mut(count) else {
                            self.loss = Some((SliceFailure::Budget(BudgetKind::RegisterQueue), At::end(prev)));
                            return None;
                        };
                        *next = At::end(prev);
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
        if depth == 0 { self.loss = Some((SliceFailure::Budget(BudgetKind::OperandDepth), At::end(use_block))); return None; }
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
                if self.loads == LoadMode::Raw { return Some(Path::new(Base::Load(at))); }
                if let Some(stack) = self.stack && let Some((region, saved)) = stack.coordinate(t, address, width) {
                    if let Err(reason) = stack.private(t.abi, at, region) {
                        self.loss = Some((reason.into(), at));
                        return None;
                    }
                    return self.reload(at, region, saved, depth - 1, nullable);
                }
                if self.loads == LoadMode::Identity { return Some(Path::new(Base::Load(at))); }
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
                let delta = displaced(0, &inst.op, width, k.low_u64())?;
                self.operand(base, block, depth - 1, false)?.shift(delta, width)
            }
            _ => None,
        }
    }

    /// Keep a byte displacement outside a nullable projection. The nullable
    /// exception applies to the receiver, not to the result of the add.
    fn projected_address(&mut self, address: &Operand, block: BlockId, depth: u8) -> Option<Path> {
        if depth == 0 { return None; }
        if let Some(path) = self.operand(address, block, depth, true) { return Some(path); }
        let inst = self.trace.defining(address)?;
        let (Op::Binary(Binary::Add), [base, Operand::Imm(k)]) = (&inst.op, inst.args.as_slice()) else { return None };
        let width = self.trace.abi.pointer_width;
        if k.width() != width { return None; }
        let delta = signed(width, k.low_u64());
        self.operand(base, block, depth-1, true)?.shift(delta,width)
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
    lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Result<Body, FlowRejection> {
    collect_with_dispatch(f, abi, contract, sources, lookup, None)
}

/// The loader's forwarding premise changes only the target demand, never
/// the call edge, the register clobber model or the lifted instruction.
pub fn collect_with_dispatch(f: &Function, abi: &Abi<'_>, contract: FrameContract, sources: &Provenance,
    lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>, guard_dispatch: Option<u64>) -> Result<Body, FlowRejection> {
    if !matches!(abi.pointer_width.bits(), 32 | 64) { return Err(FlowRejection::UnsupportedWidth); }
    if f.blocks.len() > 4096 { return Err(FlowRejection::BlocksLimit); }
    if reentered(f) { return Err(FlowRejection::Reentered); }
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
    let (stack, stack_recovery_failure) = if contract == FrameContract::AbiPrivateLocals {
        match Stack::recover(&trace, &order, lookup) {
            Ok(stack) => (Some(stack), None),
            Err(reason) => (None, Some(reason)),
        }
    } else { (None, None) };
    let mut slice = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
        indexed_addresses: BTreeMap::new(), work: 0, loss: None, loads: LoadMode::Addressed, guarded_edges: false, route: &[] };
    let mut addresses = 1 << 20;
    let mut payloads = 1 << 20;
    let mut transfers = 1 << 20;
    let mut arguments = 1 << 20;
    let mut results = 1 << 20;
    let mut out = Body { stack_recovery_failure, extents: extent::extents(&trace), ..Default::default() };
    let mut alternatives_fuel = 1 << 14;
    let mut copy_fuel = 1 << 16;
    let mut address_inputs = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
        indexed_addresses: BTreeMap::new(), work: 1 << 19, loss: None, loads: LoadMode::Identity, guarded_edges: true, route: &[] };
    let mut factory = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
        indexed_addresses: BTreeMap::new(), work: 1 << 14, loss: None, loads: LoadMode::Addressed, guarded_edges: true, route: &[] };
    out.blocks.resize_with(f.blocks.len(), Block::default);
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !reached[n] { continue; }
        let block = &mut out.blocks[n];
        block.first_escape = stack.as_ref().map_or(0, |s| s.exposed[n]);
        let outgoing = if matches!(b.term, Term::Call { .. }) {
            destination(&b.term).zip(stack.as_ref().and_then(|s| s.exit_sp(&trace, id)))
        } else { None };
        for (index, inst) in b.insts.iter().enumerate() {
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { block.clobber.get_or_insert(index); }
            let Op::WriteMem(access) = inst.op else { continue };
            let site = Site::Inst(id, index);
            let coordinate = stack.as_ref().and_then(|s| s.coordinate(&trace, &inst.args[0], access.width));
            let interval = coordinate.map(|(cell, _)| cell);
            let saved = coordinate.is_some_and(|(_, saved)| saved);
            let at = At { block: id, index };
            let region = interval.zip(stack.as_ref()).map(|(r, s)| s.private(abi, at, r));
            // The caller's local stack argument word becomes a formal of
            // this specific call. Do this before dropping private stores.
            if let Some((callee, sp)) = outgoing && let Some((cell, false)) = coordinate && cell.end() <= 0
                && access.width == abi.pointer_width && access.endian == Endian::Little
                && let Some(offset) = Stack::argument_offset(abi, cell, sp)
                && let Operand::Imm(bits) = &inst.args[1] && bits.width() == abi.pointer_width && bits.low_u64() != 0
                && let Some(target) = abi.code_pointer.decode(bits.low_u64())
                && let Some([source]) = sources.get(&site).map(AsRef::as_ref)
                && let Some(stack) = &stack && b.insts.len() - index <= 256
                && b.insts[index + 1..].iter().all(|later| {
                    if let Op::WriteMem(write) = later.op {
                        stack.interval(&trace, &later.args[0], write.width).is_some_and(|other| !cell.overlaps(other))
                    } else { MemoryContract::Normal.register_effect(&later.op) != RegisterEffect::Clobber }
                }) {
                out.stack_writers.push(StackWriter { callee, offset, at, source: source.address, target });
            }
            let control = !saved && matches!(region, Some(Ok(()) | Err(Blocker::UnknownStackExtent)))
                && access.width == abi.pointer_width && access.endian == Endian::Little
                && interval.zip(stack.as_ref()).is_some_and(|(r, s)| s.control_word(&trace, at, r, sources));
            if control { block.control_word = Some(index); }
            if region == Some(Ok(())) || control {
                out.frame_conditions.stack_frame = true;
                out.frame_conditions.open_call_preservation |= saved;
                continue;
            }
            let address = slice.query(&mut addresses, at, |s| s.address(&inst.args[0], at, 24));
            // An exhausted address proof is an unconditional may-clobber.
            // Do not repopulate its alias facts through an optional slice.
            let exhausted = matches!(slice.loss, Some((SliceFailure::Budget(_), _)));
            if !exhausted && address.is_none() && interval.is_some() {
                out.frame_conditions.open_call_preservation |= saved;
            }
            let address_loss = if exhausted { slice.loss } else {
                region.and_then(Result::err).map(|cause| (cause.into(), at)).or(slice.loss)
            };
            if let Some((SliceFailure::Blocked(Blocker::UnknownStackExtent | Blocker::StackEscapeVeto | Blocker::UnknownAddressStore), failed)) = address_loss {
                out.stack_rejections.entry(failed).or_insert_with(|| trace.stack_rejection(stack.as_ref(), sources, failed));
            }
            // A forward proof may identify the destination even when the
            // backward slice stopped at an out-parameter load.
            let value = if !exhausted && access.width == abi.pointer_width
                && (address.is_some() || matches!(inst.args[1], Operand::Imm(_))) {
                slice.query(&mut payloads, at, |s| s.operand(&inst.args[1], id, 24, false))
            } else { None };
            let field = address.is_some_and(|p| p.index.stride == 0) && interval.is_none();
            if field && access.width.bits().is_multiple_of(abi.pointer_width.bits()) && access.endian == Endian::Little {
                if alternatives_fuel == 0 {
                    out.alternatives.insert(at, Alternatives::Overflow);
                } else if value.is_none() && !matches!(inst.args[1], Operand::Imm(_))
                    && let Some(sources) = trace.alternatives(&inst.args[1], access.width, &mut alternatives_fuel) {
                    out.alternatives.insert(at, sources);
                }
            }
            let pointer_word = match abi.pointer_displacement {
                arch_common::PointerDisplacement::SignExtended(word) if !exhausted && access.width == word => {
                    let raw = match &inst.args[1] {
                        Operand::Imm(bits) => Some(bits.low_u64()),
                        operand => trace.defining(operand).and_then(|op| match (&op.op, op.args.as_slice()) {
                            (Op::Trunc(_) | Op::Extract { lo: 0, .. }, [Operand::Imm(bits)]) => Some(bits.low_u64()),
                            _ => None,
                        }),
                    };
                    raw.map(|v| signed(word, v) as u64)
                }
                arch_common::PointerDisplacement::Native | arch_common::PointerDisplacement::SignExtended(_) => None,
            };
            if field && let Some((read, src, input)) = trace.copied_load(&inst.args[1])
                && src.width == access.width && src.endian == access.endian
            {
                if let Operand::Imm(base) = input && base.width() == abi.pointer_width
                    && trace.defining(&inst.args[1]).is_some_and(|i| matches!(i.op, Op::ReadMem(_))) {
                    out.copies.insert(at, CopySource::Memory(base.low_u64()));
                } else if matches!(address.map(|p| p.base), Some(Base::Static(_)))
                    && access.endian == Endian::Little && access.width.bits().is_multiple_of(abi.pointer_width.bits())
                    && let Some(path) = slice.query(&mut copy_fuel, read, |s| s.copy_address(input, read))
                    && matches!(path.base, Base::Entry(reg) if abi.args.contains(&reg)) && path.index.stride == 0 {
                    out.copies.insert(at, CopySource::Parameter { path, read, align: src.align });
                }
            } else if field && access.width.bits() > abi.pointer_width.bits() && access.width.bits() <= 128
                && let Operand::Imm(bits) = &inst.args[1] && bits.width() == access.width
            {
                let high = bits.as_biguint().and_then(|b| b.iter_u64_digits().nth(1)).unwrap_or_default();
                out.copies.insert(at, CopySource::Literal(u128::from(high) << 64 | u128::from(bits.low_u64())));
            }
            let source = sources.get(&site).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            let local = interval.filter(|&r| !exhausted && Stack::frame_region(abi, r) && region == Some(Err(Blocker::UnknownStackExtent)));
            out.frame_conditions.stack_frame |= local.is_some();
            out.frame_conditions.open_call_preservation |= saved && local.is_some();
            block.stores.push(Store { index, address, address_loss, local, value, pointer_word, access, source });
        }
        // destination() denotes a call with a continuation only. A direct
        // jump out of the function has no local result register definition.
        if let Term::IndirectJump { context: Operand::Imm(c), target: Operand::Imm(t) } = &b.term {
            block.callee = Some(Address { context: ContextId(u32::try_from(c.low_u64()).map_err(|_| FlowRejection::UnsupportedWidth)?), pc: t.low_u64() });
            out.direct_tails.push(id);
        } else if matches!(b.term, Term::IndirectJump { .. })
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
                if let Some(result) = slice.query(&mut results, At::end(id), |s| s.register(At::end(id), reg, 24, true)) {
                    out.results.push((id, reg, result));
                }
                if Some(&reg) == abi.results.first() {
                    let end = At::end(id);
                    let exact = factory.register(end, reg, 32, false);
                    if let Some(value) = exact.or_else(|| factory.register(end, reg, 32, true))
                        .or_else(|| address_inputs.register(end,reg,32,true).filter(|p| matches!(p.base,Base::Load(_))))
                        && matches!(value.base, Base::Entry(_) | Base::Result(..) | Base::Load(_)) {
                        out.conditional.insert(end, value);
                    }
                }
            }
        }
        if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &b.term {
            block.callee = block.callee.or_else(|| destination(&b.term));
            block.call_source = sources.get(&Site::Term(id)).and_then(|bundle| match bundle.as_ref() {
                [single] => Some(single.address), _ => None,
            });
            let forwarded = guard_register(f, &trace.defs, abi, id, target, guard_dispatch);
            let transfer = |slice: &mut Slice<'_, '_>| match forwarded {
                Some(r) => slice.register(At::end(id), r, 24, false),
                None => slice.operand(target, id, 24, false),
            };
            if block.callee.is_none() {
                block.indirect_call = matches!(b.term, Term::Call { .. });
                block.unresolved_tail = matches!(b.term, Term::IndirectJump { .. }) && block.machine_exit.is_none();
                block.target = slice.query(&mut transfers, At::end(id), transfer);
                if block.target.is_none() { block.target_loss = slice.loss; }
                if let Some((SliceFailure::Blocked(Blocker::UnknownStackExtent | Blocker::StackEscapeVeto | Blocker::UnknownAddressStore), at)) = block.target_loss {
                    out.stack_rejections.entry(at).or_insert_with(|| trace.stack_rejection(stack.as_ref(), sources, at));
                }
                if let Some((SliceFailure::Blocked(Blocker::PartialStackOverwrite), at)) = block.target_loss {
                    let inst = &f.blocks[at.block.0 as usize].insts[at.index];
                    let Op::WriteMem(access) = inst.op else { unreachable!("stack overwrite") };
                    let (region, _) = stack.as_ref().and_then(|s| s.coordinate(&trace, &inst.args[0], access.width))
                        .expect("reload identified a partial write in this stack interval");
                    let source = sources.get(&Site::Inst(at.block, at.index)).and_then(|bundle| match bundle.as_ref() {
                        [single] => Some(single.address), _ => None,
                    });
                    out.partial_writes.insert(at, (source, region));
                }
            }
            // Independent fuel: an unsupported receiver must not change
            // the ordinary slice or consume its remaining budget.
            let mut raw = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
                indexed_addresses: BTreeMap::new(), work: 4096, loss: None, loads: LoadMode::Raw, guarded_edges: false, route: &[] };
            if let Some(path) = transfer(&mut raw) {
                if let Some(read) = raw.dispatch(path, id) {
                    let load = &f.blocks[read.table.block.0 as usize].insts[read.table.index];
                    if !slice.reads.contains_key(&read.table)
                        && let Some(addr) = factory.projected_address(&load.args[0], read.table.block, 24).or_else(||
                            address_inputs.operand(&load.args[0], read.table.block, 24, false)
                                .filter(|p| matches!(p.base, Base::Load(_)))) {
                        out.conditional.insert(read.table, addr);
                    }
                    out.dispatches.insert(id, read);
                }
                if let Some(stack) = &stack && path.index.stride == 0 && path.offset == 0
                    && let Base::Load(load) = path.base {
                    let inst = &f.blocks[load.block.0 as usize].insts[load.index];
                    if let Some(cell) = stack.interval(&trace, &inst.args[0], abi.pointer_width)
                        && let Some(offset) = Stack::argument_offset(abi, cell, 0)
                        && stack.entry_reaches(&trace, load, cell) {
                        out.stack_targets.insert(id, (offset, path.conditions));
                    }
                }
            }
            if block.callee.is_none() && block.target.is_some() && let Some(&first) = abi.args.first()
                && !out.dispatches.get(&id).is_some_and(|r| r.data_lane.is_some()) {
                // Capture the data lane separately. Never let a failed optional
                // slice exhaust the budget for an ordinary transfer.
                let mut lane = Slice { trace: &trace, stack: stack.as_ref(), reads: BTreeMap::new(),
                    indexed_addresses: BTreeMap::new(), work: 2048, loss: None, loads: LoadMode::Addressed, guarded_edges: false, route: &[] };
                if let Some(data) = lane.register(At::end(id), first, 24, false) {
                    let coherent = match data.base {
                        Base::Load(d) => block.target.is_some_and(|target| matches!(target.base, Base::Load(at)
                            if slice.reads.get(&at).is_some_and(|(path, _)| matches!(path.base, Base::Load(t) if trace.coherent_lanes(d, t))))),
                        Base::Entry(_) | Base::Result(..) => true,
                        Base::Static(_) => false,
                    };
                    if coherent { block.arguments.push((first, data)); }
                    slice.reads.append(&mut lane.reads);
                    slice.indexed_addresses.append(&mut lane.indexed_addresses);
                }
            }
            // A virtual target may write through any formal, not just
            // the dispatch receiver. Keep the separately sliced first lane.
            if block.callee.is_some() || block.indirect_call && out.dispatches.contains_key(&id) {
                for &reg in abi.args {
                    if block.argument(reg).is_some() { continue; }
                    if let Some(arg) = slice.query(&mut arguments, At::end(id), |s| s.register(At::end(id), reg, 24, false)) {
                        block.arguments.push((reg, arg));
                    }
                }
            }
        }
    }
    if let Some(result) = abi.results.first() {
        out.return_paths = arms::collect(&out, &trace, stack.as_ref(), *result).unwrap_or_default();
    }
    if !out.dispatches.is_empty() || !out.return_paths.is_empty() {
        for (i,b) in f.blocks.iter().enumerate() {
            if let Term::BranchIf {cond,yes,no} = &b.term && yes.block != no.block
                && let Some(test) = trace.defining(cond)
                && let Op::Binary(op @ (Binary::Eq | Binary::Ne)) = test.op
                && let [v,Operand::Imm(z)] | [Operand::Imm(z),v] = test.args.as_slice()
                && z.width() == abi.pointer_width && z.low_u64() == 0 {
                let from = BlockId(i as u32);
                if let Some(p) = address_inputs.operand(v,from,32,false)
                    && p.index.stride == 0 && p.offset == 0 && matches!(p.base,Base::Result(..)) {
                    out.null_edges.insert((from,if op == Binary::Eq {yes.block} else {no.block}),p.base);
                }
            }
        }
    }
    out.reads = slice.reads;
    out.indexed_addresses = slice.indexed_addresses;
    if let Some(stack) = stack {
        out.requests = stack.requests;
        out.bounded = stack.bounded.into_iter().map(|((id, reg), region)| (id, reg, region)).collect();
        out.frame_conditions.stack_frame |= !out.bounded.is_empty();
    }
    for (b, parents) in out.blocks.iter_mut().zip(trace.pred) { b.predecessors = parents; }
    // A nullable phi can carry yesterday's result across today's call.
    // The projected value alone has forgotten that edge. Check the dynamic
    // generation before supplying such a projection to any backwards walk.
    let mut verified = BTreeMap::new();
    let mut fuel = 1 << 14;
    let mut stable = |p: &Path| match p.base {
        Base::Result(def, _) => *verified.entry(def).or_insert_with(|| out.single_instance(def, &mut fuel).is_some()),
        Base::Entry(_) | Base::Load(_) | Base::Static(_) => true,
    };
    for p in out.conditional.values() { stable(p); }
    for (_, _, p) in &out.results { stable(p); }
    out.conditional.retain(|_, p| !matches!(p.base, Base::Result(def, _) if !verified[&def]));
    out.results.retain(|(_, _, p)| !matches!(p.base, Base::Result(def, _) if !verified[&def]));
    Ok(out)
}
