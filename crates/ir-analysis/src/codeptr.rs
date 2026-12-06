//! Code-pointer evidence for indirect transfers, for any architecture whose ABI decodes
//! code-pointer values ([`arch_common::CodePointer`]).
//!
//! For one analyzed function this records each indirect call (a `call` with a computed
//! target, or a direct call of a pure register [`Trampoline`] such as a `bx rN` veneer),
//! where its target value comes from, which code pointers the function stores to
//! memory, which entry registers it stores, and which code pointers it passes to direct
//! callees. A site turns a candidate value into a machine address by its own transfer:
//! a trampoline's exit is evaluated with its register bound to the value, and a computed
//! call pairs the value with its proved constant execution context. Stored and passed
//! code pointers are raw values (those whose value or ABI decoding names a PC where a
//! known entry starts, in any execution context); the index decodes them again with each
//! consuming site's transfer.
//!
//! Only two origins are exhaustive: a target the value analysis proves constant, and a
//! read-only table whose every word the proved address bounds can select decodes to a
//! known entry. Every other origin (table words without such a proof, a writable field,
//! an entry register) only corroborates targets seen elsewhere and never stands for the
//! complete target set.
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap},
};

use arch_common::Abi;
use ir_core::{
    ast::{Access, Binary, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, ValueId, Width},
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Site},
};
use ir_passes::ReadOnlyImage;

use crate::{extract::destination, value::ValueAnalysis};

/// Table words read for one indirect site, at most.
pub const MAX_TABLE_WORDS: u64 = 1024;

/// A memory location: `bytes`-byte cells in one byte order at `base + stride * i` for
/// `i < count` (`count` `None`: unbounded); `stride` 0 is the single cell at `base`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Location {
    pub base: u64,
    pub stride: u64,
    pub count: Option<u64>,
    pub bytes: u8,
    pub big_endian: bool,
}

impl Location {
    pub const fn cell(base: u64, bytes: u8, big_endian: bool) -> Self {
        Self { base, stride: 0, count: Some(1), bytes, big_endian }
    }

    fn of(base: u64, stride: u64, count: Option<u64>, access: Access) -> Option<Self> {
        let bytes = u8::try_from(access.width.bits() / 8).ok()?;
        Some(Self { base, stride, count, bytes, big_endian: access.endian == Endian::Big })
    }

    /// The cells corroboration considers: an unbounded pattern counts as its first
    /// [`MAX_TABLE_WORDS`] cells (matching it against everything above its base would
    /// corroborate unrelated objects).
    pub fn considered(&self) -> u64 {
        if self.stride == 0 { 1 } else { self.count.unwrap_or(MAX_TABLE_WORDS) }
    }

    /// The last considered cell's address.
    pub fn last(&self) -> u64 {
        self.base.saturating_add(self.stride.saturating_mul(self.considered() - 1))
    }

    /// Whether a load from `self` may read exactly the value a store to `store` wrote:
    /// the same access size and byte order, and a considered cell of both. Different
    /// strides never match (corroboration only, so a missed match costs precision).
    pub fn may_load(&self, store: &Self) -> bool {
        if (self.bytes, self.big_endian) != (store.bytes, store.big_endian) {
            return false;
        }
        match (self.stride, store.stride) {
            (0, _) => store.selects(self.base),
            (_, 0) => self.selects(store.base),
            (load, stored) if load == stored => {
                // Index ranges [0, n) of `self` and [shift, shift + m) of `store`.
                let difference = i128::from(store.base) - i128::from(self.base);
                let stride = i128::from(load);
                if difference % stride != 0 {
                    return false;
                }
                let shift = difference / stride;
                shift < i128::from(self.considered()) && shift + i128::from(store.considered()) > 0
            }
            (_, _) => false,
        }
    }

    fn selects(&self, cell: u64) -> bool {
        // Selected cells never wrap the address width (see `indexed_location`).
        let Some(offset) = cell.checked_sub(self.base) else { return false };
        if self.stride == 0 {
            return offset == 0;
        }
        offset.is_multiple_of(self.stride) && offset / self.stride < self.considered()
    }
}

/// Where an indirect transfer's target comes from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Origin {
    /// The value analysis proves the target constant: an exhaustive single target.
    Constant(Address),
    /// Words of the read-only image at `location`. With `exhaustive`, the proved address
    /// bounds select only these words and each decodes to a known entry; else `targets`
    /// are the known entries among words the access may read.
    Table { location: Location, targets: Vec<Address>, exhaustive: bool },
    /// A load from writable memory at `location`.
    Field(Location),
    /// The value an entry register had when the function was called.
    Parameter(RegId),
}

/// How a site turns a target value into a machine address.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Transfer {
    /// A direct call of the trampoline at this entry, which transfers through its register.
    Trampoline(Address),
    /// A computed call in this proved constant execution context.
    Context(ContextId),
}

/// One indirect call: a `call` with a computed target, or a direct call of a register
/// trampoline, whose target is that register's value at the call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndirectSite {
    pub block: BlockId,
    /// `None`: a computed call whose execution context is not a proved constant.
    pub transfer: Option<Transfer>,
    /// `None`: the target's source is not one of the recognized forms.
    pub origin: Option<Origin>,
    /// How the target extends the value `origin` describes (a MIPS `lw` sign-extends the
    /// loaded word, `lwu` zero-extends it); raw stored or passed values decode through it.
    pub extension: Option<Extension>,
}

/// A sign or zero extension from `from` to `to` bits, as `sext`/`zext` compute it.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Extension {
    pub signed: bool,
    pub from: Width,
    pub to: Width,
}

impl Extension {
    /// The extended value of the low `from` bits of `raw`; `None` past 64 bits.
    pub fn apply(self, raw: u64) -> Option<u64> {
        let (from, to) = (u32::from(self.from.bits()), u32::from(self.to.bits()));
        if from > to || to > 64 {
            return None;
        }
        let mask = |bits: u32| u64::MAX >> (64 - bits);
        let low = raw & mask(from);
        let negative = self.signed && (low >> (from - 1)) & 1 == 1;
        Some(if negative { low | !mask(from) } else { low } & mask(to))
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Facts {
    pub sites: Vec<IndirectSite>,
    /// Raw code-pointer values stored as constants to memory.
    pub stores: Vec<(Location, u64)>,
    /// Entry registers stored to memory.
    pub parameter_stores: Vec<(Location, RegId)>,
    /// Raw code-pointer values passed as constants in argument registers:
    /// (callee, register, value).
    pub arguments: Vec<(Address, RegId, u64)>,
}

/// An indexed access with a known base: `base` is the effective address at index 0,
/// before reduction to the address width.
#[derive(Clone, Copy, Debug)]
pub struct Indexed {
    pub base: u64,
    pub stride: u64,
    /// Proved inclusive index bounds, if any.
    pub bounds: Option<(u64, u64)>,
}

pub struct Context<'a, 'i> {
    pub abi: &'a Abi<'a>,
    pub image: Option<&'a ReadOnlyImage<'i>>,
    /// Known function entries: only these count as code pointers.
    pub entry: &'a dyn Fn(Address) -> bool,
    /// Whether a known entry starts at this PC in any execution context: a stored or
    /// passed value is kept for its consumers (which decode it with their own transfer
    /// and context) when its ABI decoding names such a PC.
    pub entry_pc: &'a dyn Fn(u64) -> bool,
    pub trampolines: &'a Evaluations<'a>,
    /// Indexed accesses by site, and constant effective addresses by site.
    pub indexed: &'a dyn Fn(Site) -> Option<Indexed>,
    pub constant: &'a dyn Fn(Site) -> Option<u64>,
}

/// Trampoline exit evaluations of a run, memoized per (trampoline, value) and metered:
/// past `budget` distinct evaluations a value decodes to nothing, which can only
/// weaken evidence (a table with an undecoded word is not exhaustive).
pub struct Evaluations<'t> {
    trampolines: &'t BTreeMap<Address, Trampoline>,
    memo: RefCell<HashMap<(Address, u64), Option<Address>>>,
    budget: Cell<usize>,
    refused: Cell<usize>,
}

impl<'t> Evaluations<'t> {
    pub fn new(trampolines: &'t BTreeMap<Address, Trampoline>, budget: usize) -> Self {
        Self { trampolines, memo: RefCell::default(), budget: Cell::new(budget), refused: Cell::new(0) }
    }

    pub fn get(&self, at: &Address) -> Option<&'t Trampoline> {
        self.trampolines.get(at)
    }

    /// Where the trampoline at `at` transfers when its register holds `value`.
    pub fn target(&self, at: Address, value: u64) -> Option<Address> {
        if let Some(&known) = self.memo.borrow().get(&(at, value)) {
            return known;
        }
        let Some(left) = self.budget.get().checked_sub(1) else {
            self.refused.set(self.refused.get() + 1);
            return None;
        };
        self.budget.set(left);
        let target = self.trampolines.get(&at)?.target(value);
        self.memo.borrow_mut().insert((at, value), target);
        target
    }

    /// Distinct evaluations performed, and lookups refused past the budget.
    pub fn counts(&self) -> (usize, usize) {
        (self.memo.borrow().len(), self.refused.get())
    }
}

/// A pure register trampoline: every exit is an indirect jump whose target depends on
/// one entry register (other than the ABI return-address register) and on constants
/// only, and nothing else happens (no memory access, call, device event or trap).
#[derive(Clone, Debug)]
pub struct Trampoline {
    pub register: RegId,
    width: Width,
    body: Function,
}

impl Trampoline {
    pub fn recognize(f: &Function, abi: &Abi<'_>) -> Option<Self> {
        let link = match abi.return_address {
            arch_common::ReturnAddress::Interwork { reg } | arch_common::ReturnAddress::Link { reg, .. } => Some(reg),
            arch_common::ReturnAddress::Stack { .. } | arch_common::ReturnAddress::None => None,
        };
        let defs = definitions(f);
        // Entry reads are bound to the caller's value: block 0 must run once.
        if f.blocks.iter().any(|b| b.term.edges().any(|e| e.block == BlockId(0))) {
            return None;
        }
        let mut register = None;
        for block in &f.blocks {
            for inst in &block.insts {
                if !(inst.op.is_total_pure() || matches!(inst.op, Op::ReadReg(..) | Op::WriteReg(..))) {
                    return None;
                }
            }
            match &block.term {
                Term::IndirectJump { target, .. } => {
                    let root = single_register_root(f, &defs, target)?;
                    if Some(root.0) == link || register.replace(root).is_some_and(|r| r != root) {
                        return None;
                    }
                }
                Term::Jump(_) | Term::BranchIf { .. } => {}
                Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => return None,
            }
        }
        let (register, width) = register?;
        Some(Self { register, width, body: f.clone() })
    }

    /// The machine address the trampoline transfers to when its register holds `value`:
    /// its exits evaluated with the entry reads of the register bound to `value`. `None`
    /// unless every reachable exit computes the same constant context and target.
    pub fn target(&self, value: u64) -> Option<Address> {
        let mut f = self.body.clone();
        for inst in &mut f.blocks[0].insts {
            if let Op::WriteReg(reg, _) = inst.op
                && reg == self.register
            {
                break;
            }
            if let Op::ReadReg(reg, width) = inst.op
                && reg == self.register
                && width == self.width
            {
                inst.op = Op::Const(Bits::from_u64(width, value));
                inst.args.clear();
            }
        }
        let ranges = crate::value::analyze(&f).ok()?;
        let constant = |block: BlockId, operand: &Operand| {
            let (lo, hi) = ranges.operand(block, operand)?.unsigned()?;
            (lo == hi).then_some(lo)
        };
        let mut found = None;
        for (n, block) in f.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let Term::IndirectJump { context, target } = &block.term else { continue };
            if !ranges.reachable(id) {
                continue;
            }
            let address = Address { context: ContextId(u32::try_from(constant(id, context)?).ok()?), pc: constant(id, target)? };
            if found.replace(address).is_some_and(|other| other != address) {
                return None;
            }
        }
        found
    }
}

/// Collects the code-pointer facts of `f` (see the module docs).
pub fn collect(f: &Function, ranges: &ValueAnalysis, cx: &Context<'_, '_>) -> Facts {
    let defs = definitions(f);
    let predecessors = predecessors(f);
    // Raw candidates: the value itself (as a zero-extending consumer sees it) or its ABI
    // decoding names an entry PC in some context; each consumer validates its own decoding.
    let code = |value: u64| (cx.entry_pc)(value)
        || (cx.abi.code_pointer)(value).is_some_and(|a| (cx.entry)(a) || (cx.entry_pc)(a.pc));
    let mut facts = Facts::default();
    for (n, block) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !ranges.reachable(id) {
            continue;
        }
        for (index, inst) in block.insts.iter().enumerate() {
            let (Op::WriteMem(access), [address, value]) = (&inst.op, inst.args.as_slice()) else { continue };
            let Some(location) = location(Site::Inst(id, index), *access, address, id, ranges, cx) else { continue };
            if let Some(raw) = constant(f, &defs, ranges, id, value).filter(|&raw| {
                code(raw) || (Extension { signed: true, from: access.width, to: cx.abi.pointer_width })
                    .apply(raw).is_some_and(|extended| extended != raw && code(extended))
            }) {
                facts.stores.push((location, raw));
            } else if let Some(reg) = entry_register(f, &defs, value) {
                facts.parameter_stores.push((location, reg));
            }
        }
        let Term::Call { context, target, .. } = &block.term else { continue };
        match destination(&block.term) {
            Some(callee) => match cx.trampolines.get(&callee) {
                Some(trampoline) => {
                    let decode = |value: u64| cx.trampolines.target(callee, value).filter(|&a| (cx.entry)(a));
                    let (origin, extension) = match reaching(f, &predecessors, id, trampoline.register) {
                        Reaching::Value(value, at) => traced(f, &defs, ranges, at, value, cx, &decode),
                        Reaching::Entry => (Some(Origin::Parameter(trampoline.register)), None),
                        Reaching::Unknown => (None, None),
                    };
                    facts.sites.push(IndirectSite { block: id, transfer: Some(Transfer::Trampoline(callee)), origin, extension });
                }
                None => {
                    for &reg in cx.abi.args {
                        if let Reaching::Value(value, at) = reaching(f, &predecessors, id, reg)
                            && let Some(raw) = constant(f, &defs, ranges, at, value).filter(|&raw| code(raw))
                        {
                            facts.arguments.push((callee, reg, raw));
                        }
                    }
                }
            },
            None => {
                // The IR names the execution context separately from the target PC.
                let context = constant(f, &defs, ranges, id, context).and_then(|c| u32::try_from(c).ok()).map(ContextId);
                let decode = |pc: u64| context.map(|context| Address { context, pc }).filter(|&a| (cx.entry)(a));
                let (origin, extension) = match context {
                    Some(_) => traced(f, &defs, ranges, id, target, cx, &decode),
                    None => (None, None),
                };
                facts.sites.push(IndirectSite { block: id, transfer: context.map(Transfer::Context), origin, extension });
            }
        }
    }
    facts
}

type Definitions = BTreeMap<ValueId, (BlockId, usize)>;

fn definitions(f: &Function) -> Definitions {
    let mut defs = BTreeMap::new();
    for (n, block) in f.blocks.iter().enumerate() {
        for (index, inst) in block.insts.iter().enumerate() {
            for result in &inst.results {
                defs.insert(result.id, (BlockId(n as u32), index));
            }
        }
    }
    defs
}

fn predecessors(f: &Function) -> Vec<Vec<BlockId>> {
    let mut predecessors = vec![Vec::new(); f.blocks.len()];
    for (n, block) in f.blocks.iter().enumerate() {
        for edge in block.term.edges() {
            predecessors[edge.block.0 as usize].push(BlockId(n as u32));
        }
    }
    predecessors
}

/// The register `reg`'s value at function entry: the read must be in the entry block,
/// which nothing re-enters, with no earlier write of the register or register-clobbering
/// host operation there.
fn entry_read(f: &Function, block: BlockId, index: usize, reg: RegId) -> bool {
    block == BlockId(0)
        && !reentered(f)
        && !f.blocks[0].insts[..index].iter().any(|i| {
            matches!(i.op, Op::WriteReg(r, _) if r == reg) || MemoryContract::Normal.register_effect(&i.op) == RegisterEffect::Clobber
        })
}

/// Whether a CFG edge enters block 0, so that it can run more than once.
fn reentered(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.term.edges().any(|e| e.block == BlockId(0)))
}

/// The entry register a value is, if it is one read directly.
fn entry_register(f: &Function, defs: &Definitions, value: &Operand) -> Option<RegId> {
    let Operand::Value(id) = value else { return None };
    let &(block, index) = defs.get(id)?;
    if let Op::ReadReg(reg, _) = f.blocks[block.0 as usize].insts[index].op
        && entry_read(f, block, index, reg)
    {
        Some(reg)
    } else {
        None
    }
}

/// The single entry register (and its width) a value is computed from by pure
/// operations and constants.
fn single_register_root(f: &Function, defs: &Definitions, value: &Operand) -> Option<(RegId, Width)> {
    let mut root = None;
    let mut pending = vec![value.clone()];
    let mut seen = BTreeSet::new();
    while let Some(operand) = pending.pop() {
        let Operand::Value(id) = operand else { continue };
        if !seen.insert(id) {
            continue;
        }
        let &(block, index) = defs.get(&id)?;
        let inst = &f.blocks[block.0 as usize].insts[index];
        if let Op::ReadReg(reg, width) = inst.op {
            if !entry_read(f, block, index, reg) || root.replace((reg, width)).is_some_and(|r| r != (reg, width)) {
                return None;
            }
        } else if inst.op.is_total_pure() {
            pending.extend(inst.args.iter().cloned());
        } else {
            return None;
        }
    }
    root
}

/// The value analysis's constant for `value`, read where it is defined.
fn constant(f: &Function, defs: &Definitions, ranges: &ValueAnalysis, block: BlockId, value: &Operand) -> Option<u64> {
    let at = match value {
        Operand::Imm(bits) => return Some(bits.low_u64()),
        Operand::Value(id) => defs.get(id).map_or(block, |&(at, _)| at),
    };
    let _ = f;
    let (lo, hi) = ranges.operand(at, value)?.unsigned()?;
    (lo == hi).then_some(lo)
}

/// The location an access at `site` addresses, if it is one cell or one indexed field.
fn location(site: Site, access: Access, address: &Operand, block: BlockId, ranges: &ValueAnalysis, cx: &Context<'_, '_>) -> Option<Location> {
    let cell = |base: u64| Location::of(base, 0, Some(1), access);
    if let Some(indexed) = (cx.indexed)(site) {
        let width = ranges.operand(block, address)?.width();
        return indexed_location(indexed, width, access).map(|(location, _)| location);
    }
    if let Some(base) = (cx.constant)(site) {
        return cell(base);
    }
    let (lo, hi) = ranges.operand(block, address)?.unsigned()?;
    (lo == hi).then(|| cell(lo)).flatten()
}

/// The cells an indexed access may select, at the address width: from the first proved
/// index (or index 0 without bounds), and their addresses (at most [`MAX_TABLE_WORDS`],
/// more only without bounds). `None` if a selected address crosses the width.
fn indexed_location(indexed: Indexed, width: Width, access: Access) -> Option<(Location, Vec<u64>)> {
    let base = indexed.base & mask(width);
    let at = |k: u64| u64::try_from(u128::from(base) + u128::from(indexed.stride) * u128::from(k)).ok().filter(|&a| a <= mask(width));
    let (first, count) = match indexed.bounds {
        // The full 64-bit interval has no representable count: it bounds nothing.
        Some((lo, hi)) if lo <= hi && (hi - lo).checked_add(1).is_some() => (lo, Some(hi - lo + 1)),
        Some(_) | None => (0, None),
    };
    if let Some(count) = count {
        at(first.checked_add(count - 1)?)?;
    }
    let scanned = count.unwrap_or(MAX_TABLE_WORDS).min(MAX_TABLE_WORDS);
    // Without bounds the scan stops where the address width would wrap.
    let addresses: Vec<u64> = (0..scanned).map_while(|k| at(first.checked_add(k)?)).collect();
    Some((Location::of(at(first)?, indexed.stride, count, access)?, addresses))
}

fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - u32::from(width.bits()).min(64))
}

/// What a register holds at the end of a block (just before its terminator).
enum Reaching<'f> {
    /// The value of its last write, in the writing block.
    Value(&'f Operand, BlockId),
    /// Its value at function entry.
    Entry,
    /// Anything else: several predecessors, a call, or a host operation that may
    /// replace registers.
    Unknown,
}

/// The value `reg` holds at the end of `block`: its last write on the unique chain of
/// single predecessors, if no call or register-clobbering operation intervenes.
fn reaching<'f>(f: &'f Function, predecessors: &[Vec<BlockId>], block: BlockId, reg: RegId) -> Reaching<'f> {
    let mut block = block;
    let mut seen = BTreeSet::new();
    loop {
        for inst in f.blocks[block.0 as usize].insts.iter().rev() {
            if let Op::WriteReg(written, _) = inst.op
                && written == reg
            {
                return Reaching::Value(&inst.args[0], block);
            }
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                return Reaching::Unknown;
            }
        }
        if block == BlockId(0) {
            // A re-entered entry block holds no entry value on its later runs.
            return if predecessors[0].is_empty() { Reaching::Entry } else { Reaching::Unknown };
        }
        match predecessors[block.0 as usize].as_slice() {
            &[previous] if seen.insert(previous)
                && matches!(f.blocks[previous.0 as usize].term, Term::Jump(_) | Term::BranchIf { .. }) =>
            {
                block = previous;
            }
            [] | [_] | [_, _, ..] => return Reaching::Unknown,
        }
    }
}

/// [`origin`], looking through one sign or zero extension of a non-constant target:
/// the origin of the extended value, whose candidates decode after the extension.
fn traced(
    f: &Function, defs: &Definitions, ranges: &ValueAnalysis, block: BlockId, target: &Operand, cx: &Context<'_, '_>,
    decode: &dyn Fn(u64) -> Option<Address>,
) -> (Option<Origin>, Option<Extension>) {
    let extended = match target {
        Operand::Value(id) if constant(f, defs, ranges, block, target).is_none() => defs.get(id).and_then(|&(at, index)| {
            let inst = &f.blocks[at.0 as usize].insts[index];
            let (signed, to) = if let Op::SExt(to) = inst.op {
                (true, to)
            } else if let Op::ZExt(to) = inst.op {
                (false, to)
            } else {
                return None;
            };
            let [inner @ Operand::Value(inner_id)] = inst.args.as_slice() else { return None };
            let &(def_block, def_index) = defs.get(inner_id)?;
            let from = f.blocks[def_block.0 as usize].insts[def_index].results.iter().find(|r| r.id == *inner_id)?.width;
            Some((at, inner, Extension { signed, from, to }))
        }),
        Operand::Value(_) | Operand::Imm(_) => None,
    };
    match extended {
        Some((at, inner, extension)) => {
            let decode = |raw: u64| extension.apply(raw).and_then(decode);
            (origin(f, defs, ranges, at, inner, cx, &decode), Some(extension))
        }
        None => (origin(f, defs, ranges, block, target, cx, decode), None),
    }
}

/// The origin of a target value used at the end of `block`; `decode` maps a candidate
/// value to the known entry the site would transfer to.
fn origin(
    f: &Function, defs: &Definitions, ranges: &ValueAnalysis, block: BlockId, target: &Operand, cx: &Context<'_, '_>,
    decode: &dyn Fn(u64) -> Option<Address>,
) -> Option<Origin> {
    if let Some(value) = constant(f, defs, ranges, block, target) {
        return decode(value).map(Origin::Constant);
    }
    let Operand::Value(id) = target else { return None };
    let &(at, index) = defs.get(id)?;
    let inst = &f.blocks[at.0 as usize].insts[index];
    if let Op::ReadReg(reg, _) = inst.op
        && entry_read(f, at, index, reg)
    {
        Some(Origin::Parameter(reg))
    } else if let (Op::ReadMem(access), [address]) = (&inst.op, inst.args.as_slice()) {
        loaded(Site::Inst(at, index), *access, address, at, ranges, cx, decode)
    } else if let (Op::Binary(Binary::Rol | Binary::Ror | Binary::Shl | Binary::LShr | Binary::AShr), [value, amount]) =
            (&inst.op, inst.args.as_slice())
        && ranges.operand(at, amount).and_then(|v| v.unsigned()) == Some((0, 0))
    {
        // A rotation or shift by a proved-zero amount is the identity: ARMv4 word loads
        // rotate by the address's low bits, which an aligned table address clears.
        origin(f, defs, ranges, at, value, cx, decode)
    } else {
        None
    }
}

/// The origin of a value loaded from `address` with `access` at `site`.
fn loaded(
    site: Site, access: Access, address: &Operand, block: BlockId, ranges: &ValueAnalysis, cx: &Context<'_, '_>,
    decode: &dyn Fn(u64) -> Option<Address>,
) -> Option<Origin> {
    let cell = |base: u64| Location::of(base, 0, Some(1), access);
    let read_only = |addr: u64| cx.image.and_then(|image| image.read(addr, access)).map(|value| value.low_u64());
    let width = ranges.operand(block, address)?.width();
    if let Some(indexed) = (cx.indexed)(site) {
        let (location, addresses) = indexed_location(indexed, width, access)?;
        let readable: Vec<Option<u64>> = addresses.iter().map(|&a| read_only(a)).collect();
        if readable.iter().all(Option::is_none) {
            return Some(Origin::Field(location));
        }
        let complete = location.count.is_some_and(|count| count == addresses.len() as u64);
        let targets: Vec<Address> = if complete {
            // Every selectable word must decode for an exhaustive set.
            let decoded: Option<Vec<Address>> = readable.iter().map(|word| word.and_then(decode)).collect();
            if let Some(targets) = decoded {
                return Some(Origin::Table { location, targets, exhaustive: true });
            }
            readable.iter().filter_map(|word| word.and_then(decode)).collect()
        } else if location.count.is_some() {
            // Too many selectable words: the decodable ones among the first scanned.
            readable.iter().filter_map(|word| word.and_then(decode)).collect()
        } else {
            // No bounds: words from the base while they decode, corroboration only.
            readable.iter().map_while(|word| word.and_then(decode)).collect()
        };
        return (!targets.is_empty()).then_some(Origin::Table { location, targets, exhaustive: false });
    }
    if let Some(addr) = (cx.constant)(site) {
        return read_only(addr).is_none().then(|| cell(addr).map(Origin::Field)).flatten();
    }
    // An address range the value analysis bounds: one writable cell, or every possible
    // address of a read-only range (the known low zero bits set the step; a possibly
    // unaligned address is read as such).
    let value = ranges.operand(block, address)?;
    let (lo, hi) = value.unsigned()?;
    if read_only(lo).is_none() {
        return (lo == hi).then(|| cell(lo).map(Origin::Field)).flatten();
    }
    let (zeros, _) = value.known_bits()?;
    let step = 1u64 << zeros.trailing_ones().min(63);
    let span = (hi - lo) / step;
    if span >= MAX_TABLE_WORDS || lo % step != 0 {
        return None;
    }
    let count = span + 1;
    let location = Location::of(lo, step, Some(count), access)?;
    (0..count).map(|k| read_only(lo + step * k).and_then(decode)).collect::<Option<Vec<_>>>()
        .map(|targets| Origin::Table { location, targets, exhaustive: true })
}

#[cfg(test)]
mod tests;
