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
//! Only two origins without ABI conditions are exhaustive: a target the value
//! analysis proves constant, and a read-only table whose every word the proved
//! address bounds can select decodes to a known entry. Writable fields and entry
//! parameters only corroborate targets seen elsewhere. A parameter-derived
//! table base identifies where to look. Words admitted as immutable at bases passed
//! by known callers still only corroborate code-pointer candidates.
use std::{
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet, HashMap},
};

use arch_common::Abi;
use ir_core::{
    ast::{Access, Binary, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, ValueId, Width},
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Site},
};
use ir_passes::ReadOnlyImage;

use crate::{
    extract::destination,
    frame::{self, Frame, FrameContract, Slot},
    stride::{self, AddressArithmetic, IndexedObservation},
    value::{self, ValueAnalysis},
};

mod callback;
pub mod flow;
pub use callback::{CallbackStore, InitialDispatch, InitialHead, InitialLink, InitialRead};

/// Table words read for one indirect site, at most.
pub const MAX_TABLE_WORDS: u64 = 1024;

/// A memory location: `bytes`-byte cells in one byte order at `base + stride * i` for
/// `i < count` (`count` `None`: unbounded); `stride` 0 is the single cell at `base`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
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
        let bits = access.width.bits();
        if !(8..=64).contains(&bits) || !bits.is_multiple_of(8) { return None; }
        let bytes = (bits / 8) as u8;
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
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Origin {
    /// A single constant in the recovered context; exhaustive only without conditions.
    Constant(Address),
    /// Words of the read-only image at `location`. With `exhaustive`, the proved address
    /// bounds select only these words and each decodes to a known entry; else `targets`
    /// are the known entries among words the access may read.
    Table { location: Location, targets: Vec<Address>, exhaustive: bool },
    /// A load from writable memory at `location`.
    Field(Location),
    /// The value an entry register had when the function was called.
    Parameter(RegId),
    /// A table loaded relative to an entry register. The argument is the table's
    /// base, not a code pointer (and the table need not be immutable).
    ParameterTable(ParameterTable),
    /// The word at `offset` from a pointer the function loaded from memory (a
    /// dispatch-table slot, `*(*object + offset)`). Its candidates are the words
    /// at that offset from the read-only addresses the image stores
    /// ([`Facts::table_stores`]): corroborated, never a complete set. `vptr` is
    /// the constant displacement of that pointer's load from its base value
    /// (`*(object + vptr)`), where the address has that form.
    Slot {
        offset: i64,
        access: Access,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        vptr: Option<i64>,
        /// A linked initializer reached this specific vptr load. Its placed
        /// address is not a machine constant and cannot close the transfer.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        linked_table: Option<u64>,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ParameterTable {
    pub register: RegId,
    /// Scalar conversion applied to the entry register before address arithmetic.
    pub base_extension: Option<Extension>,
    pub offset: i64,
    pub stride: i64,
    pub arithmetic: AddressArithmetic,
    pub access: Access,
    pub address_width: Width,
    pub bounds: Option<(u64, u64)>,
}

impl ParameterTable {
    /// A bounded run of admitted immutable words, never a proof of table size.
    pub fn words<'a>(&'a self, raw_base: u64, image: &'a ReadOnlyImage<'_>) -> impl Iterator<Item = (u64, u64)> + 'a {
        let base = self.base_extension.map_or(Some(raw_base), |ext| ext.apply(raw_base));
        // Without a stride every index names the same word (a `&dyn` slot): read it once.
        let (lo, hi) = if self.stride == 0 { (0, 0) } else { self.bounds.unwrap_or((0, u64::MAX)) };
        (lo..=hi).take(MAX_TABLE_WORDS as usize).map_while(move |index| {
            if self.address_width.bits() > 64 || self.access.width.bits() > 64 { return None; }
            let sum = base?.wrapping_add_signed(self.offset).wrapping_add(index.wrapping_mul(self.stride as u64));
            let pc = match self.arithmetic {
                AddressArithmetic::Native => sum,
                AddressArithmetic::SignExtended { word, outer_offset } => {
                    Extension { from: word, to: self.address_width, signed: true }.apply(sum)?.wrapping_add_signed(outer_offset)
                }
            } & mask(self.address_width);
            Some((pc, image.read(pc, self.access)?.low_u64()))
        })
    }
}

/// Assumptions of a trace, independent of whether the origin was classified or
/// corroborated. Such a trace never proves an exhaustive set.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Conditions {
    /// An open call preserves the whole modeled value of a callee-saved register.
    pub open_call_preservation: bool,
    /// Ordinary aligned stack memory and the frame analysis's ABI conditions.
    pub stack_frame: bool,
}

impl Conditions {
    pub fn is_empty(self) -> bool {
        !self.open_call_preservation && !self.stack_frame
    }

    fn include(&mut self, other: Self) {
        self.open_call_preservation |= other.open_call_preservation;
        self.stack_frame |= other.stack_frame;
    }
}

/// How a site turns a target value into a machine address.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum Transfer {
    /// A direct call of the trampoline at this entry, which transfers through its register.
    Trampoline(Address),
    /// A computed call in this proved constant execution context.
    Context(ContextId),
}

/// One indirect call: a `call` with a computed target, or a direct call of a register
/// trampoline, whose target is that register's value at the call.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct IndirectSite {
    pub block: BlockId,
    /// Exact guard dispatch, not generic ABI register preservation. Rebuilt
    /// from canonical code when replaying a serialized pre-join catalog.
    #[serde(skip)]
    pub forwarded: bool,
    /// `None`: a computed call whose execution context is not a proved constant.
    pub transfer: Option<Transfer>,
    /// `None`: the target's source is not one of the recognized forms.
    pub origin: Option<Origin>,
    /// Scalar conversion after the source (e.g. MIPS `lw` sign-extends the loaded
    /// word, `lwu` zero-extends it); raw stored or passed values decode through it.
    pub extension: Option<Extension>,
    pub conditions: Conditions,
}

impl IndirectSite {
    /// Decode exactly as the consuming site does, before checking code admission.
    pub fn decode(&self, raw: u64, trampolines: &Evaluations<'_>) -> Option<Address> {
        let target = self.extension.map_or(Some(raw), |ext| ext.apply(raw))?;
        match self.transfer? {
            Transfer::Trampoline(at) => trampolines.target(at, target),
            Transfer::Context(context) => Some(Address { context, pc: target }),
        }
    }
}

/// Project the low `from` bits, then sign or zero extend to `to` bits.
/// When the widths are equal this also represents a low-bit truncation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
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

/// An exact data-flow link between the loaded vptr and the outgoing receiver.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum DispatchReceiver {
    /// With `open_call_preservation`, using the entry table is only a candidate:
    /// a prior call may have replaced the vptr.
    Entry,
    /// An entry receiver whose vptr a frame write may have clobbered.
    /// Use the generic table join without a receiver family or vptr displacement filter.
    EntryShape,
    Store(Site),
}

#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Facts {
    pub sites: Vec<IndirectSite>,
    /// Computed indirect tail transfers (`Term::IndirectJump` blocks whose frame
    /// leaves the entry stack pointer and return address intact) that read a
    /// dispatch-table slot or writable code-pointer field.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tail_sites: Vec<IndirectSite>,
    /// Raw code-pointer values stored as constants to memory.
    pub stores: Vec<(Site, Location, u64)>,
    /// Aligned read-only image addresses stored as pointer-width constants,
    /// through any address: the tables a [`Origin::Slot`] may load from.
    pub table_stores: Vec<(Site, u64)>,
    /// The constant displacement of each such store's address from its base
    /// value (`[object + k] = table`, as a constructor installs a vtable).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub table_store_offsets: Vec<(Site, i64)>,
    /// Callback values at dynamic fields and table pointers installed in an exact cell.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_stores: Vec<CallbackStore>,
    /// The target load and, for an indirect table slot, the preceding pointer load.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_loads: Vec<(BlockId, Site, Option<Site>)>,
    /// Bounded pointer-flow graphs rooted at exact global cells.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub initial_dispatches: Vec<(BlockId, InitialDispatch)>,
    /// Table stores whose destination is based on the incoming first argument.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub receiver_table_stores: Vec<(Site, Conditions)>,
    /// Positive-displacement table stores rooted at the incoming first argument
    /// (secondary C++ vptr installations). Additive corroboration only; never
    /// used for family exclusion or completeness promotion.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub secondary_receiver_stores: Vec<SecondaryReceiverStore>,
    /// Entry dispatches whose open-call premise concerns only receiver registers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub register_only_receivers: Vec<BlockId>,
    /// Receiver evidence for a slot, kept separate from the generic offset join.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dispatch_receivers: Vec<(BlockId, DispatchReceiver, Conditions)>,
    /// Direct calls forwarding the entry receiver with its entry vptr intact.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub receiver_arguments: Vec<(Address, BlockId, Conditions)>,
    /// Stores fed by entry registers, with the exact scalar conversion and its assumptions.
    pub parameter_stores: Vec<ParameterStore>,
    /// Raw code-pointer values passed as constants in argument registers:
    /// (callee, register, value).
    pub arguments: Vec<(Address, RegId, u64)>,
    /// Constant caller arguments for deferred table lookup. Do not treat
    /// these data addresses themselves as executable entries.
    pub table_arguments: Vec<(Address, RegId, u64)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SecondaryReceiverStore {
    pub site: Site,
    pub displacement: i64,
    pub conditions: Conditions,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ParameterStore {
    pub site: Site,
    pub location: Location,
    pub register: RegId,
    pub extension: Option<Extension>,
    pub conditions: Conditions,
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
    pub frame: Option<&'a Frame>,
    /// Returning-path may-writes. Missing targets, including computed callees,
    /// have no preservation proof.
    pub closed_writes: &'a BTreeMap<Address, BTreeSet<RegId>>,
    /// Proved callee return values on a direct call's continuation; the same
    /// facts the primary value analysis of this function used.
    pub returns: &'a dyn Fn(&Term) -> Option<&'a value::ReturnValues>,
    /// Indexed accesses by site, and constant effective addresses by site.
    pub indexed: &'a dyn Fn(Site) -> Option<Indexed>,
    pub constant: &'a dyn Fn(Site) -> Option<u64>,
    pub dispatch_loads: Option<&'a BTreeMap<ValueId, (u64, bool)>>,
}

struct SiteReturns<'c, 'a>(&'c (dyn Fn(&Term) -> Option<&'a value::ReturnValues> + 'a));

impl value::Returns for SiteReturns<'_, '_> {
    fn at(&self, term: &Term) -> Option<&value::ReturnValues> {
        (self.0)(term)
    }
}

/// Trampoline exit evaluations of a run, memoized per (trampoline, value) and metered:
/// past `budget` distinct evaluations a value decodes to nothing, which can only
/// weaken evidence (a table with an undecoded word is not exhaustive). Shared
/// by threads: every [`Self::view`] uses the same memo and budget, and each
/// distinct pair is charged once, whichever thread evaluates it first.
pub struct Evaluations<'t> {
    trampolines: &'t BTreeMap<Address, Trampoline>,
    shared: std::sync::Arc<Metered>,
    /// The distinct pairs looked up since [`Self::watch`] through this view.
    watched: std::sync::Mutex<Option<std::collections::HashSet<(Address, u64)>>>,
}

/// Evaluated (trampoline, value) pairs and the budget left.
type Memo = (HashMap<(Address, u64), Option<Address>>, usize);

struct Metered {
    initial: usize,
    /// Held while one evaluation runs.
    memo: std::sync::Mutex<Memo>,
    refused: std::sync::atomic::AtomicUsize,
}

fn lock<T>(mutex: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

impl<'t> Evaluations<'t> {
    pub fn new(trampolines: &'t BTreeMap<Address, Trampoline>, budget: usize) -> Self {
        let shared = Metered { initial: budget, memo: std::sync::Mutex::new((HashMap::new(), budget)), refused: Default::default() };
        Self { trampolines, shared: std::sync::Arc::new(shared), watched: Default::default() }
    }

    /// Another handle on the same memo and budget, with its own watch.
    pub fn view(&self) -> Self {
        Self { trampolines: self.trampolines, shared: std::sync::Arc::clone(&self.shared), watched: Default::default() }
    }

    /// Start counting the distinct pairs looked up, whether or not they were memoized.
    pub fn watch(&self) {
        *lock(&self.watched) = Some(Default::default());
    }

    /// Stop counting: the distinct pairs looked up since [`Self::watch`].
    pub fn watched(&self) -> usize {
        lock(&self.watched).take().map_or(0, |pairs| pairs.len())
    }

    /// The budget spent so far: one per evaluation performed.
    pub fn spent(&self) -> usize {
        self.shared.initial - lock(&self.shared.memo).1
    }

    pub fn get(&self, at: &Address) -> Option<&'t Trampoline> {
        self.trampolines.get(at)
    }

    /// Where the trampoline at `at` transfers when its register holds `value`.
    pub fn target(&self, at: Address, value: u64) -> Option<Address> {
        if let Some(pairs) = lock(&self.watched).as_mut() {
            pairs.insert((at, value));
        }
        let mut memo = lock(&self.shared.memo);
        if let Some(&known) = memo.0.get(&(at, value)) {
            return known;
        }
        let tramp = self.trampolines.get(&at)?;
        let Some(left) = memo.1.checked_sub(1) else {
            self.shared.refused.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return None;
        };
        memo.1 = left;
        let target = tramp.target(value);
        memo.0.insert((at, value), target);
        target
    }

    /// Distinct evaluations performed, and lookups refused past the budget.
    pub fn counts(&self) -> (usize, usize) {
        (lock(&self.shared.memo).0.len(), self.shared.refused.load(std::sync::atomic::Ordering::Relaxed))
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

    /// Whether the trampoline writes no register but the program counter: its
    /// target is entered with every register of the call.
    pub fn transparent(&self, abi: &Abi<'_>) -> bool {
        self.body.blocks.iter().flat_map(|b| &b.insts)
            .all(|inst| !matches!(inst.op, Op::WriteReg(reg, _) if Some(reg) != abi.program_counter))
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
    collect_impl::<false>(f, ranges, cx, None, None, Default::default())
}

/// Evidence for the receiver walk, not for resolving any transfer semantically.
#[derive(Clone, Copy)]
pub struct DispatchContext<'a> {
    pub source: &'a ir_core::provenance::Provenance,
    /// True only for a modeled direct call whose entire may-write footprint
    /// is disjoint from the vptr cell rooted at the incoming first ABI argument.
    pub preserves_entry_vptr: &'a dyn Fn(BlockId) -> bool,
}

/// Like [`collect`], also trace the first ABI argument at computed dispatches.
pub fn collect_dispatch(f: &Function, ranges: &ValueAnalysis, cx: &Context<'_, '_>, dispatch: DispatchContext<'_>) -> Facts {
    collect_impl::<false>(f, ranges, cx, Some(dispatch), None, Default::default())
}

/// Loader evidence for the indirect-site pass, never a discovery or numeric
/// proof. In particular these imports are not catalog entries for table scans.
#[derive(Clone, Copy, Default)]
pub struct ImageBindings<'a> {
    pub elf_imports: Option<&'a BTreeMap<u64, Address>>,
    pub folded_writes: Option<&'a BTreeMap<Site, ValueId>>,
    pub guard_dispatch: Option<u64>,
}

/// Recover the analysis-only flag for tail facts on reusable SCC replay.
pub fn forwarded_tails(f: &Function, abi: &Abi<'_>, slot: u64) -> Vec<BlockId> {
    let defs = OnceCell::new();
    f.blocks.iter().enumerate().filter_map(|(n,block)| {
        let Term::IndirectJump { target, .. } = &block.term else { return None };
        let id = BlockId(n as u32);
        guard_register(f, defs.get_or_init(|| definitions(f)), abi, id, target, Some(slot)).map(|_| id)
    }).collect()
}

// Demand the exact qword SSA load in this block. This includes a load
// immediately staged through a scratch register, not a reaching-register
// guess across calls or branches. The payload is RAX at the transfer.
fn guard_register(f: &Function, defs: &Definitions, abi: &Abi<'_>, block: BlockId, target: &Operand,
    slot: Option<u64>) -> Option<RegId> {
    let slot = slot?;
    let Operand::Value(id) = target else { return None };
    let &(at, i) = defs.get(id)?;
    if at != block { return None; }
    let inst = &f.blocks[at.0 as usize].insts[i];
    let (Op::ReadMem(access), [Operand::Imm(address)]) = (&inst.op, inst.args.as_slice()) else { return None };
    if access.width != Width::B64 || access.endian != Endian::Little || address.low_u64() != slot { return None; }
    abi.results.first().copied()
}

/// Collect callback candidates from writable initializer addresses as well.
/// These bytes are not inputs to value, frame or exhaustive table proofs.
pub fn collect_initialized(
    f: &Function, ranges: &ValueAnalysis, cx: &Context<'_, '_>, dispatch: Option<DispatchContext<'_>>,
    initial_data: &ReadOnlyImage<'_>, bindings: ImageBindings<'_>,
) -> Facts {
    collect_impl::<false>(f, ranges, cx, dispatch, Some(initial_data), bindings)
}

/// Local pre-catalog analysis for opt-in parameter-table entry seeding. It sees
/// no callee proofs and its results must never change executable IR. As with
/// `collect`, `f` has already been verified during discovery.
pub fn catalog_parameter_facts(
    f: &Function, entry: Address, abi: &Abi<'_>, image: &ReadOnlyImage<'_>,
    contract: FrameContract, trampolines: &Evaluations<'_>,
) -> Result<Facts, String> {
    let mut calls = f.blocks.iter().map(|b| &b.term).filter(|term| matches!(term, Term::Call { .. })).peekable();
    if calls.peek().is_none() {
        return Ok(Facts::default());
    }
    let frame = calls.any(|term| destination(term).is_none_or(|a| trampolines.get(&a).is_some()))
        .then(|| frame::recover_verified(f, abi, contract, Some(entry.context))).transpose()?;
    let image = Some(image);
    let ranges = value::analyze_registers(f, image, None, value::CallFacts::default())?;
    let cx = Context {
        abi, image, trampolines, frame: frame.as_ref(), closed_writes: &BTreeMap::new(), returns: &|_| None,
        entry: &|_| false, entry_pc: &|_| false, indexed: &|_| None, constant: &|_| None,
        dispatch_loads: None,
    };
    let mut facts = collect_impl::<true>(f, &ranges, &cx, None, None, Default::default());
    facts.sites.retain(|site| matches!(site.origin, Some(Origin::ParameterTable(_))));
    Ok(facts)
}

/// The proved targets of `f`'s trampoline calls, before any callee is
/// summarized (pre-catalog, like [`catalog_parameter_facts`]): a constant, or
/// every word of a read-only table the proved bounds select, each a `known`
/// entry, with no assumption, through a trampoline that writes no register but
/// the program counter. Such a call transfers to one of them with the caller's
/// registers, stack and return address.
pub fn catalog_trampoline_targets(
    f: &Function, entry: Address, abi: &Abi<'_>, image: Option<&ReadOnlyImage<'_>>,
    contract: FrameContract, trampolines: &Evaluations<'_>, known: &dyn Fn(Address) -> bool,
) -> Result<Vec<(BlockId, Vec<Address>)>, String> {
    let transparent = |term: &Term| destination(term).and_then(|a| trampolines.get(&a)).is_some_and(|t| t.transparent(abi));
    if !f.blocks.iter().any(|b| transparent(&b.term)) {
        return Ok(Vec::new());
    }
    let frame = frame::recover_verified(f, abi, contract, Some(entry.context))?;
    let ranges = value::analyze_registers(f, image, None, value::CallFacts::default())?;
    let cx = Context {
        abi, image, trampolines, frame: Some(&frame), closed_writes: &BTreeMap::new(), returns: &|_| None,
        entry: known, entry_pc: &|_| false, indexed: &|_| None, constant: &|_| None,
        dispatch_loads: None,
    };
    Ok(collect_impl::<true>(f, &ranges, &cx, None, None, Default::default()).sites.into_iter().filter_map(|site| {
        let targets = match site.origin? {
            Origin::Constant(target) => vec![target],
            Origin::Table { targets, exhaustive: true, .. } => targets,
            Origin::Table { exhaustive: false, .. } | Origin::Field(_) | Origin::Parameter(_)
            | Origin::ParameterTable(_) | Origin::Slot { .. } => return None,
        };
        (site.conditions.is_empty() && !targets.is_empty() && transparent(&f.blocks[site.block.0 as usize].term))
            .then_some((site.block, targets))
    }).collect())
}

/// With `SITES_ONLY`, no stores or passed code pointers: sites and table arguments.
fn collect_impl<const SITES_ONLY: bool>(
    f: &Function, ranges: &ValueAnalysis, cx: &Context<'_, '_>, dispatch: Option<DispatchContext<'_>>,
    initial_data: Option<&ReadOnlyImage<'_>>, bindings: ImageBindings<'_>,
) -> Facts {
    let source = dispatch.map(|d| d.source);
    let defs = definitions(f);
    let pred = predecessors(f);
    let trace = Trace::new(f, ranges, cx, &defs, &pred, dispatch);
    let conditional_ranges = OnceCell::new();
    let conditional = OnceCell::new();
    let fallback = || {
        conditional.get_or_init(|| conditional_ranges.get_or_init(|| trace.conditional()).as_ref()
            .map(|fallback| Trace::new(f, fallback, cx, &defs, &pred, dispatch).abi_conditional(ranges))).as_ref()
    };
    // Raw candidates: the value itself (as a zero-extending consumer sees it) or its ABI
    // decoding names an entry PC in some context; each consumer validates its own decoding.
    let code = |value: u64| (cx.entry_pc)(value)
        || cx.abi.code_pointer.decode(value).is_some_and(|a| (cx.entry)(a) || (cx.entry_pc)(a.pc));
    let mut facts = Facts::default();
    let classify = |site: &mut IndirectSite, start, trampoline: Option<(RegId, Width)>,
        decode: &dyn Fn(u64) -> Option<Address>, dispatch, facts: &mut Facts| {
        let mut load = None;
        let forwarded = match (start, trampoline) {
            (Root::Value(target, block), None) => guard_register(f, &defs, cx.abi, block, target, bindings.guard_dispatch),
            _ => None,
        };
        let start = forwarded.map_or(start, |r| trace.reaching(site.block, f.blocks[site.block.0 as usize].insts.len(), r, Some(Width::B64)));
        let trampoline = trampoline.or(forwarded.map(|r| (r, Width::B64)));
        let external = match site.transfer {
            Some(Transfer::Context(context)) => bindings.elf_imports.map(|_| (context, bindings)),
            Some(Transfer::Trampoline(_)) | None => None,
        };
        let mut receiver = trace.classify(site, start, decode, dispatch, &mut load, external);
        if site.origin.is_none() && let Some(fallback) = fallback() {
            let start = trampoline.map_or(start, |(reg, width)| {
                fallback.reaching(site.block, f.blocks[site.block.0 as usize].insts.len(), reg, Some(width))
            });
            let mut fallback_load = None;
            let prior_conditions = site.conditions;
            receiver = fallback.classify(site, start, decode, dispatch, &mut fallback_load, external);
            if site.origin.is_none() && load.is_some() && load == fallback_load {
                site.conditions = prior_conditions;
            }
            if fallback_load.is_some() || site.origin.is_some() {
                load = fallback_load;
            }
        }
        if forwarded.is_some() {
            site.forwarded = true;
            // The loader may replace the stub. Preserving the register
            // through this open boundary is a premise even for a constant.
            site.conditions.open_call_preservation = true;
            if let Some(Origin::Table { exhaustive, .. }) = &mut site.origin { *exhaustive = false; }
        }
        if let Some((receiver, mut conditions, crossed)) = receiver {
            conditions.include(site.conditions);
            facts.dispatch_receivers.push((site.block, receiver, conditions));
            if receiver == DispatchReceiver::Entry && conditions.open_call_preservation && !crossed {
                facts.register_only_receivers.push(site.block);
            }
        }
        if !SITES_ONLY && (initial_data.is_some() || cx.image.is_some_and(|image| !image.is_empty()))
            && let Some((target, _)) = load
            && matches!(site.origin, None | Some(Origin::Slot { linked_table: None, .. }))
            && let Some(path) = trace.initial_dispatch(target, fallback)
        {
            facts.initial_dispatches.push((site.block, path));
        }
        if let Some((target, table)) = load { facts.callback_loads.push((site.block, target, table)); }
        load.is_some()
    };
    for (n, block) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !ranges.reachable(id) {
            continue;
        }
        if !SITES_ONLY {
            for (index, inst) in block.insts.iter().enumerate() {
                let (Op::WriteMem(access), [address, value]) = (&inst.op, inst.args.as_slice()) else { continue };
                let at = Site::Inst(id, index);
                let location = location(at, *access, address, id, ranges, cx);
                if access.width == cx.abi.pointer_width && let Some(image) = cx.image
                    && let Some(raw) = trace.constant(id, value)
                    && raw.is_multiple_of(u64::from(access.width.bits() / 8))
                    && !code(raw) && image.read(raw, *access).is_some()
                {
                    let site = Site::Inst(id, index);
                    facts.table_stores.push((site, raw));
                    if !trace.is_frame_site(site) && let Some(k) = displacement(f, &defs, Some(cx.abi.stack_pointer), address) {
                        facts.table_store_offsets.push((site, k));
                        let mut conditions = Conditions::default();
                        if dispatch.is_some() && let Some(&receiver) = cx.abi.args.first()
                            && let Some(pointer) = trace.receiver_pointer(Root::Value(address, id), &mut conditions)
                            && pointer.base == PointerBase::Register(receiver)
                        {
                            let ptr_disp = if access.width == Width::B32 {
                                pointer.offset as i32 as i64
                            } else {
                                pointer.offset as i64
                            };
                            if pointer.offset == 0 {
                                facts.receiver_table_stores.push((site, conditions));
                            } else if ptr_disp > 0
                                && ptr_disp == k
                                && k % i64::from(access.width.bits() / 8) == 0
                            {
                                facts.secondary_receiver_stores.push(SecondaryReceiverStore {
                                    site,
                                    displacement: k,
                                    conditions,
                                });
                            }
                        }
                    }
                }
                if let Some(location) = location {
                    if let Some(raw) = trace.constant(id, value).filter(|&raw| {
                        code(raw) || (Extension { signed: true, from: access.width, to: cx.abi.pointer_width })
                            .apply(raw).is_some_and(|extended| extended != raw && code(extended))
                    }) {
                        facts.stores.push((at, location, raw));
                        continue;
                    }
                    let (root, extension, conditions) = trace.root(id, value);
                    if let Root::Register(register) = root {
                        facts.parameter_stores.push(ParameterStore { site: at, location, register, extension, conditions });
                        continue;
                    }
                }
                let destination = if access.width > cx.abi.pointer_width {
                    (cx.constant)(at).or_else(|| trace.constant(id, address)).map(|base| {
                        Location::cell(base, (cx.abi.pointer_width.bits() / 8) as u8, access.endian == Endian::Big)
                    })
                } else { location };
                trace.callback_store(at, *access, value, destination, (&code, initial_data), &mut facts);
            }
        }
        if !SITES_ONLY
            && let Term::IndirectJump { context, target } = &block.term
            && (cx.frame.is_some_and(|frame| frame.tail_ready.contains(&id))
                || guard_register(f, &defs, cx.abi, id, target, bindings.guard_dispatch).is_some())
            && let Some(context) = trace.constant(id, context).and_then(|c| u32::try_from(c).ok()).map(ContextId)
        {
            let mut site = IndirectSite {
                block: id,
                forwarded: false,
                transfer: Some(Transfer::Context(context)),
                origin: None,
                extension: None,
                conditions: Conditions::default(),
            };
            let decode = |pc: u64| Some(Address { context, pc }).filter(|&a| (cx.entry)(a));
            let load = classify(&mut site, Root::Value(target, id), None, &decode, dispatch.is_some(), &mut facts);
            if load || matches!(site.origin, Some(Origin::Slot { .. } | Origin::Field(_))) || site.forwarded {
                facts.tail_sites.push(site);
            }
            continue;
        }
        let Term::Call { context, target, .. } = &block.term else { continue };
        match destination(&block.term) {
            Some(callee) => match cx.trampolines.get(&callee) {
                Some(trampoline) => {
                    let decode = |value: u64| cx.trampolines.target(callee, value).filter(|&a| (cx.entry)(a));
                    let mut site = IndirectSite { block: id, forwarded: false, transfer: Some(Transfer::Trampoline(callee)),
                        origin: None, extension: None, conditions: Conditions::default() };
                    let (reg, width) = (trampoline.register, trampoline.width);
                    classify(&mut site, trace.reaching(id, block.insts.len(), reg, Some(width)), Some((reg, width)), &decode, false, &mut facts);
                    facts.sites.push(site);
                }
                None => {
                    if let Some(source) = source && (cx.entry)(callee) && let Some(conditions) = trace.forwarded_receiver(id, source) {
                        facts.receiver_arguments.push((callee, id, conditions));
                    }
                    for &reg in cx.abi.args {
                        let raw = ranges.register_constant(id, reg).map(|(_, raw)| raw).or_else(||
                            match trace.reaching(id, block.insts.len(), reg, None) {
                                Root::Value(value, at) => trace.constant(at, value),
                                Root::Register(_) | Root::Load(_) | Root::Unknown => None,
                            });
                        if let Some(raw) = raw && cx.image.is_some_and(|image| !image.is_empty()) {
                            facts.table_arguments.push((callee, reg, raw));
                        }
                        if let Some(raw) = raw.filter(|&raw| !SITES_ONLY && code(raw)) {
                            facts.arguments.push((callee, reg, raw));
                        }
                    }
                }
            },
            None => {
                // The IR names the execution context separately from the target PC.
                let context = trace.constant(id, context).and_then(|c| u32::try_from(c).ok()).map(ContextId);
                let mut site = IndirectSite { block: id, forwarded: false, transfer: context.map(Transfer::Context),
                    origin: None, extension: None, conditions: Conditions::default() };
                if let Some(context) = context {
                    let decode = |pc: u64| Some(Address { context, pc }).filter(|&a| (cx.entry)(a));
                    classify(&mut site, Root::Value(target, id), None, &decode, dispatch.is_some(), &mut facts);
                }
                facts.sites.push(site);
            }
        }
    }
    facts
}

type Definitions = BTreeMap<ValueId, (BlockId, usize)>;

/// The constant displacement of an address from its non-stack base value
/// (`base + k`, `k + base`, `base - k`, modulo and signed at the immediate's
/// width), else 0 from the address value itself. A dynamic sum such as a
/// virtual-base thunk's `this + *(vptr - k)` is the object pointer, so its
/// vptr sits at 0. Returns `None` when the base derives from the ABI stack
/// pointer: a frame slot is no object field.
fn displacement(f: &Function, defs: &Definitions, stack_pointer: Option<RegId>, address: &Operand) -> Option<i64> {
    let Operand::Value(id) = address else { return None };
    // `negate` first wraps at the immediate's width: `- 0x80000000:bv32` is `+ 0x80000000:bv32`.
    let signed = |k: &ir_core::bits::Bits, negate: bool| {
        let shift = 64 - u32::from(k.width().bits()).clamp(1, 64);
        let raw = if negate { k.low_u64().wrapping_neg() } else { k.low_u64() };
        ((raw << shift) as i64) >> shift
    };
    let (base, offset) = match defs.get(id) {
        Some(&(at, index)) => {
            let inst = &f.blocks[at.0 as usize].insts[index];
            match (&inst.op, inst.args.as_slice()) {
                (Op::Binary(Binary::Add), [base @ Operand::Value(_), Operand::Imm(k)] | [Operand::Imm(k), base @ Operand::Value(_)]) => (base, signed(k, false)),
                (Op::Binary(Binary::Sub), [base @ Operand::Value(_), Operand::Imm(k)]) => (base, signed(k, true)),
                _ => (address, 0),
            }
        }
        None => (address, 0),
    };
    if let Some(sp) = stack_pointer && is_stack_derived(f, defs, sp, base) {
        return None;
    }
    Some(offset)
}

fn is_stack_derived(f: &Function, defs: &Definitions, sp: RegId, start: &Operand) -> bool {
    let mut pending = vec![start];
    let mut steps = 0usize;
    while let Some(operand) = pending.pop() {
        let Operand::Value(id) = operand else { continue };
        steps += 1;
        if steps > 32 {
            break;
        }
        let Some(&(at, index)) = defs.get(id) else { continue };
        let inst = &f.blocks[at.0 as usize].insts[index];
        match (&inst.op, inst.args.as_slice()) {
            (Op::ReadReg(reg, _), _) if *reg == sp => return true,
            (Op::Binary(Binary::Add | Binary::Sub | Binary::And), args)
            | (Op::SExt(_) | Op::ZExt(_) | Op::Trunc(_) | Op::Extract { lo: 0, .. }, args) => {
                pending.extend(args);
            }
            _ => {}
        }
    }
    false
}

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
            let preds = &mut predecessors[edge.block.0 as usize];
            let source = BlockId(n as u32);
            if preds.last() != Some(&source) {
                preds.push(source);
            }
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
fn constant(defs: &Definitions, ranges: &ValueAnalysis, block: BlockId, value: &Operand) -> Option<u64> {
    let at = match value {
        Operand::Imm(bits) => return Some(bits.low_u64()),
        Operand::Value(id) => defs.get(id).map_or(block, |&(at, _)| at),
    };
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

// Bound each backward walk, including loop-carried register and memory versions.
const MAX_TRACE_STEPS: usize = 128;
const MAX_TRACE_REGISTER_SCAN: usize = 1024;

#[derive(Clone, Copy)]
enum Root<'f> {
    Value(&'f Operand, BlockId),
    Register(RegId),
    Load(Read<'f>),
    Unknown,
}

#[derive(Clone, Copy)]
struct Read<'f> {
    block: BlockId,
    index: usize,
    access: Access,
    address: &'f Operand,
}

#[derive(Clone, Copy, PartialEq)]
enum PointerBase {
    Register(RegId),
    Load(BlockId, usize),
    Value(ValueId),
}

#[derive(Clone, Copy, PartialEq)]
struct Pointer {
    base: PointerBase,
    offset: u64,
}

enum Reload<'f> {
    Scoped(Site, i64),
    Incoming(&'f Slot),
}

struct Trace<'f, 'a, 'i> {
    f: &'f Function,
    ranges: &'f ValueAnalysis,
    cx: &'f Context<'a, 'i>,
    defs: &'f Definitions,
    pred: &'f [Vec<BlockId>],
    indexed: OnceCell<BTreeMap<Site, IndexedObservation>>,
    params: OnceCell<BTreeMap<ValueId, (BlockId, usize)>>,
    reloads: OnceCell<BTreeMap<Site, Reload<'f>>>,
    frame_sites: OnceCell<BTreeSet<Site>>,
    private_writes: OnceCell<BTreeSet<Site>>,
    baseline: Option<&'f ValueAnalysis>,
    dispatch: Option<DispatchContext<'f>>,
}

impl<'f, 'a, 'i> Trace<'f, 'a, 'i> {
    fn new(f: &'f Function, ranges: &'f ValueAnalysis, cx: &'f Context<'a, 'i>, defs: &'f Definitions, pred: &'f [Vec<BlockId>],
        dispatch: Option<DispatchContext<'f>>,
    ) -> Self {
        Self { f, ranges, cx, defs, pred, dispatch,
            indexed: OnceCell::new(), params: OnceCell::new(), reloads: OnceCell::new(),
            frame_sites: OnceCell::new(), private_writes: OnceCell::new(), baseline: None }
    }

    fn is_frame_site(&self, site: Site) -> bool {
        self.frame_sites.get_or_init(|| {
            self.cx.frame.into_iter()
                .flat_map(|frame| frame.slots.values().chain(frame.realigned_slots.values()))
                .flat_map(|slot| slot.reads.iter().chain(&slot.writes).copied())
                .collect()
        }).contains(&site)
    }

    fn is_private_write(&self, site: Site) -> bool {
        self.private_writes.get_or_init(|| self.cx.frame.into_iter()
            .filter(|frame| frame.contract() == FrameContract::AbiPrivateLocals)
            .flat_map(|frame| frame.slots.values().filter(move |slot| {
                slot.is_private_local() || frame.entry_receiver_disjoint_home(self.cx.abi, slot.offset, slot.width)
            }))
            .flat_map(|slot| slot.writes.iter().copied())
            .collect()).contains(&site)
    }

    fn abi_conditional(mut self, baseline: &'f ValueAnalysis) -> Self {
        self.baseline = Some(baseline);
        self
    }

    fn closed(&self, term: &Term) -> Option<&BTreeSet<RegId>> {
        self.cx.closed_writes.get(&destination(term)?)
    }

    /// `Some(true)` denotes preservation under the ABI rather than a closed write proof.
    fn call_preservation(&self, term: &Term, reg: RegId, allow_open: bool) -> Option<bool> {
        let abi = self.cx.abi;
        let closed = self.closed(term);
        if reg == abi.stack_pointer && (abi.call_return_stack_adjust != 0 || closed.is_none()) {
            return None;
        }
        match closed {
            Some(written) => (!written.contains(&reg)).then_some(false),
            None => (allow_open && abi.callee_saved.contains(&reg)).then_some(true),
        }
    }

    /// Charge all inspected edges, including infeasible ones, and the work of
    /// refining a candidate edge. Exhaustion is not evidence that it is dead.
    fn reaches_successor(&self, from: BlockId, to: BlockId, budget: &mut usize) -> Option<bool> {
        for (i, edge) in self.f.blocks[from.0 as usize].term.edges().enumerate() {
            *budget = budget.checked_sub(1)?;
            if edge.block == to && self.ranges.reachable_edge_metered(from, i, budget)? {
                return Some(true);
            }
        }
        Some(false)
    }

    fn conditional(&self) -> Option<ValueAnalysis> {
        if !self.f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }) && self.closed(&b.term).is_none()) {
            return None;
        }
        let kept = |term: &Term, reg| self.call_preservation(term, reg, true).is_some();
        let returns = SiteReturns(self.cx.returns);
        let calls = value::CallFacts { preserves: Some(&kept), returns: Some(&returns) };
        value::analyze_registers(self.f, self.cx.image, None, calls).ok()
    }

    fn constant(&self, block: BlockId, arg: &Operand) -> Option<u64> {
        constant(self.defs, self.ranges, block, arg)
    }

    fn reaching(&self, block: BlockId, end: usize, reg: RegId, width: Option<Width>) -> Root<'f> {
        self.reaching_register(block, end, reg, width, self.baseline.is_some(), None)
            .map_or(Root::Unknown, |(root, _)| root)
    }

    fn committed(&self, block: BlockId, index: usize, payload: &'f Operand, bindings: Option<ImageBindings<'_>>) -> Root<'f> {
        if let Some(id) = bindings.and_then(|b| b.folded_writes?.get(&Site::Inst(block,index)))
            && let Some(&(from,read)) = self.defs.get(id) {
            let inst = &self.f.blocks[from.0 as usize].insts[read];
            if let Op::ReadMem(access) = inst.op {
                return Root::Load(Read {block:from,index:read,access,address:&inst.args[0]});
            }
        }
        Root::Value(payload,block)
    }

    /// Find a single reaching register definition. A write ends its path;
    /// all feasible predecessors must agree, including paths around loops.
    fn reaching_register(
        &self, mut block: BlockId, mut end: usize, reg: RegId, width: Option<Width>, allow_open: bool, bindings: Option<ImageBindings<'_>>,
    ) -> Option<(Root<'f>, bool)> {
        let mut pending = [BlockId(0); MAX_TRACE_STEPS];
        let (mut cursor, mut queued) = (0, 0);
        let mut result = None;
        let (mut budget, mut scan) = (MAX_TRACE_STEPS, MAX_TRACE_REGISTER_SCAN);
        let mut open_call = false;
        loop {
            budget = budget.checked_sub(1)?;
            let body = &self.f.blocks[block.0 as usize];
            let mut reaching = None;
            for (index,inst) in body.insts[..end].iter().enumerate().rev() {
                scan = scan.checked_sub(1)?;
                if let Op::WriteReg(written, w) = inst.op && written == reg {
                    if width.is_some_and(|read| read != w) { return None; }
                    reaching = Some(self.committed(block,index,&inst.args[0],bindings));
                    break;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
            }
            if reaching.is_none() && block == BlockId(0) {
                if !self.pred[0].is_empty() { return None; }
                reaching = Some(Root::Register(reg));
            }
            if let Some(reaching) = reaching {
                match (result, reaching) {
                    (None, _) => result = Some(reaching),
                    (Some(Root::Value(a, at)), Root::Value(b, bt)) if a == b => {
                        // Parameter facts are queried at the writer; an
                        // instruction result instead uses its defining block.
                        if at != bt && matches!(a, Operand::Value(id) if !self.defs.contains_key(id)) {
                            return None;
                        }
                    }
                    (Some(Root::Register(a)), Root::Register(b)) if a == b => {}
                    (Some(Root::Load(a)), Root::Load(b)) if (a.block,a.index) == (b.block,b.index) => {}
                    _ => return None,
                }
            } else {
                for &previous in &self.pred[block.0 as usize] {
                    // For exact import provenance a conservative superset
                    // suffices: every live predecessor must carry the same
                    // read. Avoid spending the trace on refining unrelated
                    // branch facts and phi arguments around a saved register.
                    let live = if bindings.is_some() {
                        self.ranges.reachable(previous)
                    } else {
                        self.reaches_successor(previous, block, &mut budget)?
                    };
                    if !live { continue; }
                    let term = &self.f.blocks[previous.0 as usize].term;
                    if matches!(term, Term::Call { .. }) {
                        open_call |= self.call_preservation(term, reg, allow_open)?;
                    }
                    if !pending[..queued].contains(&previous) {
                        *pending.get_mut(queued)? = previous;
                        queued += 1;
                    }
                }
            }
            if cursor == queued { return result.map(|root| (root, open_call)); }
            block = pending[cursor];
            end = self.f.blocks[block.0 as usize].insts.len();
            cursor += 1;
        }
    }

    fn same_address(&self, a: &Operand, b: &Operand) -> bool {
        if a == b { return true; }
        let defining = |operand: &Operand| {
            let Operand::Value(id) = operand else { return None };
            let &(block, index) = self.defs.get(id)?;
            let inst = &self.f.blocks[block.0 as usize].insts[index];
            (inst.results.len() == 1 && inst.op.is_total_pure()).then_some(inst)
        };
        defining(a).zip(defining(b)).is_some_and(|(a, b)| a.op == b.op && a.args == b.args)
    }

    fn reload(&self, read: Site, access: Access) -> Option<(Site, i64)> {
        let Site::Inst(mut block, mut end) = read else { return None };
        let frame = self.cx.frame?;
        let reloads = self.reloads.get_or_init(|| {
            let mut reads = BTreeMap::new();
            for slot in frame.slots.values().filter(|slot| slot.offset >= 0) {
                reads.extend(slot.reads.iter().map(|&read| (read, Reload::Incoming(slot))));
            }
            // This witness names an entry-SP displacement, never a dynamic anchor.
            for web in frame.scoped.iter().filter(|web| !web.has_entry && web.realigned.is_none()) {
                if let &[write] = web.writes.as_slice() {
                    reads.extend(web.reads.iter().map(|&read| (read, Reload::Scoped(write, web.offset))));
                }
            }
            reads
        });
        // A store to an incoming or escaped home slot still reaches a subsequent
        // read with no intervening write, call, or host event.
        let slot = match *reloads.get(&read)? {
            Reload::Scoped(write, offset) => return Some((write, offset)),
            Reload::Incoming(slot) => slot,
        };
        let address = &self.f.blocks[block.0 as usize].insts[end].args[0];
        for _ in 0..MAX_TRACE_STEPS {
            let body = &self.f.blocks[block.0 as usize];
            for (index, inst) in body.insts[..end].iter().enumerate().rev() {
                if matches!(inst.op, Op::WriteMem(_)) {
                    let site = Site::Inst(block, index);
                    return (slot.width == access.width && slot.writes.binary_search(&site).is_ok()
                        && self.same_address(address, &inst.args[0]))
                        .then_some((site, slot.offset));
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    return None;
                }
            }
            if block == BlockId(0) { return None; }
            let &[previous] = self.pred[block.0 as usize].as_slice() else { return None };
            let previous_body = &self.f.blocks[previous.0 as usize];
            if matches!(previous_body.term, Term::Call { .. }) { return None; }
            block = previous;
            end = previous_body.insts.len();
        }
        None
    }

    fn root<'s>(&'s self, block: BlockId, value: &'s Operand) -> (Root<'s>, Option<Extension>, Conditions) {
        self.trace_root(block, value, None)
    }

    // External addresses are synthetic. Walk through constant register
    // values and exact frame reloads to the binding read, never arithmetic.
    fn trace_root<'s>(&'s self, block: BlockId, value: &'s Operand, bindings: Option<ImageBindings<'_>>) -> (Root<'s>, Option<Extension>, Conditions) {
        let mut root = Root::Value(value, block);
        let mut extension = None;
        let mut conditions = Conditions { open_call_preservation: self.baseline.is_some(), stack_frame: false };
        for _ in 0..MAX_TRACE_STEPS {
            let Root::Value(operand, block) = root else { return (root, extension, conditions) };
            if bindings.is_none() && self.constant(block, operand).is_some() {
                return (root, extension, conditions);
            }
            let Operand::Value(id) = operand else { break };
            let Some(&(at, index)) = self.defs.get(id) else { break };
            let inst = &self.f.blocks[at.0 as usize].insts[index];
            let site = Site::Inst(at, index);
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, width), []) => root = self.reaching_register(at,index,*reg,Some(*width),self.baseline.is_some(),bindings)
                    .map_or(Root::Unknown,|(root,_)| root),
                (Op::ReadMem(access), [address]) => {
                    root = Root::Load(Read { block: at, index, access: *access, address });
                    if let Some((Site::Inst(from, write), offset)) = self.reload(site, *access)
                        && self.ranges.dominates(from.0 as usize, at.0 as usize)
                        && (from != at || write < index)
                    {
                        let store = &self.f.blocks[from.0 as usize].insts[write];
                        let Op::WriteMem(stored) = store.op else { break };
                        let bytes = stored.width.bits() / 8;
                        let aligned = |align: u16| {
                            let required = align.max(bytes);
                            self.cx.abi.stack_alignment >= required && offset.rem_euclid(i64::from(required)) == 0
                        };
                        if stored.width == access.width && stored.endian == access.endian
                            && stored.width.bits().is_multiple_of(8) && bytes.is_power_of_two()
                            && aligned(stored.align) && aligned(access.align)
                        {
                            root = self.committed(from,write,&store.args[1],bindings);
                            conditions.stack_frame = true;
                        }
                    }
                }
                _ if bindings.is_some() => break,
                (Op::SExt(to) | Op::ZExt(to) | Op::Trunc(to), [inner]) => {
                    let from = if matches!(inst.op, Op::Trunc(_)) {
                        *to
                    } else if let Some(value) = self.ranges.operand(at, inner) {
                        value.width()
                    } else { break };
                    let inner_ext = Extension { from, to: *to, signed: matches!(inst.op, Op::SExt(_)) };
                    extension = match extension {
                        Some(outer) => match compose(outer, inner_ext) { Some(ext) => Some(ext), None => break },
                        None => Some(inner_ext),
                    };
                    root = Root::Value(inner, at);
                }
                (Op::Binary(Binary::Rol | Binary::Ror | Binary::Shl | Binary::LShr | Binary::AShr), [value, amount])
                    if self.ranges.operand(at, amount).and_then(|v| v.unsigned()) == Some((0, 0)) =>
                {
                    root = Root::Value(value, at);
                }
                _ => break,
            }
        }
        (Root::Unknown, extension, conditions)
    }

    fn receiver_register(&self, block: BlockId, end: usize, reg: RegId, conditions: &mut Conditions) -> Root<'f> {
        let Some((root, open_call)) = self.reaching_register(block, end, reg, Some(self.cx.abi.pointer_width), true, None)
            else { return Root::Unknown };
        conditions.open_call_preservation |= open_call;
        root
    }

    fn receiver_pointer<'s>(&'s self, mut root: Root<'s>, conditions: &mut Conditions) -> Option<Pointer> {
        let mut offset = 0u64;
        for _ in 0..MAX_TRACE_STEPS {
            let base = match root {
                Root::Register(reg) if reg != self.cx.abi.stack_pointer => PointerBase::Register(reg),
                Root::Load(read) => PointerBase::Load(read.block, read.index),
                Root::Value(original @ Operand::Value(id), _) => {
                    let &(block, index) = self.defs.get(id)?;
                    let inst = &self.f.blocks[block.0 as usize].insts[index];
                    match (&inst.op, inst.args.as_slice()) {
                        (Op::ReadReg(reg, width), []) if *width == self.cx.abi.pointer_width => {
                            root = self.receiver_register(block, index, *reg, conditions);
                            continue;
                        }
                        (Op::ReadMem(access), _) if access.width == self.cx.abi.pointer_width => {
                            // `root` traces proven frame reloads, not arbitrary vptr writes.
                            let (source, extension, reload) = self.root(block, original);
                            if extension.is_some() { return None; }
                            conditions.stack_frame |= reload.stack_frame;
                            root = source;
                            if matches!(root, Root::Value(Operand::Value(value), _) if value == id) { return None; }
                            continue;
                        }
                        (Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb,
                            [base @ Operand::Value(_), Operand::Imm(k), carry @ ..])
                        | (Op::Binary(Binary::Add) | Op::Adc, [Operand::Imm(k), base @ Operand::Value(_), carry @ ..])
                            if k.width() == self.cx.abi.pointer_width && inst.results[0].id == *id
                                && (carry.is_empty() || matches!(carry, [Operand::Imm(c)] if c.low_u64() == 0)) =>
                        {
                            let delta = if matches!(inst.op, Op::Binary(Binary::Sub) | Op::Sbb) {
                                k.low_u64().wrapping_neg()
                            } else {
                                k.low_u64()
                            };
                            offset = offset.wrapping_add(delta);
                            root = Root::Value(base, block);
                            continue;
                        }
                        _ => PointerBase::Value(*id),
                    }
                }
                Root::Register(_) | Root::Value(Operand::Imm(_), _) | Root::Unknown => return None,
            };
            return Some(Pointer { base, offset });
        }
        None
    }

    /// An earlier computed call used the same entry receiver and loaded its
    /// target through that object's primary vptr. This is not a write proof.
    fn calls_through_entry_vptr(&self, block: BlockId, target: &Operand, entry: Pointer, this: RegId) -> bool {
        let (Root::Load(target), None, mut conditions) = self.root(block, target) else { return false };
        let Some((_, vptr)) = self.slot(target.block, target.address, target.access, &mut conditions) else { return false };
        let arg = self.receiver_register(block, self.f.blocks[block.0 as usize].insts.len(), this, &mut conditions);
        self.receiver_pointer(arg, &mut conditions) == Some(entry)
            && self.receiver_pointer(Root::Value(vptr.address, vptr.block), &mut conditions) == Some(entry)
    }

    /// Follow the reaching entry vptr or local table store on all paths.
    fn reaching_vptr(
        &self, (mut block, mut end): (BlockId, usize), vptr: Pointer, this: RegId, store_endian: Option<Endian>,
        mut return_push: Option<Site>, conditions: &mut Conditions,
    ) -> Option<(DispatchReceiver, bool)> {
        let entry_base = vptr.base == PointerBase::Register(this) && vptr.offset == 0;
        let write_width = self.cx.abi.pointer_width;
        let mut pending = [BlockId(0); MAX_TRACE_STEPS];
        let (mut cursor, mut queued) = (0, 0);
        let mut result = None;
        let mut crossed_open_call = false;
        let mut unknown_store = false;
        loop {
            let body = &self.f.blocks[block.0 as usize];
            let mut reaching = None;
            let mut blocked = false;
            for (index, inst) in body.insts[..end].iter().enumerate().rev() {
                if let (Op::WriteMem(access), [address, value]) = (&inst.op, inst.args.as_slice()) {
                    let site = Site::Inst(block, index);
                    if entry_base && (self.is_private_write(site) || return_push == Some(site)) {
                        conditions.stack_frame = true;
                        continue;
                    }
                    if entry_base && store_endian.is_some() && self.is_frame_site(site) {
                        // The store may install a different table, and a frame
                        // store has no object-relative displacement of its own.
                        reaching = Some(DispatchReceiver::EntryShape);
                        break;
                    }
                    let store = self.receiver_pointer(Root::Value(address, block), conditions)?;
                    if store.base != vptr.base { return None; }
                    let distance = store.offset.wrapping_sub(vptr.offset) as i64;
                    if distance <= -i64::from(access.width.bits().div_ceil(8))
                        || distance >= i64::from(write_width.bits() / 8)
                    {
                        continue;
                    }
                    if distance == 0 && access.width == write_width && store_endian == Some(access.endian)
                        && self.constant(block, value).and_then(|table| self.cx.image?.read(table, *access)).is_some()
                    {
                        reaching = Some(DispatchReceiver::Store(site));
                    } else {
                        // This arm cannot anchor a table. Keep walking siblings
                        // for the generic fallback triggered by a frame store.
                        unknown_store = true;
                    }
                    blocked = true;
                    break;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
            }
            if !blocked && reaching.is_none() && block == BlockId(0) {
                if !entry_base || !self.pred[0].is_empty() { return None; }
                reaching = Some(DispatchReceiver::Entry);
            }
            if let Some(reaching) = reaching {
                result = Some(match (result, reaching) {
                    (None, next) => next,
                    (Some(prior), next) if prior == next => next,
                    (Some(DispatchReceiver::EntryShape), _) | (Some(_), DispatchReceiver::EntryShape) => DispatchReceiver::EntryShape,
                    _ => return None,
                });
            } else if !blocked {
                for &previous in &self.pred[block.0 as usize] {
                    if !self.ranges.reachable(previous) { continue; }
                    let body = &self.f.blocks[previous.0 as usize];
                    if let Term::Call { target, .. } = &body.term {
                        if !entry_base || self.cx.frame.is_none_or(|frame| frame.contract() != FrameContract::AbiPrivateLocals) {
                            return None;
                        }
                        let dispatch = self.dispatch?;
                        if destination(&body.term).is_some() {
                            if !(dispatch.preserves_entry_vptr)(previous) { return None; }
                        } else {
                            if store_endian.is_none() || !self.calls_through_entry_vptr(previous, target, vptr, this) {
                                return None;
                            }
                            crossed_open_call = true;
                            conditions.open_call_preservation = true;
                        }
                        conditions.stack_frame = true;
                    }
                    if !pending[..queued].contains(&previous) {
                        *pending.get_mut(queued)? = previous;
                        queued += 1;
                    }
                }
            }
            if cursor == queued {
                return result.filter(|&receiver| match (crossed_open_call, unknown_store) {
                    (true, _) => !unknown_store && receiver == DispatchReceiver::Entry,
                    (false, true) => receiver == DispatchReceiver::EntryShape,
                    (false, false) => true,
                })
                    .map(|receiver| (receiver, crossed_open_call));
            }
            block = pending[cursor];
            return_push = self.dispatch.and_then(|dispatch| {
                matches!(self.f.blocks[block.0 as usize].term, Term::Call { .. })
                    .then(|| self.return_push(block, dispatch.source)).flatten()
            });
            end = self.f.blocks[block.0 as usize].insts.len();
            cursor += 1;
        }
    }

    /// A sourced return-address store that commits a fresh stack slot disjoint
    /// from the entry receiver, not an arbitrary store in the call's block.
    fn return_push(&self, block: BlockId, source: &ir_core::provenance::Provenance) -> Option<Site> {
        let frame = self.cx.frame?;
        let abi = self.cx.abi;
        if frame.contract() != FrameContract::AbiPrivateLocals || !frame::has_stack_return(abi) { return None; }
        let arch_common::ReturnAddress::Stack { endian, .. } = abi.return_address else { return None };
        let [call] = source.get(&Site::Term(block))?.as_ref() else { return None };
        let fallthrough = call.address.pc.checked_add(call.bytes.len() as u64)?;
        let body = &self.f.blocks[block.0 as usize];
        let (sp_write, sp) = body.insts.iter().enumerate().rev().find(|(_, inst)| {
            matches!(inst.op, Op::WriteReg(reg, _) if reg == abi.stack_pointer)
        })?;
        let [sp] = sp.args.as_slice() else { return None };
        let (index, store) = body.insts[..sp_write].iter().enumerate().rfind(|(_, inst)| matches!(inst.op, Op::WriteMem(_)))?;
        let (Op::WriteMem(access), [address, value]) = (&store.op, store.args.as_slice()) else { return None };
        let site = Site::Inst(block, index);
        if address != sp || access.width != abi.pointer_width || access.endian != endian
            || self.constant(block, value) != Some(fallthrough)
            || source.get(&site)?.as_ref() != std::slice::from_ref(call)
        {
            return None;
        }
        // Local classifies only the start. The whole store must lie below entry
        // SP, within the allocation established by the matching SP write.
        let bytes = i64::from(access.width.bits() / 8);
        frame.slots.values().any(|slot| {
            slot.offset <= -bytes && slot.width == access.width && slot.writes.binary_search(&site).is_ok()
        })
            .then_some(site)
    }

    fn forwarded_receiver(&self, block: BlockId, source: &ir_core::provenance::Provenance) -> Option<Conditions> {
        let &this = self.cx.abi.args.first()?;
        let mut conditions = Conditions::default();
        let end = self.f.blocks[block.0 as usize].insts.len();
        let arg = self.receiver_register(block, end, this, &mut conditions);
        let entry = Pointer { base: PointerBase::Register(this), offset: 0 };
        if self.receiver_pointer(arg, &mut conditions)? != entry { return None; }
        self.reaching_vptr((block, end), entry, this, None, self.return_push(block, source), &mut conditions)?;
        Some(conditions)
    }

    fn dispatch_receiver(&self, block: BlockId, load: &Read<'_>) -> Option<(DispatchReceiver, Conditions, bool)> {
        let &this = self.cx.abi.args.first()?;
        let mut conditions = Conditions::default();
        let vptr = self.receiver_pointer(Root::Value(load.address, load.block), &mut conditions)?;
        let arg = self.receiver_register(block, self.f.blocks[block.0 as usize].insts.len(), this, &mut conditions);
        if self.receiver_pointer(arg, &mut conditions)? != vptr { return None; }
        let (receiver, crossed) = self.reaching_vptr((load.block, load.index), vptr, this, Some(load.access.endian), None, &mut conditions)?;
        Some((receiver, conditions, crossed))
    }

    /// A pointer-width load at a constant offset from a pointer itself loaded
    /// from memory: [`Origin::Slot`].
    fn slot<'s>(&'s self, block: BlockId, address: &'s Operand, access: Access,
        conditions: &mut Conditions,
    ) -> Option<(Origin, Read<'s>)> {
        if access.width != self.cx.abi.pointer_width {
            return None;
        }
        let width = u32::from(access.width.bits());
        let signed = |k: u64| ((k << (64 - width)) as i64) >> (64 - width);
        let (base, offset) = match address {
            Operand::Value(id) => {
                let &(at, index) = self.defs.get(id)?;
                let inst = &self.f.blocks[at.0 as usize].insts[index];
                match (&inst.op, inst.args.as_slice()) {
                    (Op::Binary(Binary::Add), [base @ Operand::Value(_), Operand::Imm(k)])
                    | (Op::Binary(Binary::Add), [Operand::Imm(k), base @ Operand::Value(_)]) => ((base, at), signed(k.low_u64())),
                    (Op::Binary(Binary::Sub), [base @ Operand::Value(_), Operand::Imm(k)]) => ((base, at), signed(k.low_u64().wrapping_neg())),
                    _ => ((address, block), 0),
                }
            }
            Operand::Imm(_) => return None,
        };
        let (root, extension, base_conditions) = self.root(base.1, base.0);
        let Root::Load(pointer) = root else { return None };
        if extension.is_some() || pointer.access.width != access.width {
            return None;
        }
        conditions.include(base_conditions);
        let load_site = Site::Inst(pointer.block, pointer.index);
        let vptr = (!self.is_frame_site(load_site))
            .then(|| displacement(self.f, self.defs, Some(self.cx.abi.stack_pointer), pointer.address))
            .flatten();
        let linked_table = self.cx.dispatch_loads
            .and_then(|loads| loads.get(&self.f.blocks[pointer.block.0 as usize].insts[pointer.index].results[0].id))
            .map(|&(table, stack_frame)| {
                conditions.stack_frame |= stack_frame;
                table
            });
        Some((Origin::Slot { offset, access, vptr, linked_table }, pointer))
    }

    fn indexed(&self, site: Site) -> Option<&IndexedObservation> {
        let preserved = |term: &Term, reg| self.call_preservation(term, reg, self.baseline.is_some()).is_some();
        self.indexed.get_or_init(|| stride::recover_verified(self.f, self.ranges, self.cx.abi, Some(&preserved))
            .1.into_iter().map(|obs| (obs.access.site, obs)).collect()).get(&site)
    }

    fn classify(&self, site: &mut IndirectSite, start: Root<'f>, decode: &dyn Fn(u64) -> Option<Address>,
        dispatch: bool, load: &mut Option<(Site, Option<Site>)>,
        external: Option<(ContextId, ImageBindings<'_>)>,
    ) -> Option<(DispatchReceiver, Conditions, bool)> {
        let mut receiver = None;
        let (root, extension, mut conditions) = match start {
            Root::Value(value, block) => self.root(block, value),
            root @ (Root::Register(_) | Root::Load(_) | Root::Unknown) =>
                (root, None, Conditions { open_call_preservation: self.baseline.is_some(), stack_frame: false }),
        };
        let decode = |raw| match extension {
            Some(ext) => ext.apply(raw).and_then(decode),
            None => decode(raw),
        };
        let mut origin = match root {
            Root::Value(value, at) => self.constant(at, value).and_then(|pc| decode(pc).or_else(|| {
                let (context, bindings) = external?;
                let imports = bindings.elf_imports?;
                let target = Address { context, pc };
                let Root::Value(start,block) = start else { return None };
                if extension.is_some() { return None; }
                let (Root::Load(read), _, provenance) = self.trace_root(block,start,Some(bindings)) else { return None };
                let slot = self.constant(read.block, read.address)?;
                if read.access.width != Width::B64 || read.access.endian != Endian::Little
                    || imports.get(&slot) != Some(&target) || self.cx.image?.read(slot, read.access)?.low_u64() != pc {
                    return None;
                }
                conditions.include(provenance);
                Some(target)
            })).map(Origin::Constant),
            Root::Register(reg) => Some(Origin::Parameter(reg)),
            Root::Load(read) => {
                let block = read.block;
                let at = Site::Inst(block, read.index);
                *load = Some((at, None));
                let indexed = (self.cx.indexed)(at).or_else(|| {
                    let baseline = self.baseline?;
                    let obs = self.indexed(at)?;
                    // This pass adds ABI-derived bases, not unrelated table
                    // guesses that also could have been made without a call.
                    if constant(self.defs, baseline, block, &obs.access.base).is_some() { return None; }
                    let base = obs.constant_base?;
                    (obs.access.arithmetic == AddressArithmetic::Native && obs.access.stride > 0).then(|| Indexed {
                        base: base.wrapping_add_signed(obs.access.offset),
                        stride: obs.access.stride.unsigned_abs(),
                        bounds: obs.access.count_bound,
                    })
                });
                let access = read.access;
                let width = self.ranges.operand(block, read.address).map(|v| v.width());
                let address = read.address;
                loaded(read, self.ranges, self.cx, indexed, &decode).or_else(|| {
                    let obs = self.indexed(at)?;
                    let (root, base_extension, base_conditions) = self.root(block, &obs.access.base);
                    let Root::Register(register) = root else { return None };
                    conditions.stack_frame |= base_conditions.stack_frame;
                    Some(Origin::ParameterTable(ParameterTable {
                        register, base_extension, offset: obs.access.offset, stride: obs.access.stride,
                        access, address_width: width?, bounds: obs.access.count_bound,
                        arithmetic: obs.access.arithmetic,
                    }))
                }).or_else(|| {
                    let (origin, pointer) = self.slot(block, address, access, &mut conditions)?;
                    *load = Some((at, Some(Site::Inst(pointer.block, pointer.index))));
                    if dispatch { receiver = self.dispatch_receiver(site.block, &pointer); }
                    Some(origin)
                }).or_else(|| {
                    if indexed.is_some() || self.cx.image.is_none_or(|image| image.is_empty())
                        || self.cx.abi.pointer_width != access.width
                    { return None; }
                    let pointer = self.receiver_pointer(Root::Value(address, block), &mut conditions)?;
                    let PointerBase::Register(register) = pointer.base else { return None };
                    if !self.cx.abi.args.contains(&register) { return None; }
                    Some(Origin::ParameterTable(ParameterTable {
                        register, base_extension: None, offset: pointer.offset as i64, stride: 0,
                        access, address_width: width?, bounds: None, arithmetic: AddressArithmetic::Native,
                    }))
                })
            }
            Root::Unknown => None,
        };
        if let Some(Origin::Table { exhaustive, .. }) = &mut origin && !conditions.is_empty() {
            *exhaustive = false;
        }
        if origin.is_some() || load.is_some() || self.baseline.is_none() {
            site.origin = origin;
            site.extension = extension;
            site.conditions = conditions;
        }
        receiver
    }
}

/// Compose low-bit projections when the result is still one scalar conversion.
fn compose(outer: Extension, inner: Extension) -> Option<Extension> {
    if outer.from <= inner.from {
        return Some(outer);
    }
    if !inner.signed || outer.signed || outer.from == outer.to {
        return Some(Extension { signed: inner.signed, from: inner.from, to: outer.to });
    }
    None
}

/// The origin of a value loaded from `address` with `access` at `site`.
fn loaded(
    Read { block, index, access, address }: Read<'_>, ranges: &ValueAnalysis, cx: &Context<'_, '_>,
    indexed: Option<Indexed>, decode: &dyn Fn(u64) -> Option<Address>,
) -> Option<Origin> {
    let site = Site::Inst(block, index);
    let cell = |base: u64| Location::of(base, 0, Some(1), access);
    let read_only = |addr: u64| cx.image.and_then(|image| image.read(addr, access)).map(|value| value.low_u64());
    let width = ranges.operand(block, address)?.width();
    if let Some(indexed) = indexed {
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
