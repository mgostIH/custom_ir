//! Register and may-memory effects over verified L1. Regions describe addresses
//! touched by observed operations, not object bounds or alias classes.
pub mod registers;
mod out_writes;
mod linked;
pub use linked::{ExportSummary, Placement};
pub use out_writes::{MAX_OUT_WRITES, OutWrite};
pub(crate) use out_writes::clear_of_field;
use out_writes::Fields;
use crate::{
    Analysis,
    globals::{self, CellGround, CellKey, Globals},
    module::components::callee_first,
    specialization::Key,
    stride::AddressArithmetic,
    fx::FxHashMap,
    value::{AbsVal, ValueAnalysis, transfer_into},
};
use arch_common::{Abi, PointerDisplacement};
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Provenance, Site},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque, hash_map};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum RegionBase {
    Global(u64),
    /// Value of an ABI argument register at function entry.
    Register(RegId),
    /// Index in the function's explicit SSA parameters (not an ABI register).
    Parameter(usize),
    /// Value of the ABI stack pointer at function entry.
    Stack,
    /// A word read from this exact pointer cell during the summarized
    /// activation, by this function or a callee; at an address width wider than
    /// the cell it is the sign-extended word. This names where a pointer was
    /// loaded, not which load, the cell's current contents, or a fixed address:
    /// the cell may be rewritten between loads, so two such regions are neither
    /// known equal nor known disjoint from each other or from any other region.
    Loaded(CellKey),
    /// What a word load left, during the summarized activation, from a
    /// pointer cell that has no one constant address ([`Slot`]): the word
    /// there, or on an ISA that rotates the word of an unaligned load, the
    /// rotated one. As with [`Self::Loaded`] this names where a pointer was
    /// read, not which read or what the cell holds: two such regions are
    /// neither known equal nor known disjoint.
    LoadedFrom(Slot),
}

/// What the address of a pointer cell is relative to.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum SlotBase {
    /// A constant address, of a sequence of cells: one cell is [`RegionBase::Loaded`].
    Global(u64),
    /// The value of an ABI argument register at function entry.
    Register(RegId),
    /// A word read from this exact pointer cell during the activation.
    Cell(CellKey),
}

/// Distinct path segments a pointer may be read through, a constant root
/// cell counting as one. A repeated segment can represent unbounded loads.
pub const MAX_LOAD_DEPTH: usize = 3;

/// One cell of a [`Slot`]: at `offset` from the pointer its chain has so far,
/// the sum taken as `arithmetic` says modulo `address`; with a nonzero
/// `step`, some cell of the sequence `offset + step * k` from there, with no
/// bound on which. `width` is the width of the word read there.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct Link {
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub address: Width,
    pub width: Width,
    pub step: u64,
    /// One or more loads, each at this displacement from the preceding word.
    pub repeated: bool,
}

impl Link {
    /// What fills a [`Slot`] past its chain, so equal chains compare equal.
    const NONE: Self = Self {
        offset: 0, arithmetic: AddressArithmetic::Native, address: Width::B1, width: Width::B1, step: 0, repeated: false,
    };

    fn of(cell: MemoryRegion) -> Self {
        let step = cell.stride.map_or(0, |stride| step_in(cell.address_width, stride.step as u64));
        Self { offset: cell.offset, arithmetic: cell.arithmetic, address: cell.address_width, width: cell.width, step, repeated: false }
    }

    fn same_operation(self, other: Self) -> bool {
        self == Self { repeated: self.repeated, ..other }
    }

    /// Two unbounded progressions can name the same residue class after
    /// rebasing even when their offsets or steps are spelled differently.
    fn same_cells(self, other: Self) -> bool {
        if self.same_operation(other) { return true; }
        let word = match self.arithmetic {
            AddressArithmetic::Native => self.address,
            AddressArithmetic::SignExtended { word, .. } => word,
        };
        let align = |step: u64| step.trailing_zeros().min(u32::from(word.bits()));
        self.same_operation(Self { offset: self.offset, step: self.step, ..other })
            && align(self.step) == align(other.step)
            && self.offset.abs_diff(other.offset).trailing_zeros() >= align(self.step)
    }

    /// One iteration of this link, from the pointer `base`.
    pub fn at(self, base: RegionBase) -> MemoryRegion {
        MemoryRegion {
            base, offset: self.offset, arithmetic: self.arithmetic, address_width: self.address, width: self.width,
            stride: (self.step != 0).then(|| Stride { step: signed(self.address, self.step), index_bounds: None }),
        }
    }
}

/// A pointer read through a chain of cells: the first addressed from `base`,
/// each later one from the pointer read at the one before, the pointer
/// being the word read at the last. At most [`MAX_LOAD_DEPTH`] segments.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct Slot {
    pub base: SlotBase,
    /// The cells, first first; [`Link::NONE`] past `len`.
    links: [Link; MAX_LOAD_DEPTH],
    len: u8,
}

impl Slot {
    /// The chain from `base` through `links`, first first: `None` for no
    /// cell, or past [`MAX_LOAD_DEPTH`] loads.
    pub fn new(base: SlotBase, links: &[Link]) -> Option<Self> {
        let mut slot = Self { base, links: [Link::NONE; MAX_LOAD_DEPTH], len: u8::try_from(links.len()).ok()? };
        if links.is_empty() || slot.loads() > MAX_LOAD_DEPTH {
            return None;
        }
        slot.links[..links.len()].copy_from_slice(links);
        Some(slot)
    }

    /// The cells the pointer is read through, first first: never empty.
    pub fn links(&self) -> &[Link] {
        &self.links[..usize::from(self.len)]
    }

    /// The cell the pointer is read from.
    pub fn last(&self) -> Link {
        self.links[usize::from(self.len) - 1]
    }

    /// Path segments the pointer is read through, a constant root cell among them.
    pub fn loads(&self) -> usize {
        usize::from(self.len) + usize::from(matches!(self.base, SlotBase::Cell(_)))
    }

    /// The pointer the root gives, before any cell of the chain.
    pub fn root(self) -> RegionBase {
        match self.base {
            SlotBase::Global(address) => RegionBase::Global(address),
            SlotBase::Register(reg) => RegionBase::Register(reg),
            SlotBase::Cell(cell) => RegionBase::Loaded(cell),
        }
    }

    /// The first iteration of the last segment, as an access: from the root,
    /// or from the pointer the preceding segments read.
    pub fn cell(self) -> MemoryRegion {
        let len = usize::from(self.len);
        let before = if len == 1 { self.root() } else {
            let mut prefix = self;
            prefix.links[len - 1] = Link::NONE;
            prefix.len -= 1;
            RegionBase::LoadedFrom(prefix)
        };
        self.last().at(before)
    }

    /// Maximal runs of one operation, first first: the operation, the fewest
    /// loads the run takes, and whether it may take more (a + link in it).
    fn runs(&self) -> ([(Link, usize, bool); MAX_LOAD_DEPTH], usize) {
        let mut runs = [(Link::NONE, 0, false); MAX_LOAD_DEPTH];
        let mut count = 0;
        for &link in self.links() {
            let letter = Link { repeated: false, ..link };
            if count > 0 && runs[count - 1].0 == letter {
                runs[count - 1].1 += 1;
                runs[count - 1].2 |= link.repeated;
            } else {
                runs[count] = (letter, 1, link.repeated);
                count += 1;
            }
        }
        (runs, count)
    }

    /// Whether every path `other` names is one this chain names: the same
    /// runs of the same operations, each of this chain's taking every count
    /// of loads the other's may take.
    fn contains(self, other: Self) -> bool {
        let ((wide, count), (narrow, other_count)) = (self.runs(), other.runs());
        self.base == other.base && count == other_count
            && wide[..count].iter().zip(&narrow[..count]).all(|(&(letter, least, more), &(other_letter, other_least, other_more))| {
                letter == other_letter && if more { other_least >= least } else { !other_more && other_least == least }
            })
    }

    /// The chain naming the paths of both, at a join where a loop may take
    /// a run any number of times: the same runs of the same operations,
    /// where they differ in length the shorter one's loads followed by
    /// more. `None` for different runs. Never longer than either chain.
    fn widen(self, other: Self) -> Option<Self> {
        let ((runs, count), (other_runs, other_count)) = (self.runs(), other.runs());
        if self.base != other.base || count != other_count {
            return None;
        }
        let mut widened = Self { base: self.base, links: [Link::NONE; MAX_LOAD_DEPTH], len: 0 };
        for (&(letter, least, more), &(other_letter, other_least, other_more)) in runs[..count].iter().zip(&other_runs[..count]) {
            if letter != other_letter {
                return None;
            }
            let open = more || other_more || least != other_least;
            for n in 0..least.min(other_least) {
                widened.links[usize::from(widened.len)] = Link { repeated: open && n + 1 == least.min(other_least), ..letter };
                widened.len += 1;
            }
        }
        Some(widened)
    }

    /// One more load at `link` past this chain. A + link of the same
    /// operation takes it in; otherwise it is a cell of its own while the
    /// chain has room. Only past [`MAX_LOAD_DEPTH`] does a last link of the
    /// same operation become a + link, or failing that each run of the
    /// chain one + link ([`Self::compressed`]) to make room, before the
    /// chain ends.
    fn append(mut self, link: Link) -> Option<Self> {
        let last = self.last();
        if last.repeated && last.same_operation(link) {
            return Some(self);
        }
        if self.loads() >= MAX_LOAD_DEPTH {
            if last.same_operation(link) {
                self.links[usize::from(self.len) - 1].repeated = true;
                return Some(self);
            }
            self = self.compressed()?;
        }
        self.links[usize::from(self.len)] = link;
        self.len += 1;
        Some(self)
    }

    /// Each run of more than one load one + link, which holds the run's
    /// paths: `None` when no run has more than one link to give up.
    fn compressed(self) -> Option<Self> {
        let (runs, count) = self.runs();
        if count == usize::from(self.len) {
            return None;
        }
        let mut links = [Link::NONE; MAX_LOAD_DEPTH];
        for (link, &(letter, least, more)) in links.iter_mut().zip(&runs[..count]) {
            *link = Link { repeated: more || least > 1, ..letter };
        }
        Some(Self { base: self.base, links, len: u8::try_from(count).ok()? })
    }

    /// Place the first load at `first`; the rest use their own displacements.
    /// `bare` is the caller's root when it needs no displacement or arithmetic.
    fn moved(self, first: MemoryRegion, bare: Option<RegionBase>) -> Option<RegionBase> {
        let link = self.links[0];
        let mut base = if link.repeated {
            // After the first (moved) load the same link is taken zero or more
            // times. One + can express this only if every iteration, including
            // the first, uses the same link. A constant first cell must keep
            // the original displacement rather than folding it into its root.
            if !RegionBase::rereadable(first) {
                return None;
            }
            let root = bare.or_else(|| link.same_cells(Link::of(first)).then_some(first.base))?;
            root.read(link)?
        } else {
            RegionBase::reread(first)?
        };
        for &link in &self.links()[1..] {
            base = base.read(link)?;
        }
        Some(base)
    }
}

impl RegionBase {
    /// The pointer read by `cell`, an access of one word, as the root of its
    /// own displacements. An index bound of the cell is dropped. `None` for a
    /// cell in a frame, and past [`MAX_LOAD_DEPTH`] (see [`Self::past_depth`]).
    /// Loads repeat a link only as [`Slot::append`] says: a loop's runs
    /// become + links where its way back joins ([`Slot::widen`]).
    fn loaded_at(cell: MemoryRegion) -> Option<Self> {
        cell.base.read(Link::of(cell))
    }

    fn read(self, link: Link) -> Option<Self> {
        let slot = |base| Slot::new(base, &[link]).map(Self::LoadedFrom);
        match self {
            Self::Global(address) if link.step == 0 && !link.repeated =>
                (link.arithmetic == AddressArithmetic::Native && link.offset == 0)
                    .then_some(Self::Loaded(CellKey { address, width: link.width })),
            Self::Global(address) => slot(SlotBase::Global(address)),
            Self::Register(reg) => slot(SlotBase::Register(reg)),
            Self::Loaded(key) => slot(SlotBase::Cell(key)),
            Self::LoadedFrom(chain) => chain.append(link).map(Self::LoadedFrom),
            Self::Stack | Self::Parameter(_) => None,
        }
    }

    /// Whether [`Self::loaded_at`] gives `cell` no pointer only because the
    /// chain it is read through is already [`MAX_LOAD_DEPTH`] loads long.
    pub(crate) fn past_depth(cell: MemoryRegion) -> bool {
        matches!(cell.base, Self::LoadedFrom(_)) && Self::loaded_at(cell).is_none()
    }

    /// A caller's constant cell can be treated as the word itself only if
    /// naturally aligned, where no ISA rotates what it loads.
    fn rereadable(cell: MemoryRegion) -> bool {
        let bytes = u64::from(cell.width.bits() / 8).max(1);
        !matches!((cell.base, cell.stride), (Self::Global(address), None) if !address.is_multiple_of(bytes))
    }

    fn reread(cell: MemoryRegion) -> Option<Self> {
        if !Self::rereadable(cell) {
            return None;
        }
        cell.base.read(Link::of(cell))
    }

    /// The entry register this base moves with at a call: the one it is, or
    /// the one its chain of pointer cells is addressed from.
    fn register(self) -> Option<RegId> {
        match self {
            Self::Register(reg) | Self::LoadedFrom(Slot { base: SlotBase::Register(reg), .. }) => Some(reg),
            Self::Global(_) | Self::Parameter(_) | Self::Stack | Self::Loaded(_)
            | Self::LoadedFrom(Slot { base: SlotBase::Global(_) | SlotBase::Cell(_), .. }) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct Stride {
    pub step: i64,
    /// Inclusive index bounds, if known. This is not a loop trip count.
    pub index_bounds: Option<(u64, u64)>,
}

/// An access starting at the address given by `arithmetic`, modulo `address_width`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MemoryRegion {
    pub base: RegionBase,
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub address_width: Width,
    pub width: Width,
    pub stride: Option<Stride>,
}

impl MemoryRegion {
    /// This access of a callee, relative to one of its entry registers, where
    /// that register holds `base`. A pointer the callee read through cells it
    /// addressed from the register stays the root: its first cell is what
    /// moves, the chain is read again from there, and the displacement from
    /// the pointer read at the last cell does not move.
    fn at(self, base: Location) -> Option<Self> {
        match self.base {
            RegionBase::LoadedFrom(slot) => match slot.base {
                SlotBase::Register(_) => {
                    let link = slot.links[0];
                    let first = link.at(slot.root()).based(base)?;
                    let bare = (base.step == 0 && base.offset == 0 && base.arithmetic == AddressArithmetic::Native).then_some(base.base);
                    Some(Self { base: slot.moved(first, bare)?, ..self })
                }
                SlotBase::Global(_) | SlotBase::Cell(_) => Some(self),
            },
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) => self.based(base),
        }
    }

    /// As [`Self::at`], where the register holds an element of a sequence.
    fn at_element(self, element: Element) -> Option<Self> {
        match self.base {
            RegionBase::LoadedFrom(slot) => match slot.base {
                SlotBase::Register(_) => Some(Self { base: slot.moved(slot.links[0].at(slot.root()).among(element)?, None)?, ..self }),
                SlotBase::Global(_) | SlotBase::Cell(_) => Some(self),
            },
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) => self.among(element),
        }
    }

    /// The access at this one's displacement and index from `base`, whatever
    /// this one's own base is.
    fn based(self, base: Location) -> Option<Self> {
        if base.step != 0 {
            return self.among(base.element());
        }
        let location = match self.arithmetic {
            AddressArithmetic::Native => {
                let base = base.truncate(self.address_width)?;
                // A native index added to a sign-extended value is outside the
                // extension; moving it inside would change wrap at the sign boundary.
                if self.stride.is_some() && base.arithmetic != AddressArithmetic::Native {
                    return None;
                }
                base.shift(self.offset)
            }
            AddressArithmetic::SignExtended { word, outer_offset } => {
                let base = base.truncate(word)?.shift(self.offset);
                if self.stride.is_some() {
                    if base.arithmetic != AddressArithmetic::Native {
                        return None;
                    }
                    return Some(Self {
                        base: match base.base {
                            RegionBase::Global(_) => base.sign_extend(self.address_width)?.base,
                            root @ (RegionBase::Stack | RegionBase::Parameter(_) | RegionBase::Register(_)
                                | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_)) => root,
                        },
                        offset: base.offset,
                        ..self
                    });
                }
                base.sign_extend(self.address_width)?.shift(outer_offset)
            }
        };
        Some(location.region(self.width, self.stride))
    }

    /// This access relative to an argument whose value is the strided address
    /// `element`. Every case is an identity of modular arithmetic: truncation
    /// to a word commutes with the sum inside it, and a native displacement
    /// added to a sign-extended sum stays outside the extension.
    ///
    /// When the access has an index term of its own, both terms are inside
    /// one sum (natively, or in the same word), where `s1*i + s2*j` is a
    /// multiple of `gcd(s1, s2)`: the result steps by that, in either
    /// direction. Its index is bounded only when both are and the steps are
    /// the same signed step, which it then keeps, by the sums of the bounds.
    /// A native index term added to a sign-extended element is outside the
    /// extension and does not compose.
    fn among(self, element: Element) -> Option<Self> {
        if self.address_width != element.width {
            return None;
        }
        let wrap = |width: Width, value: i64| signed(width, value as u64);
        let (offset, arithmetic) = match (self.arithmetic, element.arithmetic) {
            (AddressArithmetic::Native, AddressArithmetic::Native) => {
                (wrap(element.width, element.offset.wrapping_add(self.offset)), AddressArithmetic::Native)
            }
            (AddressArithmetic::Native, AddressArithmetic::SignExtended { word, outer_offset }) => {
                if self.stride.is_some() {
                    return None;
                }
                (element.offset,
                    AddressArithmetic::SignExtended { word, outer_offset: wrap(element.width, outer_offset.wrapping_add(self.offset)) })
            }
            (AddressArithmetic::SignExtended { word, .. }, AddressArithmetic::Native) => {
                (wrap(word, element.offset.wrapping_add(self.offset)), self.arithmetic)
            }
            (AddressArithmetic::SignExtended { word, .. }, AddressArithmetic::SignExtended { word: inner, outer_offset })
                if word == inner =>
            {
                (wrap(word, element.offset.wrapping_add(outer_offset).wrapping_add(self.offset)), self.arithmetic)
            }
            (AddressArithmetic::SignExtended { .. }, AddressArithmetic::SignExtended { .. }) => return None,
        };
        let stride = match self.stride {
            None => element.stride,
            Some(own) => {
                let index_bounds = match (own.index_bounds, element.stride.index_bounds) {
                    (Some((a, b)), Some((c, d))) if own.step == element.stride.step => a.checked_add(c).zip(b.checked_add(d)),
                    (Some(_) | None, Some(_) | None) => None,
                };
                // Bounded indexes count in the direction of the one step both share.
                let step = match index_bounds {
                    Some(_) => own.step,
                    None => i64::try_from(gcd(own.step.unsigned_abs(), element.stride.step.unsigned_abs())).ok()?,
                };
                Stride { step, index_bounds }
            }
        };
        Some(Self { base: element.base, offset, arithmetic, stride: Some(stride), ..self }.folded())
    }

    /// Fold a strided global's inner displacement into its base constant, as
    /// [`Self::at`] does, so one address has one description.
    fn folded(self) -> Self {
        let RegionBase::Global(address) = self.base else { return self };
        let base = match self.arithmetic {
            AddressArithmetic::Native => address.wrapping_add(self.offset as u64),
            AddressArithmetic::SignExtended { word, .. } => {
                signed(word, address.wrapping_add(self.offset as u64)) as u64
            }
        };
        Self { base: RegionBase::Global(base & mask(self.address_width)), offset: 0, ..self }
    }

    /// The cell a pointee region was loaded from.
    pub fn cell(&self) -> Option<CellKey> {
        match self.base {
            RegionBase::Loaded(cell) => Some(cell),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::LoadedFrom(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LeafAccess {
    pub function: Address,
    pub site: (u32, u32),
    pub source: Option<Address>,
    pub width: Width,
    pub write: bool,
}

/// One access relative to the entry value of an argument register, with the
/// operation that performs it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ParameterAccess {
    /// The accessed address: its base is always [`RegionBase::Register`].
    region: MemoryRegion,
    leaf: LeafAccess,
}

/// A callee's parameter-relative access placed at a direct call site of the
/// caller: the region's base is a global address or a loaded pointer cell.
/// It witnesses a call path to the leaf operation, not a local access.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct GroundedAccess {
    pub region: MemoryRegion,
    /// The constant address the caller passed (or the zero-index address of the
    /// strided sequence it passed an element of), when the region is based at
    /// a global: the object coordinate the callee's displacement is relative to.
    pub anchor: Option<u64>,
    pub block: BlockId,
    pub callee: Address,
    pub leaf: LeafAccess,
}

/// One memory operation of a function's own body whose address the region
/// walk placed, every place of it known, at least one of them a constant
/// address or the word read from a constant cell, and not at one constant
/// address alone (the site tables observe those). Evidence for index rows:
/// a caller never imports it. Where the address is one of several places,
/// a constant one below 64 KiB (the null pointer plus a displacement)
/// counts in `places` but is not among `regions`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlacedAccess {
    pub site: Site,
    pub write: bool,
    pub width: Width,
    /// How many places the address may be at: `regions` are those of them
    /// based at a constant address or a constant cell.
    pub places: u8,
    pub regions: Vec<MemoryRegion>,
}

/// Places of a function's own memory operations that no constant address
/// or constant cell roots, by what they are relative to; reads first in
/// each pair. A site at several places counts once per place.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct RelativePlaces {
    /// The entry value of an argument register or SSA parameter.
    #[serde(skip_serializing_if = "unused")]
    pub entry: [u32; 2],
    /// The function's own frame.
    #[serde(skip_serializing_if = "unused")]
    pub frame: [u32; 2],
    /// A pointer read through a chain of cells not rooted at one constant
    /// cell, or a place a row has no coordinate for.
    #[serde(skip_serializing_if = "unused")]
    pub other: [u32; 2],
}

fn unused(pair: &[u32; 2]) -> bool { *pair == [0, 0] }

impl RelativePlaces {
    pub fn is_empty(&self) -> bool { *self == Self::default() }

    fn count(&mut self, base: RegionBase, write: bool) {
        let slot = match base {
            RegionBase::Register(_) | RegionBase::Parameter(_) => &mut self.entry,
            RegionBase::Stack => &mut self.frame,
            RegionBase::LoadedFrom(_) => &mut self.other,
            RegionBase::Global(_) | RegionBase::Loaded(_) => return,
        };
        Self::add(slot, write);
    }

    /// One more place in `slot`, in the direction `write`.
    pub fn add(slot: &mut [u32; 2], write: bool) {
        slot[usize::from(write)] = slot[usize::from(write)].saturating_add(1);
    }
}

/// What discovery established about a region's local transfers.
#[derive(Default)]
pub struct Transfers {
    /// Functions with unresolved local transfers: no delegated walk starts there.
    pub incomplete: BTreeSet<Address>,
    /// Residual indirect terminators proved to have no feasible target
    /// ([`crate::discover::Discovery::dead_transfers`]); they are not unresolved.
    pub dead: BTreeSet<(Address, BlockId)>,
    /// Resident bodies replaced by image-bound exact receipts.
    pub proved_receipts: BTreeSet<Address>,
    /// Proved targets of trampoline calls, by calling function and block
    /// ([`crate::codeptr::catalog_trampoline_targets`]): such a call imports
    /// every target's summary in place of the trampoline's transfer, when each
    /// has one; otherwise the trampoline's.
    pub trampolines: BTreeMap<(Address, BlockId), Vec<Address>>,
    /// Opt in to forwarding callee writes through ABI-private caller bytes.
    pub private_stack_values: bool,
}

pub struct RegionEffects {
    pub effects: BTreeMap<Address, Effects>,
    pub globals: Globals,
    pub delegated: BTreeMap<Address, BTreeSet<GroundedAccess>>,
    /// Functions whose delegated evidence is a deterministic subset, and why.
    /// Their `delegated` witnesses and exported parameter accesses are affected.
    pub delegation_truncated: BTreeMap<Address, Truncation>,
    /// By caller and direct call block: the registers the callee may read
    /// whose value there has a known origin, sorted by register.
    pub arguments: BTreeMap<(Address, BlockId), Vec<(RegId, Place)>>,
    /// Direct calls using a range variant, only where the indexed caller's
    /// unconditioned body proves its precondition.
    pub range_uses: Vec<RangeUse>,
}

pub const MAX_RANGE_USES: usize = 128;

pub struct RangeUse {
    pub caller: Address,
    pub callee: Address,
    pub block: BlockId,
    pub key: Key,
    pub bounded_read: bool,
    pub bounded_write: bool,
}

/// Where a register's value at a call came from, as an address form: an exact
/// displacement from its base, or with `stride` one element of a strided
/// sequence. A fact about that call site, not about the callee.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Place {
    pub base: RegionBase,
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub width: Width,
    pub stride: Option<Stride>,
}

/// Why a function's delegated `via_call` evidence is incomplete.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Truncation {
    /// Cell grounding or this function's path walk exhausted the dedicated budget.
    Budget,
    /// An observed callee export was already incomplete: its own walk budget or
    /// the per-summary export cap ([`Effects::export_omits`]).
    Inherited,
}

/// Dedicated work for optional `via_call` evidence, independent of the primary
/// effect budget: call-cell grounding and the delegated path walks of one region.
/// Exhaustion truncates the evidence of the affected roots; it never fails a summary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DelegationLimits {
    /// Work shared by grounding and every root walk in a region.
    pub region_work: usize,
    /// Work any single root walk may spend, so one branching root cannot starve its peers.
    pub root_work: usize,
}

impl Default for DelegationLimits {
    fn default() -> Self {
        Self { region_work: MAX_WORK, root_work: MAX_WORK / 8 }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FixedReturnCoverage {
    bit: bool,
    /// Unresolved indirect, unknown reads, unknown writes before publishing the open head.
    bounded: Option<(bool, bool, bool)>,
}

macro_rules! unknown_causes {
    ($($variant:ident => $name:literal),+ $(,)?) => {
        /// Local reasons an effect has no precise memory region.
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
        #[repr(u8)]
        pub enum UnknownCause { $(#[serde(rename = $name)] $variant),+ }

        impl UnknownCause {
            const ALL: [Self; 0 $(+ { let _ = Self::$variant; 1 })+] = [$(Self::$variant),+];

            pub fn as_str(self) -> &'static str { match self { $(Self::$variant => $name),+ } }
        }
    };
}

unknown_causes! {
    NonAffineAddress => "non_affine_address",
    LoadDepthLimit => "load_depth_limit",
    OriginSetLimit => "origin_set_limit",
    UnmodeledInstruction => "unmodeled_instruction",
    UnknownCall => "unknown_call",
    UnresolvedTransfer => "unresolved_transfer",
    DeclaredMemory => "declared_memory",
    CalleeRebase => "callee_rebase",
    RegionLimit => "region_limit",
    ExportTruncation => "export_truncation",
    StatefulReceipt => "stateful_receipt",
    LinkMode => "link_mode",
    ModeFixedReturn => "mode_fixed_return",
}

/// A fixed-size set, serialized in enum order without duplicating names.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CauseSet(u16);

impl CauseSet {
    pub fn is_empty(&self) -> bool { self.0 == 0 }

    pub fn contains(self, cause: UnknownCause) -> bool { self.0 & (1 << cause as u8) != 0 }

    pub fn insert(&mut self, cause: UnknownCause) { self.0 |= 1 << cause as u8; }

    pub fn remove(&mut self, cause: UnknownCause) { self.0 &= !(1 << cause as u8); }

    pub fn iter(self) -> impl Iterator<Item = UnknownCause> {
        UnknownCause::ALL.into_iter().filter(move |&cause| self.contains(cause))
    }

    pub fn union(&mut self, other: Self) { self.0 |= other.0; }
}

const _: () = assert!(UnknownCause::ALL.len() <= u16::BITS as usize);

impl serde::Serialize for CauseSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl<'de> serde::Deserialize<'de> for CauseSet {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = CauseSet;

            fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                out.write_str("distinct memory effect causes in enum order")
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut causes: A) -> Result<CauseSet, A::Error> {
                let mut set = CauseSet::default();
                let mut previous = None;
                while let Some(cause) = causes.next_element()? {
                    if previous.is_some_and(|prev| prev >= cause) {
                        return Err(serde::de::Error::custom("unsorted or duplicate memory effect causes"));
                    }
                    set.insert(cause);
                    previous = Some(cause);
                }
                Ok(set)
            }
        }
        deserializer.deserialize_seq(Visitor)
    }
}

/// Causes that originate at this function, never copies from its callees.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnknownCauses {
    #[serde(default, skip_serializing_if = "CauseSet::is_empty")]
    pub read: CauseSet,
    #[serde(default, skip_serializing_if = "CauseSet::is_empty")]
    pub write: CauseSet,
}

impl UnknownCauses {
    pub fn is_empty(&self) -> bool { self.read.is_empty() && self.write.is_empty() }

    fn both(&mut self, cause: UnknownCause) {
        self.read.insert(cause);
        self.write.insert(cause);
    }
}

impl std::fmt::Display for UnknownCauses {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (n, (direction, causes)) in [("read", self.read), ("write", self.write)].into_iter().enumerate() {
            if n != 0 { write!(out, "; ")?; }
            write!(out, "{direction} [")?;
            for (i, cause) in causes.iter().enumerate() {
                write!(out, "{}{}", if i == 0 { "" } else { ", " }, cause.as_str())?;
            }
            write!(out, "]")?;
        }
        Ok(())
    }
}

/// Sites a [`CauseSites`] list keeps per direction.
pub const MAX_CAUSE_SITES: usize = 4;

/// Where in this function's own body a local cause arose, per direction: an
/// access whose address has no place, or a call (its terminator) whose callee
/// is unknown or whose effects did not rebase or fit. The first
/// [`MAX_CAUSE_SITES`] by block, then position in it, whatever order the
/// analysis met them in; never copied from callees.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CauseSites {
    pub read: Vec<(Site, UnknownCause)>,
    pub write: Vec<(Site, UnknownCause)>,
    /// More sites than the lists keep.
    pub read_truncated: bool,
    pub write_truncated: bool,
}

impl CauseSites {
    /// Block, then position, a terminator last.
    pub fn order(site: Site) -> (u32, usize) {
        match site {
            Site::Inst(block, op) => (block.0, op),
            Site::Term(block) => (block.0, usize::MAX),
        }
    }

    fn note(&mut self, write: bool, site: Site, causes: CauseSet) {
        let (list, truncated) = if write { (&mut self.write, &mut self.write_truncated) } else { (&mut self.read, &mut self.read_truncated) };
        for cause in causes.iter() {
            if let Err(at) = list.binary_search_by_key(&(Self::order(site), cause), |&(at, held)| (Self::order(at), held)) {
                list.insert(at, (site, cause));
                if list.len() > MAX_CAUSE_SITES {
                    list.pop();
                    *truncated = true;
                }
            }
        }
    }

    fn both(&mut self, site: Site, cause: UnknownCause) {
        let mut causes = CauseSet::default();
        causes.insert(cause);
        self.note(false, site, causes);
        self.note(true, site, causes);
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    /// Explicit non-bookkeeping reads that may observe the entry value, including through known calls.
    pub register_inputs: BTreeSet<RegId>,
    /// Registers overwritten before any entry-value read on all normal returns.
    /// Empty when no normal return is reachable or a reachable effect is opaque.
    pub must_write_regs: BTreeSet<RegId>,
    /// Explicit may-writes other than proved entry-value restorations.
    pub register_outputs: BTreeSet<RegId>,
    /// Closed net register may-writes on returning paths, not all writes observed
    /// in this function. `None` means no such closed control-flow proof.
    pub returning_writes: Option<BTreeSet<RegId>>,
    /// Independently proved returning lanes when `returning_writes` is open.
    pub returning_preserved: BTreeSet<RegId>,
    /// Coverage that can be sharpened only at a call with a verified link mode.
    pub fixed_return: Option<FixedReturnCoverage>,
    /// Touched ABI callee-saved registers proved preserved at every normal exit of this function.
    pub preserved_registers: BTreeSet<RegId>,
    /// May-writes some nested callee (including a recursive activation) does
    /// not prove it restores ([`Self::preserves`]), whatever this function restores.
    pub nested_clobbers: BTreeSet<RegId>,
    /// `nested_clobbers` includes SP or an ABI callee-saved register. Frame
    /// recovery keeps those registers across every call, so this function's
    /// own restoration proofs (`preserved_registers`, `restored_outputs`) may
    /// rest on a false premise.
    pub nested_saved_clobber: bool,
    /// Registers written here only as frame-proved restorations of their entry
    /// value, so not in `register_outputs`. Moved there once
    /// `nested_saved_clobber` voids that proof.
    pub restored_outputs: BTreeSet<RegId>,
    pub memory_reads: BTreeSet<MemoryRegion>,
    /// Originating sites of ordered immutable reads, including known callees.
    /// These reads are not also included in `memory_reads`.
    pub immutable_reads: BTreeSet<(Address, Site)>,
    pub memory_writes: BTreeSet<MemoryRegion>,
    /// Statically identified destinations, including destinations outside the module.
    pub direct_callees: BTreeSet<Address>,
    /// All statically identified destinations reachable through calls, including direct ones.
    pub transitive_callees: BTreeSet<Address>,
    /// External callees whose effects were included under a bound summary
    /// projection; these are not resident-body observations.
    pub stateful_callees: BTreeSet<Address>,
    pub unresolved_indirect: bool,
    pub device_read: bool,
    pub device_write: bool,
    pub trap: bool,
    pub barrier: bool,
    pub read_input: bool,
    /// A trap notification that execution continues past, here or in a
    /// callee: one that is not the last instruction of a block ending in a
    /// trap exit. Its handler is not analyzed and may come back with other
    /// registers.
    pub trap_resumes: bool,
    /// A reachable call has neither a modeled body nor an admitted summary.
    /// Its other effects are unknown, even when not reported above.
    pub unknown_call: bool,
    /// There may be memory reads in addition to the reported regions.
    pub unknown_memory_read: bool,
    /// There may be memory writes in addition to the reported regions.
    pub unknown_memory_write: bool,
    pub unknown_causes: UnknownCauses,
    /// Where this body's own `unknown_causes` arose. Never imported.
    pub cause_sites: CauseSites,
    /// Opaque register observation in the streamed analysis, including through callees.
    pub register_observer: bool,
    /// Proof inputs include recognized frame saves, unlike the public may-input set.
    pub raw_register_inputs: BTreeSet<RegId>,
    /// There is a finite modeled normal-return path (or the proof was budgeted out).
    pub can_return: bool,
    /// Additional exact SSA constants from local register/SSA propagation.
    /// Not populated from transitive effects or inferred pointee types.
    pub exact_values: BTreeMap<ValueId, u64>,
    // Site-bearing proofs, separate from the may-region lattice and its widening.
    // Values are the shortest known simple forwarding distances to the leaf.
    pub parameter_accesses: BTreeMap<ParameterAccess, u8>,
    /// `parameter_accesses` omits witnesses: a delegated walk stopped at its
    /// dedicated budget here or in an observed callee, or the export cap applied.
    pub parameter_accesses_truncated: bool,
    /// What each ABI result register holds at every modeled return: the
    /// address of one of these one-byte accesses, relative to this function's
    /// entry state, each one address or any element of an unbounded sequence.
    /// A null pointer is the address zero. Sorted; never empty. Only for a
    /// function whose returning paths are closed and fixed to no link mode,
    /// and never an address in its own frame. A caller's origins for the
    /// register after the call, not an effect.
    pub return_origins: BTreeMap<RegId, Vec<MemoryRegion>>,
    /// Proved final payloads of exact entry-register-relative stores.
    /// When [`Self::out_write_mode`] is set, only that link mode is covered.
    pub out_writes: Vec<OutWrite>,
    /// Memory effects (and any out-writes) rely on a callee summary restricted
    /// to a proved interval whose branch decision was followed through a
    /// private frame spill, or on an out-write reloaded from a private frame
    /// slot: they hold under the opt-in private-stack value contract. Register
    /// facts never do ([`Self::memory_over`]).
    pub guarded: bool,
    /// Local out-write reloads; their dependent call-argument places are not
    /// published as unguarded known-caller evidence.
    pub uses_out_write_values: bool,
    /// An effect uses a range variant at a call site that proved its precondition.
    /// It does not impose that precondition on all callers of the selected callee.
    pub range_specialized: bool,
    /// A callee here or below is analyzed as a body its project declares in
    /// place of the lifted one: every fact of this summary that crosses such
    /// a call holds only if the declared body describes that callee.
    pub declared: bool,
    /// This body or a callee was analyzed using an exact, image-bound proof receipt.
    pub proved_receipt: bool,
    /// A callee here or below is a function of another image, taken from
    /// the summary its index exports ([`linked`]): every fact of this
    /// summary that crosses such a call holds only if that index describes
    /// the library the process loads.
    pub linked: bool,
    /// This body's own memory operations placed at constant addresses or
    /// constant cells beyond what the site tables observe
    /// ([`PlacedAccess`]), in site order. Never imported by a caller.
    pub placed_accesses: Vec<PlacedAccess>,
    /// This body's own places relative to other roots. Never imported.
    pub relative_places: RelativePlaces,
    /// This body's own memory operations whose address rests on a value
    /// reloaded from a frame slot a callee's out-write filled (or derived
    /// from one): the local accesses [`Self::guarded`] covers. Never imported.
    pub guarded_sites: BTreeSet<Site>,
}

const MAX_WORK: usize = 2_000_000;
// A recursive call with a nonzero argument displacement can generate an entire address
// space. Keep the local observations and only this many additional regions per direction.
const PROPAGATED_REGIONS: usize = 128;
// Site-bearing parameter-access proofs exported per imported callee summary.
// They are positive evidence (witnessed fields), not may-effects: truncation loses
// witnesses but never soundness, so no `unknown_*` flag is raised. Deep SCCs can
// otherwise multiply them along every forwarding path. The kept subset is
// deterministic: shortest forwarding distance first, then `ParameterAccess` order.
const PROPAGATED_PARAMETER_ACCESSES: usize = 256;
// Bound exported wrapper paths independently of the size and call order of the
// image. Recursive repetitions are deliberately not part of this evidence.
const DELEGATED_HOPS: usize = 8;

impl Effects {
    /// Causes that arose at the call ending `block`: this body's own, and
    /// sited at that call.
    fn note_at_call(&mut self, block: BlockId, arose: UnknownCauses) {
        self.unknown_causes.read.union(arose.read);
        self.unknown_causes.write.union(arose.write);
        self.cause_sites.note(false, Site::Term(block), arose.read);
        self.cause_sites.note(true, Site::Term(block), arose.write);
    }

    pub fn register_transfer_safe(&self) -> bool {
        !self.unknown_call && !self.unresolved_indirect && self.fixed_return.is_none()
            && !self.trap && !self.register_observer
    }

    /// Proved unchanged on returning paths. An opaque effect need not clobber
    /// the continuation if an independent restore proves the final value.
    pub fn preserves(&self, reg: RegId) -> bool {
        self.returning_writes.as_ref().map_or_else(
            || self.returning_preserved.contains(&reg), |writes| !writes.contains(&reg),
        )
    }

    fn coverage_for(&self, token: Option<bool>) -> (bool, bool, bool) {
        let current = (self.unresolved_indirect, self.unknown_memory_read, self.unknown_memory_write);
        match self.fixed_return {
            Some(fixed) if token == Some(fixed.bit) => fixed.bounded.unwrap_or(current),
            Some(_) => (true, true, true),
            None => current,
        }
    }

    fn mode_matches(&self, token: Option<bool>) -> bool {
        self.fixed_return.is_none_or(|fixed| token == Some(fixed.bit))
    }

    pub fn out_write_mode(&self) -> Option<bool> {
        self.fixed_return.map(|fixed| fixed.bit)
    }

    fn out_write_safe(&self, token: Option<bool>) -> bool {
        (self.returning_writes.is_some() || self.fixed_return.is_some()) && self.mode_matches(token)
            && {
                let (indirect, _, write) = self.coverage_for(token);
                !write && !indirect
            } && !self.unknown_call
            && !self.trap_resumes && !self.device_read && !self.device_write && !self.barrier
    }

    /// For a function with a return that is an exit in one link mode only:
    /// that incoming link bit, and (unresolved indirect, unknown reads,
    /// unknown writes) as a call establishing it imports them, after the
    /// export cap ([`Self::for_import`]). The published flags hold for any
    /// other caller.
    pub fn link_mode_coverage(&self) -> Option<(bool, (bool, bool, bool))> {
        let fixed = self.fixed_return?;
        let (indirect, read, write) = self.coverage_for(Some(fixed.bit));
        Some((fixed.bit, (indirect, read || exported_cut(&self.memory_reads), write || exported_cut(&self.memory_writes))))
    }

    /// Keep transferable effects (including bounded parameter-relative proofs),
    /// not SSA values or the transitive closure of call edges.
    pub fn for_import(self) -> Self {
        let Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            returning_writes, returning_preserved,
            mut fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, can_return,
            device_read, device_write, trap, trap_resumes, barrier, read_input, unknown_call,
            unknown_memory_read, unknown_memory_write, register_observer, stateful_callees,
            mut unknown_causes,
            parameter_accesses, parameter_accesses_truncated, guarded, range_specialized, declared, proved_receipt, linked, return_origins,
            mut out_writes, ..
        } = self;
        // Past the export cap, nearby regions merge into hulls of their bytes
        // first; only what still does not fit is cut.
        let (memory_reads, cut_reads) = exported(memory_reads);
        let (memory_writes, cut_writes) = exported(memory_writes);
        if cut_reads { unknown_causes.read.insert(UnknownCause::ExportTruncation); }
        if cut_writes {
            unknown_causes.write.insert(UnknownCause::ExportTruncation);
            out_writes.clear();
        }
        if let Some((_, read, write)) = fixed_return.as_mut().and_then(|fixed| fixed.bounded.as_mut()) {
            *read |= cut_reads;
            *write |= cut_writes;
        }
        Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            returning_writes, returning_preserved,
            fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, can_return,
            device_read, device_write, trap, trap_resumes, barrier, read_input, unknown_call,
            unknown_memory_read: unknown_memory_read || cut_reads,
            unknown_memory_write: unknown_memory_write || cut_writes,
            register_observer, stateful_callees,
            unknown_causes,
            guarded, range_specialized, declared, proved_receipt, linked, return_origins,
            out_writes,
            parameter_accesses_truncated: parameter_accesses_truncated
                || parameter_accesses.len() > PROPAGATED_PARAMETER_ACCESSES,
            parameter_accesses: bounded_parameter_accesses(parameter_accesses),
            ..Self::default()
        }
    }

    /// This summary's memory effects with every other fact of `generic`, the
    /// summary of the whole body this one covers a part of. A restriction
    /// made under a contract the generic summary does not rest on may narrow
    /// only what [`Self::guarded`] marks; registers, control transfers and
    /// return closure stay those proved for every activation.
    pub fn memory_over(self, generic: &Self) -> Self {
        let fixed_return = generic.fixed_return.map(|fixed| FixedReturnCoverage {
            bounded: fixed.bounded.map(|(indirect, ..)| {
                let (_, read, write) = self.coverage_for(Some(fixed.bit));
                (indirect, read, write)
            }),
            ..fixed
        });
        Self {
            memory_reads: self.memory_reads,
            memory_writes: self.memory_writes,
            unknown_memory_read: self.unknown_memory_read,
            unknown_memory_write: self.unknown_memory_write,
            unknown_causes: self.unknown_causes,
            device_read: self.device_read,
            device_write: self.device_write,
            parameter_accesses: self.parameter_accesses,
            parameter_accesses_truncated: self.parameter_accesses_truncated,
            guarded: true,
            range_specialized: self.range_specialized || generic.range_specialized,
            fixed_return,
            ..generic.clone()
        }
    }

    /// Name this function's own witness sites by `blocks[n]` instead of block
    /// `n`: a summary of a sliced body, in the numbering of the whole one.
    pub fn relabel_leaf_blocks(&mut self, function: Address, blocks: &[BlockId]) {
        self.parameter_accesses = std::mem::take(&mut self.parameter_accesses).into_iter().map(|(mut access, distance)| {
            if access.leaf.function == function && let Some(block) = blocks.get(access.leaf.site.0 as usize) {
                access.leaf.site.0 = block.0;
            }
            (access, distance)
        }).collect();
    }

    /// Parameter-access witnesses [`Self::for_import`] omits under the
    /// per-summary export cap; callers then see a truncated export.
    pub fn export_omits(&self) -> usize {
        self.parameter_accesses.len().saturating_sub(PROPAGATED_PARAMETER_ACCESSES)
    }
}

/// Whether [`exported`] cuts `regions`.
fn exported_cut(regions: &BTreeSet<MemoryRegion>) -> bool {
    regions.len() > PROPAGATED_REGIONS && coalesce(regions, PROPAGATED_REGIONS).is_none()
}

/// At most [`PROPAGATED_REGIONS`] regions for callers to import: the set
/// itself, its [`coalesce`]d hulls, or else its first regions, cut.
fn exported(regions: BTreeSet<MemoryRegion>) -> (BTreeSet<MemoryRegion>, bool) {
    if regions.len() <= PROPAGATED_REGIONS {
        return (regions, false);
    }
    match coalesce(&regions, PROPAGATED_REGIONS) {
        Some(merged) => (merged, false),
        None => (regions.into_iter().take(PROPAGATED_REGIONS).collect(), true),
    }
}

fn bounded_parameter_accesses(accesses: BTreeMap<ParameterAccess, u8>) -> BTreeMap<ParameterAccess, u8> {
    if accesses.len() <= PROPAGATED_PARAMETER_ACCESSES {
        return accesses;
    }
    let mut ranked: Vec<_> = accesses.into_iter().collect();
    ranked.sort_unstable_by_key(|&(access, distance)| (distance, access));
    ranked.truncate(PROPAGATED_PARAMETER_ACCESSES);
    ranked.into_iter().collect()
}

pub struct Budget(usize);

impl Budget {
    pub fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("effect summary work budget exceeded")?;
        Ok(())
    }
}

struct Work {
    pending: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Work {
    fn new(size: usize) -> Self {
        Self {
            pending: VecDeque::new(),
            queued: vec![false; size],
        }
    }

    fn push(&mut self, id: usize) {
        if !std::mem::replace(&mut self.queued[id], true) {
            self.pending.push_back(id);
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let id = self.pending.pop_front()?;
        self.queued[id] = false;
        Some(id)
    }
}

/// Where a value came from, as an address form. With `step == 0` it is one
/// exact displacement from `base`. Otherwise it is some member of the
/// progression `base + offset + step * k`, over every integer `k` or, with
/// `bounds`, over the unsigned `k` they include, the sum taken where the
/// arithmetic takes its inner sum (natively modulo `width`, or in the low
/// word before the sign extension): a description of every value the SSA
/// value can hold, with no extent. A global base keeps its displacement
/// folded into the address, as regions do.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Location {
    base: RegionBase,
    offset: i64,
    arithmetic: AddressArithmetic,
    width: Width,
    step: u64,
    /// Inclusive bounds on `k`; only with a nonzero `step`, counting in its
    /// own direction.
    bounds: Option<(u64, u64)>,
}

/// Bytes a bounded progression may span: past it a bound says too little
/// about where an index lands to be worth keeping.
const MAX_BOUNDED_SPAN: u64 = 1 << 16;

/// A call argument whose value is one element address of a strided sequence:
/// the address form of a [`MemoryRegion`] with an index term, without an
/// access. SSA propagation keeps exact single displacements only.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Element {
    base: RegionBase,
    offset: i64,
    arithmetic: AddressArithmetic,
    width: Width,
    stride: Stride,
}

/// Members an [`Origins`] holds before it is given up.
const MAX_ORIGINS: usize = 4;
/// From here up a constant is the size of an address. Zero is kept apart
/// from one: the two as one progression would be the multiples of that
/// address, a residue no access is at.
const ADDRESS_SIZED: u64 = 1 << 16;

/// Where a value came from when no one [`Location`] holds every case: it is
/// at one of these, with no claim which. Sorted, of one width, at most
/// [`MAX_ORIGINS`], and no member holds another.
#[derive(Clone, Copy, Debug)]
struct Origins {
    members: [Location; MAX_ORIGINS],
    len: u8,
}

impl PartialEq for Origins {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl From<Location> for Origins {
    fn from(loc: Location) -> Self {
        Self { members: [loc; MAX_ORIGINS], len: 1 }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum OriginMerge {
    Separate,
    Finite,
    Widen,
}

impl Origins {
    fn as_slice(&self) -> &[Location] {
        &self.members[..usize::from(self.len)]
    }

    fn iter(&self) -> impl Iterator<Item = Location> + '_ {
        self.as_slice().iter().copied()
    }

    fn width(&self) -> Width {
        self.members[0].width
    }

    /// The location, when there is only one.
    fn single(self) -> Option<Location> {
        (self.len == 1).then_some(self.members[0])
    }

    fn constant(self) -> Option<u64> {
        self.single()?.constant()
    }

    /// Zero and an address-sized constant: never widened into one progression.
    fn apart(a: Location, b: Location) -> bool {
        let null = |loc: Location| loc.constant() == Some(0);
        let address = |loc: Location| matches!(loc.base, RegionBase::Global(at) if at >= ADDRESS_SIZED);
        (null(a) && address(b)) || (null(b) && address(a))
    }

    /// With one more possibility. A member that holds it, or that it holds,
    /// takes it in. With `widen`, so does any member one progression has in
    /// common with it: that is what ends a loop. Otherwise the two stay
    /// apart until there is no room; then try bounded same-base hulls before
    /// dropping bounds.
    fn with(self, loc: Location, widen: bool) -> Result<Self, UnknownCause> {
        self.add(loc, if widen { OriginMerge::Widen } else { OriginMerge::Separate })
    }

    fn add(mut self, mut loc: Location, mode: OriginMerge) -> Result<Self, UnknownCause> {
        if loc.width != self.width() {
            return Err(UnknownCause::NonAffineAddress);
        }
        loop {
            // Containment is decided on bounded hulls; a widening merge drops
            // the bounds, so a loop that moves a bounded member still ends.
            let merged = self.iter().enumerate().find_map(|(i, member)| {
                // A fixed choice of loads is also a member of its + path.
                let contains = |wide: Location, narrow: Location| matches!((wide.base, narrow.base),
                    (RegionBase::LoadedFrom(wide), RegionBase::LoadedFrom(narrow)) if wide.contains(narrow))
                    && wide == Location { base: wide.base, ..narrow };
                if member.base != loc.base {
                    if contains(member, loc) { return Some((i, member)); }
                    if contains(loc, member) { return Some((i, loc)); }
                    // Where a loop comes back, a run it took once more is
                    // a run it may take any number of times.
                    if mode == OriginMerge::Widen && member == (Location { base: member.base, ..loc })
                        && let (RegionBase::LoadedFrom(chain), RegionBase::LoadedFrom(other)) = (member.base, loc.base)
                        && let Some(widened) = chain.widen(other)
                    {
                        return Some((i, Location { base: RegionBase::LoadedFrom(widened), ..member }));
                    }
                }
                let joined = member.join(loc, true)?;
                if joined == member || loc.join(member, true) == Some(loc) {
                    Some((i, if joined == member { member } else { loc }))
                } else if mode == OriginMerge::Finite {
                    Some((i, member.finite_relative_hull(loc)?))
                } else if mode == OriginMerge::Widen && !Self::apart(member, loc) {
                    Some((i, member.join(loc, false)?))
                } else {
                    None
                }
            });
            let Some((i, joined)) = merged else { break };
            if joined == self.members[i] {
                return Ok(self);
            }
            // The wider member may now hold or meet the others.
            let len = usize::from(self.len);
            self.members.copy_within(i + 1..len, i);
            self.len -= 1;
            loc = joined;
            if self.len == 0 {
                return Ok(loc.into());
            }
        }
        let len = usize::from(self.len);
        if len == MAX_ORIGINS {
            if mode != OriginMerge::Separate {
                return Err(UnknownCause::OriginSetLimit);
            }
            let fold = |mode| self.iter().skip(1).chain([loc])
                .try_fold(self.members[0].into(), |set: Self, member| set.add(member, mode));
            return fold(OriginMerge::Finite).or_else(|_| fold(OriginMerge::Widen));
        }
        let at = self.as_slice().partition_point(|member| *member < loc);
        self.members.copy_within(at..len, at + 1);
        self.members[at] = loc;
        self.len += 1;
        // Unused places repeat a member, so the copies stay cheap to compare.
        Ok(self)
    }

    fn join(self, other: Self, widen: bool) -> Result<Self, UnknownCause> {
        other.iter().try_fold(self, |set, loc| set.with(loc, widen))
    }

    fn collect(mut locations: impl Iterator<Item = Result<Location, UnknownCause>>) -> Result<Self, UnknownCause> {
        let first: Self = locations.next().ok_or(UnknownCause::NonAffineAddress)??.into();
        locations.try_fold(first, |set, loc| set.with(loc?, false))
    }

    /// Every member through `f`; open when one has no image.
    fn map(self, f: impl Fn(Location) -> Option<Location>) -> Result<Self, UnknownCause> {
        Self::collect(self.iter().map(|loc| f(loc).ok_or(UnknownCause::NonAffineAddress)))
    }

    /// Every pairing of a member with one of `other` through `f`.
    fn pairs(self, other: Self, f: impl Fn(Location, Location) -> Option<Location>) -> Result<Self, UnknownCause> {
        Self::collect(self.iter().flat_map(|a| other.iter().map(move |b| (a, b)))
            .map(|(a, b)| f(a, b).ok_or(UnknownCause::NonAffineAddress)))
    }

    /// Without the constants that `value`, a bound on the same value at some
    /// point, rules out there. `None` when nothing is left: the point is
    /// unreachable, or these were never the origins of that value.
    fn within(self, value: AbsVal) -> Option<Self> {
        if value.width() != self.width() {
            return Some(self);
        }
        Self::collect(self.iter().filter(|loc| loc.constant().is_none_or(|constant| value.contains(constant))).map(Ok)).ok()
    }
}

/// Keep explicit provenance for a lost origin; an ordinary unsupported
/// expression gets the fallback only if a memory access actually needs it.
fn note_loss(result: Result<Origins, UnknownCause>, loss: &mut CauseSet) -> Option<Origins> {
    result.map_err(|cause| {
        if cause != UnknownCause::NonAffineAddress { loss.insert(cause); }
    }).ok()
}

fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits())
}

fn signed(width: Width, value: u64) -> i64 {
    let shift = 64 - width.bits();
    ((value << shift) as i64) >> shift
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// A progression's step in `width`: the multiples of a step and of its
/// negation are the same set, so the smaller magnitude names it. Zero if the
/// step vanishes in that width.
fn step_in(width: Width, step: u64) -> u64 {
    let step = step & mask(width);
    step.min(step.wrapping_neg() & mask(width))
}

impl Location {
    fn new(base: RegionBase, width: Width) -> Self {
        Self {
            base,
            offset: 0,
            arithmetic: AddressArithmetic::Native,
            width,
            step: 0,
            bounds: None,
        }
    }

    /// The multiples of `factor` modulo `width`: all that is known of a
    /// product whose other operand is not. A unit factor says nothing.
    fn multiples(width: Width, factor: u64) -> Option<Self> {
        let step = step_in(width, factor);
        match step {
            0 => Some(Self::new(RegionBase::Global(0), width)),
            1 => None,
            _ => Some(Self { step, ..Self::new(RegionBase::Global(0), width) }),
        }
    }

    fn constant(self) -> Option<u64> {
        match self.base {
            RegionBase::Global(address) if self.step == 0 => Some(address),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => None,
        }
    }

    fn shift(self, amount: i64) -> Self {
        let add = |offset: i64| signed(self.width, offset.wrapping_add(amount) as u64);
        match (self.base, self.arithmetic) {
            (RegionBase::Global(address), AddressArithmetic::Native) => Self {
                base: RegionBase::Global(address.wrapping_add(amount as u64) & mask(self.width)),
                ..self
            },
            (_, AddressArithmetic::Native) => Self {
                offset: add(self.offset),
                ..self
            },
            (_, AddressArithmetic::SignExtended { word, outer_offset }) => Self {
                arithmetic: AddressArithmetic::SignExtended {
                    word,
                    outer_offset: add(outer_offset),
                },
                ..self
            },
        }
    }

    /// The product with a constant, where the form allows it: a progression
    /// from a constant scales termwise.
    fn scale(self, factor: u64) -> Option<Self> {
        let RegionBase::Global(address) = self.base else { return None };
        if self.arithmetic != AddressArithmetic::Native {
            return None;
        }
        let scaled = self.step.wrapping_mul(factor) & mask(self.width);
        let step = step_in(self.width, scaled);
        Some(Self {
            base: RegionBase::Global(address.wrapping_mul(factor) & mask(self.width)),
            step,
            // An index counts in the step's direction: one that turned keeps no bound.
            bounds: self.bounds.filter(|_| step != 0 && step == scaled),
            ..self
        })
    }

    /// A finite progression's first displacement and span. The first is used
    /// only modulo the word; the span is an integer distance and must not wrap.
    fn bounded_span(self) -> Option<(u64, u64)> {
        if self.step == 0 {
            return Some((0, 0));
        }
        let (low, high) = self.bounds?;
        Some((self.step.wrapping_mul(low), self.step.checked_mul(high.checked_sub(low)?)?))
    }

    /// A native hull from `start` bytes past this anchor. The integer hull
    /// is sound after reduction modulo the word, but only keep it as a bounded
    /// range if the reduced interval does not cross the word boundary (signed
    /// for a displacement, unsigned for a global) or fill the word.
    fn bounded_shift(self, start: u64, span: u64, step: u64) -> Option<Self> {
        let loc = self.shift(start as i64);
        let word_mask = mask(self.width);
        if span > MAX_BOUNDED_SPAN || span >= word_mask {
            return None;
        }
        if span == 0 {
            return Some(Self { step: 0, bounds: None, ..loc });
        }
        let room = match loc.base {
            RegionBase::Global(address) => word_mask - address,
            RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
            | RegionBase::LoadedFrom(_) => (word_mask >> 1).wrapping_sub(loc.offset as u64),
        };
        // A step at the sign bit would be exported as a negative stride.
        if span > room || step > word_mask >> 1 {
            return None;
        }
        debug_assert_eq!(span % step, 0);
        Some(Self { step, bounds: Some((0, span / step)), ..loc })
    }

    /// Sum with a progression from a constant. A step added to a sign-extended
    /// value would be outside the extension, where no form puts one.
    fn sum(self, other: Self) -> Option<Self> {
        let absolute = |loc: Self| match loc.base {
            RegionBase::Global(address) if loc.arithmetic == AddressArithmetic::Native => Some(address),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => None,
        };
        let (pointer, amount, added) = match (absolute(other), absolute(self)) {
            (Some(amount), _) => (self, amount, other),
            (None, Some(amount)) => (other, amount, self),
            (None, None) => return None,
        };
        if pointer.width != other.width || pointer.width != self.width
            || (added.step != 0 && pointer.arithmetic != AddressArithmetic::Native)
        {
            return None;
        }
        let shifted = pointer.shift(amount as i64);
        match (pointer.step, added.step) {
            (_, 0) => Some(shifted),
            (0, step) => Some(Self { step, bounds: added.bounds, ..shifted }),
            (a, b) => {
                let step = gcd(a, b);
                // Both starting terms move the anchor. Every remaining term
                // is a multiple of the gcd, and their two maximal distances
                // sum to the maximal distance of the resulting hull.
                let bounded = || {
                    let (p, p_span) = pointer.bounded_span()?;
                    let (q, q_span) = added.bounded_span()?;
                    shifted.bounded_shift(p.wrapping_add(q), p_span.checked_add(q_span)?, step)
                };
                bounded().or(Some(Self { step, bounds: None, ..shifted }))
            }
        }
    }

    /// Add or subtract a bounded number with no address form. The result
    /// keeps whatever congruence the location and that number have in common.
    fn plus_range(self, value: AbsVal, subtract: bool) -> Option<Self> {
        if self.arithmetic != AddressArithmetic::Native || value.width() != self.width {
            return None;
        }
        let (mut low, mut high) = value.unsigned()?;
        // A small signed interval may straddle zero in the unsigned ordering.
        if let Some((lo, hi)) = value.signed()
            && (hi as u64).wrapping_sub(lo as u64) < high - low
        {
            (low, high) = (lo as u64, hi as u64);
        }
        let (before, before_span) = self.bounded_span()?;
        let span = before_span.checked_add(high.wrapping_sub(low))?;
        let align = value.known_bits().and_then(|(zero, _)| 1u64.checked_shl(zero.trailing_ones())).unwrap_or(1);
        // Both interval endpoints have the known zero bits. Subtraction
        // starts from the upper endpoint and counts up, so each displacement
        // from the new start is still a multiple of gcd(step, align).
        let start = if subtract { high.wrapping_neg() } else { low };
        self.bounded_shift(before.wrapping_add(start), span, gcd(self.step, align))
    }

    /// A finite union hull relative to one non-global anchor. After placing
    /// the first term of each progression, all offsets from the lower start
    /// are multiples of the gcd of their steps and the distance between them.
    fn finite_relative_hull(self, other: Self) -> Option<Self> {
        if self.width != other.width || self.base != other.base || matches!(self.base, RegionBase::Global(_))
            || self.arithmetic != AddressArithmetic::Native || other.arithmetic != AddressArithmetic::Native
        {
            return None;
        }
        let limits = |loc: Self| {
            let (start, span) = loc.bounded_span()?;
            let first = i128::from(signed(loc.width, (loc.offset as u64).wrapping_add(start)));
            Some((first, first + i128::from(span)))
        };
        let ((a, end_a), (b, end_b)) = (limits(self)?, limits(other)?);
        let low = a.min(b);
        let span = u64::try_from(end_a.max(end_b) - low).ok()?;
        let step = gcd(gcd(self.step, other.step), a.abs_diff(b) as u64);
        self.bounded_shift((low as u64).wrapping_sub(self.offset as u64), span, step)
    }

    /// The smallest progression from this location's own anchor that holds
    /// both; `None` when no one base, arithmetic and width describes both.
    /// Sound over the integers, so in any modulus: the steps and the distance
    /// between the two anchors are all multiples of the result's step.
    fn join(self, other: Self, bounded: bool) -> Option<Self> {
        if self == other {
            return Some(self);
        }
        if self.width != other.width || self.arithmetic != other.arithmetic {
            return None;
        }
        // A global's displacement is in its address: for a sign-extended sum,
        // in the word the sum is taken in.
        let inner = |address: u64| match self.arithmetic {
            AddressArithmetic::Native => address,
            AddressArithmetic::SignExtended { word, .. } => address & mask(word),
        };
        let (anchor, other_anchor) = match (self.base, other.base) {
            (RegionBase::Global(a), RegionBase::Global(b)) => (i128::from(inner(a)), i128::from(inner(b))),
            (a, b) if a == b => (i128::from(self.offset), i128::from(other.offset)),
            (RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
                | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_), _) => return None,
        };
        if bounded && (self.bounds.is_some() || other.bounds.is_some())
            && let Some(hull) = self.hull(other, anchor, other_anchor)
        {
            return Some(hull);
        }
        let step = gcd(gcd(self.step, other.step), anchor.abs_diff(other_anchor) as u64);
        (step != 0).then_some(Self { step, bounds: None, ..self })
    }

    /// The bounded progression from the lower of two places that spans both,
    /// each one exact or bounded with one shared step; natively summed, and
    /// within [`MAX_BOUNDED_SPAN`]. Integer bounds hold in any modulus.
    fn hull(self, other: Self, anchor: i128, other_anchor: i128) -> Option<Self> {
        let span = |loc: Self, at: i128| match (loc.step, loc.bounds) {
            (0, _) => Some((at, at, 0)),
            (step, Some((low, high))) => Some((at + i128::from(step) * i128::from(low), at + i128::from(step) * i128::from(high), step)),
            (_, None) => None,
        };
        let ((start, end, step), (other_start, other_end, other_step)) = (span(self, anchor)?, span(other, other_anchor)?);
        let step = match (step, other_step) {
            (0, 0) => return None,
            (0, step) | (step, 0) => step,
            (a, b) if a == b => a,
            _ => return None,
        };
        let (low, high) = (start.min(other_start), end.max(other_end));
        let step_wide = i128::from(step);
        if self.arithmetic != AddressArithmetic::Native || (start - low) % step_wide != 0 || (other_start - low) % step_wide != 0
            || high - low > i128::from(MAX_BOUNDED_SPAN)
        {
            return None;
        }
        let count = u64::try_from((high - low) / step_wide).ok()?;
        let base = match self.base {
            RegionBase::Global(_) => RegionBase::Global(low as u64 & mask(self.width)),
            base @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                | RegionBase::LoadedFrom(_)) => base,
        };
        let offset = if matches!(base, RegionBase::Global(_)) { self.offset } else { signed(self.width, low as u64) };
        Some(Self { base, offset, step, bounds: Some((0, count)), ..self })
    }

    fn truncate(self, width: Width) -> Option<Self> {
        if width == self.width {
            return Some(self);
        }
        if width > self.width {
            return None;
        }
        let step = step_in(width, self.step);
        let bounds = self.bounds.filter(|_| step != 0 && step == self.step & mask(width));
        if let RegionBase::Global(address) = self.base {
            // Sign-extended only as a progression: below the word it is the
            // plain sum again, above it the word and its extension are kept.
            return Some(match self.arithmetic {
                AddressArithmetic::SignExtended { word, outer_offset } if width > word => Self {
                    base: RegionBase::Global(address & mask(width)),
                    arithmetic: AddressArithmetic::SignExtended { word, outer_offset: signed(width, outer_offset as u64) },
                    width,
                    ..self
                },
                AddressArithmetic::SignExtended { outer_offset, .. } => Self {
                    step,
                    bounds,
                    ..Self::new(RegionBase::Global(address.wrapping_add(outer_offset as u64) & mask(width)), width)
                },
                AddressArithmetic::Native => Self { step, bounds, ..Self::new(RegionBase::Global(address & mask(width)), width) },
            });
        }
        Some(match self.arithmetic {
            AddressArithmetic::Native => Self { width, offset: signed(width, self.offset as u64), step, bounds, ..self },
            AddressArithmetic::SignExtended { word, outer_offset } if width <= word => Self {
                width,
                offset: signed(width, self.offset.wrapping_add(outer_offset) as u64),
                arithmetic: AddressArithmetic::Native,
                step,
                bounds,
                ..self
            },
            AddressArithmetic::SignExtended { word, outer_offset } => Self {
                width,
                arithmetic: AddressArithmetic::SignExtended {
                    word,
                    outer_offset: signed(width, outer_offset as u64),
                },
                ..self
            },
        })
    }

    fn sign_extend(self, width: Width) -> Option<Self> {
        if width == self.width {
            return Some(self);
        }
        if width < self.width || width.bits() > 64 {
            return None;
        }
        if let RegionBase::Global(address) = self.base
            && self.arithmetic == AddressArithmetic::Native
        {
            // One constant extends to one constant. A progression wraps in
            // the word it is summed in, so the extension stays around the sum.
            let extended = Self::new(RegionBase::Global(signed(self.width, address) as u64 & mask(width)), width);
            return Some(if self.step == 0 {
                extended
            } else {
                Self {
                    arithmetic: AddressArithmetic::SignExtended { word: self.width, outer_offset: 0 },
                    step: self.step,
                    bounds: self.bounds,
                    ..extended
                }
            });
        }
        let word = match self.base {
            RegionBase::Loaded(cell) => Some(cell.width),
            RegionBase::LoadedFrom(slot) => Some(slot.last().width),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack => None,
        };
        if word == Some(self.width) && self.offset == 0 && self.step == 0
            && self.arithmetic == AddressArithmetic::Native
        {
            // The extended word is the loaded pointer itself (see `RegionBase::Loaded`).
            return Some(Self { width, ..self });
        }
        let arithmetic = match self.arithmetic {
            AddressArithmetic::Native => AddressArithmetic::SignExtended {
                word: self.width,
                outer_offset: 0,
            },
            AddressArithmetic::SignExtended { outer_offset: 0, .. } => self.arithmetic,
            AddressArithmetic::SignExtended { .. } => return None,
        };
        // A global is spelled at the address width, extended from its word.
        let base = match (self.base, arithmetic) {
            (RegionBase::Global(address), AddressArithmetic::SignExtended { word, .. }) => {
                RegionBase::Global(signed(word, address) as u64 & mask(width))
            }
            (base, AddressArithmetic::Native | AddressArithmetic::SignExtended { .. }) => base,
        };
        Some(Self {
            base,
            width,
            arithmetic,
            ..self
        })
    }

    /// The region an exact location names, with the index term of the access.
    fn region(self, width: Width, stride: Option<Stride>) -> MemoryRegion {
        debug_assert_eq!(self.step, 0, "a progression is not one address");
        MemoryRegion {
            base: self.base,
            offset: self.offset,
            arithmetic: self.arithmetic,
            address_width: self.width,
            width,
            stride,
        }
    }

    /// The region an access at this address touches: one address, or any
    /// member of the progression, with no bound on which.
    fn access(self, width: Width) -> MemoryRegion {
        if self.step == 0 {
            return self.region(width, None);
        }
        let Element { base, offset, arithmetic, width: address_width, stride } = self.element();
        MemoryRegion { base, offset, arithmetic, address_width, width, stride: Some(stride) }
    }

    /// A progression as the element address of a strided sequence.
    fn element(self) -> Element {
        Element {
            base: self.base,
            offset: self.offset,
            arithmetic: self.arithmetic,
            width: self.width,
            stride: Stride { step: signed(self.width, self.step), index_bounds: self.bounds },
        }
    }

    /// The address form of an access: [`Self::access`] undone. An index
    /// bound is kept where the step keeps its direction.
    fn of(region: MemoryRegion) -> Self {
        let step = region.stride.map_or(0, |stride| step_in(region.address_width, stride.step as u64));
        let bounds = region.stride.and_then(|stride| stride.index_bounds)
            .filter(|_| step != 0 && region.stride.is_some_and(|stride| stride.step > 0 && stride.step as u64 == step));
        Self { base: region.base, offset: region.offset, arithmetic: region.arithmetic, width: region.address_width, step, bounds }
    }

    /// This exact location, relative to a register, once that register holds
    /// the exact location `base`.
    fn at(self, base: Self) -> Option<Self> {
        if self.step != 0 || base.step != 0 {
            return None;
        }
        let region = self.region(Width::B8, None).at(base)?;
        Some(Self { base: region.base, offset: region.offset, arithmetic: region.arithmetic, width: region.address_width, step: 0, bounds: None })
    }

    /// A progression whose constant anchor is below its step: a residue of
    /// scaling, not an address anything was based at.
    fn residue(self) -> bool {
        match (self.base, self.arithmetic) {
            (RegionBase::Global(address), AddressArithmetic::Native) => address < self.step,
            (RegionBase::Global(address), AddressArithmetic::SignExtended { word, .. }) => address & mask(word) < self.step,
            (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                | RegionBase::LoadedFrom(_), _) => false,
        }
    }
}

#[derive(Default)]
struct State {
    regs: FxHashMap<RegId, Origins>,
    // Only the exceptional missing origins with a specific explanation.
    losses: FxHashMap<RegId, CauseSet>,
    // Registers definitely overwritten locally before this point. Calls preserve this
    // property, but a callee's *may*-writes cannot establish it.
    overwritten: BTreeSet<RegId>,
    fields: Fields,
}

impl State {
    fn copy_from(&mut self, other: &Self) {
        self.regs.clone_from(&other.regs);
        self.losses.clone_from(&other.losses);
        self.overwritten.clone_from(&other.overwritten);
        self.fields.copy_from(&other.fields);
    }

    fn apply(&mut self, inst: &Inst, values: &Values) {
        if let Op::WriteReg(reg, _) = inst.op {
            self.overwritten.insert(reg);
            if let Some(loc) = operand(values, &inst.args[0]) {
                self.regs.insert(reg, loc);
                self.losses.remove(&reg);
            } else {
                self.regs.remove(&reg);
                let loss = operand_loss(values, &inst.args[0]);
                if loss.is_empty() { self.losses.remove(&reg); } else { self.losses.insert(reg, loss); }
            }
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            self.losses.clear();
            if matches!(inst.op, Op::Trap(TrapReason::Unimplemented)) {
                let mut loss = CauseSet::default();
                loss.insert(UnknownCause::UnmodeledInstruction);
                self.losses.extend(self.regs.keys().map(|&reg| (reg, loss)));
            }
            self.regs.clear();
            self.fields.clear();
        }
    }

    /// Where a callee's return origins lie for a call made in this state:
    /// each of them, at each place the register it moves with may hold.
    fn returned(&self, origins: &[MemoryRegion]) -> Option<Origins> {
        let mut result: Option<Origins> = None;
        let mut add = |loc: Location| {
            result = Some(match result {
                Some(set) => set.with(loc, false).ok()?,
                None => loc.into(),
            });
            Some(())
        };
        for &origin in origins {
            match origin.base {
                RegionBase::Stack | RegionBase::Parameter(_) => return None,
                RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => {}
            }
            match origin.base.register() {
                Some(reg) => {
                    for loc in self.regs.get(&reg)?.iter() {
                        add(Location::of(origin.at(loc)?))?;
                    }
                }
                // The callee's activation, and so each of its loads, is part of the caller's.
                None => add(Location::of(origin))?,
            }
        }
        result
    }

    fn after_call(&mut self, analysis: &Analysis, caller: Address, block: BlockId, callee: Option<Address>) {
        // These are facts about the actual returning state; an ABI stack
        // adjustment is not an extra write on that state.
        if let Some(writes) = callee.and_then(|a| analysis.returning_writes_at(caller, block, a)) {
            self.regs.retain(|r, _| !writes.contains(r));
            self.losses.retain(|r, _| !writes.contains(r));
        } else if let Some(kept) = callee.and_then(|a| analysis.returning_preserved.get(&a)) {
            self.regs.retain(|r, _| kept.contains(r));
            self.losses.retain(|r, _| kept.contains(r));
        } else {
            self.regs.clear();
            self.losses.clear();
        }
    }
}

/// Changes one block parameter or register may go through at one block entry
/// before its origin is given up. The members of a set are few, and a
/// progression's step only ever shrinks to a proper divisor, so the joins end
/// on their own; this keeps the revisits of a block few whatever the
/// constants are.
const MAX_REFINEMENTS: u8 = 6;

struct Entry {
    state: State,
    params: Vec<(Option<Origins>, CauseSet)>,
    /// Joins that changed each parameter, and each register, so far.
    refined: (Vec<u8>, FxHashMap<RegId, u8>),
    /// The fields after all instructions of a normal-return block.
    returned_fields: Fields,
}

impl Entry {
    fn new(state: State, params: Vec<(Option<Origins>, CauseSet)>) -> Self {
        Self { refined: (vec![0; params.len()], FxHashMap::default()), state, params, returned_fields: Fields::default() }
    }

    /// `widen` on an edge back into a loop: there the places one progression
    /// has become that progression at once, as a loop needs to end. On any
    /// other edge they stay apart while there is room for them.
    fn merge(&mut self, state: &State, params: impl Iterator<Item = (Option<Origins>, CauseSet)>, widen: bool) -> bool {
        // An origin is a proof only if it holds on every incoming edge: the
        // value is at one of its places, each an exact displacement or a
        // progression, whichever edge it came by. Do not recover it from an
        // arbitrary reaching definition or a reversed type-sketch edge.
        let mut changed = self.state.fields.join(&state.fields, widen);
        let (param_counts, register_counts) = &mut self.refined;
        for (&reg, &loss) in &state.losses {
            self.state.losses.entry(reg).or_default().union(loss);
        }
        self.state.regs.retain(|reg, set| {
            let mut loss = CauseSet::default();
            let joined = state.regs.get(reg).and_then(|&next| note_loss(set.join(next, widen), &mut loss));
            if joined == Some(*set) {
                return true;
            }
            changed = true;
            let count = register_counts.entry(*reg).or_default();
            *count += 1;
            match joined.filter(|_| *count <= MAX_REFINEMENTS) {
                Some(wider) => {
                    *set = wider;
                    true
                }
                None => {
                    if *count > MAX_REFINEMENTS && joined.is_some() { loss.insert(UnknownCause::OriginSetLimit); }
                    if !loss.is_empty() { self.state.losses.entry(*reg).or_default().union(loss); }
                    false
                }
            }
        });
        let overwritten = self.state.overwritten.len();
        self.state
            .overwritten
            .retain(|reg| state.overwritten.contains(reg));
        changed |= overwritten != self.state.overwritten.len();
        for (((prior, loss), count), (next, incoming_loss)) in self.params.iter_mut().zip(param_counts).zip(params) {
            let Some(current) = *prior else {
                loss.union(incoming_loss);
                continue;
            };
            let joined = next.and_then(|next| note_loss(current.join(next, widen), loss));
            if joined != Some(current) {
                *count += 1;
                *prior = joined.filter(|_| *count <= MAX_REFINEMENTS);
                if *count > MAX_REFINEMENTS && joined.is_some() { loss.insert(UnknownCause::OriginSetLimit); }
                loss.union(incoming_loss);
                changed = true;
            }
        }
        changed
    }
}

#[derive(Default)]
struct Definition {
    block: Option<usize>,
    /// The defining instruction's index in `block`, for an instruction result.
    inst: Option<usize>,
    exact_constant: Option<Location>,
    current: Option<Origins>,
    stack_value: Option<AbsVal>,
    out_reload: bool,
    loss: CauseSet,
    users: Vec<usize>,
}

type Values = FxHashMap<ValueId, Definition>;

fn literal(bits: &Bits) -> Option<Location> {
    (bits.width().bits() <= 64)
        .then(|| Location::new(RegionBase::Global(bits.low_u64()), bits.width()))
}

fn operand(values: &Values, arg: &Operand) -> Option<Origins> {
    match arg {
        Operand::Imm(bits) => literal(bits).map(Origins::from),
        Operand::Value(id) => values.get(id)?.current,
    }
}

fn stack_operand(values: &Values, arg: &Operand) -> Option<AbsVal> {
    let Operand::Value(id) = arg else { return None };
    values.get(id)?.stack_value
}

fn operand_loss(values: &Values, arg: &Operand) -> CauseSet {
    match arg {
        Operand::Imm(_) => CauseSet::default(),
        Operand::Value(id) => values.get(id).map_or_else(CauseSet::default, |def| def.loss),
    }
}

fn singleton(value: crate::value::AbsVal) -> Option<Location> {
    let (lo, hi) = value.unsigned()?;
    (lo == hi).then(|| Location::new(RegionBase::Global(lo), value.width()))
}

fn at_block(ranges: &ValueAnalysis, block: BlockId, arg: &Operand) -> Option<Location> {
    singleton(ranges.operand(block, arg)?)
}

/// `origins` without the constant places that a bound on the same value
/// rules out, where the value has several places: a null pointer, past the
/// test for it. The bound is looked up only for such a set.
fn narrowed(origins: Origins, value: impl FnOnce() -> Option<AbsVal>) -> Option<Origins> {
    if origins.len == 1 || origins.iter().all(|loc| loc.constant().is_none()) {
        return Some(origins);
    }
    match value() {
        Some(value) => origins.within(value),
        None => Some(origins),
    }
}

/// `known` bounds an operand, or the result, at the end of the block the
/// instruction is in: what a branch on the way there left of it.
fn result(
    inst: &Inst,
    width: Width,
    values: &Values,
    state: &State,
    known: &dyn Fn(&Operand) -> Option<AbsVal>,
    scratch: &mut Vec<AbsVal>,
    loss: &mut CauseSet,
) -> Option<Origins> {
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| narrowed(operand(values, &inst.args[i])?, || known(&inst.args[i]));
    let sum = |lhs: Location, rhs: Location, subtract: bool, carry: i64| {
        if let Some(delta) = rhs.constant() {
            let amount = (delta as i64).wrapping_add(carry);
            Some(lhs.shift(if subtract {
                amount.wrapping_neg()
            } else {
                amount
            }))
        } else if let Some(amount) = lhs.constant().filter(|_| !subtract) {
            Some(rhs.shift((amount as i64).wrapping_add(carry)))
        } else if subtract {
            // Only a progression from a constant has a negation of its own form.
            let RegionBase::Global(address) = rhs.base else { return None };
            if rhs.arithmetic != AddressArithmetic::Native {
                return None;
            }
            // `-(a + s*k)` for `k` in `low..=high` counts up from `-(a + s*high)`.
            let (top, bounds) = match rhs.bounds {
                Some((low, high)) => (address.wrapping_add(rhs.step.wrapping_mul(high)), Some((0, high.checked_sub(low)?))),
                None => (address, None),
            };
            let negated = Location { base: RegionBase::Global(top.wrapping_neg() & mask(rhs.width)), bounds, ..rhs };
            Some(lhs.sum(negated)?.shift(carry.wrapping_neg()))
        } else {
            Some(lhs.sum(rhs)?.shift(carry))
        }
    };
    // An operand with no address form, bounded where it is used, added to
    // one with a form. A borrow subtracts.
    let arithmetic = |subtract, carry: i64, loss: &mut CauseSet| match (arg(0), arg(1)) {
        (Some(lhs), Some(rhs)) => note_loss(lhs.pairs(rhs, |lhs, rhs| sum(lhs, rhs, subtract, carry)), loss),
        (Some(lhs), None) => lhs.map(|loc| {
            Some(loc.plus_range(known(&inst.args[1])?, subtract)?.shift(if subtract { carry.wrapping_neg() } else { carry }))
        }).ok(),
        (None, Some(rhs)) if !subtract => rhs.map(|loc| loc.plus_range(known(&inst.args[0])?, false)?.shift(carry).into()).ok(),
        (None, Some(_)) | (None, None) => None,
    };
    // What a product with a constant can be, whatever the other operand is.
    let product = |index: usize, factor: u64, loss: &mut CauseSet| {
        let scaled = arg(index).and_then(|set| note_loss(set.map(|loc| loc.scale(factor)), loss));
        if scaled.is_some_and(|set| set.iter().all(|loc| loc.step == 0 || loc.bounds.is_some())) {
            return scaled;
        }
        // A mask or narrowing load may bound the index without giving it
        // an address origin. Scale its numeric range before falling back to
        // unconstrained multiples, so an address sum can still use the bound.
        let bounded = || {
            let loc = Location::new(RegionBase::Global(0), width)
                .plus_range(known(&inst.args[index])?, false)?
                .scale(factor)?;
            let (start, span) = loc.bounded_span()?;
            loc.bounded_shift(start, span, loc.step).map(Origins::from)
        };
        bounded().or(scaled).or_else(|| Location::multiples(width, factor).map(Origins::from))
    };
    let constant = |i: usize| arg(i).and_then(Origins::constant);
    match &inst.op {
        Op::Const(bits) => literal(bits).map(Origins::from),
        Op::ReadReg(reg, _) => {
            let held = state.regs.get(reg).copied().filter(|set| set.width() == width)?;
            narrowed(held, || known(&Operand::Value(inst.results[0].id)))
        }
        Op::Binary(Binary::Add) => arithmetic(false, 0, loss),
        Op::Binary(Binary::Sub) => arithmetic(true, 0, loss),
        Op::Adc => arithmetic(false, constant(2)? as i64, loss),
        Op::Sbb => arithmetic(true, constant(2)? as i64, loss),
        // A word load rotated by a multiple of its width is the loaded word.
        Op::Binary(Binary::Rol | Binary::Ror)
            if arg(0).is_some_and(|set| set.width() == width && set.iter().all(|loc| loc.constant().is_none()))
                && constant(1).is_some_and(|n| n.is_multiple_of(u64::from(width.bits()))) =>
        {
            arg(0)
        }
        Op::Binary(Binary::Shl) if constant(0).is_none() && constant(1).is_some() => {
            // L1 shifts yield zero at counts of the width and above.
            let count = constant(1)?;
            product(0, if count < u64::from(width.bits()) { 1 << count } else { 0 }, loss)
        }
        Op::Binary(Binary::Mul) if constant(0).is_none() && constant(1).is_some() => product(0, constant(1)?, loss),
        Op::Binary(Binary::Mul) if constant(1).is_none() && constant(0).is_some() => product(1, constant(0)?, loss),
        // A shift right divides the multiples of a power of two exactly.
        Op::Binary(Binary::LShr | Binary::AShr) if constant(0).is_none() && constant(1).is_some() => {
            let (loc, count) = (arg(0)?.single()?, constant(1)?);
            let twos = u64::from(loc.step.trailing_zeros());
            let multiples = loc.base == RegionBase::Global(0) && loc.arithmetic == AddressArithmetic::Native
                && loc.width == width && loc.step != 0 && count <= twos;
            multiples.then(|| Location::multiples(width, 1 << (twos - count))).flatten().map(Origins::from)
        }
        Op::Binary(_) => {
            let fact = |i| {
                let loc = arg(i)?.single()?;
                Some(AbsVal::constant(loc.width, loc.constant()?))
            };
            // Reuse the numeric transfer for constants newly grounded through registers,
            // including the mask and shift that compute a lifted word-load rotation.
            transfer_into(&inst.op, &[fact(0)?, fact(1)?], &inst.results, scratch);
            singleton(scratch[0]).map(Origins::from)
        }
        Op::Select => {
            if let Some(cond) = constant(0) {
                let i = if cond == 0 { 2 } else { 1 };
                let selected = arg(i);
                if selected.is_none() { loss.union(operand_loss(values, &inst.args[i])); }
                selected
            } else {
                let merged = arg(1).and_then(|a| note_loss(a.join(arg(2)?, false), loss));
                if merged.is_none() {
                    for arg in &inst.args[1..] { loss.union(operand_loss(values, arg)); }
                }
                merged
            }
        }
        Op::Trunc(_) | Op::Extract { lo: 0, .. } => note_loss(arg(0)?.map(|loc| loc.truncate(width)), loss),
        Op::SExt(_) => note_loss(arg(0)?.map(|loc| loc.sign_extend(width)), loss),
        Op::ZExt(_) => note_loss(arg(0)?.map(|loc| {
            if loc.width == width {
                Some(loc)
            } else {
                Some(Location::new(RegionBase::Global(loc.constant()?), width))
            }
        }), loss),
        Op::Unary(_) | Op::Extract { .. } | Op::Concat | Op::LaneMap { .. } | Op::ByteSelect
        | Op::Fp(_) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_)
        | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => None,
    }
}

/// A pointer-sized word read from memory is the root of its own
/// displacements, wherever a [`RegionBase`] can say the cell is: at a
/// constant address, at a displacement from an entry register or from a
/// pointer read at a constant address, or among the cells of a sequence from
/// one of those. The fact is where the value came from, not what the cell
/// holds. A cell at one of several places gives one such root for each.
fn loaded(access: Access, width: Width, address: Option<Origins>, abi: &Abi<'_>, loss: &mut CauseSet) -> Option<Origins> {
    let word = match abi.pointer_displacement {
        PointerDisplacement::SignExtended(word) => word,
        PointerDisplacement::Native => abi.pointer_width,
    };
    if access.width != width || (width != abi.pointer_width && width != word) {
        return None;
    }
    note_loss(Origins::collect(address?.iter().map(|at| {
        if at.residue() || (at.constant().is_none() && at.width != abi.pointer_width) {
            return Err(UnknownCause::NonAffineAddress);
        }
        let cell = at.access(width);
        match RegionBase::loaded_at(cell) {
            Some(base) => Ok(Location::new(base, width)),
            None if RegionBase::past_depth(cell) => Err(UnknownCause::LoadDepthLimit),
            None => Err(UnknownCause::NonAffineAddress),
        }
    })), loss)
}

/// The word `rotation` rotates, if that is the rotation an ARMv4 word load
/// applies to what it read: right by eight times the low two bits of the
/// load's own address, as the lifter spells a load that may be unaligned.
/// Its parts may be defined in dominating blocks (cleanup shares them).
fn rotated_load<'f>(f: &'f Function, values: &Values, rotation: &Inst) -> Option<ValueId> {
    if rotation.op != Op::Binary(Binary::Ror) {
        return None;
    }
    let defined = |operand: &Operand| -> Option<&'f Inst> {
        let Operand::Value(id) = operand else { return None };
        let definition = values.get(id)?;
        Some(&f.blocks[definition.block?].insts[definition.inst?])
    };
    let three = |operand: &Operand| matches!(operand, Operand::Imm(bits) if bits.width() == Width::B32 && bits.low_u64() == 3);
    let (load, shift) = (defined(&rotation.args[0])?, defined(&rotation.args[1])?);
    if load.op != Op::ReadMem(Access { width: Width::B32, endian: Endian::Little, align: 1 })
        || shift.op != Op::Binary(Binary::Shl) || !three(&shift.args[1])
    {
        return None;
    }
    let mask = defined(&shift.args[0])?;
    (mask.op == Op::Binary(Binary::And)
        && ((mask.args[0] == load.args[0] && three(&mask.args[1])) || (mask.args[1] == load.args[0] && three(&mask.args[0]))))
        .then(|| load.results[0].id)
}

/// Address arithmetic on its block's own parameters, and constants, alone.
fn merging(inst: &Inst, params: &[Binding]) -> bool {
    let own = |arg: &Operand| match arg {
        Operand::Value(id) => params.iter().any(|p| p.id == *id),
        Operand::Imm(_) => true,
    };
    matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb)
        && inst.args.iter().all(own) && inst.args.iter().any(|arg| matches!(arg, Operand::Value(_)))
}

/// What a [`merging`] instruction of `block` gives on each way in, from what
/// that way passes and what its block bounds: every way's places, or none.
/// A way the value analysis rules out passes nothing.
fn per_way_in(
    f: &Function,
    (block, ways): (usize, &[usize]),
    inst: &Inst,
    width: Width,
    (values, state): (&Values, &State),
    ranges: &ValueAnalysis,
    scratch: &mut Vec<AbsVal>,
) -> Option<Origins> {
    if !merging(inst, &f.blocks[block].params) {
        return None;
    }
    let params = &f.blocks[block].params;
    let mut joined: Option<Origins> = None;
    for &from in ways {
        let at = BlockId(from as u32);
        if !ranges.reachable(at) {
            continue;
        }
        let known = |arg: &Operand| ranges.operand(at, arg);
        let feasible = f.blocks[from].term.edges().enumerate()
            .filter(|&(which, edge)| edge.block.0 as usize == block && ranges.reachable_edge(f, at, which));
        for (_, edge) in feasible {
            let mut taken = inst.clone();
            for arg in &mut taken.args {
                if let Operand::Value(id) = *arg
                    && let Some(index) = params.iter().position(|p| p.id == id)
                {
                    *arg = edge.args[index].clone();
                }
            }
            let one = result(&taken, width, values, state, &known, scratch, &mut CauseSet::default())?;
            joined = Some(match joined {
                Some(set) => set.join(one, false).ok()?,
                None => one,
            });
        }
    }
    joined
}

/// Values that may rest on an out-write reload: the reloads, and whatever is
/// computed from one, through block parameters, proved spill reloads and the
/// registers a block leaves its successors. A call is taken to keep what a
/// register held, so this holds whatever the callee writes.
fn reload_dependents(f: &Function, values: &Values, ranges: &ValueAnalysis) -> BTreeSet<ValueId> {
    let mut dependent: BTreeSet<ValueId> = values.iter().filter(|(_, def)| def.out_reload).map(|(&id, _)| id).collect();
    if dependent.is_empty() {
        return dependent;
    }
    let rests = |arg: &Operand, dependent: &BTreeSet<ValueId>| matches!(arg, Operand::Value(id) if dependent.contains(id));
    let mut entry_regs = vec![BTreeSet::<RegId>::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (load, source) in &ranges.spill_copies {
            if dependent.contains(source) {
                changed |= dependent.insert(*load);
            }
        }
        for (n, body) in f.blocks.iter().enumerate() {
            let mut regs = entry_regs[n].clone();
            for inst in &body.insts {
                let rests_on = if let Op::ReadReg(reg, _) = inst.op {
                    regs.contains(&reg)
                } else {
                    inst.args.iter().any(|arg| rests(arg, &dependent))
                };
                if let Op::WriteReg(reg, _) = inst.op {
                    if rests(&inst.args[0], &dependent) { regs.insert(reg); } else { regs.remove(&reg); }
                }
                if rests_on {
                    for result in &inst.results {
                        changed |= dependent.insert(result.id);
                    }
                }
            }
            for edge in body.term.edges() {
                let target = edge.block.0 as usize;
                for (param, arg) in f.blocks[target].params.iter().zip(&edge.args) {
                    if rests(arg, &dependent) {
                        changed |= dependent.insert(param.id);
                    }
                }
                for &reg in &regs {
                    changed |= entry_regs[target].insert(reg);
                }
            }
        }
        if !changed {
            return dependent;
        }
    }
}

fn define(values: &mut Values, id: ValueId, loc: Option<Origins>, loss: CauseSet, reload: Option<Option<AbsVal>>, work: &mut Work) {
    let def = values.get_mut(&id).expect("verified SSA definition");
    let next = def.exact_constant.map(Origins::from).or(loc);
    // Explanations ride the geometry's worklist; they never change its order
    // or budget, and a recovered origin needs no explanation.
    def.loss = if next.is_none() { loss } else { CauseSet::default() };
    let stack_value = reload.flatten();
    def.out_reload = reload.is_some();
    if def.current != next || def.stack_value != stack_value {
        def.current = next;
        def.stack_value = stack_value;
        for &user in &def.users {
            work.push(user);
        }
    }
}

// Track directional value origins across actual SSA and register versions. The value
// analysis supplies numeric constants, and what a branch rules out of several
// places; the other facts are displacements from a base, exact or stepped.
/// `returned` gives the return origins of the callee summarized for the call
/// ending a block, if it has a finished summary.
struct OutPaths<'a, 'r> {
    frame: &'a crate::frame::Frame,
    closed: Option<Option<bool>>,
    lend: bool,
    callee: &'a dyn Fn(BlockId) -> Option<&'r Effects>,
}

impl OutPaths<'_, '_> {
    fn returning(&self, block: BlockId, term: &Term) -> bool {
        self.closed.is_some() && match term {
            Term::Return(_) => true,
            Term::IndirectJump { .. } => self.frame.machine_returns.contains_key(&block)
                || self.frame.fixed_returns.get(&block).is_some_and(|&bit| self.closed == Some(Some(bit))),
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::TrapExit(_) => false,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn origins<'a>(
    key: Address,
    f: &Function,
    analysis: &Analysis,
    ranges: &ValueAnalysis,
    abi: &Abi<'_>,
    returned: &dyn Fn(BlockId) -> Option<&'a BTreeMap<RegId, Vec<MemoryRegion>>>,
    out: OutPaths<'_, '_>,
    budget: &mut Budget,
) -> Result<(Values, Vec<Option<Entry>>), String> {
    let mut values = Values::default();
    for (index, p) in f.params.iter().enumerate() {
        values.insert(
            p.id,
            Definition {
                current: (p.width.bits() <= 64)
                    .then(|| Location::new(RegionBase::Parameter(index), p.width).into()),
                ..Definition::default()
            },
        );
    }
    for (block, body) in f.blocks.iter().enumerate() {
        let params = body.params.iter().map(|p| (None, p));
        let results = body.insts.iter().enumerate().flat_map(|(n, i)| i.results.iter().map(move |p| (Some(n), p)));
        for (inst, p) in params.chain(results) {
            let constant = analysis
                .values
                .get(&(key, p.id))
                .and_then(|n| analysis.facts.get(n))
                .and_then(|&v| singleton(v));
            values.insert(
                p.id,
                Definition {
                    block: Some(block),
                    inst,
                    exact_constant: constant,
                    current: constant.map(Origins::from),
                    stack_value: None,
                    out_reload: false,
                    loss: CauseSet::default(),
                    users: Vec::new(),
                },
            );
        }
        budget.spend(1 + body.insts.len())?;
    }
    for (block, body) in f.blocks.iter().enumerate() {
        // Uses in the same block are recomputed by the current visit. A dominating
        // definition may also change the facts in blocks reached through other edges.
        let mut watch = |arg: &Operand| {
            if let Operand::Value(id) = arg
                && let Some(def) = values.get_mut(id)
                && def.block.is_some_and(|definition| definition != block)
                && def.users.last() != Some(&block)
            {
                def.users.push(block);
            }
        };
        for inst in &body.insts {
            inst.args.iter().for_each(&mut watch);
            if matches!(inst.op, Op::ReadMem(_))
                && let Some(&source) = ranges.spill_copies.get(&inst.results[0].id)
            {
                watch(&Operand::Value(source));
            }
        }
        body.term.visit_operands(watch);
    }
    // A sum of a block's own parameters, where more than one other block
    // enters it, is also taken on each way in: a tail-merged address whose
    // parts are a pointer on one path and a number on another. Such a block
    // uses what each way in passes.
    let mut ways_in = vec![Vec::new(); f.blocks.len()];
    for (block, body) in f.blocks.iter().enumerate() {
        for edge in body.term.edges() {
            let into: &mut Vec<usize> = &mut ways_in[edge.block.0 as usize];
            if !into.contains(&block) {
                into.push(block);
            }
        }
    }
    // Not at a loop header: what a way back passes depends on the block's own
    // results, and taking it would feed the block's sums back into themselves.
    let merged: Vec<bool> = f.blocks.iter().enumerate().map(|(block, body)| {
        ways_in[block].len() > 1 && !ways_in[block].iter().any(|&from| ranges.dominates(block, from))
            && body.insts.iter().any(|inst| merging(inst, &body.params))
    }).collect();
    for dest in (0..f.blocks.len()).filter(|&dest| merged[dest]) {
        for &from in &ways_in[dest] {
            for edge in f.blocks[from].term.edges().filter(|edge| edge.block.0 as usize == dest) {
                for arg in &edge.args {
                    if let Operand::Value(id) = arg
                        && let Some(def) = values.get_mut(id)
                        && def.users.last() != Some(&dest)
                    {
                        def.users.push(dest);
                    }
                }
            }
        }
    }

    let mut work = Work::new(f.blocks.len());
    work.push(0);
    let mut entries: Vec<Option<Entry>> = f.blocks.iter().map(|_| None).collect();
    let width = abi.pointer_width;
    let mut state = State::default();
    state.regs.extend(
        analysis.signatures[&key].inputs.keys()
            .map(|&r| (r, Location::new(RegionBase::Register(r), width).into())),
    );
    state
        .regs
        .insert(abi.stack_pointer, Location::new(RegionBase::Stack, width).into());
    entries[0] = Some(Entry::new(state, Vec::new()));
    let mut state = State::default();
    let mut scratch = Vec::new();
    while let Some(block) = work.pop() {
        let Some(entry) = &entries[block] else {
            continue;
        };
        let body = &f.blocks[block];
        let id = BlockId(block as u32);
        budget.spend(1 + entry.state.regs.len() + entry.state.overwritten.len()
            + entry.state.fields.len() + body.insts.len())?;
        state.copy_from(&entry.state);
        for (p, &(loc, loss)) in body.params.iter().zip(&entry.params) {
            let loc = loc.and_then(|set| narrowed(set, || ranges.operand(id, &Operand::Value(p.id))));
            define(&mut values, p.id, loc, loss, None, &mut work);
        }
        for inst in &body.insts {
            let known = |arg: &Operand| stack_operand(&values, arg).or_else(|| ranges.operand(id, arg));
            if let Op::WriteMem(access) = inst.op && (out.closed.is_some() || !state.fields.is_empty()) {
                let address = &inst.args[0];
                let dst = known(address).and_then(singleton).map(Origins::from)
                    .or_else(|| narrowed(operand(&values, address)?, || known(address)));
                let source = &inst.args[1];
                state.fields.store(dst, access, known(source).and_then(crate::value::stored_value),
                    operand(&values, source), width, out.closed.is_some());
            }
            if let Some(p) = inst.results.first() {
                let mut loss = CauseSet::default();
                let loc = if let Op::ReadMem(access) = inst.op {
                    if out.lend && !state.fields.is_empty() {
                        let address = operand(&values, &inst.args[0]);
                        let (value, origins) = state.fields.read(address, access, abi);
                        if value.is_some() || origins.is_some() {
                            let loc = value.and_then(singleton).map(Origins::from).or(origins);
                            define(&mut values, p.id, loc, loss, Some(value), &mut work);
                            continue;
                        }
                    }
                    ranges.spill_copies.get(&p.id).and_then(|source| values.get(source)?.current).or_else(|| {
                        let address = &inst.args[0];
                        let at = at_block(ranges, id, address).map(Origins::from)
                            .or_else(|| narrowed(operand(&values, address)?, || known(address)));
                        loaded(access, p.width, at, abi, &mut loss)
                    })
                } else {
                    // What a word load through a pointer leaves is the root,
                    // whichever way the ISA turned the word it read.
                    rotated_load(f, &values, inst).and_then(|load| values.get(&load)?.current)
                        .filter(|set| set.width() == p.width && set.iter().all(|loc| {
                            matches!(loc.base, RegionBase::LoadedFrom(_)) && loc.offset == 0 && loc.step == 0
                                && loc.arithmetic == AddressArithmetic::Native
                        }))
                        .or_else(|| result(inst, p.width, &values, &state, &known, &mut scratch, &mut loss))
                        .or_else(|| {
                            let ways = merged[block].then_some(&ways_in[block])?;
                            per_way_in(f, (block, ways), inst, p.width, (&values, &state), ranges, &mut scratch)
                        })
                };
                if loc.is_none() {
                    if inst.op != Op::Select {
                        for arg in &inst.args { loss.union(operand_loss(&values, arg)); }
                    }
                    if let Op::ReadReg(reg, _) = inst.op && let Some(&cause) = state.losses.get(&reg) { loss.union(cause); }
                    if let Some(&spill) = ranges.spill_copies.get(&p.id) { loss.union(operand_loss(&values, &Operand::Value(spill))); }
                }
                define(&mut values, p.id, loc, loss, None, &mut work);
            }
            state.apply(inst, &values);
        }
        if out.returning(id, &body.term) {
            entries[block].as_mut().expect("reachable return").returned_fields.copy_from(&state.fields);
        }
        let taken = match &body.term {
            Term::Call { .. } => {
                // Placed in the state the call is made in, before it is forgotten.
                let arrived: Vec<_> = returned(id).into_iter().flatten()
                    .filter_map(|(&reg, origins)| Some((reg, state.returned(origins)?))).collect();
                budget.spend(arrived.len())?;
                let call = analysis.calls.get(&(key, id));
                let callee = if out.closed.is_some() || out.lend {
                    call.and_then(|call| (out.callee)(id).filter(|e| e.out_write_safe(call.return_token_bit)))
                } else { None };
                if !state.fields.is_empty() {
                    budget.spend(callee.map_or(1, |e| e.memory_writes.len()))?;
                    state.fields.killed_by(callee, &state.regs, abi.stack_pointer);
                }
                if let Some(callee) = callee.filter(|e| !e.out_writes.is_empty()) {
                    budget.spend(callee.out_writes.len())?;
                    if out.lend && out.frame.out_loans.contains_key(&id) {
                        budget.spend(callee.memory_writes.len() * callee.out_writes.len())?;
                        let lent = out_writes::lend(out.frame, id, abi, &state, callee);
                        state.fields.extend(lent);
                    }
                    if out.closed.is_some() {
                        for field in &callee.out_writes {
                            if let Some(loc) = state.regs.get(&field.register).and_then(|set| set.single()) {
                                let origins = state.returned(&field.origins);
                                state.fields.forward(loc, field, origins, width);
                            }
                        }
                    }
                }
                let sp = if out.lend {
                    call.and_then(|call| call.return_stack_delta).and_then(|delta| {
                        state.regs.get(&abi.stack_pointer)?.map(|loc| Some(loc.shift(delta))).ok()
                    })
                } else { None };
                state.after_call(analysis, key, id, crate::extract::destination(&body.term));
                for (reg, _) in &arrived { state.losses.remove(reg); }
                state.regs.extend(arrived);
                if let Some(sp) = sp { state.regs.insert(abi.stack_pointer, sp); }
                None
            }
            Term::BranchIf { cond, .. } => at_block(ranges, id, cond)
                .and_then(Location::constant)
                .map(|bit| usize::from(bit == 0)),
            Term::Jump(_) | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => None,
        };
        for (which, edge) in body.term.edges().enumerate() {
            let dest = edge.block.0 as usize;
            if !ranges.reachable(edge.block) || ranges.ends(id) || taken.is_some_and(|taken| which != taken) {
                continue;
            }
            budget.spend(1 + state.regs.len() + state.overwritten.len() + state.fields.len() + edge.args.len())?;
            let params = edge.args.iter().map(|arg| (operand(&values, arg), operand_loss(&values, arg)));
            let changed = if let Some(next) = &mut entries[dest] {
                next.merge(&state, params, ranges.dominates(dest, block))
            } else {
                let mut next = Entry::new(State::default(), params.collect());
                next.state.copy_from(&state);
                entries[dest] = Some(next);
                true
            };
            if changed {
                work.push(dest);
            }
        }
    }
    Ok((values, entries))
}

#[derive(Clone, Copy)]
enum Callee<'a> {
    Resident(usize),
    /// A callee summarized in an earlier region, with the key whose entry
    /// precondition the call site proves, if any.
    Imported(Address, Option<Key>),
    Stateful(&'a Effects),
}

/// Entry-conditioned effect summaries. A call site may use one only when
/// its proved register interval is a subset of the variant's key.
pub type Variants = BTreeMap<Address, BTreeMap<Key, Effects>>;

/// The summaries a region imports: one per callee for any entry state, and
/// the [`Variants`] a call site may select instead.
#[derive(Clone, Copy)]
struct Imports<'a> {
    generic: &'a BTreeMap<Address, Effects>,
    variants: Option<&'a Variants>,
}

impl<'a> Imports<'a> {
    fn get(self, callee: Address, key: Option<Key>) -> Option<&'a Effects> {
        key.and_then(|key| self.variants?.get(&callee)?.get(&key)).or_else(|| self.generic.get(&callee))
    }

    /// The summary of an imported call; the call was built against these imports.
    fn of(self, callee: Address, key: Option<Key>) -> &'a Effects {
        self.get(callee, key).expect("an imported call has a summary")
    }

    /// The variant this call site proves, unless it leaves open an effect the
    /// generic summary closes: both describe the call, so it takes the one
    /// that says more. (A variant is analyzed alone, and its own callees
    /// may then select less than the generic body's do.)
    fn proved(self, callee: Address, ranges: &ValueAnalysis, block: BlockId) -> Option<Key> {
        let key = proved_variant(self.variants?, callee, ranges, block)?;
        let open = |e: &Effects| e.fixed_return.and_then(|fixed| fixed.bounded)
            .unwrap_or((e.unresolved_indirect, e.unknown_memory_read, e.unknown_memory_write));
        let (variant, generic) = (open(self.get(callee, Some(key))?), self.generic.get(&callee).map(open));
        let wider = generic.is_some_and(|generic| (variant.0 && !generic.0) || (variant.1 && !generic.1) || (variant.2 && !generic.2));
        (!wider).then_some(key)
    }
}

/// A variant whose entry condition the call site proves. The register value
/// at the call terminator is the value at the callee's entry.
pub fn proved_variant(variants: &Variants, callee: Address, ranges: &ValueAnalysis, block: BlockId) -> Option<Key> {
    Key::select(variants.get(&callee)?, ranges, block)
}

struct Call<'a> {
    block: BlockId,
    target: Address,
    callee: Callee<'a>,
    /// Registers that hold one exact location at the call.
    regs: FxHashMap<RegId, Location>,
    /// The caller's [`State::overwritten`] at the call.
    overwritten: BTreeSet<RegId>,
    /// Argument registers without an exact location whose value is one
    /// element address of a strided sequence.
    elements: FxHashMap<RegId, Element>,
    /// Argument registers that hold one of several places, each an exact
    /// location or a progression. Only memory effects are placed at these;
    /// the delegated witnesses follow a register with one location.
    alternatives: FxHashMap<RegId, Origins>,
    token: Option<bool>,
    returning_writes: Option<&'a BTreeSet<RegId>>,
    /// For a trampoline call with proved targets, each target and its summary:
    /// imported in place of `callee`'s memory effects and flags.
    through: Vec<(Address, Callee<'a>)>,
}

impl Call<'_> {
    fn preserves(&self, effects: &Effects, reg: RegId) -> bool {
        self.returning_writes.map_or_else(|| effects.preserves(reg), |writes| !writes.contains(&reg))
    }
}

impl Call<'_> {
    /// A callee region based on one of its entry registers, at this call site.
    fn place(&self, reg: RegId, effect: MemoryRegion) -> Option<MemoryRegion> {
        match self.regs.get(&reg) {
            Some(&loc) => effect.at(loc),
            None => effect.at_element(*self.elements.get(&reg)?),
        }
    }

    /// A callee's `effect` at this call site: `each` gets it once, or once
    /// for every place the register it moves with may hold, and `None` for a
    /// place that gives it no form.
    fn rebase(&self, effect: MemoryRegion, stack: RegId, mut each: impl FnMut(Option<MemoryRegion>)) {
        let reg = match effect.base {
            RegionBase::Stack => stack,
            // A Term::Call carries a destination and continuation, not SSA arguments.
            RegionBase::Parameter(_) => return each(None),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => {
                // The callee's activation, and so each of its loads, is part of the caller's.
                let Some(reg) = effect.base.register() else { return each(Some(effect)) };
                reg
            }
        };
        match self.alternatives.get(&reg) {
            Some(places) => places.iter().for_each(|loc| each(effect.at(loc))),
            None => each(self.place(reg, effect)),
        }
    }

    /// The callee's parameter access in the caller's own entry frame, if the
    /// argument is still relative to one of the caller's entry registers.
    fn parameter(&self, access: ParameterAccess) -> Option<ParameterAccess> {
        let region = self.place(access.region.base.register()?, access.region)?;
        region.base.register().map(|_| ParameterAccess { region, ..access })
    }
}

#[allow(clippy::too_many_arguments)]
fn local<'a, 'r>(
    (key, f): (Address, &Function),
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    indices: &BTreeMap<Address, usize>,
    imports: Option<Imports<'r>>,
    resident: &dyn Fn(Address) -> Option<&'r Effects>,
    sources: Option<&BTreeMap<Address, Provenance>>,
    budget: &mut Budget,
    transfers: &Transfers,
) -> Result<(Effects, Vec<Call<'a>>), String> {
    let dead = &transfers.dead;
    let ranges = analysis
        .ranges
        .get(&key)
        .ok_or("missing value analysis for effect summary")?;
    let frame = analysis
        .frames
        .get(&key)
        .ok_or("missing frame analysis for effect summary")?;
    let returned = |block: BlockId| -> Option<&'r BTreeMap<RegId, Vec<MemoryRegion>>> {
        let target = crate::extract::destination(&f.blocks[block.0 as usize].term)?;
        // A callee in this region speaks for its returns once its own walk
        // is done: what it publishes holds whatever its callers do.
        if indices.contains_key(&target) {
            return Some(&resident(target)?.return_origins);
        }
        let imports = imports?;
        Some(&imports.get(target, imports.proved(target, ranges, block))?.return_origins)
    };
    let closed = if analysis.unmodeled.contains(&key) { None }
        else if analysis.closed_writes.contains_key(&key) { Some(None) }
        else { analysis.fixed_writes.get(&key).map(|&(bit, _)| Some(bit)) };
    let callee = |block: BlockId| -> Option<&'r Effects> {
        if transfers.trampolines.contains_key(&(key, block)) { return None; }
        let target = crate::extract::destination(&f.blocks[block.0 as usize].term)?;
        let summary = if indices.contains_key(&target) {
            // Resident effects have not reached their transitive fixed point.
            resident(target).filter(|e| e.direct_callees.is_empty())?
        } else {
            imports?.generic.get(&target)?
        };
        // Do not mix the epistemic scope of a generic out-write and a
        // specialized footprint, or of a replacement and a lifted body.
        (!summary.guarded && !summary.declared && !summary.proved_receipt && !summary.linked).then_some(summary)
    };
    let lend = transfers.private_stack_values && !frame.out_loans.is_empty();
    let out = OutPaths { frame, closed, lend, callee: &callee };
    let (values, entries) = origins(key, f, analysis, ranges, abi, &returned, out, budget)?;
    let guarded_values = if lend { reload_dependents(f, &values, ranges) } else { BTreeSet::new() };
    let guarded_operand = |arg: &Operand| matches!(arg, Operand::Value(id) if guarded_values.contains(id));
    let stack: BTreeMap<_, _> = if abi.pointer_displacement == PointerDisplacement::Native {
        frame
            .slots
            .values()
            .flat_map(|slot| {
                slot.reads
                    .iter()
                    .chain(&slot.writes)
                    .map(|&site| (site, slot.offset))
            })
            .collect()
    } else {
        // Word-encoded frame offsets are logical ABI coordinates, not
        // necessarily native-width affine expressions in L1.
        BTreeMap::new()
    };
    let stride_sites = analysis
        .strided
        .range((key, Site::Inst(BlockId(0), 0))..=(key, Site::Term(BlockId(u32::MAX))));
    let bases: BTreeSet<_> = stride_sites
        .filter(|(_, a)| a.constant_base.is_none())
        .map(|(_, a)| a.base)
        .collect();
    let by_node: FxHashMap<_, Origins> = if bases.is_empty() {
        FxHashMap::default()
    } else {
        analysis
            .values
            .range((key, ValueId(0))..=(key, ValueId(u32::MAX)))
            .filter(|&(_, node)| bases.contains(node))
            .filter_map(|(&(_, id), &node)| Some((node, values.get(&id)?.current?)))
            .collect()
    };
    let mut effects = Effects {
        returning_writes: analysis.closed_writes.get(&key).cloned(),
        returning_preserved: analysis.returning_preserved.get(&key).cloned().unwrap_or_default(),
        fixed_return: analysis.fixed_writes.get(&key)
            .map(|&(bit, _)| FixedReturnCoverage { bit, bounded: None }),
        ..Effects::default()
    };
    effects.preserved_registers.clone_from(&frame.preserved_registers);
    // An unmodeled instruction below a call may come back with another stack
    // pointer: in the blocks past such a call, the offset frame recovery
    // recorded for a slot access places nothing.
    let mut adrift = vec![false; f.blocks.len()];
    let mut pending: Vec<_> = f.blocks.iter().enumerate()
        .filter(|&(n, _)| analysis.unmodeled_calls.contains(&(key, BlockId(n as u32)))).map(|(n, _)| n).collect();
    while let Some(n) = pending.pop() {
        for edge in f.blocks[n].term.edges() {
            let next = edge.block.0 as usize;
            if !std::mem::replace(&mut adrift[next], true) {
                pending.push(next);
            }
        }
    }
    let mut calls = Vec::new();
    // What the result registers hold at each modeled return: the join so far.
    let mut results: Option<Vec<Option<Origins>>> = None;
    // An indirect exit this frame does not recognize as a return. The proof
    // that closes the returning paths may recognize it under what the callees
    // keep; the join above did not see what it returns.
    let mut unjoined = false;
    let mut out_results: Option<Fields> = None;
    let mut out_unjoined = false;
    for (n, (body, entry)) in f.blocks.iter().zip(entries).enumerate() {
        let Some(Entry { mut state, returned_fields, .. }) = entry else {
            continue;
        };
        let block = BlockId(n as u32);
        if closed.is_some() && matches!(body.term, Term::Return(_) | Term::IndirectJump { .. }) {
            let fixed = frame.fixed_returns.get(&block);
            if matches!(body.term, Term::Return(_)) || frame.machine_returns.contains_key(&block)
                || fixed.is_some_and(|&bit| closed == Some(Some(bit)))
            {
                if let Some(prior) = &mut out_results {
                    prior.join(&returned_fields, false);
                } else {
                    out_results = Some(returned_fields);
                }
            } else {
                out_unjoined |= fixed.is_some() || !dead.contains(&(key, block));
            }
        }
        if lend && !effects.uses_out_write_values && body.insts.iter().any(|inst| {
            matches!(inst.op, Op::ReadMem(_)) && inst.results.first()
                .is_some_and(|r| values[&r.id].out_reload)
        }) {
            effects.guarded = true;
            effects.uses_out_write_values = true;
        }
        for (i, inst) in body.insts.iter().enumerate() {
            state.apply(inst, &values);
            effects.register_observer |= MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve;
            let site = Site::Inst(block, i);
            let (access, regions, unknown, causes) = match inst.op {
                Op::ReadReg(reg, _) => {
                    if !state.overwritten.contains(&reg) && !frame.save_reads.contains(&site) {
                        effects.register_inputs.insert(reg);
                    }
                    continue;
                }
                Op::WriteReg(reg, _) => {
                    if frame.restore_writes.contains(&site) {
                        effects.restored_outputs.insert(reg);
                    } else {
                        effects.register_outputs.insert(reg);
                    }
                    continue;
                }
                Op::ReadMem(_) if analysis.immutable_literals.contains_key(&(key, site)) => {
                    effects.immutable_reads.insert((key, site));
                    continue;
                }
                Op::ReadMem(access) => (
                    access,
                    &mut effects.memory_reads,
                    &mut effects.unknown_memory_read,
                    &mut effects.unknown_causes.read,
                ),
                Op::WriteMem(access) => (
                    access,
                    &mut effects.memory_writes,
                    &mut effects.unknown_memory_write,
                    &mut effects.unknown_causes.write,
                ),
                Op::ReadInput(..) => {
                    effects.read_input = true;
                    continue;
                }
                // A value the model leaves open: no input, memory or device is touched.
                Op::Havoc(_) => continue,
                Op::Trap(_) => {
                    effects.trap = true;
                    effects.trap_resumes |= i + 1 != body.insts.len() || !matches!(body.term, Term::TrapExit(_));
                    continue;
                }
                Op::Barrier(_) => {
                    effects.barrier = true;
                    continue;
                }
                Op::DeviceRead(..) => {
                    effects.device_read = true;
                    continue;
                }
                Op::DeviceWrite(..) => {
                    effects.device_write = true;
                    continue;
                }
                Op::Fp(fp) => {
                    // This includes synchronous FP exits, which notify the host
                    // without an explicit Trap instruction or TrapExit.
                    let rounding_can_trap = inst.args.last().and_then(|mode| ranges.operand(block, mode))
                        .and_then(AbsVal::unsigned).is_none_or(|(_, hi)| hi >= 4);
                    effects.trap |= rounding_can_trap
                        || (fp.policy.trap_subnormal && !matches!(fp.kind, FpKind::FromInt { .. }));
                    continue;
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect => continue,
            };
            let arg = &inst.args[0];
            let input = stack_operand(&values, arg).or_else(|| ranges.operand(block, arg))
                .ok_or("missing operand in effect value analysis")?;
            // One exact address first; then the indexed form of the access,
            // which may bound its index; then any progression the address is
            // confined to, which bounds nothing. An address at one of several
            // places is an access at each of them, indexed where it is.
            let described = operand(&values, arg).and_then(|set| narrowed(set, || Some(input)));
            let one = described.and_then(Origins::single);
            let addr = singleton(input)
                .or_else(|| one.filter(|loc| loc.step == 0))
                .or_else(|| {
                    let offset = *stack.get(&site).filter(|_| !adrift[n])?;
                    (input.width() == abi.pointer_width).then(|| {
                        Location::new(RegionBase::Stack, input.width()).shift(offset)
                    })
                });
            let strided = analysis.strided.get(&(key, site));
            let bases = strided.and_then(|a| match a.constant_base {
                Some(pc) => Some(Location::new(RegionBase::Global(pc), input.width()).into()),
                None => by_node.get(&a.base).copied(),
            });
            let indexed = |base: Location| {
                let a = strided?;
                MemoryRegion {
                    base: base.base,
                    offset: a.offset,
                    arithmetic: a.arithmetic,
                    address_width: input.width(),
                    width: access.width,
                    stride: Some(Stride {
                        step: a.stride,
                        index_bounds: a.count_bound,
                    }),
                }
                .based(base)
            };
            let mut places = [None; MAX_ORIGINS];
            let mut count = 1;
            places[0] = addr.map(|loc| loc.region(access.width, None))
                .or_else(|| indexed(bases?.single()?))
                .or_else(|| confined(input, access.width))
                .or_else(|| one.filter(|loc| !loc.residue()).map(|loc| loc.access(access.width)));
            if places[0].is_none() {
                let from = bases.filter(|set| set.len > 1);
                if let Some(set) = from.or(described).filter(|set| set.len > 1) {
                    count = 0;
                    for loc in set.iter() {
                        places[count] = if from.is_some() {
                            indexed(loc)
                        } else {
                            (!loc.residue()).then(|| loc.access(access.width))
                        };
                        count += 1;
                    }
                }
            }
            let mut arose = CauseSet::default();
            for &region in &places[..count] {
                if region.is_none() {
                    let loss = operand_loss(&values, arg);
                    if !loss.is_empty() {
                        causes.union(loss);
                        arose.union(loss);
                        *unknown = true;
                        continue;
                    }
                    arose.insert(UnknownCause::NonAffineAddress);
                }
                insert_region(regions, unknown, causes, region, usize::MAX, UnknownCause::NonAffineAddress);
            }
            let write = matches!(inst.op, Op::WriteMem(_));
            effects.cause_sites.note(write, site, arose);
            if guarded_operand(arg) {
                effects.guarded_sites.insert(site);
            }
            if places[..count].iter().all(Option::is_some) {
                let mut listed = Vec::new();
                for region in places[..count].iter().flatten() {
                    effects.relative_places.count(region.base, write);
                    let null = count > 1 && region.stride.is_none() && matches!(region.base, RegionBase::Global(at) if at < ADDRESS_SIZED);
                    if matches!(region.base, RegionBase::Global(_) | RegionBase::Loaded(_)) && !null {
                        listed.push(*region);
                    }
                }
                // One constant address is a direct observation of the site tables.
                let direct = count == 1 && listed.first().is_some_and(|r| matches!(r.base, RegionBase::Global(_)) && r.stride.is_none());
                if !listed.is_empty() && !direct {
                    effects.placed_accesses.push(PlacedAccess {
                        site, write, width: access.width, places: count as u8, regions: listed,
                    });
                }
            }
            let Some(sources) = sources else { continue };
            for &region in places[..count].iter().flatten() {
                if region.base.register().is_none() || region.address_width != abi.pointer_width {
                    continue;
                }
                let source = sources.get(&key).and_then(|p| p.get(&site)).and_then(|bundle| {
                    if let [inst] = bundle.as_ref() { Some(inst.address) } else { None }
                });
                // Bounded by the instructions already charged above: optional
                // evidence spends nothing more from the primary budget.
                effects.parameter_accesses.insert(ParameterAccess {
                    region,
                    leaf: LeafAccess {
                        function: key,
                        site: (block.0, u32::try_from(i).map_err(|_| "memory witness site exceeds u32")?),
                        source,
                        width: access.width,
                        write: matches!(inst.op, Op::WriteMem(_)),
                    },
                }, 0);
            }
        }
        let constant = |arg| {
            at_block(ranges, block, arg)
                .or_else(|| operand(&values, arg)?.single())
                .and_then(Location::constant)
        };
        let destination = |context, target| {
            Some(Address {
                context: ContextId(constant(context)? as u32),
                pc: constant(target)?,
            })
        };
        if matches!(body.term, Term::Return(_))
            || matches!(body.term, Term::IndirectJump { .. }) && frame.machine_returns.contains_key(&block)
        {
            // What a branch on the way to this return left of each result.
            let here = abi.results.iter().map(|&reg| narrowed(*state.regs.get(&reg)?, || ranges.register(block, reg)));
            results = Some(match results {
                Some(joined) => joined.into_iter().zip(here).map(|(joined, here)| joined?.join(here?, false).ok()).collect(),
                None => here.collect(),
            });
        }
        match &body.term {
            Term::Call {
                context, target, ..
            } => {
                let target = if imports.is_some() {
                    crate::extract::destination(&body.term)
                } else {
                    destination(context, target)
                };
                if let Some(target) = target {
                    effects.direct_callees.insert(target);
                }
                let mut missing = UnknownCause::UnknownCall;
                let summarized = |target: Address| if let Some(&callee) = indices.get(&target) {
                    Some(Callee::Resident(callee))
                } else {
                    imports.filter(|imports| imports.generic.contains_key(&target))
                        .map(|imports| Callee::Imported(target, imports.proved(target, ranges, block)))
                };
                // Every proved target of a trampoline call, or none.
                let through: Vec<_> = transfers.trampolines.get(&(key, block)).and_then(|targets| {
                    targets.iter().map(|&target| Some((target, summarized(target)?))).collect::<Option<Vec<_>>>()
                }).unwrap_or_default();
                for &(target, _) in &through {
                    effects.transitive_callees.insert(target);
                }
                let callee = target.and_then(|target| {
                    let callee = if let Some(callee) = summarized(target) {
                        callee
                    } else {
                        let record = analysis.calls.get(&(key, block))?.stateful.as_ref()?;
                        if record.callee != target { return None }
                        let Some(receipt) = record.effects() else {
                            missing = UnknownCause::StatefulReceipt;
                            return None;
                        };
                        Callee::Stateful(receipt)
                    };
                    Some((target, callee))
                });
                if let Some((target, callee)) = callee {
                    let inputs = &analysis.calls[&(key, block)].signature.inputs;
                    state.regs.retain(|reg, _| *reg == abi.stack_pointer || inputs.contains_key(reg));
                    let arguments = analysis.strided_arguments.get(&(key, block)).map_or(&[][..], Vec::as_slice);
                    budget.spend(arguments.len())?;
                    // What each register holds at the call, without a null a
                    // branch on the way ruled out.
                    let held = |reg: RegId| narrowed(*state.regs.get(&reg)?, || ranges.register(block, reg));
                    let mut elements: FxHashMap<RegId, Element> = arguments.iter().filter_map(|argument| {
                        if held(argument.register).and_then(Origins::single).is_some_and(|loc| loc.step == 0)
                            || !inputs.contains_key(&argument.register)
                        {
                            return None;
                        }
                        let base = match argument.constant_base {
                            Some(address) => Location::new(RegionBase::Global(address), abi.pointer_width),
                            None => operand(&values, &argument.base)?.single()?,
                        };
                        let element = MemoryRegion {
                            base: base.base,
                            offset: argument.offset,
                            arithmetic: argument.arithmetic,
                            address_width: abi.pointer_width,
                            width: Width::B8,
                            stride: Some(Stride { step: argument.stride, index_bounds: argument.count_bound }),
                        }.based(base)?;
                        Some((argument.register, Element {
                            base: element.base,
                            offset: element.offset,
                            arithmetic: element.arithmetic,
                            width: element.address_width,
                            stride: element.stride?,
                        }))
                    }).collect();
                    let mut regs = FxHashMap::default();
                    let mut alternatives = FxHashMap::default();
                    for &reg in state.regs.keys() {
                        let Some(places) = held(reg) else { continue };
                        match places.single() {
                            Some(loc) if loc.step == 0 => {
                                regs.insert(reg, loc);
                            }
                            // A register confined to a progression passes an element of
                            // an unbounded sequence, where no indexed form says more.
                            Some(loc) => {
                                if !loc.residue() {
                                    elements.entry(reg).or_insert_with(|| loc.element());
                                }
                            }
                            None => {
                                if !elements.contains_key(&reg) && places.iter().all(|loc| !loc.residue()) {
                                    alternatives.insert(reg, places);
                                }
                            }
                        }
                    }
                    calls.push(Call {
                        block, target, callee, regs, elements, alternatives,
                        overwritten: state.overwritten,
                        token: analysis.calls[&(key, block)].return_token_bit,
                        returning_writes: analysis.returning_writes_at(key, block, target),
                        through,
                    });
                } else {
                    effects.unknown_call = true;
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                    effects.unknown_causes.both(missing);
                    effects.cause_sites.both(Site::Term(block), missing);
                }
            }
            Term::IndirectJump { .. } => {
                let unresolved = !frame.machine_returns.contains_key(&block)
                    && !dead.contains(&(key, block))
                    && !(effects.fixed_return.is_some() && frame.fixed_returns.contains_key(&block));
                effects.unresolved_indirect |= unresolved;
                unjoined |= !frame.machine_returns.contains_key(&block) && !dead.contains(&(key, block));
                if unresolved {
                    // Resolving an address does not model its subsequent effects.
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                    effects.unknown_causes.both(UnknownCause::UnresolvedTransfer);
                    effects.cause_sites.both(Site::Term(block), UnknownCause::UnresolvedTransfer);
                }
            }
            Term::TrapExit(_) => effects.trap = true,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => {}
        }
    }
    // Closed returning paths: every way back to a caller is one of the returns joined above.
    if effects.returning_writes.is_some() && effects.fixed_return.is_none() && !unjoined
        && !analysis.unmodeled.contains(&key) && !effects.guarded
    {
        effects.return_origins = abi.results.iter().zip(results.unwrap_or_default())
            .filter_map(|(&reg, places)| {
                let places = places?;
                places.iter().all(|loc| loc.base != RegionBase::Stack && !loc.residue())
                    .then(|| (reg, places.iter().map(|loc| loc.access(Width::B8)).collect()))
            })
            .collect();
    }
    if !out_unjoined && effects.out_write_safe(closed.flatten()) {
        effects.out_writes = out_results.map_or_else(Vec::new, |fields| fields.exported());
    }
    effects.transitive_callees.extend(&effects.direct_callees);
    effects.exact_values = values
        .into_iter()
        .filter(|(_, def)| def.exact_constant.is_none())
        .filter_map(|(id, def)| Some((id, def.current?.constant()?)))
        .collect();
    Ok((effects, calls))
}

/// Low address bits a range-confined region may treat as one residue.
const MAX_RESIDUE_BITS: u32 = 16;

/// The region of an access whose address the value analysis confines to a
/// short unsigned range, with whatever low bits it knows: the members of that
/// range in their residue class, as elements from the first one. A proved
/// fact about the address, whatever computed it, so a signed or masked
/// selector into a table needs no index of its own. The range must be shorter
/// than its own start and than 1/256 of the address space, the size of an
/// object rather than a statement about high address bits.
fn confined(address: AbsVal, width: Width) -> Option<MemoryRegion> {
    let bits = address.width();
    let (lo, hi) = address.unsigned()?;
    let (zero, one) = address.known_bits()?;
    let known = (zero | one).trailing_ones().min(MAX_RESIDUE_BITS);
    if known >= u32::from(bits.bits()) {
        return None;
    }
    let step = 1u64 << known;
    let residue = one & (step - 1);
    // The first and last members of the class inside the range.
    let first = lo.checked_add(residue.wrapping_sub(lo) & (step - 1))?;
    let last = hi.checked_sub(hi.wrapping_sub(residue) & (step - 1))?;
    let span = last.checked_sub(first)?;
    if span >= first || span > mask(bits) >> 8 {
        return None;
    }
    // One member is one address.
    let stride = if span == 0 { None } else { Some(Stride { step: i64::try_from(step).ok()?, index_bounds: Some((0, span >> known)) }) };
    Some(MemoryRegion {
        base: RegionBase::Global(first),
        offset: 0,
        arithmetic: AddressArithmetic::Native,
        address_width: bits,
        width,
        stride,
    })
}

/// Regions merged into one hull: a global's address, or the same other
/// base, at one address width.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Group {
    /// `None` for a global, whose address is its anchor.
    base: Option<RegionBase>,
    width: Width,
}

/// Where a region's elements may start, `[first, last]` from its group's
/// anchor (a global's address, any other base's displacement), and their
/// width in bytes: only for a natively summed region with at most a bounded
/// index whose bytes span at most [`MAX_BOUNDED_SPAN`]. A global's bytes
/// never pass the top of its address space; others' anchors stay within
/// 2^65 of zero, so any two spans compare without overflow.
#[derive(Clone, Copy, Debug)]
struct Span {
    group: Group,
    first: i128,
    last: i128,
    bytes: i128,
    /// Every start from `first` to `last` is an element's.
    contiguous: bool,
}

impl Span {
    /// Every element of `other` is one of these, or lies inside one.
    fn holds(self, other: Self) -> bool {
        self.contiguous && self.bytes >= other.bytes && self.first <= other.first && other.last <= self.last
    }
}

fn extent(region: &MemoryRegion) -> Option<Span> {
    if region.arithmetic != AddressArithmetic::Native {
        return None;
    }
    let bytes = i128::from(region.width.bits().div_ceil(8));
    let (group, anchor) = match region.base {
        RegionBase::Global(address) => (Group { base: None, width: region.address_width }, i128::from(address) + i128::from(region.offset)),
        base @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_)) =>
            (Group { base: Some(base), width: region.address_width }, i128::from(region.offset)),
    };
    let (first, last, contiguous) = match region.stride {
        None => (anchor, anchor, true),
        Some(Stride { step, index_bounds: Some((low, high)) }) => {
            let at = |index: u64| i128::from(step).checked_mul(i128::from(index))?.checked_add(anchor);
            let (a, b) = (at(low)?, at(high)?);
            (a.min(b), a.max(b), low == high || step.unsigned_abs() == 1)
        }
        Some(Stride { index_bounds: None, .. }) => return None,
    };
    let reach = 1i128 << 65;
    if first < -reach || last > reach || last + bytes - first - 1 > i128::from(MAX_BOUNDED_SPAN) {
        return None;
    }
    let top = 1i128 << region.address_width.bits();
    (group.base.is_some() || (first >= 0 && last + bytes <= top)).then_some(Span { group, first, last, bytes, contiguous })
}

/// Elements of `bytes` bytes starting at every byte from `first` to `last`
/// of `group`: a region holding each element of every span merged into it,
/// at its own start and width, also where its address wraps. `None` past
/// [`MAX_BOUNDED_SPAN`].
fn hull(group: Group, first: i128, last: i128, bytes: i128) -> Option<MemoryRegion> {
    let count = u64::try_from(last - first).ok().filter(|&count| count <= MAX_BOUNDED_SPAN)?;
    let width = Width::new(u16::try_from(bytes * 8).ok()?)?;
    let (base, offset) = match group.base {
        None => (RegionBase::Global(u64::try_from(first).ok()?), 0),
        Some(base) => (base, i64::try_from(first).ok()?),
    };
    Some(MemoryRegion {
        base, offset, arithmetic: AddressArithmetic::Native, address_width: group.width, width,
        stride: (count != 0).then_some(Stride { step: 1, index_bounds: Some((0, count)) }),
    })
}

/// Place `region` in a set at its size limit without growing it: `false`
/// when it is there or a region holds each of its elements, `true` when the
/// nearest region of its group (the smallest hull, then the first in order)
/// became a hull of both; `None` when neither is possible.
fn absorb(regions: &mut BTreeSet<MemoryRegion>, region: MemoryRegion) -> Option<bool> {
    let span = extent(&region)?;
    let mut best: Option<(i128, MemoryRegion, i128, i128, i128)> = None;
    for &other in regions.iter() {
        let Some(held) = extent(&other).filter(|held| held.group == span.group) else { continue };
        if other == region || held.holds(span) {
            return Some(false);
        }
        let (first, last, bytes) = (span.first.min(held.first), span.last.max(held.last), span.bytes.max(held.bytes));
        if last + bytes - first - 1 <= i128::from(MAX_BOUNDED_SPAN) && best.is_none_or(|(size, ..)| last + bytes - first < size) {
            best = Some((last + bytes - first, other, first, last, bytes));
        }
    }
    let (_, other, first, last, bytes) = best?;
    let merged = hull(span.group, first, last, bytes)?;
    regions.remove(&other);
    regions.insert(merged);
    Some(true)
}

/// At most `limit` regions holding each element of `regions`: groups'
/// nearby regions merged into hulls ([`hull`]), the smallest gaps first,
/// within [`MAX_BOUNDED_SPAN`]. A region with no bounded extent is kept as
/// it is. `None` when no merging fits the limit.
fn coalesce(regions: &BTreeSet<MemoryRegion>, limit: usize) -> Option<BTreeSet<MemoryRegion>> {
    let mut kept = BTreeSet::new();
    let mut groups: BTreeMap<Group, Vec<(i128, i128, i128, MemoryRegion)>> = BTreeMap::new();
    for &region in regions {
        match extent(&region) {
            Some(span) => groups.entry(span.group).or_default().push((span.first, span.last, span.bytes, region)),
            None => { kept.insert(region); }
        }
    }
    for members in groups.values_mut() {
        members.sort_unstable();
    }
    // A cluster: its first and last element start, widest element, and its region if it has one member.
    type Cluster = (i128, i128, i128, Option<MemoryRegion>);
    // Merging every gap up to `gap` (and within the span cap), group by group.
    let merge = |gap: i128| -> Vec<(Group, Cluster)> {
        let mut clusters = Vec::new();
        for (&group, members) in &groups {
            let mut current: Option<Cluster> = None;
            for &(first, last, bytes, region) in members {
                current = match current {
                    Some((start, end, wide, _)) if first - (end + wide) <= gap
                        && end.max(last) + wide.max(bytes) - start - 1 <= i128::from(MAX_BOUNDED_SPAN) =>
                    {
                        Some((start, end.max(last), wide.max(bytes), None))
                    }
                    previous => {
                        clusters.extend(previous.map(|cluster| (group, cluster)));
                        Some((first, last, bytes, Some(region)))
                    }
                };
            }
            clusters.extend(current.map(|cluster| (group, cluster)));
        }
        clusters
    };
    let mut gaps: Vec<i128> = groups.values()
        .flat_map(|members| members.windows(2).map(|pair| pair[1].0 - (pair[0].1 + pair[0].2))).collect();
    gaps.sort_unstable();
    gaps.dedup();
    let fits = |gap: i128| kept.len() + merge(gap).len() <= limit;
    let at = gaps.partition_point(|&gap| !fits(gap));
    let clusters = merge(*gaps.get(at)?);
    if kept.len() + clusters.len() > limit {
        return None;
    }
    for (group, (first, last, bytes, single)) in clusters {
        kept.insert(match single {
            Some(region) => region,
            None => hull(group, first, last, bytes)?,
        });
    }
    Some(kept)
}

fn insert_region(
    regions: &mut BTreeSet<MemoryRegion>,
    unknown: &mut bool,
    causes: &mut CauseSet,
    region: Option<MemoryRegion>,
    limit: usize,
    unplaced: UnknownCause,
) -> bool {
    insert_bounded(regions, unknown, causes, region, (limit, false), unplaced)
}

/// [`insert_region`]; with `absorb`, a region past the limit first merges
/// into a nearby one of its group ([`absorb`]) before it makes the effect unknown.
fn insert_bounded(
    regions: &mut BTreeSet<MemoryRegion>,
    unknown: &mut bool,
    causes: &mut CauseSet,
    region: Option<MemoryRegion>,
    (limit, merge): (usize, bool),
    unplaced: UnknownCause,
) -> bool {
    if let Some(region) = region {
        if regions.len() < limit {
            return regions.insert(region);
        }
        if regions.contains(&region) {
            return false;
        }
        if merge && let Some(changed) = absorb(regions, region) {
            return changed;
        }
        causes.insert(UnknownCause::RegionLimit);
    } else {
        causes.insert(unplaced);
    }
    !std::mem::replace(unknown, true)
}

fn add_flag(current: &mut bool, incoming: bool) -> bool {
    incoming && !std::mem::replace(current, true)
}

#[derive(Clone, Copy)]
struct TransferPolicy {
    keep_origins: bool,
    legacy_register_inputs: bool,
}

/// SP and the ABI callee-saved registers: what frame recovery keeps across every call.
#[derive(Clone, Copy)]
struct Kept<'a> {
    stack: RegId,
    callee_saved: &'a [RegId],
}

impl Kept<'_> {
    fn contains(self, reg: RegId) -> bool {
        reg == self.stack || self.callee_saved.contains(&reg)
    }
}

/// Import `from`, the summary of the callee at `call`, into `into`. With
/// `merge` (a callee outside this function's component, whose summary is
/// final), a region past the caller's limit merges into a nearby one.
#[allow(clippy::too_many_arguments)]
fn transfer(
    into: &mut Effects,
    from: &Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    merge: bool,
    policy: TransferPolicy,
    budget: &mut Budget,
) -> Result<bool, String> {
    let stack = kept.stack;
    let TransferPolicy { keep_origins, legacy_register_inputs } = policy;
    budget.spend(
        1 + (if legacy_register_inputs { from.register_inputs.len() } else { 0 })
            + from.register_outputs.len()
            + from.memory_reads.len()
            + from.memory_writes.len()
            + from.stateful_callees.len()
            + if keep_origins {
                from.transitive_callees.len() + from.immutable_reads.len()
            } else {
                0
            },
    )?;
    let before = (
        into.register_inputs.len(),
        into.register_outputs.len(),
        into.nested_clobbers.len(),
        into.transitive_callees.len(),
        into.immutable_reads.len(),
        into.stateful_callees.len(),
    );
    if legacy_register_inputs {
        into.register_inputs.extend(
            from.register_inputs.iter().filter(|&r| !call.overwritten.contains(r)),
        );
    }
    into.register_outputs.extend(&from.register_outputs);
    for &reg in from.register_outputs.iter().filter(|&&r| !call.preserves(from, r)) {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    into.stateful_callees.extend(&from.stateful_callees);
    if keep_origins {
        into.transitive_callees.extend(&from.transitive_callees);
        into.immutable_reads.extend(&from.immutable_reads);
    }
    let mut changed = before
        != (
            into.register_inputs.len(),
            into.register_outputs.len(),
            into.nested_clobbers.len(),
            into.transitive_callees.len(),
            into.immutable_reads.len(),
            into.stateful_callees.len(),
        );
    let (indirect, unknown_read, unknown_write) = from.coverage_for(call.token);
    changed |= add_flag(&mut into.unresolved_indirect, indirect);
    changed |= add_flag(&mut into.device_read, from.device_read);
    changed |= add_flag(&mut into.device_write, from.device_write);
    changed |= add_flag(&mut into.trap, from.trap);
    changed |= add_flag(&mut into.barrier, from.barrier);
    changed |= add_flag(&mut into.trap_resumes, from.trap_resumes);
    changed |= add_flag(&mut into.read_input, from.read_input);
    changed |= add_flag(&mut into.register_observer, from.register_observer);
    changed |= add_flag(&mut into.unknown_call, from.unknown_call);
    changed |= add_flag(&mut into.unknown_memory_read, unknown_read);
    changed |= add_flag(&mut into.unknown_memory_write, unknown_write);
    // What arises at this call, noted at its terminator as well.
    let mut arose = UnknownCauses::default();
    if !from.mode_matches(call.token) {
        arose.both(UnknownCause::LinkMode);
    } else if matches!(call.callee, Callee::Stateful(_)) {
        if unknown_read { arose.read.insert(UnknownCause::StatefulReceipt); }
        if unknown_write { arose.write.insert(UnknownCause::StatefulReceipt); }
    }
    changed |= add_flag(&mut into.guarded, from.guarded);
    changed |= add_flag(&mut into.range_specialized, from.range_specialized);
    changed |= add_flag(&mut into.declared, from.declared);
    changed |= add_flag(&mut into.proved_receipt, from.proved_receipt);
    changed |= add_flag(&mut into.linked, from.linked);
    for &read in &from.memory_reads {
        call.rebase(read, stack, |region| {
            changed |= insert_bounded(&mut into.memory_reads, &mut into.unknown_memory_read, &mut arose.read,
                region, (limits.0, merge), UnknownCause::CalleeRebase);
        });
    }
    for &write in &from.memory_writes {
        call.rebase(write, stack, |region| {
            changed |= insert_bounded(&mut into.memory_writes, &mut into.unknown_memory_write, &mut arose.write,
                region, (limits.1, merge), UnknownCause::CalleeRebase);
        });
    }
    into.note_at_call(call.block, arose);
    Ok(changed)
}

/// A trampoline call with proved targets: the trampoline's register writes,
/// then each target's summary entered with the call's registers, but for those
/// the trampoline writes (a region based on one gets no place).
fn transfer_through(
    effects: &mut [Effects],
    (caller, call): (usize, &Call<'_>),
    imports: Option<Imports<'_>>,
    (kept, limits, component): (Kept<'_>, (usize, usize), &[usize]),
    policy: TransferPolicy,
    budget: &mut Budget,
) -> Result<bool, String> {
    let summary = |effects: &[Effects], callee: &Callee<'_>| -> Result<Effects, String> {
        Ok(match *callee {
            Callee::Resident(i) => effects[i].clone(),
            Callee::Imported(addr, key) => imports.and_then(|m| m.get(addr, key)).ok_or("missing callee effects")?.clone(),
            Callee::Stateful(from) => from.clone(),
        })
    };
    let trampoline = summary(effects, &call.callee)?;
    budget.spend(1 + trampoline.register_outputs.len())?;
    let written = &trampoline.register_outputs;
    let into = &mut effects[caller];
    let before = (into.register_outputs.len(), into.nested_clobbers.len());
    into.register_outputs.extend(written);
    for &reg in written.iter().filter(|&&r| !call.preserves(&trampoline, r)) {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    let mut changed = before != (into.register_outputs.len(), into.nested_clobbers.len());
    let entered = Call {
        regs: call.regs.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &loc)| (reg, loc)).collect(),
        elements: call.elements.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &element)| (reg, element)).collect(),
        alternatives: call.alternatives.iter().filter(|(reg, _)| !written.contains(reg)).map(|(&reg, &places)| (reg, places)).collect(),
        overwritten: call.overwritten.clone(),
        through: Vec::new(),
        ..*call
    };
    for (_, callee) in &call.through {
        let from = summary(effects, callee)?;
        let merge = match *callee {
            Callee::Resident(i) => component[caller] != component[i],
            Callee::Imported(..) | Callee::Stateful(_) => true,
        };
        changed |= transfer(&mut effects[caller], &from, &entered, kept, limits, merge, policy, budget)?;
    }
    Ok(changed)
}

fn transfer_self(
    into: &mut Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    scratch: &mut Vec<Option<MemoryRegion>>,
    budget: &mut Budget,
) -> Result<bool, String> {
    // All non-memory information from a self-edge is already included. Stage only
    // the rebased regions so a single edge observes the previous iteration's set.
    // The nested activation writes what this one may write and, by induction on
    // the recursion depth, restores what this one proves it restores.
    budget.spend(into.register_outputs.len())?;
    let unrestored: Vec<_> = into.register_outputs.iter().copied().filter(|&r| !call.preserves(into, r)).collect();
    let before = into.nested_clobbers.len();
    for reg in unrestored {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    let mut changed = into.nested_clobbers.len() != before;
    let mut arose = UnknownCauses::default();
    if !into.mode_matches(call.token) {
        changed |= add_flag(&mut into.unresolved_indirect, true);
        changed |= add_flag(&mut into.unknown_memory_read, true);
        changed |= add_flag(&mut into.unknown_memory_write, true);
        arose.both(UnknownCause::LinkMode);
    }
    for (regions, unknown, causes, limit) in [
        (
            &mut into.memory_reads,
            &mut into.unknown_memory_read,
            &mut arose.read,
            limits.0,
        ),
        (
            &mut into.memory_writes,
            &mut into.unknown_memory_write,
            &mut arose.write,
            limits.1,
        ),
    ] {
        budget.spend(1 + regions.len())?;
        for &region in regions.iter() {
            call.rebase(region, kept.stack, |placed| scratch.push(placed));
        }
        for region in scratch.drain(..) {
            changed |= insert_region(regions, unknown, causes, region, limit, UnknownCause::CalleeRebase);
        }
    }
    into.note_at_call(call.block, arose);
    Ok(changed)
}

/// Summarize the exact verified functions and ABI used for `analysis`. Unmodeled
/// addresses, missing callees, and widened regions are explicitly unknown.
/// An admitted bound footprint contributes conditional byte envelopes and
/// register may-effects; a rejected call stays unknown.
/// Register values across calls follow the ABI's callee-saved and stack-return conventions.
pub fn summarize(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
) -> Result<BTreeMap<Address, Effects>, String> {
    summarize_with_memory(functions, analysis, abi, MemoryContract::Normal)
}

/// As [`summarize`], with an explicit fault-register observation contract.
pub fn summarize_with_memory(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    memory: MemoryContract,
) -> Result<BTreeMap<Address, Effects>, String> {
    summarize_impl(functions, analysis, abi, None, &Transfers::default(), None, memory)
        .map(|run| run.effects)
}

pub fn summarize_region(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &BTreeMap<Address, Effects>,
    transfers: &Transfers,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    summarize_region_with_variants(functions, analysis, abi, imports, None, transfers, sources, limits)
}

/// As [`summarize_region`]. A direct call whose site proves the precondition
/// of a summary in `variants` uses that summary in place of
/// the callee's generic one: its footprint, flags, register effects and
/// parameter-access witnesses are those of the callee's reachable part.
#[allow(clippy::too_many_arguments)]
pub fn summarize_region_with_variants(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &BTreeMap<Address, Effects>,
    variants: Option<&Variants>,
    transfers: &Transfers,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    region(functions, analysis, abi, Imports { generic: imports, variants }, transfers, sources, limits, true)
}

/// The summary of the one function in `functions` as later regions import it:
/// a callee sliced to what one entry interval reaches, analyzed alone
/// under that interval, every call in it to an import. Its delegated walk
/// forwards the callees' parameter accesses into its own entry frame and
/// grounds nothing: a variant is exported, never recorded as a row.
pub fn summarize_variant(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &BTreeMap<Address, Effects>,
    variants: Option<&Variants>,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<Effects, String> {
    let imports = Imports { generic: imports, variants };
    let mut summarized = region(functions, analysis, abi, imports, &Transfers::default(), sources, limits, false)?.effects;
    match (summarized.pop_first(), summarized.is_empty()) {
        (Some((_, effects)), true) => Ok(effects.for_import()),
        (Some(_) | None, _) => Err("a variant summarizes exactly one function".into()),
    }
}

#[allow(clippy::too_many_arguments)]
fn region(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: Imports<'_>,
    transfers: &Transfers,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
    grounded: bool,
) -> Result<RegionEffects, String> {
    let Run { mut effects, calls, components, component } =
        summarize_impl(functions, analysis, abi, Some(imports), transfers, Some(sources), MemoryContract::Normal)?;
    let imported = |predicate: fn(&Effects) -> bool| calls.iter().flatten()
        .any(|call| matches!(call.callee, Callee::Imported(addr, key) if predicate(imports.of(addr, key))));
    let has_leaf = effects.values().any(|e| !e.parameter_accesses.is_empty())
        || imported(|e| !e.parameter_accesses.is_empty());
    // A truncated import must be walked even when empty, so callers inherit its
    // marker; with no witness anywhere there is nothing to ground.
    let walk_calls = has_leaf || imported(|e| e.parameter_accesses_truncated);
    let addresses: Vec<_> = functions.keys().copied().collect();
    // Grounding and walks spend only this pool: delegated evidence is optional.
    let mut pool = Budget(limits.region_work);
    let (globals, ground) = if grounded {
        globals::aggregate_with_call_cells(
            analysis, functions, &effects,
            (has_leaf && calls.iter().any(|c| !c.is_empty())).then_some(&mut pool),
        )
    } else {
        (Globals::default(), Some(CellGround::default()))
    };
    let mut delegation_truncated = BTreeMap::new();
    let ground = ground.unwrap_or_else(|| {
        // Without grounding no delegated witness can name its pointer cell.
        delegation_truncated.extend(addresses.iter().zip(&calls)
            .filter(|(_, c)| !c.is_empty()).map(|(&a, _)| (a, Truncation::Budget)));
        CellGround::default()
    });
    let mut delegated = BTreeMap::new();
    if walk_calls {
        let eligible: Vec<_> = addresses.iter().map(|a| {
            let e = &effects[a];
            !e.unknown_call && if let Some(fixed) = e.fixed_return {
                !e.coverage_for(Some(fixed.bit)).0
            } else {
                !transfers.incomplete.contains(a) && !e.unresolved_indirect
            }
        }).collect();
        let mut seen = vec![false; effects.len()];
        for members in components {
            for root in members {
                let owner = addresses[root];
                // The root's own sites (distance 0) never depend on the walk or its budget.
                let local = &mut effects.get_mut(&owner).expect("resident effects").parameter_accesses;
                let mut relative = if eligible[root] { std::mem::take(local) } else { BTreeMap::new() };
                let mut concrete = BTreeSet::new();
                let mut truncated = None;
                if !calls[root].is_empty() {
                    let mut budget = Budget(limits.root_work.min(pool.0));
                    let granted = budget.0;
                    let mut walk = Delegation {
                        analysis, imports, calls: &calls, addresses: &addresses, effects: &effects,
                        component: &component, eligible: &eligible, root, ground: &ground,
                        width: abi.pointer_width, budget: &mut budget,
                        relative: &mut relative, concrete: &mut concrete,
                        frame: BTreeMap::new(), expanded: HashMap::new(), path: Vec::new(), tainted: false,
                    };
                    truncated = if walk.walk(&mut seen).is_err() {
                        Some(Truncation::Budget)
                    } else {
                        walk.tainted.then_some(Truncation::Inherited)
                    };
                    pool.0 -= granted - budget.0;
                    if let Some(cause) = truncated {
                        // Grounding failure (Budget) dominates an inherited cut.
                        delegation_truncated.entry(owner).or_insert(cause);
                    }
                }
                let summary = effects.get_mut(&owner).expect("resident effects");
                summary.parameter_accesses = relative;
                summary.parameter_accesses_truncated = truncated.is_some() && eligible[root];
                if !concrete.is_empty() {
                    delegated.insert(owner, concrete);
                }
            }
        }
    }
    let mut range_uses = Vec::new();
    let arguments = addresses.iter().zip(&calls).flat_map(|(&caller, sites)| {
        sites.iter().map(move |call| (caller, call))
    }).filter_map(|(caller, call)| {
        if grounded && let Callee::Imported(callee, Some(key)) = call.callee
            && call.through.is_empty() && key.is_range() && range_uses.len() < MAX_RANGE_USES
        {
            let (_, before_read, before_write) = imports.of(callee, None).coverage_for(call.token);
            let (_, after_read, after_write) = imports.of(callee, Some(key)).coverage_for(call.token);
            range_uses.push(RangeUse { caller, callee, block: call.block, key,
                bounded_read: before_read && !after_read, bounded_write: before_write && !after_write });
        }
        // Places that may rest on an out-write reload are no unguarded caller evidence.
        if effects[&caller].uses_out_write_values {
            return None;
        }
        let exact = call.regs.iter().map(|(&reg, loc)| (reg, Place {
            base: loc.base, offset: loc.offset, arithmetic: loc.arithmetic, width: loc.width, stride: None,
        }));
        let elements = call.elements.iter().map(|(&reg, element)| (reg, Place {
            base: element.base, offset: element.offset, arithmetic: element.arithmetic, width: element.width,
            stride: Some(element.stride),
        }));
        let mut places: Vec<_> = exact.chain(elements).collect();
        places.sort_unstable_by_key(|&(reg, _)| reg);
        Some(((caller, call.block), places))
    }).collect();
    Ok(RegionEffects { effects, globals, delegated, delegation_truncated, arguments, range_uses })
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Node {
    Resident(usize),
    Imported(Address, Option<Key>),
}

/// Composed forwarding from a walked function's entry registers to the entry
/// frame of the first callee: sorted by register, each with its location
/// relative to one of the first callee's entry registers.
type Forwarding = Box<[(RegId, Location)]>;

/// `None` is the identity, at the first callee itself.
type Projection = Option<Forwarding>;

/// `small ⊆ large` for sorted, duplicate-free slices.
fn subset(small: &[usize], large: &[usize]) -> bool {
    let mut large = large.iter();
    small.iter().all(|x| large.any(|y| y == x))
}

/// One expansion of a state: its depth and the sorted SCC members it blocked.
type Expansion = (usize, Box<[usize]>);

/// Nonrepeating direct call paths of at most [`DELEGATED_HOPS`] hops from one root.
/// Each distinct first callee is expanded once into its own entry frame; every root
/// call site to it then grounds and forwards that frame. Below a first callee, a
/// state (function, projection) is expanded again unless an earlier expansion
/// covers it: no deeper, and blocking a subset of the SCC members on the current
/// path. That expansion already walked every nonrepeating continuation of this
/// one at no greater distance, so the witnesses are exactly those of the paths.
struct Delegation<'a, 'call> {
    analysis: &'a Analysis,
    imports: Imports<'a>,
    calls: &'a [Vec<Call<'call>>],
    addresses: &'a [Address],
    effects: &'a BTreeMap<Address, Effects>,
    component: &'a [usize],
    eligible: &'a [bool],
    root: usize,
    ground: &'a CellGround,
    width: Width,
    budget: &'a mut Budget,
    relative: &'a mut BTreeMap<ParameterAccess, u8>,
    concrete: &'a mut BTreeSet<GroundedAccess>,
    /// Accesses in the current first callee's entry frame, at their shortest distance from the root.
    frame: BTreeMap<ParameterAccess, u8>,
    /// Expansions of each state below the current first callee; none is
    /// dominated by another.
    expanded: HashMap<(Node, Projection), Vec<Expansion>>,
    /// The root and the members of its SCC on the current call path.
    path: Vec<usize>,
    /// An observed callee export was itself truncated.
    tainted: bool,
}

impl Delegation<'_, '_> {
    fn walk(&mut self, seen: &mut [bool]) -> Result<(), String> {
        seen[self.root] = true;
        self.path.push(self.root);
        let result = self.walk_calls(seen);
        self.path.pop();
        seen[self.root] = false;
        result
    }

    fn walk_calls(&mut self, seen: &mut [bool]) -> Result<(), String> {
        let calls = self.calls;
        let mut frames = HashMap::<Node, BTreeMap<ParameterAccess, u8>>::new();
        for first in &calls[self.root] {
            self.budget.spend(1)?;
            let Some(node) = self.node(first, seen) else { continue };
            let frame = match frames.entry(node) {
                hash_map::Entry::Occupied(frame) => frame.into_mut(),
                hash_map::Entry::Vacant(slot) => {
                    self.frame.clear();
                    self.expanded.clear();
                    self.enter(node, None, 1, seen)?;
                    slot.insert(std::mem::take(&mut self.frame))
                }
            };
            for (&access, &distance) in frame.iter() {
                self.budget.spend(1)?;
                self.forward(first, access, distance);
            }
        }
        Ok(())
    }

    fn node(&self, call: &Call<'_>, seen: &[bool]) -> Option<Node> {
        match call.callee {
            Callee::Resident(callee) if self.eligible[callee] && !seen[callee]
                && self.effects[&self.addresses[callee]].mode_matches(call.token) => Some(Node::Resident(callee)),
            Callee::Imported(addr, key) if self.imports.of(addr, key).mode_matches(call.token) => Some(Node::Imported(addr, key)),
            Callee::Resident(_) | Callee::Imported(..) | Callee::Stateful(_) => None,
        }
    }

    /// Expand `node`, reached `depth` hops from the root, unless an earlier
    /// expansion of the same state below this first callee covers this one.
    fn enter(&mut self, node: Node, projection: Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        self.budget.spend(1)?;
        let member = match node {
            Node::Resident(callee) if self.component[callee] == self.component[self.root] => Some(callee),
            Node::Resident(_) | Node::Imported(..) => None,
        };
        // Only members of the root's SCC can be blocked below; other callees just
        // contribute their export, which no path state changes.
        let blocked: Box<[usize]> = match member {
            Some(callee) => {
                let mut path = self.path.clone();
                path.push(callee);
                path.sort_unstable();
                path.into()
            }
            None => Box::default(),
        };
        let prior = self.expanded.entry((node, projection.clone())).or_default();
        self.budget.spend(prior.len())?;
        if prior.iter().any(|(at, set)| *at <= depth && subset(set, &blocked)) {
            return Ok(());
        }
        prior.retain(|(at, set)| !(depth <= *at && subset(&blocked, set)));
        prior.push((depth, blocked));
        let (effects, imports) = (self.effects, self.imports);
        match node {
            Node::Resident(callee) if member.is_some() => {
                seen[callee] = true;
                self.path.push(callee);
                let result = self.expand(callee, &projection, depth, seen);
                self.path.pop();
                seen[callee] = false;
                result
            }
            Node::Resident(callee) => {
                let callee = &effects[&self.addresses[callee]];
                self.tainted |= callee.parameter_accesses_truncated;
                self.observe(callee, &projection, depth, false)
            }
            Node::Imported(addr, key) => {
                let callee = imports.of(addr, key);
                self.tainted |= callee.parameter_accesses_truncated;
                self.observe(callee, &projection, depth, false)
            }
        }
    }

    fn expand(&mut self, at: usize, projection: &Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        let (effects, calls) = (self.effects, self.calls);
        // A peer in this SCC might already have its own expanded export. Use
        // only its actual local sites here; the current walk owns the path.
        self.observe(&effects[&self.addresses[at]], projection, depth, true)?;
        if depth >= DELEGATED_HOPS {
            return Ok(());
        }
        for call in &calls[at] {
            self.budget.spend(1)?;
            let Some(node) = self.node(call, seen) else { continue };
            // No register reaches the first callee: nothing below can project.
            let Some(next) = self.compose(projection, call)? else { continue };
            self.enter(node, Some(next), depth + 1, seen)?;
        }
        Ok(())
    }

    /// Forwarding from `call`'s callee to the first callee, as [`Call::parameter`]
    /// followed by `projection`; `None` if no register survives.
    fn compose(&mut self, projection: &Projection, call: &Call<'_>) -> Result<Option<Forwarding>, String> {
        self.budget.spend(1 + call.regs.len())?;
        let mut next: Vec<_> = call.regs.iter().filter_map(|(&reg, &loc)| {
            let RegionBase::Register(from) = loc.base else { return None };
            if loc.width != self.width {
                return None;
            }
            let Some(projection) = projection else { return Some((reg, loc)) };
            let &(_, outer) = projection.iter().find(|&&(r, _)| r == from)?;
            Some((reg, loc.at(outer)?))
        }).collect();
        next.sort_unstable_by_key(|&(reg, _)| reg);
        Ok((!next.is_empty()).then(|| next.into_boxed_slice()))
    }

    fn observe(&mut self, effects: &Effects, projection: &Projection, depth: usize, local_only: bool) -> Result<(), String> {
        for (&access, &distance) in &effects.parameter_accesses {
            self.budget.spend(1)?;
            let total = usize::from(distance) + depth;
            if total > DELEGATED_HOPS || (local_only && distance != 0) {
                continue;
            }
            let mut access = access;
            if let Some(projection) = projection {
                let Some(reg) = access.region.base.register() else { continue };
                let Some(&(_, outer)) = projection.iter().find(|&&(r, _)| r == reg) else { continue };
                let Some(region) = access.region.at(outer) else { continue };
                access.region = region;
            }
            let total = total as u8;
            self.frame.entry(access).and_modify(|d| *d = (*d).min(total)).or_insert(total);
        }
        Ok(())
    }

    /// Ground an access in `first`'s callee frame at the root's call site and
    /// forward it into the root's own entry frame. A loaded cell is grounded
    /// through the generating flows of the type graph, as local pointee fields
    /// are; otherwise by the exact argument location: a global address, a
    /// loaded cell, or an element of a strided sequence based on either.
    fn forward(&mut self, first: &Call<'_>, access: ParameterAccess, distance: u8) {
        let Some(reg) = access.region.base.register() else { return };
        let placed = first.place(reg, access.region);
        // Only an access at the argument itself is a field of what the argument points to.
        let exact = matches!(access.region.base, RegionBase::Register(_))
            && access.region.arithmetic == AddressArithmetic::Native && access.region.stride.is_none()
            && access.region.address_width == self.width;
        let node = self.analysis.calls.get(&(self.addresses[self.root], first.block))
            .and_then(|call| call.signature.inputs.get(&reg)).filter(|_| exact);
        let grounded = node.and_then(|&node| self.ground.at(node, self.width)).map(|(cell, offset)| MemoryRegion {
            base: RegionBase::Loaded(cell),
            offset: signed(self.width, offset.wrapping_add(access.region.offset) as u64),
            ..access.region
        }).or_else(|| placed.filter(|region| matches!(region.base, RegionBase::Global(_) | RegionBase::Loaded(_))));
        if let Some(region) = grounded {
            let anchor = match (region.base, first.regs.get(&reg)) {
                (RegionBase::Global(_), Some(loc)) => loc.constant(),
                (RegionBase::Global(_), None) => first.elements.get(&reg).and_then(|element| match element.base {
                    RegionBase::Global(base) => Some(base),
                    RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                    | RegionBase::LoadedFrom(_) => None,
                }),
                (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                    | RegionBase::LoadedFrom(_), _) => None,
            };
            self.concrete.insert(GroundedAccess { region, anchor, block: first.block, callee: first.target, leaf: access.leaf });
        }
        if self.eligible[self.root] && let Some(next) = first.parameter(access) {
            self.relative.entry(next).and_modify(|d| *d = (*d).min(distance)).or_insert(distance);
        }
    }
}

struct Run<'a> {
    effects: BTreeMap<Address, Effects>,
    calls: Vec<Vec<Call<'a>>>,
    components: Vec<Vec<usize>>,
    component: Vec<usize>,
}

fn summarize_impl<'a>(
    functions: &BTreeMap<Address, Function>,
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    imports: Option<Imports<'_>>,
    transfers: &Transfers,
    sources: Option<&BTreeMap<Address, Provenance>>,
    memory: MemoryContract,
) -> Result<Run<'a>, String> {
    let keep_origins = imports.is_none();
    if abi.pointer_width.bits() > 64 {
        return Err("effect summary pointer width exceeds 64 bits".into());
    }
    let indices: BTreeMap<_, _> = functions.keys().copied().zip(0..).collect();
    let mut budget = Budget(MAX_WORK);
    for (&key, f) in functions {
        ir_core::verify::verify(f).map_err(|e| format!("{key:?}: {e}"))?;
    }
    // Callees before their callers along static calls, so a walk reads what
    // a finished resident callee returns. Any order is sound: a callee not
    // walked yet gives no return origin. This one only adds precision.
    let static_edges: Vec<Vec<usize>> = functions.values().map(|f| f.blocks.iter()
        .filter_map(|b| crate::extract::destination(&b.term).and_then(|target| indices.get(&target).copied()))
        .collect()).collect();
    let bodies: Vec<_> = functions.iter().collect();
    let mut done: Vec<Option<(Effects, Vec<Call<'a>>)>> = (0..functions.len()).map(|_| None).collect();
    for n in callee_first(&static_edges).into_iter().flatten() {
        let (&key, f) = bodies[n];
        let resident = |target: Address| done[indices[&target]].as_ref().map(|(e, _)| e);
        let walked = local((key, f), analysis, abi, &indices, imports, &resident, sources, &mut budget, transfers)?;
        let mut walked = walked;
        walked.0.proved_receipt = transfers.proved_receipts.contains(&key);
        done[n] = Some(walked);
    }
    let (mut effects, calls): (Vec<_>, Vec<_>) = done.into_iter().map(|walked| walked.expect("every function walked")).unzip();
    let mut register_graph = registers::Graph::default();
    for ((&key, f), sites) in functions.iter().zip(&calls) {
        let mut sites = sites.iter().peekable();
        let dead = |block: BlockId| transfers.dead.contains(&(key, block));
        let exits = registers::Exits { incomplete: transfers.incomplete.contains(&key), dead: &dead };
        register_graph.add(f, Some(&analysis.ranges[&key]), Some(&analysis.frames[&key]), memory, exits, |block| {
                match sites.next_if(|call| call.block == block) {
                    // Several targets: no one callee's register facts.
                    Some(call) if !call.through.is_empty() => registers::Target::Unknown,
                    Some(call) => match call.callee {
                        Callee::Resident(i) => registers::Target::Resident(i),
                        Callee::Imported(a, key) => registers::Target::Imported(imports.expect("imported call").of(a, key)),
                        Callee::Stateful(e) => registers::Target::Footprint(e),
                    },
                    None => registers::Target::Unknown,
                }
            });
    }
    let register_facts = register_graph.solve(false);
    let policy = TransferPolicy { keep_origins, legacy_register_inputs: register_facts.is_none() };
    if let Some(facts) = register_facts {
        for (e, facts) in effects.iter_mut().zip(facts) {
            e.register_inputs = facts.inputs;
            e.raw_register_inputs = facts.raw_inputs;
            e.must_write_regs = facts.kills;
            e.can_return = facts.can_return;
            e.register_observer |= facts.opaque;
        }
    } else {
        // Keep the original local-write-only may-input propagation, but do
        // not let any streamed consumer apply a register transfer proof.
        for e in &mut effects {
            e.can_return = true;
            e.register_observer = true;
        }
    }
    let limits: Vec<_> = effects
        .iter()
        .map(|e| {
            (
                e.memory_reads.len() + PROPAGATED_REGIONS,
                e.memory_writes.len() + PROPAGATED_REGIONS,
            )
        })
        .collect();
    let edges: Vec<Vec<_>> = calls
        .iter()
        .map(|sites| sites.iter().flat_map(|site| std::iter::once(&site.callee).chain(site.through.iter().map(|(_, callee)| callee)))
            .filter_map(|callee| match callee {
                Callee::Resident(i) => Some(*i),
                Callee::Imported(..) | Callee::Stateful(_) => None,
            }).collect())
        .collect();
    let components = callee_first(&edges);
    let mut component = vec![0; effects.len()];
    for (id, members) in components.iter().enumerate() {
        for &member in members {
            component[member] = id;
        }
    }
    let mut callers = vec![Vec::new(); effects.len()];
    for (caller, callees) in edges.into_iter().enumerate() {
        for callee in callees {
            if component[caller] == component[callee] {
                callers[callee].push(caller);
            }
        }
    }
    let mut work = Work::new(effects.len());
    let mut scratch = Vec::new();
    let kept = Kept { stack: abi.stack_pointer, callee_saved: abi.callee_saved };
    for members in &components {
        for &caller in members {
            work.push(caller);
        }
        while let Some(caller) = work.pop() {
            let mut changed = false;
            for call in &calls[caller] {
                if !call.through.is_empty() {
                    changed |= transfer_through(&mut effects, (caller, call), imports, (kept, limits[caller], &component),
                        policy, &mut budget)?;
                    continue;
                }
                match call.callee {
                    Callee::Imported(addr, key) => {
                        let from = imports.and_then(|m| m.get(addr, key)).ok_or("missing callee effects")?;
                        changed |= transfer(
                            &mut effects[caller], from, call, kept,
                            limits[caller], true, policy, &mut budget,
                        )?;
                    }
                    Callee::Stateful(from) => {
                        changed |= transfer(
                            &mut effects[caller], from, call, kept,
                            limits[caller], true, policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(callee) if caller != callee => {
                        let [into, from] = effects.get_disjoint_mut([caller, callee])
                            .expect("distinct resident function indices");
                        changed |= transfer(
                            into, from, call, kept,
                            limits[caller], component[caller] != component[callee], policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(_) => {
                        changed |= transfer_self(
                            &mut effects[caller], call, kept,
                            limits[caller], &mut scratch, &mut budget,
                        )?;
                    }
                }
                let e = &mut effects[caller];
                if e.nested_saved_clobber && !e.restored_outputs.is_empty() {
                    // The frame proof that made these writes restorations no longer holds.
                    let restored = std::mem::take(&mut e.restored_outputs);
                    e.register_outputs.extend(restored);
                    changed = true;
                }
            }
            if changed {
                for &parent in &callers[caller] {
                    work.push(parent);
                }
            }
        }
    }
    for e in &mut effects {
        if !e.out_write_safe(e.out_write_mode()) { e.out_writes.clear(); }
        if !e.register_transfer_safe() { e.must_write_regs.clear(); }
        if let Some(fixed) = &mut e.fixed_return {
            fixed.bounded = Some((e.unresolved_indirect, e.unknown_memory_read, e.unknown_memory_write));
            e.unresolved_indirect = true;
            e.unknown_memory_read = true;
            e.unknown_memory_write = true;
            e.unknown_causes.both(UnknownCause::ModeFixedReturn);
        }
    }
    Ok(Run { effects: functions.keys().copied().zip(effects).collect(), calls, components, component })
}

#[cfg(test)]
mod progression_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_sum_keeps_the_native_congruence_and_hull() {
        let anchor = Location::new(RegionBase::Register(RegId(0)), Width::B32).shift(-32);
        let rows = Location { step: 12, bounds: Some((1, 3)), ..anchor };
        let cols = Location { step: 8, bounds: Some((2, 4)), ..Location::new(RegionBase::Global(4), Width::B32) };
        let expected = Location { step: 4, bounds: Some((0, 10)), ..anchor.shift(32) };
        assert_eq!(rows.sum(cols), Some(expected));
        assert_eq!(cols.sum(rows), Some(expected));
        assert_eq!(anchor.sum(cols), Some(Location { base: anchor.base, offset: -28, ..cols }));
        assert_eq!(rows.sum(Location { bounds: None, ..cols }).map(|loc| loc.bounds), Some(None));
        // Scaling by -1 flips the step's direction; its discarded bounds
        // must not be reconstructed by summing it with a bounded term.
        let reversed = cols.scale(u64::MAX).expect("native scaling");
        assert_eq!(rows.sum(reversed).map(|loc| loc.bounds), Some(None));

        let before_wrap = Location { step: 8, bounds: Some((0, 2)), ..Location::new(RegionBase::Global(0xf0), Width::B8) };
        let delta = Location { step: 4, bounds: Some((0, 1)), ..Location::new(RegionBase::Global(0), Width::B8) };
        assert_eq!(before_wrap.sum(delta).map(|loc| loc.bounds), Some(None));
        assert_eq!(before_wrap.shift(-8).sum(delta).map(|loc| loc.bounds), Some(Some((0, 5))));
        let carry = Location { step: 4, bounds: Some((0, MAX_BOUNDED_SPAN)), ..Location::new(RegionBase::Global(0), Width::B32) };
        assert_eq!(rows.sum(carry).map(|loc| loc.bounds), Some(None));
        let extended = before_wrap.sign_extend(Width::B32).expect("wider word");
        assert!(extended.sum(cols).is_none());
        assert!(extended.sum(Location::new(RegionBase::Global(1), Width::B32)).is_some());
    }

    #[test]
    fn bounded_range_handles_subtraction_without_crossing_the_word() {
        let base = Location::new(RegionBase::Global(128), Width::B8);
        let rows = Location { step: 12, bounds: Some((1, 3)), ..base };
        let constant = |n| AbsVal::constant(Width::B8, n);
        let cols = constant(8).join(constant(24));
        assert_eq!(rows.plus_range(cols, false), Some(Location { step: 4, bounds: Some((0, 10)), ..base.shift(20) }));
        assert_eq!(rows.plus_range(cols, true), Some(Location { step: 4, bounds: Some((0, 10)), ..base.shift(-12) }));
        let signed = constant(248).join(constant(8));
        assert_eq!(base.plus_range(signed, false), Some(Location { step: 8, bounds: Some((0, 2)), ..base.shift(-8) }));
        assert!(base.shift(120).plus_range(constant(0).join(constant(8)), false).is_none());
        assert!(base.shift(-120).plus_range(constant(4).join(constant(12)), true).is_none());
        assert!(Location { bounds: None, ..rows }.plus_range(cols, false).is_none());
        assert!(base.plus_range(AbsVal::top(Width::B8), false).is_none());
        let extended = rows.sign_extend(Width::B32).expect("wider word");
        assert!(extended.plus_range(AbsVal::constant(Width::B32, 4), false).is_none());
    }

    #[test]
    fn origin_overflow_keeps_nearby_relative_offsets_bounded() {
        let base = Location::new(RegionBase::Register(RegId(0)), Width::B32);
        let null = Location::new(RegionBase::Global(0), Width::B32);
        let fields = [base.shift(16), base.shift(28), base.shift(40), base.shift(52)];
        for choices in [[null, fields[0], fields[1], fields[2], fields[3]],
            [fields[3], fields[2], fields[1], fields[0], null]]
        {
            let joined = Origins::collect(choices.into_iter().map(Ok)).expect("same base fits one hull");
            let hull = Location { step: 12, bounds: Some((0, 3)), ..fields[0] };
            assert_eq!(joined, Origins::collect([Ok(null), Ok(hull)].into_iter()).expect("two distinct origins"));
        }
        let unbounded = Location { step: 12, ..base };
        assert!(base.finite_relative_hull(unbounded).is_none());
        assert!(base.finite_relative_hull(base.shift(MAX_BOUNDED_SPAN as i64 + 1)).is_none());
        assert!(null.finite_relative_hull(null.shift(4)).is_none());
        let narrow = Location::new(base.base, Width::B8);
        assert!(narrow.shift(-128).finite_relative_hull(narrow.shift(127)).is_none());
    }

    #[test]
    fn identical_loads_stay_exact_until_a_loop_join_or_the_depth_limit() {
        let root = RegionBase::Register(RegId(0));
        let location = |base| Location::new(base, Width::B32);
        let load = |base, offset| RegionBase::loaded_at(location(base).shift(offset).access(Width::B32));
        // A table of tables read straight through: two loads, not one or more.
        let once = load(root, 4).expect("one load");
        let twice = load(once, 4).expect("two loads");
        let RegionBase::LoadedFrom(chain) = twice else { panic!("{twice:?}") };
        assert_eq!(chain.loads(), 2);
        assert!(chain.links().iter().all(|link| !link.repeated), "{chain:?}");

        // Past the depth limit the same displacement again becomes a + link
        // rather than no place at all; another one ends the chain.
        let thrice = load(twice, 4).expect("three loads");
        let step = location(thrice).shift(4).access(Width::B32);
        assert!(!RegionBase::past_depth(step));
        let repeated = RegionBase::loaded_at(step).expect("same link at cap");
        let RegionBase::LoadedFrom(slot) = repeated else { panic!("{repeated:?}") };
        assert!(slot.last().repeated);
        assert_eq!(slot.loads(), MAX_LOAD_DEPTH);
        assert_eq!(RegionBase::loaded_at(MemoryRegion { base: repeated, ..step }), Some(repeated));
        // Another displacement makes room by giving up the run's count.
        let Some(RegionBase::LoadedFrom(compressed)) = RegionBase::loaded_at(MemoryRegion { offset: 8, ..step }) else {
            panic!("room after compressing the run")
        };
        assert_eq!(compressed.links().iter().map(|link| (link.offset, link.repeated)).collect::<Vec<_>>(), [(4, true), (8, false)]);
        // A chain of distinct links has no run to give up.
        let mut distinct = root;
        for n in 1..=MAX_LOAD_DEPTH {
            distinct = load(distinct, 4 * n as i64).expect("within cap");
        }
        let step = location(distinct).shift(4 * MAX_LOAD_DEPTH as i64).access(Width::B32);
        assert!(!RegionBase::past_depth(step));
        for different in [
            MemoryRegion { offset: 0, ..step },
            MemoryRegion { width: Width::B16, ..step },
            MemoryRegion { address_width: Width::B64, ..step },
            MemoryRegion { arithmetic: AddressArithmetic::SignExtended { word: Width::B16, outer_offset: 0 }, ..step },
            MemoryRegion { stride: Some(Stride { step: 4, index_bounds: None }), ..step },
        ] {
            assert!(RegionBase::past_depth(different));
            assert_eq!(RegionBase::loaded_at(different), None);
        }

        // Where a loop comes back, the run it took once more becomes a +,
        // which then holds every fixed count; without a loop they stay apart.
        let RegionBase::LoadedFrom(one) = once else { panic!("{once:?}") };
        let plus = RegionBase::LoadedFrom(Slot::new(one.base, &[Link { repeated: true, ..one.last() }]).expect("one + link"));
        let head = Origins::from(location(root)).with(location(once), true).expect("two distinct origins");
        let widened = head.with(location(twice), true).expect("the + holds both");
        assert_eq!(widened.as_slice(), &[location(root), location(plus)]);
        for held in [once, twice, thrice, repeated] {
            assert_eq!(widened.with(location(held), false), Ok(widened), "{held:?}");
        }
        assert_eq!(head.with(location(twice), false).map(|set| set.len), Ok(3));
    }

    #[test]
    fn chains_hold_and_widen_by_runs_of_one_operation() {
        let x = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: false };
        let y = Link { offset: 8, ..x };
        let plus = Link { repeated: true, ..x };
        let chain = |links: &[Link]| Slot::new(SlotBase::Register(RegId(0)), links).expect("bounded chain");
        assert!(chain(&[plus]).contains(chain(&[x, x])));
        assert!(chain(&[x, plus]).contains(chain(&[x, x, x])));
        assert!(chain(&[x, plus]).contains(chain(&[plus, x])), "both spell two or more");
        assert!(!chain(&[x, plus]).contains(chain(&[x])));
        assert!(!chain(&[x, x]).contains(chain(&[plus])));
        assert!(!chain(&[plus]).contains(chain(&[x, y])));
        assert!(!chain(&[plus, y]).contains(chain(&[y, x])));

        assert_eq!(chain(&[y, x]).widen(chain(&[y, x, x])), Some(chain(&[y, plus])));
        assert_eq!(chain(&[x, y]).widen(chain(&[x, x, y])), Some(chain(&[plus, y])));
        assert_eq!(chain(&[x, x]).widen(chain(&[x, x, plus])), Some(chain(&[x, plus])));
        assert_eq!(chain(&[x, x]).widen(chain(&[x, x])), Some(chain(&[x, x])));
        assert_eq!(chain(&[x]).widen(chain(&[y])), None);
        assert_eq!(chain(&[x]).widen(chain(&[x, y])), None);
        let other_root = Slot::new(SlotBase::Register(RegId(1)), &[x, x]).expect("bounded chain");
        assert_eq!(chain(&[x]).widen(other_root), None);

        // Out of room, runs give up their counts before the chain ends.
        let z = Link { offset: 12, ..x };
        assert_eq!(chain(&[x, x, y]).append(z), Some(chain(&[plus, y, z])));
        assert_eq!(chain(&[x, x, y]).append(y), Some(chain(&[x, x, Link { repeated: true, ..y }])));
        assert_eq!(chain(&[x, y, z]).append(x), None);
        assert_eq!(chain(&[x, x]).append(y), Some(chain(&[x, x, y])), "room left: exact");
    }

    #[test]
    fn rebasing_only_the_first_load_keeps_the_plus_or_fails_closed() {
        let reg = SlotBase::Register(RegId(0));
        let location = |base| Location::new(base, Width::B32);
        let link = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: true };
        let chain = |base, links: &[Link]| RegionBase::LoadedFrom(Slot::new(base, links).expect("bounded slot"));
        let region = location(chain(reg, &[link])).shift(12).access(Width::B16);
        let global = location(RegionBase::Global(0x1000));
        assert_eq!(region.at(global), Some(MemoryRegion { base: chain(SlotBase::Global(0x1000), &[link]), ..region }));
        let forwarded = location(RegionBase::Register(RegId(1)));
        assert_eq!(region.at(forwarded), Some(MemoryRegion { base: chain(SlotBase::Register(RegId(1)), &[link]), ..region }));
        assert_eq!(region.at(forwarded.shift(8)), None);
        assert_eq!(region.at(global.shift(1)), None, "do not collapse an unaligned first load into a raw cell");
        let root_cell = CellKey { address: 0x2000, width: Width::B32 };
        assert_eq!(region.at(location(RegionBase::Loaded(root_cell))),
            Some(MemoryRegion { base: chain(SlotBase::Cell(root_cell), &[link]), ..region }));

        // An unbounded strided link is unchanged by a congruent displacement.
        let stride = Link { step: 4, ..link };
        let strided = MemoryRegion { base: chain(reg, &[stride]), ..region };
        assert_eq!(strided.at(forwarded.shift(8)),
            Some(MemoryRegion { base: chain(SlotBase::Register(RegId(1)), &[stride]), ..strided }));
        assert_eq!(strided.at(forwarded.shift(2)), None);

        // A non-repeated first link can move without moving a later + link.
        let prefix = Link { offset: 8, repeated: false, ..link };
        let after_prefix = MemoryRegion { base: chain(reg, &[prefix, link]), ..region };
        let cell = SlotBase::Cell(CellKey { address: 0x1008, width: Width::B32 });
        assert_eq!(after_prefix.at(global), Some(MemoryRegion { base: chain(cell, &[link]), ..region }));
        // Composing two one-load summaries is exact, not a local backedge widening.
        let once = Link { repeated: false, ..link };
        let inner = location(chain(reg, &[once]));
        assert_eq!(inner.access(Width::B32).at(inner).map(|placed| placed.base), Some(chain(reg, &[once, once])));
    }

    fn access(n: u64) -> ParameterAccess {
        ParameterAccess {
            region: Location::new(RegionBase::Register(RegId(0)), Width::B32)
                .shift(i64::try_from(n).expect("small offset")).region(Width::B32, None),
            leaf: LeafAccess {
                function: Address { context: ContextId(0), pc: 0x1000 },
                site: (0, 0),
                source: None,
                width: Width::B32,
                write: false,
            },
        }
    }

    #[test]
    fn imported_parameter_accesses_are_capped_by_distance_then_order() {
        let total = PROPAGATED_PARAMETER_ACCESSES as u64 + 40;
        // Distances descend with the key, so key order alone would keep the farthest.
        let accesses: BTreeMap<_, _> = (0..total)
            .map(|n| (access(n), u8::try_from((total - 1 - n) % 8).expect("bounded distance")))
            .collect();
        let effects = Effects { parameter_accesses: accesses.clone(), ..Effects::default() };
        let imported = effects.for_import();
        assert_eq!(imported.parameter_accesses.len(), PROPAGATED_PARAMETER_ACCESSES);
        assert!(!imported.unknown_memory_read && !imported.unknown_memory_write);
        assert!(imported.parameter_accesses_truncated, "the export cap omits witnesses");
        let worst_kept = imported.parameter_accesses.values().max().copied().expect("nonempty");
        for (access, distance) in &accesses {
            if *distance < worst_kept {
                assert_eq!(imported.parameter_accesses.get(access), Some(distance), "closer witness dropped");
            }
        }
        // Deterministic and idempotent on an already bounded summary.
        let again = Effects { parameter_accesses: accesses, ..Effects::default() }.for_import();
        assert_eq!(again.parameter_accesses, imported.parameter_accesses);
        let small: BTreeMap<_, _> = (0..4).map(|n| (access(n), 3)).collect();
        let kept = Effects { parameter_accesses: small.clone(), ..Effects::default() }.for_import();
        assert_eq!(kept.parameter_accesses, small);
        assert!(!kept.parameter_accesses_truncated);
    }

    /// Every address a region may touch, for a small one: each byte of
    /// each element, modulo the address width.
    fn bytes(region: &MemoryRegion) -> BTreeSet<(Option<RegionBase>, u64)> {
        let modulus = mask(region.address_width);
        let (key, anchor) = match region.base {
            RegionBase::Global(address) => (None, address.wrapping_add(region.offset as u64)),
            base @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_)) =>
                (Some(base), region.offset as u64),
        };
        let indexes: Vec<i64> = match region.stride {
            None => vec![0],
            Some(Stride { step, index_bounds: Some((low, high)) }) => (low..=high).map(|i| step * i as i64).collect(),
            Some(Stride { index_bounds: None, .. }) => panic!("unbounded region"),
        };
        let width = u64::from(region.width.bits().div_ceil(8));
        indexes.into_iter().flat_map(|at| (0..width).map(move |byte| (key, anchor.wrapping_add(at as u64).wrapping_add(byte) & modulus)))
            .collect()
    }

    fn covered(regions: &BTreeSet<MemoryRegion>) -> BTreeSet<(Option<RegionBase>, u64)> {
        regions.iter().flat_map(bytes).collect()
    }

    /// Each element's start (modulo the address width) and width in bytes:
    /// an access is held by an element at its start at least as wide, even
    /// where its bytes pass the top of the address space.
    fn elements(region: &MemoryRegion) -> Vec<(Option<RegionBase>, u64, u64)> {
        let width = u64::from(region.width.bits().div_ceil(8));
        let single = MemoryRegion { width: Width::B8, ..*region };
        // A one-byte region's bytes are its element starts.
        bytes(&single).into_iter().map(|(key, start)| (key, start, width)).collect()
    }

    /// Whether `regions` hold every element of each of `of`.
    fn holds_elements<'a>(regions: &BTreeSet<MemoryRegion>, of: impl IntoIterator<Item = &'a MemoryRegion>) -> bool {
        let mut held = BTreeMap::new();
        for (key, start, width) in regions.iter().flat_map(elements) {
            let widest = held.entry((key, start)).or_insert(width);
            *widest = (*widest).max(width);
        }
        of.into_iter().flat_map(elements).all(|(key, start, width)| held.get(&(key, start)).is_some_and(|&w| w >= width))
    }

    /// Round 16: merged hulls hold every byte of what they replace, fit the
    /// limit, and never merge across the top of a global address space;
    /// absorbing a covered region changes nothing.
    #[test]
    fn coalesced_hulls_hold_every_byte_they_replace() {
        let mut seed = 0x1234_5678_9abc_def1u64;
        let mut next = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % n };
        let widths = [Width::B8, Width::B16, Width::B32, Width::B64];
        let mut merged_rounds = 0;
        for round in 0..64 {
            let address_width = if round % 2 == 0 { Width::B32 } else { Width::B64 };
            let mut regions = BTreeSet::new();
            for _ in 0..(40 + next(80)) {
                let base = match next(3) {
                    0 => RegionBase::Global(0x0200_0000 + next(0x3000)),
                    1 => RegionBase::Register(RegId(next(2) as u16)),
                    _ => RegionBase::Global(mask(address_width) - next(6)),
                };
                let stride = (next(3) == 0).then(|| {
                    let step = [1, -2, 4, 12][next(4) as usize];
                    let low = next(4);
                    Stride { step, index_bounds: Some((low, low + next(6))) }
                });
                regions.insert(MemoryRegion {
                    base, offset: next(64) as i64 - 32, arithmetic: AddressArithmetic::Native,
                    address_width, width: widths[next(4) as usize], stride,
                });
            }
            let limit = 8 + next(24) as usize;
            let before = covered(&regions);
            if let Some(merged) = coalesce(&regions, limit) {
                merged_rounds += 1;
                assert!(merged.len() <= limit, "round {round}: {} regions over {limit}", merged.len());
                assert!(before.is_subset(&covered(&merged)), "round {round}: a hull lost a byte");
                assert!(holds_elements(&merged, &regions), "round {round}: a hull lost an element");
                for region in &merged {
                    if let RegionBase::Global(address) = region.base && region.stride.is_some() && !regions.contains(region) {
                        // A hull never wraps past the top of the address space.
                        let last = region.stride.and_then(|s| s.index_bounds).map_or(0, |(_, high)| high);
                        assert!(address.checked_add(last).is_some_and(|end| end <= mask(address_width)), "round {round}: wrapped hull");
                    }
                }
            }
            let mut absorbed = regions.clone();
            for region in regions.iter().copied().take(12) {
                assert_eq!(absorb(&mut absorbed, region), extent(&region).map(|_| false), "round {round}: a held region changed the set");
            }
            // A new region past the limit is held, merged, or the effect is unknown.
            for &region in regions.iter().take(6) {
                let shifted = MemoryRegion { offset: region.offset.wrapping_add(1 + next(5) as i64), ..region };
                let (mut full, mut unknown, mut causes) = (regions.clone(), false, CauseSet::default());
                let limit = full.len();
                insert_bounded(&mut full, &mut unknown, &mut causes, Some(shifted), (limit, true), UnknownCause::CalleeRebase);
                let after = covered(&full);
                assert!(full.len() <= limit && before.is_subset(&after), "round {round}: absorbing lost a byte");
                assert!(unknown || bytes(&shifted).is_subset(&after) && holds_elements(&full, [&shifted]), "round {round}: {shifted:?} neither held nor unknown");
                assert!(holds_elements(&full, &regions), "round {round}: absorbing lost an element");
            }
        }
        assert!(merged_rounds >= 16, "only {merged_rounds} rounds merged");
        // A region that would wrap has no extent and merges with nothing.
        let top = MemoryRegion { base: RegionBase::Global(0xffff_fffe), offset: 0, arithmetic: AddressArithmetic::Native,
            address_width: Width::B32, width: Width::B32, stride: None };
        assert!(extent(&top).is_none());
    }

    /// The link-mode coverage a caller imports includes an export cut.
    #[test]
    fn link_mode_coverage_counts_the_export_cut() {
        let write = |n: u64| MemoryRegion { base: RegionBase::Global(0x0200_0000 + n * 0x2_0000), offset: 0,
            arithmetic: AddressArithmetic::Native, address_width: Width::B32, width: Width::B8, stride: None };
        let fixed = Some(FixedReturnCoverage { bit: true, bounded: Some((false, false, false)) });
        let near = Effects { fixed_return: fixed, memory_writes: (0..4).map(write).collect(), ..Effects::default() };
        assert_eq!(near.link_mode_coverage(), Some((true, (false, false, false))));
        let far = Effects { fixed_return: fixed, memory_writes: (0..=PROPAGATED_REGIONS as u64).map(write).collect(), ..Effects::default() };
        assert_eq!(far.link_mode_coverage(), Some((true, (false, false, true))));
        assert_eq!(far.clone().for_import().link_mode_coverage(), far.link_mode_coverage());
    }

    /// An overflowing import merges into its nearest region instead of
    /// making the effect unknown; a far one still overflows.
    #[test]
    fn an_overflowing_region_merges_into_its_neighbor() {
        let at = |address: u64| MemoryRegion { base: RegionBase::Global(address), offset: 0, arithmetic: AddressArithmetic::Native,
            address_width: Width::B32, width: Width::B16, stride: None };
        let mut regions = BTreeSet::from([at(0x0200_0000), at(0x0300_0000)]);
        let (mut unknown, mut causes) = (false, CauseSet::default());
        assert!(insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0200_0010)), (2, true), UnknownCause::CalleeRebase));
        assert!(!unknown && regions.len() == 2);
        assert!(covered(&regions).is_superset(&bytes(&at(0x0200_0010))) && covered(&regions).is_superset(&bytes(&at(0x0200_0000))));
        // Held already: nothing changes.
        assert!(!insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0200_0008)), (2, true), UnknownCause::CalleeRebase));
        // Past the span cap of every neighbor: unknown, as before.
        assert!(insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0400_0000)), (2, true), UnknownCause::CalleeRebase));
        assert!(unknown && causes.contains(UnknownCause::RegionLimit));
        // A hull keeps its widest member's width: a word near the top of the
        // address space keeps its bytes past the top once rebased there.
        let word = |offset| MemoryRegion { base: RegionBase::Register(RegId(0)), offset, arithmetic: AddressArithmetic::Native,
            address_width: Width::B32, width: Width::B32, stride: None };
        let merged = coalesce(&BTreeSet::from([word(0), word(8)]), 1).expect("one hull");
        assert_eq!(merged.iter().map(|r| (r.width, r.stride)).collect::<Vec<_>>(),
            [(Width::B32, Some(Stride { step: 1, index_bounds: Some((0, 8)) }))]);
        // A sparse element sequence does not hold the bytes between its elements.
        let sparse = MemoryRegion { width: Width::B8, stride: Some(Stride { step: 4, index_bounds: Some((0, 1)) }), ..at(0x0500_0000) };
        let mut gapped = BTreeSet::from([sparse, at(0x0300_0000)]);
        let (mut unknown, mut causes) = (false, CauseSet::default());
        let between = MemoryRegion { width: Width::B8, ..at(0x0500_0002) };
        assert!(insert_bounded(&mut gapped, &mut unknown, &mut causes, Some(between), (2, true), UnknownCause::CalleeRebase));
        assert!(unknown || covered(&gapped).is_superset(&bytes(&between)));
        // Bounded indices spanning more than a hull may are left as they are, without overflow.
        let wide = |step| MemoryRegion { base: RegionBase::Register(RegId(0)), offset: 0, arithmetic: AddressArithmetic::Native,
            address_width: Width::B64, width: Width::B8, stride: Some(Stride { step, index_bounds: Some((1 << 63, u64::MAX)) }) };
        assert!(extent(&wide(i64::MIN)).is_none() && extent(&wide(1 << 62)).is_none());
        // Two one-element regions far apart on one base compare without overflow.
        let far = |step| MemoryRegion { stride: Some(Stride { step, index_bounds: Some((u64::MAX, u64::MAX)) }), ..wide(step) };
        let mut apart = BTreeSet::from([far(i64::MIN)]);
        assert_eq!(absorb(&mut apart, far(1 << 62)), None);
        let mut huge = BTreeSet::from([wide(i64::MIN), wide(1 << 62)]);
        assert_eq!(absorb(&mut huge, wide(3)), None);
        assert_eq!(coalesce(&huge, 1), None);
        // Without merging, the limit makes the effect unknown at once.
        let (mut unknown, mut causes) = (false, CauseSet::default());
        let mut strict = BTreeSet::from([at(0x0200_0000), at(0x0300_0000)]);
        assert!(insert_region(&mut strict, &mut unknown, &mut causes, Some(at(0x0200_0010)), 2, UnknownCause::CalleeRebase));
        assert!(unknown);
    }
}

#[cfg(test)]
mod delegation_tests {
    use super::*;
    use arch_gba::{AAPCS, ARM};
    use ir_core::text::parse;

    const CELL: u64 = 0x0300_5d8c;
    const MEMBERS: u64 = 10;

    fn member(i: u64) -> Address {
        Address { context: ARM, pc: 0x1000 + 0x100 * i }
    }

    const CALLER: Address = Address { context: ARM, pc: 0x8000 };

    /// A complete recursive SCC: every member reads its own field of the
    /// forwarded pointer and calls every other member with that pointer. An
    /// outer caller passes a loaded pointer cell. Simple paths of eight hops
    /// number in the hundreds of thousands per root.
    fn branching_scc() -> Result<BTreeMap<Address, Function>, String> {
        let mut fs = BTreeMap::new();
        for i in 0..MEMBERS {
            let mut body = format!("fn @m{i}() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, {}:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    %x: bv32 = zext[bv32] %v
                    write_reg[2, bv32] %x
                    jump c0
            ", 4 * i);
            let others: Vec<_> = (0..MEMBERS).filter(|&j| j != i).collect();
            for (n, j) in others.iter().enumerate() {
                body.push_str(&format!("c{n}:
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, c{}
                ", member(*j).pc, n + 1));
            }
            body.push_str(&format!("c{}: ret\n}}", others.len()));
            fs.insert(member(i), parse(&body)?);
        }
        fs.insert(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", member(0).pc))?);
        Ok(fs)
    }

    fn region(fs: &BTreeMap<Address, Function>, limits: DelegationLimits) -> Result<RegionEffects, String> {
        let analysis = crate::analyze(fs, &AAPCS)?;
        summarize_region(fs, &analysis, &AAPCS, &BTreeMap::new(), &Transfers::default(), &BTreeMap::new(), limits)
    }

    fn fields(accesses: &BTreeMap<ParameterAccess, u8>) -> BTreeMap<i64, u8> {
        accesses.iter().map(|(a, &d)| (a.region.offset, d)).collect()
    }

    #[test]
    fn branching_recursive_scc_walk_is_memoized_within_the_default_budget() -> Result<(), String> {
        let fs = branching_scc()?;
        let region = region(&fs, DelegationLimits::default())?;
        assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
        // Every field is one forwarding hop from any member, or local.
        for i in 0..MEMBERS {
            let expected = (0..MEMBERS).map(|j| (4 * j as i64, u8::from(i != j))).collect::<BTreeMap<_, _>>();
            assert_eq!(fields(&region.effects[&member(i)].parameter_accesses), expected, "member {i}");
        }
        let witnesses = &region.delegated[&CALLER];
        assert_eq!(witnesses.len(), MEMBERS as usize);
        for (w, j) in witnesses.iter().zip(0..) {
            assert_eq!((w.region.cell().map(|cell| cell.address), w.region.offset, w.callee, w.leaf.function),
                (Some(CELL), 4 * j, member(0), member(j as u64)));
        }
        Ok(())
    }

    #[test]
    fn exhausted_delegation_budgets_truncate_evidence_but_keep_primary_effects() -> Result<(), String> {
        let fs = branching_scc()?;
        let strip = |region: RegionEffects| -> BTreeMap<Address, Effects> {
            region.effects.into_iter().map(|(a, mut e)| {
                e.parameter_accesses.clear();
                e.parameter_accesses_truncated = false;
                (a, e)
            }).collect()
        };
        let complete = region(&fs, DelegationLimits::default())?;
        let witnesses = complete.delegated[&CALLER].clone();
        let primary = strip(complete);
        let all: BTreeSet<_> = fs.keys().copied().collect();
        for (limits, grounded) in [
            // Each root walk stops early; grounding still fits the region pool.
            (DelegationLimits { root_work: 12, ..DelegationLimits::default() }, true),
            // Grounding cannot fit: no witness can name a cell, and walks share what is left.
            (DelegationLimits { region_work: 12, root_work: 12 }, false),
        ] {
            let truncated = region(&fs, limits)?;
            assert_eq!(truncated.delegation_truncated.keys().copied().collect::<BTreeSet<_>>(), all, "{limits:?}");
            for i in 0..MEMBERS {
                assert_eq!(truncated.delegation_truncated[&member(i)], Truncation::Budget, "{limits:?} member {i}");
            }
            for i in 0..MEMBERS {
                // Local sites never depend on the walk.
                let local = fields(&truncated.effects[&member(i)].parameter_accesses);
                assert_eq!(local.get(&(4 * i as i64)), Some(&0), "{limits:?} member {i}");
            }
            let kept = truncated.delegated.get(&CALLER).cloned().unwrap_or_default();
            assert!(kept.is_subset(&witnesses) && kept.len() < witnesses.len(), "{limits:?}");
            assert!(grounded || kept.is_empty(), "{limits:?}");
            assert_eq!(strip(truncated), primary, "{limits:?}");
        }
        Ok(())
    }

    /// Root R calls A. A reaches C along two equal-length diamond routes, A -> X -> C
    /// (tried first) and A -> B -> C, with identical forwarding. C may call X with
    /// r0 + 16; only the second route can, since X is already on the first route's path.
    /// X reads [r0 + 8]. Exact nonrepeating paths ground both 8 and 24 at R.
    #[test]
    fn diamond_routes_with_different_paths_each_keep_their_witnesses() -> Result<(), String> {
        let [r, a, b, c, x] = [0, 1, 2, 3, 4].map(member);
        let branch = |left: Address, left_offset: i64, right: Address| format!("fn @f(%k: bv1) -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                br_if %k, left, right
            left:
                %q: bv32 = add %p, {left_offset}:bv32
                write_reg[0, bv32] %q
                call 0:bv32, {}:bv32, done
            right:
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", left.pc, right.pc);
        let forward = |to: Address| format!("fn @f() -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", to.pc);
        let fs = BTreeMap::from([
            (r, parse(&forward(a))?),
            (a, parse(&branch(x, 0, b))?),
            (b, parse(&forward(c))?),
            (c, parse(&branch(x, 16, r))?),
            (x, parse(&format!("fn @x() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 8:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", c.pc))?),
        ]);
        let region = region(&fs, DelegationLimits::default())?;
        assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
        let at_root: BTreeMap<i64, u8> = region.effects[&r].parameter_accesses.iter()
            .filter(|(access, _)| access.leaf.function == x)
            .map(|(access, &distance)| (access.region.offset, distance))
            .collect();
        // R -> A -> X, and R -> A -> B -> C -> X with the shifted pointer.
        assert_eq!(at_root, BTreeMap::from([(8, 2), (24, 4)]));
        Ok(())
    }

    #[test]
    fn truncation_reaches_callers_through_an_empty_export() -> Result<(), String> {
        // leaf reads [r0 + 4]; wrapper only forwards r0; the caller passes a pointer cell.
        let (leaf, wrapper) = (member(0), member(1));
        let inner = BTreeMap::from([
            (leaf, parse("fn @leaf() -> () {
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 4:bv32
                    %v: bv32 = read_mem[bv32, le, align=4] %f
                    write_reg[2, bv32] %v
                    ret
            }")?),
            (wrapper, parse(&format!("fn @wrapper() -> () {{
                entry:
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", leaf.pc))?),
        ]);
        // The wrapper's walk is cut before it reaches the leaf: it exports nothing, marked.
        let cut = region(&inner, DelegationLimits { root_work: 0, ..DelegationLimits::default() })?;
        assert_eq!(cut.delegation_truncated.get(&wrapper), Some(&Truncation::Budget));
        let export = cut.effects.into_iter().find(|(a, _)| *a == wrapper).ok_or("wrapper effects")?.1.for_import();
        assert!(export.parameter_accesses.is_empty() && export.parameter_accesses_truncated);

        let outer = BTreeMap::from([(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", wrapper.pc))?)]);
        let analysis = crate::analyze(&outer, &AAPCS)?;
        let imports = BTreeMap::from([(wrapper, export)]);
        let region = summarize_region(&outer, &analysis, &AAPCS, &imports, &Transfers::default(), &BTreeMap::new(),
            DelegationLimits::default())?;
        assert_eq!(region.delegation_truncated.get(&CALLER), Some(&Truncation::Inherited));
        assert!(region.effects[&CALLER].parameter_accesses_truncated);
        Ok(())
    }
}
