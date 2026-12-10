//! Address regions and paths through pointer cells.

use super::origin::{Element, Location, gcd, mask, signed, step_in};
use crate::globals::CellKey;
use crate::stride::AddressArithmetic;
use ir_core::ast::{RegId, Width};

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
    /// A nonempty live allocation made at a non-repeating call site in the
    /// current activation, under the declared allocator's lifetime premise.
    Fresh(FreshSite),
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct FreshSite {
    pub block: u32,
    pub register: RegId,
    pub min_bytes: u64,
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
    pub(super) fn contains(self, other: Self) -> bool {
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
    pub(super) fn widen(self, other: Self) -> Option<Self> {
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
    pub(super) fn append(mut self, link: Link) -> Option<Self> {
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
    pub(super) fn loaded_at(cell: MemoryRegion) -> Option<Self> {
        cell.base.read(Link::of(cell))
    }

    pub(super) fn read(self, link: Link) -> Option<Self> {
        let slot = |base| Slot::new(base, &[link]).map(Self::LoadedFrom);
        match self {
            Self::Global(address) if link.step == 0 && !link.repeated =>
                (link.arithmetic == AddressArithmetic::Native && link.offset == 0)
                    .then_some(Self::Loaded(CellKey { address, width: link.width })),
            Self::Global(address) => slot(SlotBase::Global(address)),
            Self::Register(reg) => slot(SlotBase::Register(reg)),
            Self::Loaded(key) => slot(SlotBase::Cell(key)),
            Self::LoadedFrom(chain) => chain.append(link).map(Self::LoadedFrom),
            Self::Stack | Self::Parameter(_) | Self::Fresh(_) => None,
        }
    }

    /// Whether [`Self::loaded_at`] gives `cell` no pointer only because the
    /// chain it is read through is already [`MAX_LOAD_DEPTH`] loads long.
    pub(crate) fn past_depth(cell: MemoryRegion) -> bool {
        matches!(cell.base, Self::LoadedFrom(_)) && Self::loaded_at(cell).is_none()
    }

    /// A caller's constant cell can be treated as the word itself only if
    /// naturally aligned, where no ISA rotates what it loads.
    pub(super) fn rereadable(cell: MemoryRegion) -> bool {
        let bytes = u64::from(cell.width.bits() / 8).max(1);
        !matches!((cell.base, cell.stride), (Self::Global(address), None) if !address.is_multiple_of(bytes))
    }

    pub(super) fn reread(cell: MemoryRegion) -> Option<Self> {
        if !Self::rereadable(cell) {
            return None;
        }
        cell.base.read(Link::of(cell))
    }

    /// The entry register this base moves with at a call: the one it is, or
    /// the one its chain of pointer cells is addressed from.
    pub(super) fn register(self) -> Option<RegId> {
        match self {
            Self::Register(reg) | Self::LoadedFrom(Slot { base: SlotBase::Register(reg), .. }) => Some(reg),
            Self::Global(_) | Self::Parameter(_) | Self::Stack | Self::Loaded(_) | Self::Fresh(_)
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
    /// Whether this access is within the guaranteed extent of its fresh base.
    pub(super) fn within_fresh(self) -> bool {
        let RegionBase::Fresh(site) = self.base else { return true; };
        if self.arithmetic != AddressArithmetic::Native { return false; }
        let first = i128::from(self.offset);
        let (low, high) = match self.stride {
            None => (first, first),
            Some(Stride { step, index_bounds: Some((lo, hi)) }) => {
                let at = |i| i128::from(step).checked_mul(i128::from(i)).and_then(|d| first.checked_add(d));
                let (Some(a), Some(b)) = (at(lo), at(hi)) else { return false };
                (a.min(b), a.max(b))
            }
            Some(Stride { index_bounds: None, .. }) => return false,
        };
        low >= 0 && high <= i128::from(site.min_bytes) - i128::from(self.width.bits().div_ceil(8))
    }

    /// This access of a callee, relative to one of its entry registers, where
    /// that register holds `base`. A pointer the callee read through cells it
    /// addressed from the register stays the root: its first cell is what
    /// moves, the chain is read again from there, and the displacement from
    /// the pointer read at the last cell does not move.
    pub(super) fn at(self, base: Location) -> Option<Self> {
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
            | RegionBase::Loaded(_) | RegionBase::Fresh(_) => self.based(base),
        }
    }

    /// As [`Self::at`], where the register holds an element of a sequence.
    pub(super) fn at_element(self, element: Element) -> Option<Self> {
        match self.base {
            RegionBase::LoadedFrom(slot) => match slot.base {
                SlotBase::Register(_) => Some(Self { base: slot.moved(slot.links[0].at(slot.root()).among(element)?, None)?, ..self }),
                SlotBase::Global(_) | SlotBase::Cell(_) => Some(self),
            },
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) | RegionBase::Fresh(_) => self.among(element),
        }
    }

    /// The access at this one's displacement and index from `base`, whatever
    /// this one's own base is.
    pub(super) fn based(self, base: Location) -> Option<Self> {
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
                                | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_)) => root,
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
    pub(super) fn among(self, element: Element) -> Option<Self> {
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
            | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
        }
    }
}
