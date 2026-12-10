//! Address origins and their bounded progression lattice.

use super::address::{MemoryRegion, RegionBase, Stride};
use super::summary::{CauseSet, UnknownCause};
use crate::stride::AddressArithmetic;
use crate::value::AbsVal;
use ir_core::ast::Width;

/// Where a value came from, as an address form. With `step == 0` it is one
/// exact displacement from `base`. Otherwise it is some member of the
/// progression `base + offset + step * k`, over every integer `k` or, with
/// `bounds`, over the unsigned `k` they include, the sum taken where the
/// arithmetic takes its inner sum (natively modulo `width`, or in the low
/// word before the sign extension): a description of every value the SSA
/// value can hold, with no extent. A global base keeps its displacement
/// folded into the address, as regions do.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Location {
    pub(super) base: RegionBase,
    pub(super) offset: i64,
    pub(super) arithmetic: AddressArithmetic,
    pub(super) width: Width,
    pub(super) step: u64,
    /// Inclusive bounds on `k`; only with a nonzero `step`, counting in its
    /// own direction.
    pub(super) bounds: Option<(u64, u64)>,
}

/// Bytes a bounded progression may span: past it a bound says too little
/// about where an index lands to be worth keeping.
pub(super) const MAX_BOUNDED_SPAN: u64 = 1 << 16;

/// A call argument whose value is one element address of a strided sequence:
/// the address form of a [`MemoryRegion`] with an index term, without an
/// access. SSA propagation keeps exact single displacements only.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Element {
    pub(super) base: RegionBase,
    pub(super) offset: i64,
    pub(super) arithmetic: AddressArithmetic,
    pub(super) width: Width,
    pub(super) stride: Stride,
}

/// Members an [`Origins`] holds before it is given up.
pub(super) const MAX_ORIGINS: usize = 4;
/// From here up a constant is the size of an address. Zero is kept apart
/// from one: the two as one progression would be the multiples of that
/// address, a residue no access is at.
pub(super) const ADDRESS_SIZED: u64 = 1 << 16;

/// Where a value came from when no one [`Location`] holds every case: it is
/// at one of these, with no claim which. Sorted, of one width, at most
/// [`MAX_ORIGINS`], and no member holds another.
#[derive(Clone, Copy, Debug)]
pub(super) struct Origins {
    members: [Location; MAX_ORIGINS],
    pub(super) len: u8,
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
    pub(super) fn as_slice(&self) -> &[Location] {
        &self.members[..usize::from(self.len)]
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = Location> + '_ {
        self.as_slice().iter().copied()
    }

    pub(super) fn width(&self) -> Width {
        self.members[0].width
    }

    /// The location, when there is only one.
    pub(super) fn single(self) -> Option<Location> {
        (self.len == 1).then_some(self.members[0])
    }

    pub(super) fn constant(self) -> Option<u64> {
        self.single()?.constant()
    }

    /// Zero and an address-sized constant: never widened into one progression.
    fn apart(a: Location, b: Location) -> bool {
        let null = |loc: Location| loc.constant() == Some(0);
        let address = |loc: Location| matches!(loc.base, RegionBase::Global(at) if at >= ADDRESS_SIZED)
            || matches!(loc.base, RegionBase::Fresh(_));
        (null(a) && address(b)) || (null(b) && address(a))
    }

    /// With one more possibility. A member that holds it, or that it holds,
    /// takes it in. With `widen`, so does any member one progression has in
    /// common with it: that is what ends a loop. Otherwise the two stay
    /// apart until there is no room; then try bounded same-base hulls before
    /// dropping bounds.
    pub(super) fn with(self, loc: Location, widen: bool) -> Result<Self, UnknownCause> {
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

    pub(super) fn join(self, other: Self, widen: bool) -> Result<Self, UnknownCause> {
        other.iter().try_fold(self, |set, loc| set.with(loc, widen))
    }

    pub(super) fn collect(mut locations: impl Iterator<Item = Result<Location, UnknownCause>>) -> Result<Self, UnknownCause> {
        let first: Self = locations.next().ok_or(UnknownCause::NonAffineAddress)??.into();
        locations.try_fold(first, |set, loc| set.with(loc?, false))
    }

    /// Every member through `f`; open when one has no image.
    pub(super) fn map(self, f: impl Fn(Location) -> Option<Location>) -> Result<Self, UnknownCause> {
        Self::collect(self.iter().map(|loc| f(loc).ok_or(UnknownCause::NonAffineAddress)))
    }

    /// Every pairing of a member with one of `other` through `f`.
    pub(super) fn pairs(self, other: Self, f: impl Fn(Location, Location) -> Option<Location>) -> Result<Self, UnknownCause> {
        Self::collect(self.iter().flat_map(|a| other.iter().map(move |b| (a, b)))
            .map(|(a, b)| f(a, b).ok_or(UnknownCause::NonAffineAddress)))
    }

    /// Without the constants that `value`, a bound on the same value at some
    /// point, rules out there. `None` when nothing is left: the point is
    /// unreachable, or these were never the origins of that value.
    pub(super) fn within(self, value: AbsVal) -> Option<Self> {
        if value.width() != self.width() {
            return Some(self);
        }
        Self::collect(self.iter().filter(|loc| {
            loc.constant().is_none_or(|constant| value.contains(constant))
                && !(matches!(loc.base, RegionBase::Fresh(_)) && loc.offset == 0 && loc.step == 0
                    && value.unsigned() == Some((0, 0)))
        }).map(Ok)).ok()
    }
}

/// One fresh base, optionally or zero. Distinct births never collapse to
/// one location, even when their extents or payloads are equal.
pub(super) fn fresh_origin(origins: Origins) -> Option<(Location, bool)> {
    let mut fresh = None;
    let mut nullable = false;
    for at in origins.iter() {
        if at.constant() == Some(0) { nullable = true; }
        else if at.step == 0 && at.arithmetic == AddressArithmetic::Native
            && matches!(at.base, RegionBase::Fresh(_)) && fresh.is_none() { fresh = Some(at); }
        else { return None; }
    }
    Some((fresh?, nullable))
}

/// Keep explicit provenance for a lost origin; an ordinary unsupported
/// expression gets the fallback only if a memory access actually needs it.
pub(super) fn note_loss(result: Result<Origins, UnknownCause>, loss: &mut CauseSet) -> Option<Origins> {
    result.map_err(|cause| {
        if cause != UnknownCause::NonAffineAddress { loss.insert(cause); }
    }).ok()
}

pub(super) fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits())
}

pub(super) fn signed(width: Width, value: u64) -> i64 {
    let shift = 64 - width.bits();
    ((value << shift) as i64) >> shift
}

pub(super) fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// A progression's step in `width`: the multiples of a step and of its
/// negation are the same set, so the smaller magnitude names it. Zero if the
/// step vanishes in that width.
pub(super) fn step_in(width: Width, step: u64) -> u64 {
    let step = step & mask(width);
    step.min(step.wrapping_neg() & mask(width))
}

impl Location {
    pub(super) fn new(base: RegionBase, width: Width) -> Self {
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
    pub(super) fn multiples(width: Width, factor: u64) -> Option<Self> {
        let step = step_in(width, factor);
        match step {
            0 => Some(Self::new(RegionBase::Global(0), width)),
            1 => None,
            _ => Some(Self { step, ..Self::new(RegionBase::Global(0), width) }),
        }
    }

    pub(super) fn constant(self) -> Option<u64> {
        match self.base {
            RegionBase::Global(address) if self.step == 0 => Some(address),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
        }
    }

    pub(super) fn shift(self, amount: i64) -> Self {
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
    pub(super) fn scale(self, factor: u64) -> Option<Self> {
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
    pub(super) fn bounded_span(self) -> Option<(u64, u64)> {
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
    pub(super) fn bounded_shift(self, start: u64, span: u64, step: u64) -> Option<Self> {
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
            | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => (word_mask >> 1).wrapping_sub(loc.offset as u64),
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
    pub(super) fn sum(self, other: Self) -> Option<Self> {
        let absolute = |loc: Self| match loc.base {
            RegionBase::Global(address) if loc.arithmetic == AddressArithmetic::Native => Some(address),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack
            | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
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
    pub(super) fn plus_range(self, value: AbsVal, subtract: bool) -> Option<Self> {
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
    pub(super) fn finite_relative_hull(self, other: Self) -> Option<Self> {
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
    pub(super) fn join(self, other: Self, bounded: bool) -> Option<Self> {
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
                | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_), _) => return None,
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
                | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_)) => base,
        };
        let offset = if matches!(base, RegionBase::Global(_)) { self.offset } else { signed(self.width, low as u64) };
        Some(Self { base, offset, step, bounds: Some((0, count)), ..self })
    }

    pub(super) fn truncate(self, width: Width) -> Option<Self> {
        if width == self.width {
            return Some(self);
        }
        if width > self.width || matches!(self.base, RegionBase::Fresh(_)) {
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

    pub(super) fn sign_extend(self, width: Width) -> Option<Self> {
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
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Fresh(_) => None,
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
    pub(super) fn region(self, width: Width, stride: Option<Stride>) -> MemoryRegion {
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
    pub(super) fn access(self, width: Width) -> MemoryRegion {
        if self.step == 0 {
            return self.region(width, None);
        }
        let Element { base, offset, arithmetic, width: address_width, stride } = self.element();
        MemoryRegion { base, offset, arithmetic, address_width, width, stride: Some(stride) }
    }

    /// A progression as the element address of a strided sequence.
    pub(super) fn element(self) -> Element {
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
    pub(super) fn of(region: MemoryRegion) -> Self {
        let step = region.stride.map_or(0, |stride| step_in(region.address_width, stride.step as u64));
        let bounds = region.stride.and_then(|stride| stride.index_bounds)
            .filter(|_| step != 0 && region.stride.is_some_and(|stride| stride.step > 0 && stride.step as u64 == step));
        Self { base: region.base, offset: region.offset, arithmetic: region.arithmetic, width: region.address_width, step, bounds }
    }

    /// This exact location, relative to a register, once that register holds
    /// the exact location `base`.
    pub(super) fn at(self, base: Self) -> Option<Self> {
        if self.step != 0 || base.step != 0 {
            return None;
        }
        let region = self.region(Width::B8, None).at(base)?;
        Some(Self { base: region.base, offset: region.offset, arithmetic: region.arithmetic, width: region.address_width, step: 0, bounds: None })
    }

    /// A progression whose constant anchor is below its step: a residue of
    /// scaling, not an address anything was based at.
    pub(super) fn residue(self) -> bool {
        match (self.base, self.arithmetic) {
            (RegionBase::Global(address), AddressArithmetic::Native) => address < self.step,
            (RegionBase::Global(address), AddressArithmetic::SignExtended { word, .. }) => address & mask(word) < self.step,
            (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_)
                | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_), _) => false,
        }
    }
}
