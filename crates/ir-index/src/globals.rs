use super::{Access, AccessIndexKind, AddressArithmetic, DelegatedAccess, PublishedSummary, GlobalRegion, GlobalSpan, Index, ObjectName};
use ir_analysis::solve::Disjoint;
use std::{collections::BTreeMap, ops::Range};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Form {
    Native,
    SignExtended { word: u16, outer: i64 },
}

impl Form {
    pub(super) fn arithmetic(self) -> crate::AddressArithmetic {
        match self {
            Self::Native => crate::AddressArithmetic::Native,
            Self::SignExtended { word, outer } => crate::AddressArithmetic::SignExtended {
                word: ir_core::ast::Width::new(word).expect("validated word"), outer_offset: outer,
            },
        }
    }

    pub(super) fn validate(access: &Access) -> Result<Self, &'static str> {
        if !(1..=64).contains(&access.address_bits) || access.width == 0 {
            return Err("invalid address or access width");
        }
        if u128::from(access.base) >= 1u128 << access.address_bits {
            return Err("base outside its address space");
        }
        if access.bounds.is_some_and(|(lo, hi)| lo > hi || access.stride == 0) {
            return Err("invalid index bounds");
        }
        if access.index_kind.is_some() && access.stride == 0 {
            return Err("invalid index kind");
        }
        if let Some(upper) = access.local_guard_upper
            && (access.write || access.cell || access.stride <= 0 || !matches!(access.width, 32 | 64)
                || access.index_kind != Some(AccessIndexKind::Value) || access.source.is_none()
                || access.bounds.is_none_or(|(_, hi)| hi > upper) || upper == u64::MAX) {
            return Err("invalid local index guard evidence");
        }
        if access.cell_width.is_some_and(|width| !access.cell || width == 0) {
            return Err("invalid pointer-cell width");
        }
        match access.arithmetic {
            AddressArithmetic::Native => Ok(Self::Native),
            AddressArithmetic::SignExtended { word, outer_offset } if word.bits() < access.address_bits =>
                Ok(Self::SignExtended { word: word.bits(), outer: outer_offset }),
            AddressArithmetic::SignExtended { .. } => Err("invalid address arithmetic"),
        }
    }

    pub(super) fn coordinate(self, access: &Access, offset: i64) -> u64 {
        let sum = i128::from(access.base) + i128::from(offset);
        let full = match self {
            Self::Native => sum,
            Self::SignExtended { word, outer } => signed(sum, word) + i128::from(outer),
        };
        full.rem_euclid(1i128 << access.address_bits) as u64
    }

    /// A single monotone progression when neither modular arithmetic step wraps over the bound.
    pub(super) fn progression(self, access: &Access) -> Option<Progression> {
        let (lo, hi) = access.bounds?;
        self.interval(access, lo, hi)
    }

    fn interval(self, access: &Access, lo: u64, hi: u64) -> Option<Progression> {
        let low_base = match self {
            Self::Native => i128::from(access.base),
            Self::SignExtended { word, .. } => i128::from(access.base) % (1i128 << word),
        };
        let bias = low_base + i128::from(access.offset);
        let step = i128::from(access.stride);
        let mut a = (step * i128::from(lo)).checked_add(bias)?;
        let mut b = (step * i128::from(hi)).checked_add(bias)?;
        if let Self::SignExtended { word, outer } = self {
            let modulus = 1i128 << word;
            let shift = modulus / 2;
            if a.checked_add(shift)?.div_euclid(modulus) != b.checked_add(shift)?.div_euclid(modulus) {
                return None;
            }
            a = signed(a, word) + i128::from(outer);
            b = signed(b, word) + i128::from(outer);
        }
        let modulus = 1i128 << access.address_bits;
        if a.div_euclid(modulus) != b.div_euclid(modulus) {
            return None;
        }
        let a = a.rem_euclid(modulus) as u128;
        let b = b.rem_euclid(modulus) as u128;
        Some(Progression {
            first: a.min(b),
            last: a.max(b),
            step: u128::from(access.stride.unsigned_abs()),
            width: byte_width(access.width),
        })
    }

    /// Split at modular discontinuities before applying physical region
    /// ownership. Each monotone run can be clipped without joining the high
    /// and low ends of the address space. Bound work independently of count.
    pub(super) fn runs(self, access: &Access, mut emit: impl FnMut(Progression)) -> bool {
        let Some((mut lo, hi)) = access.bounds else { return false };
        for _ in 0..crate::GlobalFootprint::LIMIT {
            if let Some(run) = self.interval(access, lo, hi) {
                emit(run);
                return true;
            }
            let (mut last, mut upper) = (lo, hi);
            while last < upper {
                let mid = last + (upper - last).div_ceil(2);
                if self.interval(access, lo, mid).is_some() { last = mid; } else { upper = mid - 1; }
            }
            let Some(run) = self.interval(access, lo, last) else { return false };
            emit(run);
            lo = last + 1;
        }
        false
    }

    fn mapped(self, access: &Access, regions: &[GlobalRegion], policy: Projection,
        mut emit: impl FnMut(GlobalRegion, Progression)) -> bool {
        let mut project = |run: Progression, anchor| {
            if policy == Projection::Query && run.covered(regions) {
                run.emit_parts(run.regions(regions), &mut emit);
                true
            } else {
                // Incomplete accesses retain only their home-bank witnesses.
                run.split(anchor, regions, &mut emit)
            }
        };
        if let Some(full) = self.progression(access) {
            return project(full, self.coordinate(access, access.offset));
        }
        let mut covered = true;
        self.runs(access, |run| covered &= project(run, run.first as u64)) && covered
    }

    /// Test a strided access even when its coordinate wraps inside the bound.
    pub(super) fn strided_hits(self, access: &Access, point: u64) -> bool {
        self.hits(access, point, byte_width(access.width))
    }

    /// Return the single concrete start address of a singleton progression, if non-wrapping.
    pub(super) fn singleton_address(self, access: &Access) -> Option<u64> {
        self.progression(access).map(|p| p.first as u64)
    }

    /// Test whether a strided access can overlap any byte in `[start, end)`.
    /// Returns `None` if a wrapping/unbounded progression exceeds the 4096-byte scan cap.
    pub(super) fn strided_hits_range(self, access: &Access, start: u64, end: u64) -> Option<bool> {
        if start >= end { return Some(false); }
        if !access.cell && let Some(p) = self.progression(access) {
            return Some(Progression { width: byte_width(access.width), ..p }
                .intersects(&(u128::from(start)..u128::from(end))));
        }
        if end.saturating_sub(start) > 4096 {
            return None;
        }
        Some((start..end).any(|point| self.strided_hits(access, point)))
    }

    fn hits(self, access: &Access, point: u64, bytes: u128) -> bool {
        if !access.cell && let Some(p) = self.progression(access) {
            let point = u128::from(point);
            return Progression { width: bytes, ..p }.intersects(&(point..point + 1));
        }
        let (lo, hi) = access.bounds.unwrap_or((0, u64::MAX));
        let word = match self { Self::Native => access.address_bits, Self::SignExtended { word, .. } => word };
        let stride = access.stride as u64;
        let zero_bits = stride.trailing_zeros().min(u32::from(word));
        let period = 1u128 << (u32::from(word) - zero_bits);
        let divisor = 1u64 << zero_bits.min(63);
        // After removing the common powers of two, the stride is odd and has
        // an inverse modulo the period. Newton doubles the correct low bits.
        let odd = stride.checked_shr(zero_bits).unwrap_or(0);
        let mut inverse = 1u64;
        for _ in 0..6 { inverse = inverse.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inverse))); }
        let origin = (if access.cell { 0 } else { access.base }).wrapping_add_signed(access.offset);
        let max_start = (1u128 << access.address_bits) - 1;
        let word_mask = u64::MAX >> (64 - word);
        for back in 0..bytes as u64 {
            let start = if access.cell {
                point.wrapping_sub(back) & word_mask
            } else if let Some(start) = point.checked_sub(back) { start } else { break };
            if u128::from(start) > max_start { continue; }
            let target = match self {
                Self::Native => start,
                Self::SignExtended { outer, .. } => {
                    let inner = i128::from(start) - i128::from(outer);
                    if (signed(inner, word) + i128::from(outer)).rem_euclid(1i128 << access.address_bits) != i128::from(start) { continue; }
                    inner as u64
                }
            };
            let delta = target.wrapping_sub(origin) & word_mask;
            if period == 1 {
                if delta == 0 { return true; }
                continue;
            }
            if !delta.is_multiple_of(divisor) { continue; }
            let index = u128::from((delta / divisor).wrapping_mul(inverse));
            let first = u128::from(lo) + ((index + period - u128::from(lo) % period) % period);
            if first <= u128::from(hi) { return true; }
        }
        false
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MatchKind { Structural, BoundedStart, PossibleUnbounded, ByteOverlap }

impl MatchKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Structural => "structural", Self::BoundedStart => "bounded_start",
            Self::PossibleUnbounded => "possible_unbounded", Self::ByteOverlap => "byte_overlap",
        }
    }
}

/// A logical field name is not necessarily the bias of its physical address
/// expression. Borrow that expression intact, including cell storage identity.
#[derive(Clone, Copy)]
pub struct FieldCoordinate<'a> {
    access: &'a Access,
    form: Form,
}

impl<'a> FieldCoordinate<'a> {
    pub fn new(access: &'a Access) -> Result<Self, &'static str> {
        Ok(Self { access, form: Form::validate(access)? })
    }

    pub(super) fn from_parts(access: &'a Access, form: Form) -> Self { Self { access, form } }

    pub fn physical(self) -> &'a Access { self.access }
    pub fn arithmetic(self) -> crate::AddressArithmetic { self.form.arithmetic() }
    fn outer(self) -> i64 {
        match self.form { Form::Native => 0, Form::SignExtended { outer, .. } => outer }
    }

    pub fn logical_offset(self) -> i64 {
        self.access.field_offset.unwrap_or_else(|| self.access.offset.wrapping_add(self.outer()))
    }

    fn logical_start(self) -> u64 {
        // Recorded field offsets already include the outer adjustment. Undo
        // it before evaluating the inner word, just as for directory keys.
        self.form.coordinate(self.access, self.logical_offset().wrapping_sub(self.outer()))
    }

    /// Relative to the array anchor, or to the unknown loaded pointer (never
    /// the address of the cell). A byte-only hit is not a dependency start.
    pub fn classify(self, offset: i64) -> Result<Option<MatchKind>, &'static str> {
        let a = self.access;
        if a.cell && self.form != Form::Native { return Err("unknown word-truncated pointee anchor"); }
        let mask = u64::MAX >> (64 - a.address_bits);
        let point = (if a.cell { 0 } else { a.base }).wrapping_add_signed(offset) & mask;
        let zero = if a.cell { a.offset as u64 & mask } else { self.form.coordinate(a, a.offset) };
        let start = if a.stride == 0 { point == zero } else { self.form.hits(a, point, 1) };
        if start {
            let logical = if a.cell { self.logical_offset() as u64 & mask } else { self.logical_start() };
            return Ok(Some(if logical == point && (a.bounds.is_none() || a.bounds.is_some_and(|(lo, _)| lo == 0)) {
                MatchKind::Structural
            } else if a.bounds.is_some() {
                MatchKind::BoundedStart
            } else {
                MatchKind::PossibleUnbounded
            }));
        }
        let overlaps = if a.cell && a.stride == 0 {
            u128::from(point.wrapping_sub(zero) & mask) < byte_width(a.width)
        } else if a.stride == 0 { byte_range(zero, a.width).contains(&u128::from(point)) }
            else { a.width > 8 && self.form.strided_hits(a, point) };
        Ok(overlaps.then_some(MatchKind::ByteOverlap))
    }
}

fn signed(value: i128, bits: u16) -> i128 {
    let modulus = 1i128 << bits;
    let low = value.rem_euclid(modulus);
    if low >= modulus / 2 { low - modulus } else { low }
}

fn byte_width(bits: u16) -> u128 {
    u128::from(bits.div_ceil(8))
}

pub(super) fn byte_range(base: u64, width: u16) -> Range<u128> {
    let start = u128::from(base);
    // Modular address arithmetic determines the start, before byte addressing.
    start..(start + byte_width(width)).min(1u128 << 64)
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Progression {
    first: u128,
    last: u128,
    step: u128,
    width: u128,
}

impl Progression {
    pub(super) fn envelope(self) -> Range<u128> {
        self.first..(self.last + self.width).min(1u128 << 64)
    }

    /// Keep whole elements in the region of the zero-index field. The caller
    /// must account for discarded possibilities in a may-access summary.
    fn clipped(self, region: GlobalRegion) -> Option<Self> {
        let lo = self.first.max(u128::from(region.start));
        let hi = self.last.min(u128::from(region.end).checked_sub(self.width)?);
        if lo > hi { return None; }
        let first = self.first + (lo - self.first).div_ceil(self.step) * self.step;
        let last = self.first + (hi - self.first) / self.step * self.step;
        (first <= last).then_some(Self { first, last, ..self })
    }

    fn span(self) -> Option<GlobalSpan> {
        let count_bound = u64::try_from((self.last - self.first) / self.step + 1).ok()?;
        (self.last + self.width <= u128::from(u64::MAX)).then_some(GlobalSpan::StridedRange {
            base: self.first as u64, stride: self.step as u64, count_bound, width: self.width as u16 })
    }

    fn regions(self, regions: &[GlobalRegion]) -> &[GlobalRegion] {
        let range = self.envelope();
        &regions[regions.partition_point(|r| u128::from(r.end) <= range.start)
            ..regions.partition_point(|r| u128::from(r.start) < range.end)]
    }

    /// A sparse progression may jump across holes. Neither unused bytes in
    /// its hull nor the synthetic k=0 address are required to be mapped.
    pub(super) fn covered(self, regions: &[GlobalRegion]) -> bool {
        if regions.is_empty() { return true; }
        let range = self.envelope();
        let mut cursor = range.start;
        for region in self.regions(regions) {
            if self.intersects(&(cursor..u128::from(region.start))) { return false; }
            cursor = region.end.into();
        }
        !self.intersects(&(cursor..range.end))
    }

    /// Partition into whole elements and at most two partial elements per
    /// segment. Never step through a hole to assign a different bank's layout.
    /// A false return always requires top, even if a local piece was emitted.
    fn split(self, anchor: u64, regions: &[GlobalRegion], emit: impl FnMut(GlobalRegion, Self)) -> bool {
        if regions.is_empty() { return self.span().is_some(); }
        let Some(home) = GlobalRegion::containing(regions, anchor) else { return false };
        let lo = self.first.min(u128::from(anchor));
        let hi = (self.last + self.width).max(u128::from(anchor) + 1);
        let first = regions.partition_point(|r| u128::from(r.end) <= lo);
        let last = regions.partition_point(|r| u128::from(r.start) < hi);
        let range = &regions[first..last];
        let complete = range.len() <= crate::GlobalFootprint::LIMIT && u128::from(range[0].start) <= lo
            && u128::from(range[range.len() - 1].end) >= hi && range.windows(2).all(|p| p[0].end == p[1].start);
        self.emit_parts(if complete { range } else { std::slice::from_ref(&home) }, emit);
        complete
    }

    fn emit_parts(self, regions: &[GlobalRegion], mut emit: impl FnMut(GlobalRegion, Self)) {
        for &r in regions {
            let start = u128::from(r.start);
            let end = u128::from(r.end);
            let Some((a, b)) = self.overlap_inclusive(&(start..end)) else { continue };
            if self.width >= self.step && (self.first < start || self.last + self.width > end) {
                // Overlapping elements cover a continuous interval.
                emit(r, Self { first: a.into(), last: b.into(), step: 1, width: 1 });
                continue;
            }
            if let Some(whole) = self.clipped(r) { emit(r, whole); }
            for boundary in [start, end] {
                if boundary <= self.first { continue; }
                let at = (self.first + (boundary - 1 - self.first) / self.step * self.step).min(self.last);
                if at + self.width <= boundary || boundary == end && at < start { continue; }
                let part = at.max(start);
                emit(r, Self { first: part, last: part, width: (at + self.width).min(end) - part, ..self });
            }
        }
    }

    pub(super) fn intersects(self, range: &Range<u128>) -> bool {
        if range.is_empty() { return false; }
        let lo = (range.start + 1).saturating_sub(self.width).max(self.first);
        let hi = (range.end - 1).min(self.last);
        lo <= hi && self.first + (lo - self.first).div_ceil(self.step) * self.step <= hi
    }

    /// Exact inclusive `[first_byte, last_byte]` envelope of the elements of this
    /// strided progression that actually intersect `range` (never claiming untouched
    /// gaps, and exact even when `range.end == 2^64`).
    pub(super) fn overlap_inclusive(self, range: &Range<u128>) -> Option<(u64, u64)> {
        if range.start >= range.end { return None; }
        let lo = (range.start + 1).saturating_sub(self.width).max(self.first);
        let hi = (range.end - 1).min(self.last);
        if lo > hi { return None; }
        let first_elem = self.first + (lo - self.first).div_ceil(self.step) * self.step;
        if first_elem > hi { return None; }
        let last_elem = self.first + ((hi - self.first) / self.step) * self.step;
        let ov_first = first_elem.max(range.start);
        let ov_last = (last_elem + self.width - 1).min(range.end - 1);
        (ov_first <= ov_last).then_some((ov_first as u64, ov_last as u64))
    }

    /// Exact inclusive overlap `[first_byte, last_byte]` between two strided
    /// progressions (returning `None` if their elements never touch, `Err(false)` if
    /// the single pair exceeds its per-pair bound, or `Err(true)` if the shared
    /// work budget is exhausted).
    pub(super) fn overlap_progression(self, other: Self, work: &mut usize, cap: usize) -> Result<Option<(u64, u64)>, bool> {
        let env_lo = self.first.max(other.first);
        let env_hi = (self.last + self.width).min(other.last + other.width);
        if env_lo >= env_hi { return Ok(None); }
        let (a, b) = if self.step >= other.step { (self, other) } else { (other, self) };
        let hi_bound = (env_hi - 1).min(a.last);
        if hi_bound < a.first { return Ok(None); }
        let k_lo = (env_lo + 1).saturating_sub(a.width).saturating_sub(a.first).div_ceil(a.step);
        let k_hi = (hi_bound - a.first) / a.step;
        if k_lo > k_hi { return Ok(None); }
        let count = k_hi.saturating_sub(k_lo).saturating_add(1);
        if count > 4096 {
            return Err(false);
        }
        if (*work).saturating_add(count as usize) > cap {
            *work = cap.saturating_add(1);
            return Err(true);
        }
        *work += count as usize;
        let mut first = None;
        let mut last = 0u64;
        for k in k_lo..=k_hi {
            let elem_lo = a.first + k * a.step;
            let elem_hi = (elem_lo + a.width).min(1u128 << 64);
            if let Some((ov_lo, ov_hi)) = b.overlap_inclusive(&(elem_lo..elem_hi)) {
                first = Some(first.map_or(ov_lo, |f: u64| f.min(ov_lo)));
                last = last.max(ov_hi);
            }
        }
        Ok(first.map(|lo| (lo, last)))
    }
}

/// Emit the disjoint pieces of a byte access, retaining mapped tails even
/// when the first byte is outside the map. False means some bytes are lost.
pub(super) fn split_bytes(start: u64, width: u16, regions: &[GlobalRegion], mut emit: impl FnMut(u64, u64)) -> bool {
    let Some(end) = start.checked_add(u64::from(width.div_ceil(8))) else { return false };
    if regions.is_empty() { emit(start, end); return true; }
    let mut covered = 0;
    for r in &regions[regions.partition_point(|r| r.end <= start)..] {
        if r.start >= end { break; }
        let (lo, hi) = (start.max(r.start), end.min(r.end));
        emit(lo, hi);
        covered += hi - lo;
    }
    covered == end - start
}

/// Published may summaries retain the V26 bank-partition contract. Query
/// evidence can additionally resolve sparse jumps over unmapped holes.
pub(super) fn clipped(access: &Access, regions: &[GlobalRegion], mut emit: impl FnMut(GlobalSpan)) -> bool {
    let Ok(form) = Form::validate(access) else { return false };
    if access.cell { return false; }
    let start = form.coordinate(access, access.offset);
    if access.stride == 0 {
        return split_bytes(start, access.width, regions, |start, end| emit(GlobalSpan::ExactRange { start, end }));
    }
    if access.bounds.is_none() {
        if let Some(region) = GlobalRegion::containing(regions, start) { emit(GlobalSpan::UnboundedRegion { region }); }
        return false;
    }
    if regions.is_empty() {
        let mut covered = true;
        return form.runs(access, |run| {
            if let Some(span) = run.span() { emit(span); } else { covered = false; }
        }) && covered;
    }
    form.mapped(access, regions, Projection::Published, |_, part| emit(part.span().expect("bounded mapped progression")))
}

impl Access {
    /// Visit the statically placeable byte intervals of this access, without
    /// asserting completeness. Unbounded and loaded-pointer addresses are not
    /// concrete intervals. Use the function footprint when completeness matters.
    pub fn visit_absolute_spans(&self, emit: impl FnMut(GlobalSpan)) {
        clipped(self, &[], emit);
    }
}

pub(super) fn intersects(left: &Range<u128>, right: &Range<u128>) -> bool {
    !left.is_empty() && !right.is_empty() && left.start < right.end && right.start < left.end
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Extent(pub u64, pub u64);

impl Extent {
    pub(super) fn clipped(self, regions: &[GlobalRegion]) -> Option<Self> {
        if regions.is_empty() { return Some(self); }
        let region = GlobalRegion::containing(regions, self.0)?;
        Some(Self(self.0, self.1.min(region.end - self.0)))
    }

    pub(super) fn bytes(self) -> Range<u128> {
        u128::from(self.0)..(u128::from(self.0) + u128::from(self.1.max(1)))
    }
}

/// Interval lookup without assuming that ELF symbols form a disjoint partition.
struct Symbols {
    keys: Vec<Extent>,
    coverage: Vec<Extent>,
    max_end: Vec<u128>,
}

impl Symbols {
    fn new(objects: &[ObjectName], regions: &[GlobalRegion]) -> Self {
        let mut keys: Vec<_> = objects.iter().map(|o| Extent(o.base, o.size))
            .filter(|key| key.clipped(regions).is_some()).collect();
        keys.sort_unstable();
        keys.dedup();
        let mut max = 0;
        let coverage: Vec<_> = keys.iter().filter_map(|&key| key.clipped(regions)).collect();
        let max_end = coverage
            .iter()
            .map(|&key| {
                max = max.max(key.bytes().end);
                max
            })
            .collect();
        Self { keys, coverage, max_end }
    }

    fn unique(&self, addr: u64) -> Option<Extent> {
        let point = u128::from(addr);
        let start = self.max_end.partition_point(|&end| end <= point);
        let end = self.keys.partition_point(|key| key.0 <= addr);
        let mut candidates = (start..end).filter(|&i| self.coverage[i].bytes().end > point).map(|i| self.keys[i]);
        let first = candidates.next()?;
        candidates.next().is_none().then_some(first)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Cell(pub u64, pub u16, pub u16);

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub(super) enum Coverage { Mapped, Partial, Unmapped }

impl Cell {
    pub(super) fn of(a: &Access) -> Self {
        Self(a.base, a.cell_width.unwrap_or(a.address_bits), a.address_bits)
    }

    pub(super) fn storage(self) -> Range<u128> {
        byte_range(self.0, self.1)
    }

    pub(super) fn coverage(self, regions: &[GlobalRegion]) -> Coverage {
        if regions.is_empty() { return Coverage::Mapped; }
        let start = u128::from(self.0);
        let end = start + byte_width(self.1);
        let mut mapped = 0;
        for r in &regions[regions.partition_point(|r| r.end <= self.0)..] {
            if u128::from(r.start) >= end { break; }
            mapped += end.min(u128::from(r.end)) - start.max(u128::from(r.start));
        }
        if mapped == 0 { Coverage::Unmapped }
        else if mapped == end - start { Coverage::Mapped }
        else { Coverage::Partial }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Coordinate {
    Cell(Cell),
    Direct { start: u64 },
    Table { zero: u64, field: u64, table: u64 },
}

pub(super) struct Observation<'a> {
    pub(super) function: &'a PublishedSummary,
    pub(super) access: &'a Access,
    pub(super) via_call: Option<&'a DelegatedAccess>,
    pub(super) coordinate: Coordinate,
    form: Form,
    pub(super) region: Option<GlobalRegion>,
    projection: Option<Progression>,
}

impl Observation<'_> {
    pub(super) fn field_coordinate(&self) -> FieldCoordinate<'_> {
        FieldCoordinate { access: self.access, form: self.form }
    }

    pub(super) fn bytes(&self) -> Option<Range<u128>> {
        match self.coordinate {
            Coordinate::Direct { start } => {
                let original = self.form.coordinate(self.access, self.access.offset);
                let mut bytes = byte_range(original, self.access.width);
                bytes.start = u128::from(start);
                if let Some(region) = self.region { bytes.end = bytes.end.min(region.end.into()); }
                Some(bytes)
            }
            Coordinate::Cell(_) | Coordinate::Table { .. } => None,
        }
    }

    pub(super) fn progression(&self) -> Option<Progression> {
        self.projection
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Field {
    pub(super) stride: i64,
    /// A nonzero-stride absolute table has a zero-index grouping origin, not a byte claim.
    pub(super) table: Option<u64>,
    pub(super) offset: i128,
    pub(super) width: u16,
}

pub(super) struct Layout<'a> {
    pub(super) base: u64,
    /// Original symbol key; the physical extent below may be shorter.
    pub(super) identity: Option<Extent>,
    pub(super) extent: Option<Extent>,
    pub(super) cell: Option<Cell>,
    pub(super) cell_coverage: Coverage,
    pub(super) anchors: Vec<u64>,
    pub(super) direct_bytes: Vec<Range<u128>>,
    pub(super) fields: BTreeMap<Field, Vec<Observation<'a>>>,
}

#[derive(serde::Serialize)]
pub(super) struct Counts {
    pub observed_globals: usize,
    pub pointer_cells: usize,
    pub delegated_pointer_cells: usize,
    pub unmapped_pointer_cells: usize,
    pub strided_tables: usize,
}

pub(super) fn counts(layouts:&[Layout<'_>]) -> Counts {
    let mut counts = Counts { observed_globals: 0, pointer_cells: 0, delegated_pointer_cells: 0, unmapped_pointer_cells: 0, strided_tables: 0 };
    for layout in layouts {
        // The V26 certificate includes the exact --stats census of *all*
        // recorded observations. Count unmapped cells separately, not instead.
        counts.unmapped_pointer_cells += usize::from(layout.cell_coverage != Coverage::Mapped);
        if layout.cell.is_some() {
            counts.pointer_cells += usize::from(layout.observations().any(|site| site.via_call.is_none()));
            counts.delegated_pointer_cells += usize::from(layout.observations().any(|site| site.via_call.is_some()));
        } else {
            counts.observed_globals += usize::from(!layout.fields.is_empty());
        }
        let mut last = None;
        counts.strided_tables += layout.fields.keys()
            .filter(|f| f.stride != 0 && last.replace((f.stride, f.table)) != Some((f.stride, f.table))).count();
    }
    counts
}

impl<'a> Layout<'a> {
    fn new(base: u64, extent: Option<Extent>, cell: Option<Cell>) -> Self {
        Self { base, identity: extent, extent, cell, cell_coverage: Coverage::Mapped, anchors: vec![base], direct_bytes: Vec::new(), fields: BTreeMap::new() }
    }

    fn add(&mut self, site: Observation<'a>) {
        let access = site.access;
        if self.cell.is_none() {
            let anchor = site.form.coordinate(access, 0);
            if site.region.is_none_or(|r| (r.start..r.end).contains(&anchor)) { self.anchors.push(anchor); }
        }
        let (table, offset) = match site.coordinate {
            Coordinate::Cell(_) => (None, i128::from(access.field_offset.unwrap_or(access.offset))),
            Coordinate::Direct { start } => (None, i128::from(start) - i128::from(self.base)),
            Coordinate::Table { field, table, .. } => (Some(table), i128::from(field) - i128::from(table)),
        };
        if let Some(bytes) = site.bytes() {
            self.direct_bytes.push(bytes);
        }
        self.fields.entry(Field { stride: access.stride, table, offset, width: access.width }).or_default().push(site);
    }

    pub(super) fn observations(&self) -> impl Iterator<Item = &Observation<'a>> {
        self.fields.values().flatten()
    }

    pub(super) fn coordinate_matches(&self, range: &Range<u128>) -> bool {
        let point = u128::from(self.base);
        range.contains(&point)
            || self.anchors.iter().any(|&anchor| range.contains(&u128::from(anchor)))
            || self.extent.is_some_and(|extent| intersects(&extent.bytes(), range))
            || self.cell.is_some_and(|cell| intersects(&cell.storage(), range))
            || self.direct_bytes.iter().any(|bytes| intersects(bytes, range))
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Projection { Published, Query }

/// The exact --stats census is signed by the archive and cached in QIDX.
pub(super) fn census_layouts(index: &Index) -> Result<Vec<Layout<'_>>, String> {
    build(index, Projection::Published).map(|p| p.0)
}

pub(super) fn synthesize(index: &Index) -> Result<Vec<Layout<'_>>, String> {
    audit_layouts(index).map(|p| p.0)
}

pub(super) fn audit_layouts(index: &Index) -> Result<(Vec<Layout<'_>>, usize), String> {
    build(index, Projection::Query)
}

fn build(index: &Index, policy: Projection) -> Result<(Vec<Layout<'_>>, usize), String> {
    let mut incomplete = 0;
    let regions = &index.header.semantic_contract.memory_regions;
    let region_at = |address| GlobalRegion::containing(regions, address);
    let symbols = Symbols::new(&index.objects, regions);
    let mut groups = BTreeMap::new();
    for &key in &symbols.keys {
        groups.insert(key, Layout::new(key.0, Some(key), None));
    }
    let mut cells = BTreeMap::new();
    let mut absolute = Vec::new();
    let mut functions: Vec<_> = index.functions.iter().collect();
    functions.sort_unstable_by_key(|f| f.entry);
    for function in functions {
        // A delegated witness has the geometry of a local access: only its
        // `via_call` mark distinguishes the callee's operation from the caller's.
        let local = function.local().accesses.iter().map(|access| (access, None));
        let delegated = function.local().delegated_accesses.iter().map(|delegated| (&delegated.access, Some(delegated)));
        for (access, via_call) in local.chain(delegated) {
            let what = if via_call.is_some() { "delegated access" } else { "access" };
            let form = Form::validate(access).map_err(|e| format!("{what} in {}: {e}", function.entry))?;
            let coordinate = if access.cell {
                Coordinate::Cell(Cell::of(access))
            } else if access.stride == 0 {
                Coordinate::Direct { start: form.coordinate(access, access.offset) }
            } else {
                let zero = form.coordinate(access, access.offset);
                // A bias (e.g. a signed index cast to unsigned) can put the
                // synthetic zero outside every mapping. It is not a layout
                // spanning the gap. The may-summary retains UnknownGlobal.
                let field = match (policy, access.field_offset) {
                    (_, None) => zero,
                    (Projection::Published, Some(offset)) => form.coordinate(access, offset),
                    (Projection::Query, Some(_)) => FieldCoordinate::from_parts(access, form).logical_start(),
                };
                let field = if region_at(field) == region_at(zero) { field } else { zero };
                if access.bounds.is_none() {
                    incomplete += 1;
                    if !regions.is_empty() && region_at(zero).is_none() { continue; }
                }
                Coordinate::Table { zero, field, table: field }
            };
            let region = region_at(match coordinate {
                Coordinate::Direct { start } => start, Coordinate::Table { zero, .. } => zero, Coordinate::Cell(cell) => cell.0,
            });
            let site = Observation { function, access, via_call, coordinate, form, region, projection: None };
            match coordinate {
                Coordinate::Cell(cell) => {
                    let layout = cells.entry(cell).or_insert_with(|| {
                        let mut layout = Layout::new(cell.0, symbols.unique(cell.0), Some(cell));
                        layout.cell_coverage = cell.coverage(regions);
                        layout
                    });
                    incomplete += usize::from(layout.cell_coverage != Coverage::Mapped);
                    layout.add(site);
                }
                Coordinate::Direct { start } => {
                    let mut add = |part, _| {
                        let piece = Observation { coordinate: Coordinate::Direct { start: part }, region: region_at(part), ..site };
                        if let Some(key) = symbols.unique(part) {
                            groups.get_mut(&key).expect("symbol group").add(piece);
                        } else {
                            absolute.push((None, piece));
                        }
                    };
                    if regions.is_empty() { add(start, 0); }
                    else { incomplete += usize::from(!split_bytes(start, access.width, regions, &mut add)); }
                }
                Coordinate::Table { zero, field, .. } => {
                    if access.bounds.is_some() && !regions.is_empty() {
                        let covered = form.mapped(access, regions, policy, |r, part| {
                            let (zero, field) = if Some(r) == region { (zero, field) } else { (part.first as u64, part.first as u64) };
                            let coordinate = Coordinate::Table { zero, field, table: field };
                            absolute.push((symbols.unique(field), Observation {
                                coordinate, projection: Some(part), region: Some(r), ..site }));
                        });
                        incomplete += usize::from(!covered);
                    } else { absolute.push((symbols.unique(field), Observation { projection: form.progression(access), ..site })); }
                }
            }
        }
    }

    let mut sets = Disjoint::new(absolute.len());
    let mut bases = BTreeMap::new();
    let mut direct = Vec::new();
    let mut tables = Vec::new();
    for (n, &(owner, ref site)) in absolute.iter().enumerate() {
        let bits = site.access.address_bits;
        if owner.is_none() {
            let actual = match site.coordinate {
                Coordinate::Direct { start } => start,
                Coordinate::Table { field, .. } => field,
                Coordinate::Cell(_) => unreachable!(),
            };
            // Do not join unlabeled layouts via a coordinate already anchored by ELF.
            for addr in [actual, site.form.coordinate(site.access, 0)] {
                if region_at(addr) == site.region && symbols.unique(addr).is_none()
                    && let Some(previous) = bases.insert((bits, addr), n) {
                    sets.join(previous, n);
                }
            }
        }
        match site.coordinate {
            Coordinate::Direct { start } => direct.push(((bits, site.region), start, n)),
            Coordinate::Table { field, .. } => tables.push((owner, (bits, site.region), site.form, site.access.stride, field, n)),
            Coordinate::Cell(_) => unreachable!(),
        }
    }
    direct.sort_unstable();
    let mut active = None;
    for (bits, start, n) in direct {
        let end = absolute[n].1.bytes().expect("direct access span").end;
        active = match active {
            Some((other_bits, other, other_end)) if bits == other_bits && u128::from(start) <= other_end => {
                sets.join(n, other);
                Some((bits, other, end.max(other_end)))
            }
            _ => Some((bits, n, end)),
        };
    }
    tables.sort_unstable();
    let mut active = None;
    for (owner, bits, form, stride, field, n) in tables {
        let magnitude = stride.unsigned_abs();
        let key = (bits, form, stride);
        let table = if let Some(Extent(base, _)) = owner {
            base + (field - base) / magnitude * magnitude
        } else if let Some((other, first, member)) = active
            && key == other && field - first < magnitude
        {
            sets.join(n, member);
            first
        } else {
            active = Some((key, field, n));
            field
        };
        if let Coordinate::Table { table: origin, .. } = &mut absolute[n].1.coordinate {
            *origin = table;
        }
    }

    // Choose the minimum observed coordinate in each unlabeled component, not a
    // low arithmetic anchor, as the displayed origin of the component.
    let mut unlabelled = BTreeMap::<_, Layout<'_>>::new();
    for (n, (owner, site)) in absolute.iter().enumerate() {
        if owner.is_none() {
            let start = match site.coordinate {
                Coordinate::Direct { start } => start,
                Coordinate::Table { table, .. } => table,
                Coordinate::Cell(_) => unreachable!(),
            };
            let layout = unlabelled.entry(sets.find(n)).or_insert_with(|| Layout::new(start, None, None));
            layout.base = layout.base.min(start);
        }
    }
    for (n, (owner, site)) in absolute.into_iter().enumerate() {
        if let Some(owner) = owner {
            groups.get_mut(&owner).expect("symbol group").add(site);
        } else {
            unlabelled.get_mut(&sets.find(n)).expect("unlabelled group").add(site);
        }
    }
    let mut layouts: Vec<_> = groups.into_values().chain(cells.into_values()).chain(unlabelled.into_values()).collect();
    for layout in &mut layouts {
        layout.extent = layout.identity.and_then(|key| key.clipped(regions));
        layout.anchors.sort_unstable();
        layout.anchors.dedup();
        layout.direct_bytes.sort_unstable_by_key(|span| (span.start, span.end));
        let mut kept = 0;
        for n in 0..layout.direct_bytes.len() {
            if kept > 0 && layout.direct_bytes[n].start <= layout.direct_bytes[kept - 1].end {
                layout.direct_bytes[kept - 1].end = layout.direct_bytes[kept - 1].end.max(layout.direct_bytes[n].end);
            } else {
                layout.direct_bytes.swap(n, kept);
                kept += 1;
            }
        }
        layout.direct_bytes.truncate(kept);
        for sites in layout.fields.values_mut() {
            sites.sort_unstable_by_key(|site| (site.function.entry, site.access, site.via_call));
        }
    }
    layouts.sort_by_key(|layout| (layout.base, layout.cell, layout.extent));
    Ok((layouts, incomplete))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_storage_never_moves_relative_pointee_bytes() {
        for base in [0, 0x1000, 0x2000, u64::MAX - 7] {
            for stride in [0, 16, -16] {
                for offset in [-0x1001, -1, 0, 1] {
                    let a = Access { base, cell: true, offset, stride, width: 16, address_bits: 64,
                        bounds: (stride != 0).then_some((0, 2)), ..Default::default() };
                    let c = FieldCoordinate::new(&a).expect("native displacement");
                    for delta in -33..=33 {
                        let expected = if delta == 0 { Some(MatchKind::Structural) }
                            else if [stride, 2 * stride].contains(&delta) { Some(MatchKind::BoundedStart) }
                            else if [1, stride + 1, 2 * stride + 1].contains(&delta) { Some(MatchKind::ByteOverlap) }
                            else { None };
                        assert_eq!(c.classify(offset + delta), Ok(expected), "{a:?} delta={delta}");
                    }
                }
            }
        }
    }

    #[test]
    fn recorded_word_field_already_contains_outer_adjustment() -> Result<(), String> {
        let a = Access { base: 0x7fff_fffc, stride: 8, offset: 4, field_offset: Some(12), width: 16,
            address_bits: 64, arithmetic: AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 8 },
            ..Default::default() };
        let expected = 0xffff_ffff_8000_0008u64;
        let c = FieldCoordinate::new(&a)?;
        assert_eq!(c.classify(expected.wrapping_sub(a.base) as i64)?, Some(MatchKind::Structural));
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_local().accesses = vec![a];
            fixture
        }], ..Default::default() };
        assert_eq!(synthesize(&index)?[0].base, expected);
        Ok(())
    }

    #[test]
    fn seeded_field_geometry_matches_enumeration_and_gcd() {
        let mut seed = 0x37a9_10d4_b651_008bu64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for bits in [4u16, 5, 6, 32, 64] {
            let mask = u64::MAX >> (64 - bits);
            for case in 0..96 {
                let word = if case & 1 == 0 { bits } else { bits / 2 };
                let sign = 1u64 << (word - 1);
                let base = [0, sign - 1, sign, mask, next() & mask][case % 5];
                let outer = if word == bits { 0 } else { next() as i64 };
                let bias = (next() % 17) as i64 - 8;
                let stride = [1, -3, 4, -8, 88, i64::MIN, next() as i64 | 1][case % 7];
                let arithmetic = if word == bits { AddressArithmetic::Native } else {
                    AddressArithmetic::SignExtended { word: ir_core::ast::Width::new(word).expect("valid word"), outer_offset: outer }
                };
                let start = |k: u64| {
                    let raw = base.wrapping_add_signed(bias).wrapping_add(k.wrapping_mul(stride as u64));
                    let signed = ((raw << (64 - word)) as i64 >> (64 - word)) as u64;
                    signed.wrapping_add_signed(outer) & mask
                };
                let lo = if case % 3 == 0 { 0 } else { next() % 9 };
                let hi = lo + 7;
                for bounds in [Some((lo, hi)), None] {
                    let access = Access { base, offset: bias, stride, bounds, width: 24, address_bits: bits,
                        field_offset: (case % 3 != 0).then_some(bias.wrapping_add(outer)),
                        arithmetic, ..Default::default() };
                    let coordinate = FieldCoordinate::new(&access).expect("valid coordinate");
                    // Exhaust all starts and all query points for small words.
                    // On wide words use an independent gcd/residue test.
                    let contains = |p: u64| {
                        if p > mask { return false; }
                        if let Some((lo, hi)) = bounds { return (lo..=hi).any(|k| start(k) == p); }
                        let raw = p.wrapping_sub_signed(outer);
                        let signed = ((raw << (64 - word)) as i64 >> (64 - word)) as u64;
                        let gcd = 1u128 << stride.trailing_zeros().min(u32::from(word));
                        let residue = signed.wrapping_add_signed(outer) & mask == p
                            && u128::from(raw.wrapping_sub(base.wrapping_add_signed(bias))).is_multiple_of(gcd);
                        if bits <= 6 { assert_eq!(residue, (0..=mask).any(|k| start(k) == p)); }
                        residue
                    };
                    let check = |point: u64| {
                        let expected = if contains(point) {
                            Some(if point == start(0) && bounds.is_none_or(|(lo,_)| lo == 0) { MatchKind::Structural }
                                else if bounds.is_some() { MatchKind::BoundedStart } else { MatchKind::PossibleUnbounded })
                        } else if (1..=2).any(|n| point.checked_sub(n).is_some_and(contains)) {
                            Some(MatchKind::ByteOverlap)
                        } else { None };
                        assert_eq!(coordinate.classify(point.wrapping_sub(base) as i64), Ok(expected),
                            "point={point:#x} {access:?}");
                    };
                    if bits <= 6 { (0..=mask).for_each(check); }
                    else {
                        for k in [0, lo, hi, hi + 1, u64::MAX] {
                            for n in 0..=3 { check(start(k).wrapping_add(n) & mask); }
                        }
                        check(next() & mask);
                    }
                }
            }
        }
    }
}
