//! Bounded region sets and hulls for may-effects.

use super::address::{MemoryRegion, RegionBase, Stride};
use super::origin::MAX_BOUNDED_SPAN;
use super::summary::{CauseSet, UnknownCause};
use crate::stride::AddressArithmetic;
use ir_core::ast::Width;
use std::collections::{BTreeMap, BTreeSet};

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
pub(super) struct Span {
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

pub(super) fn extent(region: &MemoryRegion) -> Option<Span> {
    if region.arithmetic != AddressArithmetic::Native {
        return None;
    }
    let bytes = i128::from(region.width.bits().div_ceil(8));
    let (group, anchor) = match region.base {
        RegionBase::Global(address) => (Group { base: None, width: region.address_width }, i128::from(address) + i128::from(region.offset)),
        base @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_)) =>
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
pub(super) fn absorb(regions: &mut BTreeSet<MemoryRegion>, region: MemoryRegion) -> Option<bool> {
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
pub(super) fn coalesce(regions: &BTreeSet<MemoryRegion>, limit: usize) -> Option<BTreeSet<MemoryRegion>> {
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

pub(super) fn insert_region(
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
pub(super) fn insert_bounded(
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
