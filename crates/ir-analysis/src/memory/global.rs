//! Absolute may-access sets. No convex hulls: a gap in a stride is not a byte claim.
use serde::{Deserialize, Serialize};
use std::ops::Range;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GlobalRegion {
    pub start: u64,
    pub end: u64,
}

impl GlobalRegion {
    /// Physical banks and distinct bus apertures, not a single ROM-to-RAM envelope.
    pub const fn gba() -> &'static [Self] {
        &[
            Self { start: 0, end: 0x4000 },
            Self { start: 0x0200_0000, end: 0x0204_0000 },
            Self { start: 0x0300_0000, end: 0x0300_8000 },
            Self { start: 0x0400_0000, end: 0x0400_0400 },
            Self { start: 0x0500_0000, end: 0x0500_0400 },
            Self { start: 0x0600_0000, end: 0x0601_8000 },
            Self { start: 0x0700_0000, end: 0x0700_0400 },
            Self { start: 0x0800_0000, end: 0x0a00_0000 },
            Self { start: 0x0a00_0000, end: 0x0c00_0000 },
            Self { start: 0x0c00_0000, end: 0x0e00_0000 },
            Self { start: 0x0e00_0000, end: 0x0e01_0000 },
        ]
    }
    pub fn containing(regions: &[Self], address: u64) -> Option<Self> {
        let i = regions.partition_point(|r| r.start <= address).checked_sub(1)?;
        (address < regions[i].end).then_some(regions[i])
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum GlobalSpan {
    /// A half-open byte interval.
    ExactRange { start: u64, end: u64 },
    /// `count_bound` elements in increasing address order, each `width` bytes.
    StridedRange { base: u64, stride: u64, count_bound: u64, width: u16 },
    UnboundedRegion { region: GlobalRegion },
    UnknownGlobal,
}

impl GlobalSpan {
    /// `false` proves disjointness. Unknown effects intersect every nonempty query.
    pub fn may_overlap(self, bytes: Range<u64>) -> bool {
        if bytes.is_empty() { return false; }
        match self {
            Self::UnknownGlobal => true,
            Self::ExactRange { start, end } | Self::UnboundedRegion { region: GlobalRegion { start, end } } => {
                start < bytes.end && bytes.start < end
            }
            Self::StridedRange { base, stride, count_bound, width } => {
                if bytes.end <= base || stride == 0 { return stride == 0; }
                let last = ((bytes.end - 1 - base) / stride).min(count_bound.saturating_sub(1));
                base + last * stride >= bytes.start.saturating_sub(u64::from(width).saturating_sub(1))
            }
        }
    }

    fn valid(self, regions: &[GlobalRegion]) -> bool {
        let (start, end) = match self {
            Self::UnknownGlobal => return true,
            Self::UnboundedRegion { region } => return regions.binary_search(&region).is_ok(),
            Self::ExactRange { start, end } => (start, end),
            Self::StridedRange { base, stride, count_bound, width } => {
                if stride == 0 || count_bound == 0 || width == 0 { return false; }
                let Some(end) = (count_bound - 1).checked_mul(stride).and_then(|n| n.checked_add(base))
                    .and_then(|last| last.checked_add(u64::from(width))) else { return false; };
                (base, end)
            }
        };
        start < end && (regions.is_empty() || GlobalRegion::containing(regions, start).is_some_and(|r| end <= r.end))
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GlobalFootprint {
    pub reads: Vec<GlobalSpan>,
    pub writes: Vec<GlobalSpan>,
}

impl GlobalFootprint {
    /// Per direction. Overflow widens to unknown, never a silently truncated set.
    pub const LIMIT: usize = 64;

    /// The conservative closure for a body with unresolved effects.
    pub fn unknown() -> Self {
        Self { reads: vec![GlobalSpan::UnknownGlobal], writes: vec![GlobalSpan::UnknownGlobal] }
    }

    pub fn may_read(&self, bytes: Range<u64>) -> bool {
        self.reads.iter().any(|span| span.may_overlap(bytes.clone()))
    }

    pub fn may_write(&self, bytes: Range<u64>) -> bool {
        self.writes.iter().any(|span| span.may_overlap(bytes.clone()))
    }

    pub fn valid(&self, regions: &[GlobalRegion]) -> bool {
        [&self.reads, &self.writes].into_iter().all(|spans| spans.len() <= Self::LIMIT
            && spans.is_sorted_by(|a, b| a < b) && spans.iter().all(|s| s.valid(regions)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_overlap_distinguishes_stride_holes_and_unknown_scope() {
        let span = GlobalSpan::StridedRange { base: 100, stride: 8, count_bound: 3, width: 3 };
        for start in 90..125 {
            for end in start..125 {
                assert_eq!(span.may_overlap(start..end), (start..end).any(|p| [100, 108, 116].iter().any(|&a| (a..a+3).contains(&p))));
            }
        }
        let region = GlobalRegion { start: 100, end: 119 };
        let scoped = GlobalSpan::UnboundedRegion { region };
        assert!(scoped.may_overlap(99..101));
        assert!(!scoped.may_overlap(119..120));
        assert!(GlobalSpan::UnknownGlobal.may_overlap(119..120));
        assert!(span.valid(&[region]));
        assert!(!span.valid(&[GlobalRegion { end: 118, ..region }]));
    }
}
