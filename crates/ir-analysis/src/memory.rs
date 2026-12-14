//! Byte regions and structural names for conditional memory observations.
//! A definition identifies a value, not necessarily a fresh allocation.
use ir_core::{ast::{BlockId, RegId, Width}, provenance::Address};

mod global;
pub use global::{GlobalFootprint, GlobalRegion, GlobalSpan};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Interval {
    start: i64,
    end: i64,
}

impl Interval {
    /// Reject intervals that cannot be represented without native wrap.
    pub fn new(start: i64, bytes: u16, native: Width) -> Option<Self> {
        let end = start.checked_add(i64::from(bytes))?;
        let bits = native.bits();
        if bytes == 0 || !(1..=64).contains(&bits) { return None; }
        let bound = 1i128 << (bits - 1);
        (i128::from(start) >= -bound && i128::from(end) <= bound).then_some(Self { start, end })
    }

    pub fn start(self) -> i64 { self.start }
    pub fn end(self) -> i64 { self.end }
    pub fn overlaps(self, other: Self) -> bool { self.start < other.end && other.start < self.end }
}

/// Exclusive upper byte bound of all accesses derived from an entry register.
/// A returned copy requires a caller-side kill before *any* observation.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AccessExtent {
    pub register: u16,
    pub bytes: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alias: Option<u16>,
}

/// Conditional on successful, valid allocation under the named declaration.
/// `aliases` retains possibly stale register copies across a factory return;
/// they can veto another call but cannot name a new object.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Freshness {
    pub allocator: crate::Pc,
    /// Explicit provenance premise: until escape, unrelated addresses
    /// and calls cannot access this allocation, even in flat RAM.
    pub fresh_unaliased: bool,
    pub bits: u16,
    pub register: u16,
    pub min_bytes: u64,
    pub nullable: bool,
    pub aliases: u64,
    pub depth: u8,
}

impl Freshness {
    pub fn valid_for(self, abi: &arch_common::Abi<'_>) -> bool {
        self.fresh_unaliased && self.bits == abi.pointer_width.bits() && matches!(self.bits, 32 | 64)
            && self.min_bytes >= u64::from(self.bits / 8) && (self.bits == 64 || self.min_bytes <= u64::from(u32::MAX))
            && self.depth <= 8 && abi.results.contains(&RegId(self.register))
            && self.register < 64 && self.aliases & (1 << self.register) == 0
            && ![Some(abi.stack_pointer), abi.program_counter].into_iter().flatten()
                .any(|r| r.0 < 64 && self.aliases & (1 << r.0) != 0)
    }
}

/// Canonical union of statically bounded exposures. A pointer address on its
/// own is not an interval: unknown extents must invalidate isolation instead.
#[derive(Default)]
pub struct Exposures(Vec<Interval>);

impl Exposures {
    pub fn extend(&mut self, interval: Interval) { self.0.push(interval); }

    pub fn finish(&mut self) {
        self.0.sort_unstable();
        self.0.dedup_by(|next, current| {
            if next.start > current.end { return false; }
            current.end = current.end.max(next.end);
            true
        });
    }

    pub fn intersects(&self, interval: Interval) -> bool {
        let n = self.0.partition_point(|other| other.start < interval.end);
        n != 0 && self.0[n - 1].overlaps(interval)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Multiplicity { Unique, Summary }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Root {
    /// Relative to one active invocation, never exported across calls.
    Stack(Interval),
    Static(u64),
    Result(Address, BlockId, RegId),
    Stamped(u64),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Object {
    Root(Root),
    Field(Root, i64),
    Elements(Root, i64),
}

impl Object {
    pub fn multiplicity(self) -> Multiplicity {
        match self {
            Self::Root(Root::Stack(_)) => Multiplicity::Unique,
            Self::Root(_) | Self::Field(..) | Self::Elements(..) => Multiplicity::Summary,
        }
    }

    /// Only a whole, exact write to this invocation's private cell can
    /// replace its value. An overlapping partial write loses the pointer.
    pub fn replaces(self, write: Interval) -> bool {
        self.multiplicity() == Multiplicity::Unique && self == Self::Root(Root::Stack(write))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn union_is_half_open_and_unknown_extents_are_not_intervals() {
        let at = |n, bytes| Interval::new(n, bytes, Width::B64).expect("bounded interval");
        let mut set = Exposures::default();
        for item in [at(-8, 8), at(-48, 32), at(-46, 1), at(-20, 6)] { set.extend(item); }
        set.finish();
        assert!(set.intersects(at(-16, 1)));
        assert!(!set.intersects(at(-14, 6)));
        assert!(!set.intersects(at(-56, 8)));
        assert!(Interval::new(i64::MAX, 1, Width::B64).is_none());
        assert!(Interval::new(i64::from(i32::MAX), 2, Width::B32).is_none());
    }

    #[test]
    fn summary_updates_never_replace_a_family() {
        let cell = Interval::new(-16, 8, Width::B64).expect("cell");
        for root in [Root::Static(16), Root::Stamped(24)] {
            for object in [Object::Root(root), Object::Field(root, -16), Object::Elements(root, -16)] {
                assert_eq!(object.multiplicity(), Multiplicity::Summary);
                assert!(!object.replaces(cell));
            }
        }
        let local = Object::Root(Root::Stack(cell));
        assert!(local.replaces(cell));
        assert!(!local.replaces(Interval::new(-16, 4, Width::B64).expect("partial")));
    }
}
