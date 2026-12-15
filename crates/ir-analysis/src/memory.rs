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

/// One pointer-sized publication. For a buffer, `cell` is the address
/// of the captured cursor, not the element or the enclosing data section.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Publication {
    pub cell: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub buffer_offset: Option<u16>,
    pub writer: crate::Pc,
    pub block: u32,
    pub instruction: usize,
    pub bits: u16,
    pub store: crate::Pc,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Preservation {
    DisjointGlobals,
    CheckedElementUses,
    /// The only global-top contributor is an unlisted ABI stack access
    /// (including the machine return word). Recheck every access in L1.
    CheckedFrameUses,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreservationStep {
    pub caller: crate::Pc,
    pub source: crate::Pc,
    pub block: u32,
    pub callee: crate::Pc,
    /// Number of publications in scope on entry to this call.
    pub regions: u8,
    pub basis: Preservation,
}

/// A failed or overflowing proof is discarded, never truncated. Insertion
/// order is significant: each check refers to a prefix of the publications.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfinedEscape {
    /// Conditional, not inferred from a global footprint: publication does
    /// not enable independent numeric access to the allocation. Only derived
    /// pointers (including reloads from these cells) can reach its bytes.
    pub derived_access_only_through_load: bool,
    pub publications: Vec<Publication>,
    pub slots_preserved: Vec<i64>,
    pub calls: Vec<PreservationStep>,
}

impl ConfinedEscape {
    pub fn valid_scope(publications: &[Publication], bits: u16, calls: &[PreservationStep]) -> bool {
        let bytes = u64::from(bits / 8);
        let buffer = publications.iter().any(|p| p.buffer_offset.is_some());
        matches!(bits, 32 | 64) && (1..=Self::MAX_REGIONS).contains(&publications.len())
            && publications.iter().enumerate().all(|(i, p)| p.cell != 0 && p.cell.is_multiple_of(bytes)
                && p.cell.checked_add(bytes).is_some_and(|end| bits == 64 || end <= 1 << 32)
                && p.buffer_offset.is_none_or(|off| publications.len() == 1 && u64::from(off).is_multiple_of(bytes))
                && p.bits == bits && p.writer.0 == p.store.0 && !publications[..i].iter().any(|q| q.cell == p.cell))
            && calls.len() <= Self::MAX_CALLS && calls.is_sorted_by_key(|s| s.regions)
            && calls.iter().all(|s| s.source.0 == s.caller.0 && (1..=publications.len()).contains(&usize::from(s.regions))
                && (!buffer || s.basis == Preservation::CheckedElementUses))
    }

    pub const MAX_REGIONS: usize = 4;
    pub const MAX_CALLS: usize = 8;

    /// Export admission may discard tables, but cannot change a publication
    /// or omit, insert or permute a call on the way to the return.
    pub fn projects(&self, original: &Self) -> bool {
        self.derived_access_only_through_load && original.derived_access_only_through_load
            && self.publications == original.publications && self.calls == original.calls
            && !self.slots_preserved.is_empty() && self.slots_preserved.is_sorted_by(|a, b| a < b)
            && self.slots_preserved.iter().all(|off| original.slots_preserved.binary_search(off).is_ok())
    }

    pub fn extends(&self, earlier: &Self) -> bool {
        self.publications.starts_with(&earlier.publications) && self.calls.starts_with(&earlier.calls)
            && self.slots_preserved.iter().all(|off| earlier.slots_preserved.contains(off))
    }
}
/// Conditional on successful, valid allocation under the named declaration.
/// `aliases` retains possibly stale register copies across a factory return;
/// they can veto another call but cannot name a new object.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Freshness {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fresh_except_escaped_to: Option<Box<ConfinedEscape>>,
    pub allocator: crate::Pc,
    /// Excludes independent access before publication. Confined dispatch
    /// additionally requires the continuing premise in `ConfinedEscape`.
    pub fresh_unaliased: bool,
    pub bits: u16,
    pub register: u16,
    pub min_bytes: u64,
    pub nullable: bool,
    pub aliases: u64,
    pub depth: u8,
}

impl Freshness {
    pub fn contains_slot(&self, off: i64) -> bool {
        let bytes = u64::from(self.bits / 8);
        (0..=65535).contains(&off) && bytes != 0 && (off as u64).is_multiple_of(bytes)
            && off as u64 + bytes <= self.min_bytes
            && self.fresh_except_escaped_to.as_ref().is_none_or(|e| e.slots_preserved.contains(&off))
    }

    pub fn escape_in_window(&self, start: u64, end: u64) -> bool {
        let inside = |pc: crate::Pc| (start..end).contains(&pc.1);
        self.fresh_except_escaped_to.as_ref().is_none_or(|e| e.publications.iter().all(|p|
            inside(p.writer) && inside(p.store) && p.cell >= start && p.cell.checked_add(u64::from(self.bits / 8)).is_some_and(|last| last <= end))
            && e.calls.iter().all(|s| inside(s.caller) && inside(s.callee) && inside(s.source)))
    }

    pub fn valid_escape(&self) -> bool {
        let Some(e) = &self.fresh_except_escaped_to else { return true };
        e.derived_access_only_through_load && ConfinedEscape::valid_scope(&e.publications, self.bits, &e.calls)
            && (1..=16).contains(&e.slots_preserved.len()) && e.slots_preserved.is_sorted_by(|a,b| a < b)
            && e.slots_preserved.iter().all(|&off| self.contains_slot(off))
    }

    pub fn valid_for(&self, abi: &arch_common::Abi<'_>) -> bool {
        self.fresh_unaliased && self.bits == abi.pointer_width.bits() && matches!(self.bits, 32 | 64)
            && self.min_bytes >= u64::from(self.bits / 8) && (self.bits == 64 || self.min_bytes <= u64::from(u32::MAX))
            && self.depth <= 8 && self.valid_escape() && abi.results.contains(&RegId(self.register))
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
