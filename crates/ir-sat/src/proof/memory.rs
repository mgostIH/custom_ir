//! Symbolic canonical flat byte intervals. The last occupied byte, not the
//! exclusive end, must be representable (as for `footprint::ByteRange`).

use super::{Error, Universal};
use arch_common::{MachineTarget, target::DataAddressRule};
use sat_smt::{Sort, Term, Terms};

pub(super) const RAM: Sort = Sort::Array {
    index: 64,
    value: 8,
};

pub(super) fn expect(s: &Terms, term: Term, sort: Sort) -> Result<(), Error> {
    if term.index() >= s.len() || s.sort(term) != sort {
        return Err(Error::InvalidTerm);
    }
    Ok(())
}

/// The selected byte is meaningful only if `guard` holds. Use `check` to
/// incorporate that obligation, including canonicality, into a predicate.
#[must_use]
#[derive(Clone, Copy, Debug)]
pub struct Byte {
    guard: Term,
    value: Term,
}

impl Byte {
    pub fn check(self, s: &mut Terms, predicate: impl FnOnce(&mut Terms, Term) -> Term) -> Term {
        let holds = predicate(s, self.value);
        s.and2(self.guard, holds)
    }

    pub fn equals(self, s: &mut Terms, other: Self) -> Term {
        let same = s.eq(self.value, other.value);
        s.and(&[self.guard, other.guard, same])
    }
}

/// An interval of canonical, unaliased flat RAM addresses. No hardware
/// mirror folding is performed (including GBA mirrors and MIPS segments).
#[derive(Clone, Copy, Debug)]
pub struct Slice {
    arena: u64,
    target: MachineTarget,
    ram: Term,
    base: Term,
    len: Term,
    valid: Term,
}

/// A frozen flat RAM expression in the same canonical coordinates as
/// [`Slice`], never rebound by a machine or ghost update.
#[derive(Clone, Copy, Debug)]
pub struct Snapshot(Slice);

impl Slice {
    /// Both endpoints use the register pointer width. RAM, even on a 32-bit
    /// target, uses absolute, zero-extended flat byte coordinates.
    pub fn new(
        s: &mut Terms,
        target: MachineTarget,
        ram: Term,
        base: Term,
        len: Term,
    ) -> Result<Self, Error> {
        let layout = target.profile().pointer_layout();
        let width = u32::from(layout.register_bits);
        expect(s, ram, RAM)?;
        expect(s, base, Sort::BitVec(width))?;
        expect(s, len, Sort::BitVec(width))?;
        let zero = s.bv_zero(width);
        let empty = s.eq(len, zero);
        let one = s.bv_u64(1, width);
        let delta = s.bvsub(len, one);
        let last = s.bvadd(base, delta);
        let last = s.ite(empty, base, last);
        let nowrap = s.bvuge(last, base);
        let bits = match layout.data_address_rule {
            DataAddressRule::Flat32 => None,
            DataAddressRule::Canonical48 => Some(48),
            DataAddressRule::SignExtended32In64 => Some(32),
        };
        let valid = if let Some(bits) = bits {
            // Both the sign bit and the entire extension must agree. Merely
            // testing the two endpoints misses a span across the address gap.
            let low = s.extract(base, bits - 1, 0);
            let canonical = s.sext(low, 64 - bits);
            let ok = s.eq(base, canonical);
            let a = s.extract(base, 63, bits - 1);
            let b = s.extract(last, 63, bits - 1);
            let same = s.eq(a, b);
            s.and(&[ok, nowrap, same])
        } else {
            nowrap
        };
        Ok(Self {
            arena: s.arena_id(),
            target,
            ram,
            base,
            len,
            valid,
        })
    }

    pub fn base(self) -> Term {
        self.base
    }
    pub fn length(self) -> Term {
        self.len
    }
    pub fn ram(self) -> Term {
        self.ram
    }
    pub fn valid(self) -> Term {
        self.valid
    }
    pub fn snapshot(self) -> Snapshot {
        Snapshot(self)
    }

    pub fn at(self, s: &Terms, ram: Term) -> Result<Self, Error> {
        self.check(s)?;
        expect(s, ram, RAM)?;
        Ok(Self { ram, ..self })
    }

    pub(super) fn target(self) -> MachineTarget {
        self.target
    }

    pub(super) fn check(self, s: &Terms) -> Result<(), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(())
    }

    pub(super) fn address(self, s: &mut Terms, index: Term) -> Result<Term, Error> {
        self.check(s)?;
        expect(s, index, s.sort(self.len))?;
        Ok(physical_byte(s, self.base, index))
    }

    pub fn read_byte(self, s: &mut Terms, index: Term) -> Result<Byte, Error> {
        let address = self.address(s, index)?;
        let inside = s.bvult(index, self.len);
        let guard = s.and2(self.valid, inside);
        Ok(Byte {
            guard,
            value: s.select(self.ram, address),
        })
    }

    pub(super) fn coordinates(
        self,
        s: &mut Terms,
        address: Term,
    ) -> Result<(Term, Term, Term), Error> {
        self.check(s)?;
        expect(s, address, Sort::BitVec(64))?;
        let extra = 64 - s.width(self.base);
        let base = s.zext(self.base, extra);
        let len = s.zext(self.len, extra);
        Ok((base, s.bvsub(address, base), len))
    }

    /// Membership of an absolute flat bv64 byte address.
    pub fn contains(self, s: &mut Terms, address: Term) -> Result<Term, Error> {
        let (_, offset, len) = self.coordinates(s, address)?;
        let inside = s.bvult(offset, len);
        Ok(s.and2(self.valid, inside))
    }

    /// Containment in this one slice. Both address and byte count are bv64.
    /// Bound the offset, not the exclusive end (which can be 2^64).
    pub fn contains_span(self, s: &mut Terms, address: Term, bytes: Term) -> Result<Term, Error> {
        expect(s, bytes, Sort::BitVec(64))?;
        let (base, offset, len) = self.coordinates(s, address)?;
        // An empty span can start one past the last byte, but not at a
        // wrapped representation of that position when it would be 2^64.
        let above = s.bvuge(address, base);
        let fits = s.bvule(bytes, len);
        let last_start = s.bvsub(len, bytes);
        let inside = s.bvule(offset, last_start);
        Ok(s.and(&[self.valid, above, fits, inside]))
    }

    pub fn disjoint(self, s: &mut Terms, other: Self) -> Result<Term, Error> {
        self.check(s)?;
        other.check(s)?;
        if self.target != other.target {
            return Err(Error::AbiMismatch);
        }
        let zero = s.bv_zero(s.width(self.base));
        let a = s.eq(self.len, zero);
        let b = s.eq(other.len, zero);
        let ab = s.bvsub(other.base, self.base);
        let ba = s.bvsub(self.base, other.base);
        let outside_a = s.bvuge(ab, self.len);
        let outside_b = s.bvuge(ba, other.len);
        let separate = s.and2(outside_a, outside_b);
        let disjoint = s.or(&[a, b, separate]);
        Ok(s.and(&[self.valid, other.valid, disjoint]))
    }

    pub(super) fn bind(
        self,
        s: &mut Terms,
        target: MachineTarget,
        ram: Term,
        pairs: &[(Term, Term)],
    ) -> Result<Self, Error> {
        self.check(s)?;
        if self.target != target {
            return Err(Error::AbiMismatch);
        }
        let terms = s.substitute_pairs(&[self.base, self.len], pairs);
        Self::new(s, target, ram, terms[0], terms[1])
    }
}

impl Snapshot {
    pub(super) fn slice(self) -> Slice {
        self.0
    }

    pub fn new(
        s: &mut Terms,
        target: MachineTarget,
        ram: Term,
        base: Term,
        len: Term,
    ) -> Result<Self, Error> {
        Ok(Slice::new(s, target, ram, base, len)?.snapshot())
    }

    pub fn valid(self) -> Term {
        self.0.valid
    }
    pub fn read_byte(self, s: &mut Terms, index: Term) -> Result<Byte, Error> {
        self.0.read_byte(s, index)
    }

    pub fn preserved(self, s: &mut Terms, ram: Term) -> Result<Universal, Error> {
        let after = self.0.at(s, ram)?;
        let lo = s.bv_zero(s.width(self.0.len));
        Universal::new(s, "snapshot preserved", lo, self.0.len, |s, i| {
            let old = self.read_byte(s, i)?;
            let new = after.read_byte(s, i)?;
            Ok(old.equals(s, new))
        })
    }
}

/// Permissions for every byte in canonical flat RAM, not mirror-folded bus
/// addresses. Every range and separation is checked against the requested domain.
#[derive(Clone, Debug, Default)]
pub struct Layout {
    pub reads: Vec<Slice>,
    pub modifies: Vec<Slice>,
    pub disjoint: Vec<(Slice, Slice)>,
}

impl Layout {
    pub(super) fn covers(s: &mut Terms, spans: &[Slice], address: Term) -> Result<Term, Error> {
        let mut allowed = s.ff();
        for &span in spans {
            let hit = span.contains(s, address)?;
            allowed = s.or2(allowed, hit);
        }
        Ok(allowed)
    }

    /// Sufficient, not necessary: the union can cover a transfer even when
    /// no individual slice does. A countermodel needs the exact lane check.
    pub(super) fn covers_span(
        s: &mut Terms,
        spans: &[Slice],
        address: Term,
        bytes: Term,
    ) -> Result<Term, Error> {
        let mut allowed = s.ff();
        for &span in spans {
            let hit = span.contains_span(s, address, bytes)?;
            allowed = s.or2(allowed, hit);
        }
        Ok(allowed)
    }

    pub(super) fn requirements(
        &self,
        s: &mut Terms,
        target: MachineTarget,
        ram: Term,
    ) -> Result<Term, Error> {
        let mut valid = s.tt();
        for &span in self
            .reads
            .iter()
            .chain(&self.modifies)
            .chain(self.disjoint.iter().flat_map(|(a, b)| [a, b]))
        {
            span.check(s)?;
            if span.target != target || span.ram != ram {
                return Err(Error::InvalidTerm);
            }
            valid = s.and2(valid, span.valid);
        }
        for &(a, b) in &self.disjoint {
            let separate = a.disjoint(s, b)?;
            valid = s.and2(valid, separate);
        }
        Ok(valid)
    }
}

fn physical_byte(s: &mut Terms, base: Term, offset: Term) -> Term {
    let at = s.bvadd(base, offset);
    s.zext(at, 64 - s.width(at))
}

/// One uniform native transfer. Keep the original pointer width for the
/// exact lane reconstruction; the permission sets always use flat bv64.
#[derive(Clone, Copy)]
pub(super) struct Permission {
    pub address: Term,
    pub bytes: u16,
    pub write: bool,
}

impl Permission {
    pub(super) fn spans(self, layout: &Layout) -> &[Slice] {
        if self.write {
            &layout.modifies
        } else {
            &layout.reads
        }
    }

    /// A too-short slice folds out of the fast check, but its selects can
    /// still supply the entry instances needed by exact lane coverage.
    pub fn trigger_roots(self, layout: &Layout, roots: &mut Vec<Term>) {
        roots.push(self.address);
        for span in self.spans(layout) {
            roots.extend([span.valid, span.base, span.len]);
        }
    }

    fn action(self) -> &'static str {
        if self.write { "modifies" } else { "reads" }
    }

    pub fn label(self) -> String {
        if self.bytes == 1 {
            self.lane_label(0)
        } else {
            format!("{} {} bytes", self.action(), self.bytes)
        }
    }

    pub fn lane_label(self, offset: usize) -> String {
        format!("{} byte +{offset}", self.action())
    }

    pub fn allowed(self, s: &mut Terms, layout: &Layout) -> Result<Term, Error> {
        let address = s.zext(self.address, 64 - s.width(self.address));
        if self.bytes == 1 {
            return Layout::covers(s, self.spans(layout), address);
        }
        let bytes = s.bv_u64(u64::from(self.bytes), 64);
        Layout::covers_span(s, self.spans(layout), address, bytes)
    }

    pub fn failed_lanes(self, s: &mut Terms, layout: &Layout) -> Result<Vec<Term>, Error> {
        let width = s.width(self.address);
        let spans = self.spans(layout);
        (0..self.bytes)
            .map(|i| {
                let offset = s.bv_u64(u64::from(i), width);
                let physical = physical_byte(s, self.address, offset);
                let allowed = Layout::covers(s, spans, physical)?;
                Ok(s.not(allowed))
            })
            .collect()
    }
}
