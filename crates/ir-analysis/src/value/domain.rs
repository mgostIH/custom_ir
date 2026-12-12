//! A reduced product of unsigned bounds, signed bounds, and known bits.
use ir_core::ast::Width;

mod transfer;
pub use transfer::transfer;
pub(crate) use transfer::transfer_into;

#[cfg(test)]
mod tests;

/// The intersection of two interval orderings and a bit mask. Bottom is represented
/// by `None` outside this type; widths over 64 have only an opaque top value.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct AbsVal {
    width: Width,
    u: (u64, u64),
    s: (i64, i64),
    zero: u64,
    one: u64,
}

impl AbsVal {
    pub fn top(width: Width) -> Self {
        let bits = width.bits().min(64);
        Self {
            width,
            u: (0, low_mask(bits)),
            s: signed_limits(bits),
            zero: 0,
            one: 0,
        }
    }

    pub fn constant(width: Width, value: u64) -> Self {
        let bits = width.bits();
        if bits > 64 {
            return Self::top(width);
        }
        let mask = low_mask(bits);
        let value = value & mask;
        let signed = as_signed(value, bits);
        Self {
            width,
            u: (value, value),
            s: (signed, signed),
            zero: mask ^ value,
            one: value,
        }
    }

    pub fn width(self) -> Width {
        self.width
    }

    /// Inclusive bounds in the unsigned ordering.
    pub fn unsigned(self) -> Option<(u64, u64)> {
        (self.width.bits() <= 64).then_some(self.u)
    }

    /// Inclusive bounds in the two's-complement ordering.
    pub fn signed(self) -> Option<(i64, i64)> {
        (self.width.bits() <= 64).then_some(self.s)
    }

    /// Masks of bits known zero and known one, respectively.
    pub fn known_bits(self) -> Option<(u64, u64)> {
        (self.width.bits() <= 64).then_some((self.zero, self.one))
    }

    /// Intersect with additional certified bit constraints. Bits above the word
    /// are zero; contradictory constraints give bottom. Wide values retain Top.
    pub fn restrict_known_bits(self, zero: u64, one: u64) -> Option<Self> {
        if zero & one != 0 { return None; }
        if self.width.bits() > 64 { return Some(self); }
        let mask = low_mask(self.width.bits());
        if one & !mask != 0 { return None; }
        Self { zero: self.zero | (zero & mask), one: self.one | one, ..self }.reduce()
    }

    pub(crate) fn may_be_sign_extended(self, word: Width) -> bool {
        let Some((zeros, ones)) = self.known_bits() else {
            return true;
        };
        // A sign-extended word has one common value in its sign bit and all
        // higher bits. Opposite known bits in that range rule out that encoding.
        let sign_and_high = u64::MAX << (word.bits() - 1);
        zeros & sign_and_high == 0 || ones & sign_and_high == 0
    }

    pub fn contains(self, u: u64) -> bool {
        if self.width.bits() > 64 {
            return true;
        }
        let s = as_signed(u, self.width.bits());
        self.u.0 <= u
            && u <= self.u.1
            && self.s.0 <= s
            && s <= self.s.1
            && (u & self.zero) == 0
            && (u & self.one) == self.one
    }

    pub fn join(self, other: Self) -> Self {
        debug_assert_eq!(self.width, other.width);
        // Every endpoint and every non-fixed bit has a witness in at least one
        // input, so the componentwise join is already reduced.
        Self {
            width: self.width,
            u: (self.u.0.min(other.u.0), self.u.1.max(other.u.1)),
            s: (self.s.0.min(other.s.0), self.s.1.max(other.s.1)),
            zero: self.zero & other.zero,
            one: self.one & other.one,
        }
    }

    /// Widen growing endpoints to their type limits, retaining stable bits.
    /// `next` must contain `self`.
    pub fn widen(self, next: Self) -> Self {
        debug_assert_eq!(self.width, next.width);
        if self == next || self.width.bits() > 64 {
            return self;
        }
        let mut wide = Self::top(self.width);
        if self.u.0 == next.u.0 {
            wide.u.0 = self.u.0;
        }
        if self.u.1 == next.u.1 {
            wide.u.1 = self.u.1;
        }
        if self.s.0 == next.s.0 {
            wide.s.0 = self.s.0;
        }
        if self.s.1 == next.s.1 {
            wide.s.1 = self.s.1;
        }
        wide.zero = self.zero & next.zero;
        wide.one = self.one & next.one;
        wide.reduce()
            .expect("widened bounds contain the next value")
    }

    pub fn restrict_unsigned(self, lo: u64, hi: u64) -> Option<Self> {
        if lo > hi {
            return None;
        }
        if self.width.bits() > 64 || (lo <= self.u.0 && hi >= self.u.1) {
            return Some(self);
        }
        Self {
            u: (self.u.0.max(lo), self.u.1.min(hi)),
            ..self
        }
        .reduce()
    }

    pub fn restrict_signed(self, lo: i64, hi: i64) -> Option<Self> {
        if lo > hi {
            return None;
        }
        if self.width.bits() > 64 || (lo <= self.s.0 && hi >= self.s.1) {
            return Some(self);
        }
        Self {
            s: (self.s.0.max(lo), self.s.1.min(hi)),
            ..self
        }
        .reduce()
    }

    pub(crate) fn intersect(self, other: Self) -> Option<Self> {
        debug_assert_eq!(self.width, other.width);
        if self == other {
            return Some(self);
        }
        Self {
            width: self.width,
            u: (self.u.0.max(other.u.0), self.u.1.min(other.u.1)),
            s: (self.s.0.max(other.s.0), self.s.1.min(other.s.1)),
            zero: self.zero | other.zero,
            one: self.one | other.one,
        }
        .reduce()
    }

    /// Reduce exactly: in each sign half, unsigned and signed order coincide.
    /// Rounding each endpoint to the nearest matching bit pattern yields the
    /// actual extrema, and the common prefix of those extrema fixes every
    /// additional bit in the half. The two halves are then combined.
    fn reduce(self) -> Option<Self> {
        let Self {
            width,
            u: (ulo, uhi),
            s: (slo, shi),
            zero,
            one,
        } = self;
        if ulo > uhi || slo > shi || zero & one != 0 {
            return None;
        }
        let bits = width.bits();
        if ulo == uhi {
            return self.contains(ulo).then(|| Self::constant(width, ulo));
        }
        let mask = low_mask(bits);
        let half = |lo: u64, hi: u64| {
            let lo = lo.max(ulo);
            let hi = hi.min(uhi);
            if lo > hi {
                return None;
            }
            let first = first_matching(lo, zero, one)?;
            if first > hi {
                return None;
            }
            // Complementing reverses the order and swaps known zero and one.
            let last = !first_matching(!hi, one, zero)?;
            // Removing the fixed positions gives an ordinary contiguous interval
            // on its free bits, so no free bit below the first difference is fixed.
            let varying = u64::MAX
                .checked_shr((first ^ last).leading_zeros())
                .unwrap_or(0);
            let fixed = mask & !varying;
            Some(Self {
                width,
                u: (first, last),
                s: (as_signed(first, bits), as_signed(last, bits)),
                zero: zero | (fixed & !first),
                one: one | (fixed & first),
            })
        };
        let negative = if slo < 0 {
            half(slo as u64 & mask, shi.min(-1) as u64 & mask)
        } else {
            None
        };
        let nonnegative = if shi >= 0 {
            half(slo.max(0) as u64, shi as u64)
        } else {
            None
        };
        match (negative, nonnegative) {
            (Some(neg), Some(pos)) => Some(neg.join(pos)),
            (Some(val), None) | (None, Some(val)) => Some(val),
            (None, None) => None,
        }
    }
}

/// Least pattern at or above `lo` satisfying both known-bit masks.
fn first_matching(lo: u64, zero: u64, one: u64) -> Option<u64> {
    let mismatch = (lo & zero) | (!lo & one);
    if mismatch == 0 {
        return Some(lo);
    }
    let highest = 1u64 << (63 - mismatch.leading_zeros());
    let higher = !(highest | (highest - 1));
    let pivot = if highest & one != 0 {
        highest
    } else {
        // The first conflict needs a decrease. Increase the least free bit
        // above it and then choose the smallest possible suffix.
        let free = higher & !(lo | zero | one);
        if free == 0 {
            return None;
        }
        free.isolate_lowest_one()
    };
    Some((lo & !(pivot - 1)) | pivot | (one & (pivot - 1)))
}

fn low_mask(bits: u16) -> u64 {
    u64::MAX.checked_shr(u32::from(64 - bits)).unwrap_or(0)
}

fn as_signed(value: u64, bits: u16) -> i64 {
    let shift = 64 - bits;
    ((value << shift) as i64) >> shift
}

fn signed_limits(bits: u16) -> (i64, i64) {
    (i64::MIN >> (64 - bits), i64::MAX >> (64 - bits))
}
