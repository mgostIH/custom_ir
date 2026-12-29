//! Little-endian arithmetic in Z/(2^w). Scratch words are allocated at the
//! matrix width, never the (possibly much larger) literal's width. Callers
//! meter linear passes per step; products pay separately for every limb pair.
use std::num::NonZeroU16;

use crate::error::{ErrorLocation, Result};
use crate::{CheckedBitVector, CheckerBudget};

pub(crate) fn bit(value: &CheckedBitVector, index: u16) -> bool {
    value.little_endian()[usize::from(index / 8)] & (1 << (index % 8)) != 0
}

/// Saturating conversion is exact for all shifts of a supported word.
pub(crate) fn amount(
    value: &CheckedBitVector,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<u16> {
    let bytes = value.little_endian();
    budget.charge(bytes.len(), at)?;
    if bytes.iter().skip(2).any(|&b| b != 0) {
        return Ok(u16::MAX);
    }
    Ok(u16::from_le_bytes([
        bytes[0],
        bytes.get(1).copied().unwrap_or(0),
    ]))
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Word {
    width: NonZeroU16,
    limbs: Vec<u64>,
}

impl Word {
    pub(crate) fn zero(
        width: NonZeroU16,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<Self> {
        let limbs = budget.filled(usize::from(width.get()).div_ceil(64), 0, at)?;
        Ok(Self { width, limbs })
    }

    fn mask(&mut self) {
        let rem = self.width.get() % 64;
        if rem != 0 {
            let last = self.limbs.len() - 1;
            self.limbs[last] &= (1u64 << rem) - 1;
        }
    }

    pub(crate) fn one(&mut self) {
        self.limbs.fill(0);
        self.limbs[0] = 1;
    }

    pub(crate) fn clear(&mut self) {
        self.limbs.fill(0);
    }

    /// Extract starting at `low`, truncating excess bits or zero-extending.
    pub(crate) fn extract(&mut self, value: &CheckedBitVector, low: u16) {
        let bytes = value.little_endian();
        let offset = usize::from(low / 8);
        let shift = low % 8;
        for (i, dst) in self.limbs.iter_mut().enumerate() {
            let start = offset + 8 * i;
            let mut limb = [0; 8];
            if let Some(tail) = bytes.get(start..) {
                let n = tail.len().min(8);
                limb[..n].copy_from_slice(&tail[..n]);
            }
            *dst = u64::from_le_bytes(limb) >> shift;
            if shift != 0
                && let Some(&next) = bytes.get(start + 8)
            {
                *dst |= u64::from(next) << (64 - shift);
            }
        }
        self.mask();
    }

    pub(crate) fn matches(&self, value: &CheckedBitVector) -> bool {
        value.width() == self.width
            && value
                .little_endian()
                .chunks(8)
                .zip(&self.limbs)
                .all(|(bytes, word)| bytes == &word.to_le_bytes()[..bytes.len()])
    }

    pub(crate) fn v2(&self) -> u16 {
        for (i, &limb) in self.limbs.iter().enumerate() {
            if limb != 0 {
                return (64 * i + limb.trailing_zeros() as usize) as u16;
            }
        }
        self.width.get()
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.v2() == self.width.get()
    }

    pub(crate) fn add(&mut self, rhs: &Self) {
        let mut carry = 0;
        for (dst, &x) in self.limbs.iter_mut().zip(&rhs.limbs) {
            let sum = u128::from(*dst) + u128::from(x) + carry;
            *dst = sum as u64;
            carry = sum >> 64;
        }
        self.mask();
    }

    pub(crate) fn sub(&mut self, rhs: &Self) {
        let mut borrow = 0;
        for (dst, &x) in self.limbs.iter_mut().zip(&rhs.limbs) {
            let difference = i128::from(*dst) - i128::from(x) - borrow;
            *dst = difference as u64;
            borrow = i128::from(difference < 0);
        }
        self.mask();
    }

    pub(crate) fn shl(&mut self, shift: u16) {
        let words = usize::from(shift / 64);
        let bits = shift % 64;
        for i in (0..self.limbs.len()).rev() {
            let mut limb = 0;
            if let Some(j) = i.checked_sub(words) {
                limb = self.limbs[j] << bits;
                if bits != 0 && j != 0 {
                    limb |= self.limbs[j - 1] >> (64 - bits);
                }
            }
            self.limbs[i] = limb;
        }
        self.mask();
    }

    /// self += a*b mod 2^w. The largest intermediate is (2^64-1)^2
    /// plus two single limbs, which fits in u128 without wrapping.
    pub(crate) fn mul_add(
        &mut self,
        a: &Self,
        b: &Self,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        let n = self.limbs.len(); // at most 1024 limbs
        budget.charge(n * (n + 1) / 2, at)?;
        for (i, &x) in a.limbs.iter().enumerate() {
            let mut carry = 0;
            for (dst, &y) in self.limbs[i..].iter_mut().zip(&b.limbs) {
                let product = u128::from(x) * u128::from(y) + u128::from(*dst) + carry;
                *dst = product as u64;
                carry = product >> 64;
            }
        }
        self.mask();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CheckerLimits, Section};

    #[test]
    fn partial_limb_carries_products_and_non_byte_slices() -> Result<()> {
        let mut budget = CheckerBudget::new(CheckerLimits::default());
        let at = ErrorLocation::new(Section::Proofs);
        let width = NonZeroU16::new(131).expect("width");
        let mut one = Word::zero(width, &mut budget, at)?;
        one.one();
        let mut minus_one = Word::zero(width, &mut budget, at)?;
        minus_one.sub(&one);
        assert_eq!(minus_one.limbs, [u64::MAX, u64::MAX, 7]);
        let mut x = Word::zero(width, &mut budget, at)?;
        x.mul_add(&minus_one, &minus_one, &mut budget, at)?;
        assert_eq!(x, one);
        x.shl(65);
        assert_eq!(x.v2(), 65);
        x.sub(&one);
        assert_eq!(x.limbs, [u64::MAX, 1, 0]);
        x.add(&one);
        x.shl(65);
        assert_eq!(x.v2(), 130);
        x.shl(1);
        assert_eq!(x.v2(), 131);
        let mut bytes = vec![0; 17];
        bytes[8] = 3;
        bytes[16] = 4;
        let wide = CheckedBitVector::new(width, bytes)?;
        x.extract(&wide, 3);
        assert_eq!(x.limbs, [3 << 61, 1 << 63, 0]);
        x.extract(&wide, 128);
        assert_eq!(x.limbs, [4, 0, 0]);
        let mut low = Word::zero(NonZeroU16::new(65).expect("width"), &mut budget, at)?;
        low.extract(&wide, 0);
        assert_eq!(low.limbs, [0, 1]);
        low.shl(u16::MAX);
        assert!(low.is_zero());
        Ok(())
    }
}
