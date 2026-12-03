use ir_analysis::value::{AbsVal, Relation};

use crate::{Aig, Lit};

pub(super) fn scalar(aig: &mut Aig, word: &[Lit], fact: AbsVal) -> Lit {
    let (Some((zero, one)), Some((lo, hi)), Some((slo, shi))) =
        (fact.known_bits(), fact.unsigned(), fact.signed())
    else {
        return Lit::TRUE; // The domain has no refined facts at widths above 64.
    };
    debug_assert_eq!(word.len(), usize::from(fact.width().bits()));
    let sign = 1 << (word.len() - 1);
    let mask = sign | (sign - 1);
    let mut applies = range(aig, word, lo, hi, mask, false);
    let signed_key = |x: i64| ((x as u64) & mask) ^ sign;
    let signed = range(aig, word, signed_key(slo), signed_key(shi), mask, true);
    applies = aig.and(applies, signed);
    let mut fixed = zero | one;
    while fixed != 0 {
        let i = fixed.trailing_zeros() as usize;
        let bit = if one & (1 << i) != 0 { word[i] } else { !word[i] };
        applies = aig.and(applies, bit);
        fixed &= fixed - 1;
    }
    applies
}

fn range(aig: &mut Aig, word: &[Lit], lo: u64, hi: u64, mask: u64, signed: bool) -> Lit {
    let lower = if lo != 0 {
        at_least(aig, word, lo, signed)
    } else {
        Lit::TRUE
    };
    let upper = if hi != mask {
        !at_least(aig, word, hi + 1, signed)
    } else {
        Lit::TRUE
    };
    aig.and(lower, upper)
}

fn at_least(aig: &mut Aig, word: &[Lit], bound: u64, signed: bool) -> Lit {
    let mut ge = Lit::TRUE;
    for (i, &bit) in word.iter().enumerate() {
        let bit = if signed && i + 1 == word.len() { !bit } else { bit };
        ge = if bound & (1 << i) != 0 {
            aig.and(bit, ge)
        } else {
            aig.or(bit, ge)
        };
    }
    ge
}

pub(super) fn unsigned_at_least(aig: &mut Aig, word: &[Lit], bound: u64) -> Lit {
    if word.len() < 64 && bound >= 1u64 << word.len() {
        Lit::FALSE
    } else {
        at_least(aig, word, bound, false)
    }
}

/// Check `base + offset == address` in the address word's bitvector arithmetic.
pub(super) fn offset_eq(aig: &mut Aig, base: &[Lit], address: &[Lit], offset: i64) -> Lit {
    let mut carry = Lit::FALSE;
    let mut eq = Lit::TRUE;
    for (i, (&bit, &addr)) in base.iter().zip(address).enumerate() {
        let sum = aig.xor(bit, carry);
        let sum = if (offset as u64) & (1 << i) != 0 {
            carry = aig.or(bit, carry);
            !sum
        } else {
            carry = aig.and(bit, carry);
            sum
        };
        let different = aig.xor(sum, addr);
        eq = aig.and(eq, !different);
    }
    eq
}

pub(super) fn relation(aig: &mut Aig, a: &[Lit], b: &[Lit], rel: Relation) -> Lit {
    debug_assert_eq!(a.len(), b.len());
    match rel {
        Relation::Eq | Relation::Ne => {
            let mut different = Lit::FALSE;
            for (&a, &b) in a.iter().zip(b) {
                let xor = aig.xor(a, b);
                different = aig.or(different, xor);
            }
            if rel == Relation::Eq { !different } else { different }
        }
        Relation::Ult | Relation::Ule | Relation::Slt | Relation::Sle => {
            let signed = matches!(rel, Relation::Slt | Relation::Sle);
            let mut less = Lit::constant(matches!(rel, Relation::Ule | Relation::Sle));
            for (i, (&a_bit, &b_bit)) in a.iter().zip(b).enumerate() {
                let different = aig.xor(a_bit, b_bit);
                let b_bit = if signed && i + 1 == a.len() { !b_bit } else { b_bit };
                less = aig.mux(different, b_bit, less);
            }
            less
        }
    }
}
