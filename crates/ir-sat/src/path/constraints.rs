use ir_analysis::value::{AbsVal, Relation};
use sat_smt::{Term, Terms};

/// `word` satisfies the known bits and both intervals of `fact`.
pub(super) fn scalar(s: &mut Terms, word: Term, fact: AbsVal) -> Term {
    let (Some((zero, one)), Some((lo, hi)), Some((slo, shi))) =
        (fact.known_bits(), fact.unsigned(), fact.signed())
    else {
        return s.tt(); // The domain has no refined facts at widths above 64.
    };
    let width = s.width(word);
    debug_assert_eq!(width, u32::from(fact.width().bits()));
    let mask = u64::MAX >> (64 - width);
    let mut applies = Vec::new();
    if lo != 0 {
        let lo = s.bv_u64(lo, width);
        applies.push(s.bvule(lo, word));
    }
    if hi != mask {
        let hi = s.bv_u64(hi, width);
        applies.push(s.bvule(word, hi));
    }
    let (min, max) = (i64::MIN >> (64 - width), i64::MAX >> (64 - width));
    if slo != min {
        let slo = s.bv_u64(slo as u64 & mask, width);
        applies.push(s.bvsle(slo, word));
    }
    if shi != max {
        let shi = s.bv_u64(shi as u64 & mask, width);
        applies.push(s.bvsle(word, shi));
    }
    let fixed = (zero | one) & mask;
    if fixed != 0 {
        let fixed_t = s.bv_u64(fixed, width);
        let masked = s.bvand(word, fixed_t);
        let one = s.bv_u64(one & mask, width);
        applies.push(s.eq(masked, one));
    }
    s.and(&applies)
}

/// The low `bits` bits of `word` are at least `bound` (unsigned).
pub(super) fn unsigned_at_least(s: &mut Terms, word: Term, bits: u32, bound: u64) -> Term {
    if bits < 64 && bound >= 1u64 << bits {
        return s.ff();
    }
    let low = s.extract(word, bits - 1, 0);
    let bound = s.bv_u64(bound, bits);
    s.bvule(bound, low)
}

/// Check `base + offset == address` in the address word's bitvector arithmetic.
pub(super) fn offset_eq(s: &mut Terms, base: Term, address: Term, offset: i64) -> Term {
    let width = s.width(base);
    let offset = s.bv_u64(offset as u64 & (u64::MAX >> (64 - width)), width);
    let sum = s.bvadd(base, offset);
    s.eq(sum, address)
}

pub(super) fn relation(s: &mut Terms, a: Term, b: Term, rel: Relation) -> Term {
    match rel {
        Relation::Eq => s.eq(a, b),
        Relation::Ne => {
            let eq = s.eq(a, b);
            s.not(eq)
        }
        Relation::Ult => s.bvult(a, b),
        Relation::Ule => s.bvule(a, b),
        Relation::Slt => s.bvslt(a, b),
        Relation::Sle => s.bvsle(a, b),
    }
}
