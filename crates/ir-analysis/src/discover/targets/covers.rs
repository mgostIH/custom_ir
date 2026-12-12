use super::{AbsVal, Backed, MAX_CELLS, Values};

pub(super) fn dense_cover_exceeds_cap(fact: AbsVal) -> bool {
    let Some((lo, hi)) = fact.unsigned() else { return false };
    if !(MAX_CELLS as u64..=MAX_CELLS as u64 * 16).contains(&(hi - lo)) {
        return false;
    }
    let Some((zero, one)) = fact.known_bits() else { return false };
    let varying = u64::MAX >> (lo ^ hi).leading_zeros();
    let sign = 1u64 << (fact.width().bits() - 1);
    // Inside one signed half, the unsigned endpoints and the fixed bits
    // suffice to prove that every value in this interval belongs to the fact.
    (lo ^ hi) & sign == 0 && varying & (zero | one) == 0
}

pub(super) fn enumerate(value: AbsVal, budget: &mut usize) -> Values {
    enumerate_matching(value, budget, Some)
}

pub(super) fn enumerate_matching(value: AbsVal, budget: &mut usize, mut witness: impl FnMut(u64) -> Option<u64>) -> Values {
    let Some((mut next, hi)) = value.unsigned() else { return Values::default() };
    // Avoid reading table bytes or trying code addresses just because an otherwise
    // unconstrained word has a few fixed bits (for example target alignment).
    if u128::from(hi) - u128::from(next) > MAX_CELLS as u128 * 16 {
        let Some((zero, one)) = value.known_bits() else { return Values::default() };
        let free = (zero | one).count_zeros() - u32::from(64 - value.width().bits());
        if 1u128 << free > MAX_CELLS as u128 {
            return Values::default();
        }
    }
    let mut values = Vec::new();
    loop {
        if *budget == 0 {
            return Values { values, truncated: true, ..Values::default() };
        }
        *budget -= 1;
        if let Some(witness) = witness(next) {
            if values.len() == MAX_CELLS {
                return Values { values, truncated: true, ..Values::default() };
            }
            values.push((Backed, witness));
        }
        let Some(after) = next.checked_add(1) else { break };
        let Some((lo, _)) = value.restrict_unsigned(after, hi).and_then(AbsVal::unsigned) else { break };
        next = lo;
    }
    Values { values, exhaustive: true, ..Values::default() }
}
