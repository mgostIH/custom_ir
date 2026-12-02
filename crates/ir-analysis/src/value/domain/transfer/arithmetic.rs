use ir_core::ast::{Binary, Width};

use super::{AbsVal, Bounds, flag, join_into, low_mask, shift_at, signed_limits, u_range};

type Range = (i128, i128);

pub(super) fn add_sub(a: AbsVal, b: AbsVal, subtract: bool) -> AbsVal {
    sum(a, b, (0, 0), subtract).0
}

pub(super) fn flagged(a: AbsVal, b: AbsVal, input: AbsVal, subtract: bool) -> [AbsVal; 3] {
    let (value, (ulo, uhi), (slo, shi)) = sum(a, b, input.u, subtract);
    let bits = a.width.bits();
    let modulus = 1i128 << bits;
    let (min, max) = signed_limits(bits);
    let (min, max) = (i128::from(min), i128::from(max));
    let (carry_low, carry_high) = if subtract {
        (uhi < 0, ulo < 0)
    } else {
        (ulo >= modulus, uhi >= modulus)
    };
    let overflow_low = shi < min || slo > max;
    let overflow_high = slo < min || shi > max;
    let abstract_flag = |low, high| {
        if low == high {
            flag(low)
        } else {
            AbsVal::top(Width::B1)
        }
    };
    [
        value,
        abstract_flag(carry_low, carry_high),
        abstract_flag(overflow_low, overflow_high),
    ]
}

fn sum(a: AbsVal, b: AbsVal, input: (u64, u64), subtract: bool) -> (AbsVal, Range, Range) {
    let width = a.width;
    let combine = |a: Range, b: Range| {
        let (lo, hi) = (i128::from(input.0), i128::from(input.1));
        if subtract {
            (a.0 - b.1 - hi, a.1 - b.0 - lo)
        } else {
            (a.0 + b.0 + lo, a.1 + b.1 + hi)
        }
    };
    let u = combine(
        (i128::from(a.u.0), i128::from(a.u.1)),
        (i128::from(b.u.0), i128::from(b.u.1)),
    );
    let s = combine(
        (i128::from(a.s.0), i128::from(a.s.1)),
        (i128::from(b.s.0), i128::from(b.s.1)),
    );
    let (b_zero, b_one, cin) = if subtract {
        (b.one, b.zero, (1 - input.1, 1 - input.0))
    } else {
        (b.zero, b.one, input)
    };
    // Subtraction is addition of the complement plus the inverted borrow.
    // The carry into a bit is monotone in both lower-bit operand prefixes.
    // The extreme masks determine where that carry must be the same.
    let min = a.one.wrapping_add(b_one).wrapping_add(cin.0);
    let max = (!a.zero).wrapping_add(!b_zero).wrapping_add(cin.1);
    let carry_min = min ^ a.one ^ b_one;
    let carry_max = max ^ !a.zero ^ !b_zero;
    let known = !(carry_min ^ carry_max) & (a.zero | a.one) & (b_zero | b_one);
    let value = Bounds::signed(width, u.0, u.1)
        .intersect(Bounds::signed(width, s.0, s.1))
        .value(width, !min & known, min & known);
    (value, u, s)
}

fn corners(a: (i64, i64), b: (i64, i64), op: impl Fn(i128, i128) -> i128) -> Range {
    let x = i128::from(a.0);
    let y = i128::from(a.1);
    let z = i128::from(b.0);
    let w = i128::from(b.1);
    let (xz, xw, yz, yw) = (op(x, z), op(x, w), op(y, z), op(y, w));
    (xz.min(xw).min(yz.min(yw)), xz.max(xw).max(yz.max(yw)))
}

pub(super) fn multiply(a: AbsVal, b: AbsVal) -> AbsVal {
    let width = a.width;
    if a.u.1 == 0 || b.u.1 == 0 {
        return AbsVal::constant(width, 0);
    }
    for (factor, other) in [(a, b), (b, a)] {
        if factor.u.0 == factor.u.1 && factor.u.0.is_power_of_two() {
            return shift_at(Binary::Shl, other, factor.u.0.trailing_zeros() as u16);
        }
    }
    let (slo, shi) = corners(a.s, b.s, |x, y| x * y);
    // If an operand has k known low bits, its variation is a multiple of
    // 2^k. That term is additionally multiplied by the other operand.
    let a_known = (a.zero | a.one).trailing_ones();
    let b_known = (b.zero | b.one).trailing_ones();
    let known = (a_known + b.zero.trailing_ones())
        .min(b_known + a.zero.trailing_ones())
        .min(u32::from(width.bits()));
    let fixed = low_mask(known as u16);
    let sample = a.one.wrapping_mul(b.one);
    Bounds::unsigned(
        width,
        u128::from(a.u.0) * u128::from(b.u.0),
        u128::from(a.u.1) * u128::from(b.u.1),
    )
    .intersect(Bounds::signed(width, slo, shi))
    .value(width, !sample & fixed, sample & fixed)
}

pub(super) fn unsigned_div_rem(a: AbsVal, b: AbsVal, division: bool) -> AbsVal {
    let width = a.width;
    let by_zero = || {
        if division {
            AbsVal::constant(width, low_mask(width.bits()))
        } else {
            a
        }
    };
    let Some(positive) = b.restrict_unsigned(1, b.u.1) else {
        return by_zero();
    };
    let (lo, hi) = positive.u;
    let value = if division {
        if lo == hi && lo.is_power_of_two() {
            shift_at(Binary::LShr, a, lo.trailing_zeros() as u16)
        } else {
            u_range(width, a.u.0 / hi, a.u.1 / lo)
        }
    } else if a.u.1 < lo {
        a
    } else if lo == hi {
        let (rlo, rhi) = if a.u.0 / lo == a.u.1 / lo {
            (a.u.0 % lo, a.u.1 % lo)
        } else {
            (0, lo - 1)
        };
        let keep = if lo.is_power_of_two() { lo - 1 } else { 0 };
        Bounds::unsigned(width, u128::from(rlo), u128::from(rhi)).value(
            width,
            a.zero & keep,
            a.one & keep,
        )
    } else {
        u_range(width, 0, a.u.1.min(hi - 1))
    };
    if b.u.0 == 0 {
        value.join(by_zero())
    } else {
        value
    }
}

pub(super) fn signed_div_rem(a: AbsVal, b: AbsVal, division: bool) -> AbsVal {
    let width = a.width;
    let mut result = None;
    if b.contains(0) {
        if division {
            if a.s.0 < 0 {
                join_into(&mut result, AbsVal::constant(width, 1));
            }
            if a.s.1 >= 0 {
                join_into(&mut result, AbsVal::constant(width, low_mask(width.bits())));
            }
        } else {
            result = Some(a);
        }
    }
    for (lo, hi) in [(b.s.0, b.s.1.min(-1)), (b.s.0.max(1), b.s.1)] {
        if let Some(divisor) = b.restrict_signed(lo, hi) {
            let value = if division {
                let (lo, hi) = corners(a.s, divisor.s, |x, y| x / y);
                Bounds::signed(width, lo, hi).value(width, 0, 0)
            } else {
                signed_remainder(a, divisor)
            };
            join_into(&mut result, value);
        }
    }
    result.expect("the divisor has a witness")
}

fn signed_remainder(a: AbsVal, divisor: AbsVal) -> AbsVal {
    let width = a.width;
    let x = i128::from(divisor.s.0).abs();
    let y = i128::from(divisor.s.1).abs();
    let min = x.min(y);
    let max = x.max(y);
    let lo = i128::from(a.s.0);
    let hi = i128::from(a.s.1);
    if lo.abs().max(hi.abs()) < min {
        return a;
    }
    let (lo, hi) = if min == max && lo / min == hi / min {
        (lo % min, hi % min)
    } else {
        (lo.min(0).max(1 - max), hi.max(0).min(max - 1))
    };
    Bounds::signed(width, lo, hi).value(width, 0, 0)
}
