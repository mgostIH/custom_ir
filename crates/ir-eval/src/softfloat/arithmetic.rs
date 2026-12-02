use super::*;

pub(super) fn arithmetic(i: FpInst, rm: Mode, args: &[Number]) -> Answer {
    let (fmt, p) = (i.format, i.policy);
    match (i.kind, args) {
        (FpKind::Add | FpKind::Sub, [a, b]) => {
            let b_sign = b.sign ^ matches!(i.kind, FpKind::Sub);
            let invalid = matches!((a.class, b.class), (Class::Infinity, Class::Infinity))
                && a.sign != b_sign;
            if let Some(result) = nan(fmt, fmt, p, args, invalid) {
                return Ok(result);
            }
            if matches!(a.class, Class::Infinity) {
                return Ok((infinity(fmt, a.sign), 0));
            }
            if matches!(b.class, Class::Infinity) {
                return Ok((infinity(fmt, b_sign), 0));
            }
            let mut right = Term::from(b);
            right.sign = b_sign;
            sum(i, rm, Term::from(a), right)
        }
        (FpKind::Mul, [a, b]) => {
            if let Some(result) = nan(fmt, fmt, p, args, invalid_product(a.class, b.class)) {
                return Ok(result);
            }
            if matches!(a.class, Class::Infinity) || matches!(b.class, Class::Infinity) {
                return Ok((infinity(fmt, a.sign ^ b.sign), 0));
            }
            Term::from(a).mul(Term::from(b)).round(i, rm)
        }
        (FpKind::Div, [a, b]) => {
            let invalid = matches!(
                (a.class, b.class),
                (Class::Zero, Class::Zero) | (Class::Infinity, Class::Infinity)
            );
            if let Some(result) = nan(fmt, fmt, p, args, invalid) {
                return Ok(result);
            }
            let sign = a.sign ^ b.sign;
            match (a.class, b.class) {
                (Class::Infinity, _) => Ok((infinity(fmt, sign), 0)),
                (Class::Zero, _) | (_, Class::Infinity) => Ok((zero(fmt, sign), 0)),
                (_, Class::Zero) => Ok((infinity(fmt, sign), DIVZERO)),
                (Class::Finite { sig: a, exp: ea }, Class::Finite { sig: b, exp: eb }) => {
                    div(i, rm, sign, a, b, ea - eb)
                }
                (Class::Nan { .. }, _) | (_, Class::Nan { .. }) => {
                    unreachable!("division NaN already handled")
                }
            }
        }
        (FpKind::Sqrt, [a]) => {
            let invalid = a.sign && matches!(a.class, Class::Infinity | Class::Finite { .. });
            if let Some(result) = nan(fmt, fmt, p, args, invalid) {
                return Ok(result);
            }
            match a.class {
                Class::Zero => Ok((zero(fmt, a.sign), 0)),
                Class::Infinity => Ok((infinity(fmt, false), 0)),
                Class::Finite { sig, exp } => sqrt(i, rm, sig, exp),
                Class::Nan { .. } => unreachable!("square root NaN already handled"),
            }
        }
        (FpKind::Fma, [a, b, c]) => {
            let product_sign = a.sign ^ b.sign;
            let product_infinite = matches!(
                (a.class, b.class),
                (Class::Infinity, Class::Finite { .. } | Class::Infinity)
                    | (Class::Finite { .. }, Class::Infinity)
            );
            let invalid = invalid_product(a.class, b.class)
                || (product_infinite
                    && matches!(c.class, Class::Infinity)
                    && product_sign != c.sign);
            if let Some(result) = nan(fmt, fmt, p, args, invalid) {
                return Ok(result);
            }
            if product_infinite {
                return Ok((infinity(fmt, product_sign), 0));
            }
            if matches!(c.class, Class::Infinity) {
                return Ok((infinity(fmt, c.sign), 0));
            }
            sum(i, rm, Term::from(a).mul(Term::from(b)), Term::from(c))
        }
        (FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt | FpKind::Fma, _) => {
            Err("incorrect floating-point arithmetic operand count".into())
        }
        (
            FpKind::Eq
            | FpKind::Lt
            | FpKind::Le
            | FpKind::Unordered
            | FpKind::ToInt { .. }
            | FpKind::FromInt { .. }
            | FpKind::Convert(_),
            _,
        ) => Err("not a floating-point arithmetic operation".into()),
    }
}

fn invalid_product(a: Class, b: Class) -> bool {
    matches!(
        (a, b),
        (Class::Zero, Class::Infinity) | (Class::Infinity, Class::Zero)
    )
}

struct Term {
    sign: bool,
    sig: u128,
    exp: i32,
}

impl From<&Number> for Term {
    fn from(n: &Number) -> Self {
        let (sig, exp) = match n.class {
            Class::Zero => (0, 0),
            Class::Finite { sig, exp } => (u128::from(sig), exp),
            Class::Infinity | Class::Nan { .. } => unreachable!("non-finite term"),
        };
        Self {
            sign: n.sign,
            sig,
            exp,
        }
    }
}

impl Term {
    fn mul(self, rhs: Self) -> Self {
        // Binary64 needs at most 53 * 2 bits for the exact product.
        Self {
            sign: self.sign ^ rhs.sign,
            sig: self.sig * rhs.sig,
            exp: self.exp + rhs.exp,
        }
    }

    fn round(self, i: FpInst, rm: Mode) -> Answer {
        pack(i.format, i.policy, rm, self.sign, self.sig, self.exp, false)
    }

    fn top_exp(&self) -> i32 {
        self.exp + (u128::BITS - 1 - self.sig.leading_zeros()) as i32
    }

    // Called with a nonzero significand and an exponent that cannot overflow on left shift.
    fn align(&self, exp: i32) -> (u128, bool) {
        if self.exp >= exp {
            (self.sig << (self.exp - exp), false)
        } else {
            let shift = (exp - self.exp) as u32;
            if shift >= u128::BITS {
                (0, true)
            } else {
                let whole = self.sig >> shift;
                (whole, self.sig != whole << shift)
            }
        }
    }
}

fn sum(i: FpInst, rm: Mode, a: Term, b: Term) -> Answer {
    let cancel_sign = matches!(rm, Mode::Down);
    match (a.sig == 0, b.sig == 0) {
        (true, true) => {
            let sign = if a.sign == b.sign {
                a.sign
            } else {
                cancel_sign
            };
            return Ok((zero(i.format, sign), 0));
        }
        (true, false) => return b.round(i, rm),
        (false, true) => return a.round(i, rm),
        (false, false) => {}
    }

    // Align the leading term at bit 126, leaving one carry bit. Each term has at most
    // 106 bits, so only a term at least 22 exponents smaller can lose a tail. This
    // guarantees exact close cancellation and enough guard bits whenever a tail exists.
    let exp = a.top_exp().max(b.top_exp()) - (u128::BITS as i32 - 2);
    let (left, left_tail) = a.align(exp);
    let (right, right_tail) = b.align(exp);
    let sticky = left_tail || right_tail;
    let (sign, sig) = if a.sign == b.sign {
        (a.sign, left + right)
    } else {
        let (sign, difference) = if left > right {
            (a.sign, left - right)
        } else if right > left {
            (b.sign, right - left)
        } else {
            return Ok((zero(i.format, cancel_sign), 0));
        };
        // A discarded tail belongs to the smaller operand. Subtracting it borrows
        // one unit, leaving a nonzero positive fractional tail for pack to round.
        (sign, difference - u128::from(sticky))
    };
    pack(i.format, i.policy, rm, sign, sig, exp, sticky)
}

fn div(i: FpInst, rm: Mode, sign: bool, a: u64, b: u64, exp: i32) -> Answer {
    // Scale according to both leading bits: the quotient has frac + 2 or frac + 3
    // bits (at least one guard bit), with at most 107 bits in the scaled numerator.
    let shift = i.format.frac() + 2 + a.leading_zeros() - b.leading_zeros();
    let numerator = u128::from(a) << shift;
    let denominator = u128::from(b);
    let quotient = numerator / denominator;
    let sticky = quotient * denominator != numerator;
    pack(
        i.format,
        i.policy,
        rm,
        sign,
        quotient,
        exp - shift as i32,
        sticky,
    )
}

fn sqrt(i: FpInst, rm: Mode, sig: u64, exp: i32) -> Answer {
    // Give the integer root frac + 2 bits, including a guard bit. Allow one
    // fewer radicand bit so the remaining exponent is even (at most 108 bits).
    let bits = u64::BITS - sig.leading_zeros();
    let mut shift = 2 * (i.format.frac() + 2) - bits;
    shift -= (exp - shift as i32).rem_euclid(2) as u32;
    let radicand = u128::from(sig) << shift;
    let root = radicand.isqrt();
    let sticky = root * root != radicand;
    pack(
        i.format,
        i.policy,
        rm,
        false,
        root,
        (exp - shift as i32) / 2,
        sticky,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval<const N: usize>(kind: FpKind, format: FpFormat, rm: Mode, raw: [u64; N]) -> (u64, u8) {
        let policy = FpPolicy::default();
        let args =
            raw.map(|bits| decode(format, policy, bits).expect("valid floating-point input"));
        arithmetic(
            FpInst {
                kind,
                format,
                policy,
            },
            rm,
            &args,
        )
        .expect("valid floating-point result")
    }

    #[test]
    fn fma_rounds_only_after_cancellation() {
        let fma = |raw| eval(FpKind::Fma, FpFormat::F32, Mode::NearestEven, raw);
        assert_eq!(
            fma([0x3f80_0001, 0x3f7f_fffe, 0xbf80_0000]),
            (0xa880_0000, 0)
        );
        assert_eq!(
            fma([0x7f7f_ffff, 0x4000_0000, 0xff7f_ffff]),
            (0x7f7f_ffff, 0)
        );
        assert_eq!(fma([1, 0x3f00_0000, 1]), (2, UNDERFLOW | INEXACT));
    }

    #[test]
    fn fma_reports_invalid_product_with_quiet_nan_addend() {
        assert_eq!(
            eval(
                FpKind::Fma,
                FpFormat::F32,
                Mode::NearestEven,
                [0, 0x7f80_0000, 0x7fc0_1234]
            ),
            (0x7fc0_1234, INVALID),
        );
    }

    #[test]
    fn subtraction_borrows_from_discarded_tail() {
        let one = 0x3ff0_0000_0000_0000;
        let sub = |rm| eval(FpKind::Sub, FpFormat::F64, rm, [one, 1]);
        assert_eq!(sub(Mode::NearestEven), (one, INEXACT));
        assert_eq!(sub(Mode::Down), (one - 1, INEXACT));
    }
}
