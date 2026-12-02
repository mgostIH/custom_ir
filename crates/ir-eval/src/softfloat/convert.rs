use std::cmp::Ordering;

use ir_core::ast::Width;

use super::*;

pub(super) fn convert(i: FpInst, rm: Mode, raw: &[&Bits]) -> Answer {
    let compare_op = matches!(
        i.kind,
        FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered
    );
    if raw.len() != 1 + usize::from(compare_op) {
        return Err("wrong floating comparison or conversion operand count".into());
    }
    let src = i.format;
    let p = i.policy;
    let bits = raw[0].low_u64();
    match i.kind {
        FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => {
            let a = decode(src, p, bits)?;
            let b = decode(src, p, raw[1].low_u64())?;
            Ok(compare(i.kind, src, a, b))
        }
        FpKind::Convert(dst) => {
            let a = decode(src, p, bits)?;
            match a.class {
                Class::Zero => Ok((zero(dst, a.sign), 0)),
                Class::Infinity => Ok((infinity(dst, a.sign), 0)),
                Class::Nan { .. } => Ok(nan(src, dst, p, &[a], false).expect("decoded NaN")),
                Class::Finite { sig, exp } => pack(dst, p, rm, a.sign, u128::from(sig), exp, false),
            }
        }
        FpKind::ToInt { width, signed } => Ok(to_int(decode(src, p, bits)?, rm, width, signed)),
        FpKind::FromInt { width, signed } => {
            let (sign, mag) = if signed {
                let shift = 64 - width.bits();
                let value = ((bits << shift) as i64) >> shift;
                (value < 0, value.unsigned_abs())
            } else {
                (false, bits)
            };
            pack(src, p, rm, sign, u128::from(mag), 0, false)
        }
        FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt | FpKind::Fma => {
            unreachable!("not a floating-point conversion or comparison")
        }
    }
}

fn compare(kind: FpKind, fmt: FpFormat, a: Number, b: Number) -> (u64, u8) {
    let unordered = matches!(a.class, Class::Nan { .. }) || matches!(b.class, Class::Nan { .. });
    if unordered {
        let invalid = matches!(kind, FpKind::Lt | FpKind::Le)
            || matches!(a.class, Class::Nan { signaling: true })
            || matches!(b.class, Class::Nan { signaling: true });
        return (
            u64::from(kind == FpKind::Unordered),
            if invalid { INVALID } else { 0 },
        );
    }
    if kind == FpKind::Unordered {
        return (0, 0);
    }

    // Non-NaN IEEE encodings increase with absolute value. Decode has already applied DAZ.
    let x = a.raw & !fmt.sign_mask();
    let y = b.raw & !fmt.sign_mask();
    let order = if x == 0 && y == 0 {
        Ordering::Equal
    } else if a.sign != b.sign {
        b.sign.cmp(&a.sign)
    } else if a.sign {
        y.cmp(&x)
    } else {
        x.cmp(&y)
    };
    let result = if kind == FpKind::Eq {
        order == Ordering::Equal
    } else {
        order == Ordering::Less || (kind == FpKind::Le && order == Ordering::Equal)
    };
    (u64::from(result), 0)
}

fn to_int(a: Number, rm: Mode, width: Width, signed: bool) -> (u64, u8) {
    let bits = width.bits();
    let mask = u64::MAX >> (64 - bits);
    let (limit, indefinite) = if signed {
        let sign_bit = 1u64 << (bits - 1);
        (sign_bit - u64::from(!a.sign), sign_bit)
    } else {
        (if a.sign { 0 } else { mask }, mask)
    };
    let (sig, exp) = match a.class {
        Class::Zero => return (0, 0),
        Class::Nan { .. } | Class::Infinity => return (indefinite, INVALID),
        Class::Finite { sig, exp } => (sig, exp),
    };
    // Any nonzero significand shifted this far already exceeds the destination range.
    if exp >= i32::from(bits) {
        return (indefinite, INVALID);
    }
    let (mag, lost) = round_integer(u128::from(sig), -exp, false, a.sign, rm);
    // Range is tested after rounding: a negative fraction may round to unsigned zero.
    if mag > u128::from(limit) {
        return (indefinite, INVALID);
    }
    let value = mag as u64;
    let value = if a.sign {
        value.wrapping_neg() & mask
    } else {
        value
    };
    (value, if lost { INEXACT } else { 0 })
}
