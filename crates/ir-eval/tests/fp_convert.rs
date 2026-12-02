use std::cmp::Ordering::{Equal, Greater, Less};

use ir_core::ast::{
    Bits, FpFormat::*, FpInst, FpKind::*, FpPolicy, NanPolicy, Op, Tininess, Width,
};
use ir_core::ast::{FpFormat, FpKind};
use ir_eval::pure::eval_pure;

const INEXACT: u64 = 1;
const UNDERFLOW: u64 = 2;
const OVERFLOW: u64 = 4;
const INVALID: u64 = 16;

// Smallest f64 that rounds to the minimum f32 normal at 24-bit precision
// with an unbounded exponent: 2^-126 - 2^-151, a nearest-even tie.
const F32_MIN_NORMAL_NEAREST: u64 = 0x380f_ffff_f000_0000;

fn width(n: u16) -> Width {
    Width::new(n).expect("nonzero width")
}

fn fp(format: FpFormat, kind: FpKind) -> FpInst {
    FpInst {
        format,
        kind,
        policy: FpPolicy::default(),
    }
}

fn to_int(format: FpFormat, width: Width, signed: bool) -> FpInst {
    fp(format, ToInt { width, signed })
}

fn from_int(format: FpFormat, width: Width, signed: bool) -> FpInst {
    fp(format, FromInt { width, signed })
}

fn eval<const N: usize>(i: FpInst, rm: u64, raw: [u64; N]) -> Result<Vec<Bits>, String> {
    let input = if let FromInt { width, .. } = i.kind {
        width
    } else {
        i.format.width()
    };
    let values = raw.map(|value| Bits::from_u64(input, value));
    let mode = Bits::from_u64(width(3), rm);
    let mut args = values.each_ref().to_vec();
    args.push(&mode);
    let mut out = Vec::new();
    eval_pure(&Op::Fp(i), &args, &mut out)?;
    Ok(out)
}

fn check<const N: usize>(i: FpInst, rm: u64, raw: [u64; N], (value, flags): (u64, u64)) {
    let out = eval(i, rm, raw).expect("floating-point evaluation");
    assert_eq!(
        out.as_slice(),
        &[
            Bits::from_u64(i.result_width(), value),
            Bits::from_u64(width(5), flags)
        ],
        "{i:?} mode={rm} inputs={raw:x?}",
    );
}

#[test]
fn comparisons_distinguish_ordered_quiet_and_signaling_predicates() {
    for (fmt, one) in [(F32, 0x3f80_0000), (F64, 0x3ff0_0000_0000_0000)] {
        let sign = fmt.sign_mask();
        let inf = fmt.exp_mask();
        for (lhs, rhs, order) in [
            (sign, 0, Equal),
            (one, one + 1, Less),
            (sign | one, sign | (one + 1), Greater),
            (sign | one, one, Less),
            (sign | inf, sign | one, Less),
            (inf, one, Greater),
            (inf, inf, Equal),
            (sign | 1, 0, Less),
            (0, 1, Less),
        ] {
            for (kind, result) in [
                (Eq, order == Equal),
                (Lt, order == Less),
                (Le, order != Greater),
                (Unordered, false),
            ] {
                check(fp(fmt, kind), 0, [lhs, rhs], (u64::from(result), 0));
            }
        }
        for (value, signaling) in [(inf | fmt.quiet_mask() | 1, false), (inf | 1, true)] {
            for (kind, signaling_predicate) in
                [(Eq, false), (Lt, true), (Le, true), (Unordered, false)]
            {
                let expected = (
                    u64::from(kind == Unordered),
                    if signaling || signaling_predicate {
                        INVALID
                    } else {
                        0
                    },
                );
                check(fp(fmt, kind), 0, [value, one], expected);
                check(fp(fmt, kind), 3, [one, value], expected);
            }
        }
        let mut i = fp(fmt, Eq);
        i.policy.daz = true;
        check(i, 0, [1, sign | 1], (1, 0));
        i.policy.trap_subnormal = true;
        assert!(eval(i, 0, [0, 1]).is_err());
    }
}

#[test]
fn format_conversion_keeps_nan_sign_and_high_payload_bits() {
    let payload = 0x12_3456;
    let narrow_snan = 0xff80_0000 | payload;
    let narrow_qnan = 0xffc0_0000 | payload;
    let wide_snan = 0xfff0_0000_0000_0000 | (payload << 29);
    let wide_qnan = 0xfff8_0000_0000_0000 | (payload << 29);
    let mut widen = fp(F32, Convert(F64));
    let mut narrow = fp(F64, Convert(F32));
    check(widen, 0, [narrow_snan], (wide_qnan, INVALID));
    check(widen, 0, [narrow_qnan], (wide_qnan, 0));
    check(narrow, 0, [wide_snan | 1], (narrow_qnan, INVALID));
    check(narrow, 0, [wide_qnan | 1], (narrow_qnan, 0));
    check(narrow, 0, [0x7ff0_0000_0000_0001], (0x7fc0_0000, INVALID));
    check(
        fp(F32, Convert(F32)),
        0,
        [narrow_snan],
        (narrow_qnan, INVALID),
    );
    widen.policy.nan = NanPolicy::Canonical;
    narrow.policy.nan = NanPolicy::Canonical;
    check(widen, 0, [narrow_qnan], (0x7ff8_0000_0000_0000, 0));
    check(narrow, 0, [wide_snan], (0x7fc0_0000, INVALID));
}

#[test]
fn format_conversion_directed_rounding_and_subnormal_policies() {
    let mut i = fp(F64, Convert(F32));
    let sign64 = F64.sign_mask();
    let sign32 = F32.sign_mask();
    let midpoint = 0x3ff0_0000_1000_0000; // 1 + 2^-24
    let half_min_sub = 0x3690_0000_0000_0000; // 2^-150
    let beyond_max = 0x47f0_0000_0000_0000; // 2^128
    for rm in 0..4 {
        check(
            i,
            rm,
            [midpoint],
            (0x3f80_0000 + u64::from(rm == 3), INEXACT),
        );
        check(
            i,
            rm,
            [sign64 | midpoint],
            (0xbf80_0000 + u64::from(rm == 2), INEXACT),
        );
        check(
            i,
            rm,
            [half_min_sub],
            (u64::from(rm == 3), UNDERFLOW | INEXACT),
        );
        check(
            i,
            rm,
            [sign64 | half_min_sub],
            (sign32 | u64::from(rm == 2), UNDERFLOW | INEXACT),
        );
        let over = if rm == 0 || rm == 3 {
            0x7f80_0000
        } else {
            0x7f7f_ffff
        };
        check(i, rm, [beyond_max], (over, OVERFLOW | INEXACT));
    }

    let subnormal_midpoint = 0x380f_ffff_e000_0000;
    check(
        i,
        0,
        [subnormal_midpoint],
        (0x0080_0000, UNDERFLOW | INEXACT),
    );
    check(i, 0, [F32_MIN_NORMAL_NEAREST], (0x0080_0000, INEXACT));
    i.policy.tininess = Tininess::Before;
    check(
        i,
        0,
        [F32_MIN_NORMAL_NEAREST],
        (0x0080_0000, UNDERFLOW | INEXACT),
    );

    let min_sub = 0xb6a0_0000_0000_0000; // -2^-149
    check(i, 0, [min_sub], (sign32 | 1, 0));
    i.policy.ftz = true;
    check(i, 0, [min_sub], (sign32, UNDERFLOW | INEXACT));
    i.policy.trap_subnormal = true;
    assert!(eval(i, 0, [min_sub]).is_err());
    check(i, 0, [half_min_sub], (0, UNDERFLOW | INEXACT));

    let mut widen = fp(F32, Convert(F64));
    check(widen, 0, [sign32 | 1], (min_sub, 0));
    widen.policy.daz = true;
    check(widen, 0, [sign32 | 1], (sign64, 0));
    widen.policy.trap_subnormal = true;
    assert!(eval(widen, 0, [sign32 | 1]).is_err());
}

#[test]
fn to_integer_range_check_uses_rounded_value() {
    for (signed, value, rm, result, flags) in [
        (true, -1.0, 0, 1, 0),
        (true, 1.0, 0, 1, INVALID),
        (true, -0.5, 0, 0, INEXACT),
        (true, -0.5, 2, 1, INEXACT),
        (true, 0.5, 0, 0, INEXACT),
        (true, 0.5, 3, 1, INVALID),
        (false, -0.0, 0, 0, 0),
        (false, -0.5, 0, 0, INEXACT),
        (false, -0.5, 2, 1, INVALID),
        (false, -0.75, 0, 1, INVALID),
        (false, -0.75, 1, 0, INEXACT),
        (false, -0.75, 3, 0, INEXACT),
        (false, 0.5, 3, 1, INEXACT),
        (false, 1.5, 0, 1, INVALID),
        (false, 1.5, 1, 1, INEXACT),
    ] {
        let i = to_int(F32, Width::B1, signed);
        check(i, rm, [u64::from(f32::to_bits(value))], (result, flags));
    }
    let i = to_int(F64, Width::B8, true);
    for (value, rm, result, flags) in [
        (126.5, 0, 126, INEXACT),
        (127.5, 0, 128, INVALID),
        (127.5, 2, 127, INEXACT),
        (-128.5, 0, 128, INEXACT),
        (-128.5, 2, 128, INVALID),
    ] {
        check(i, rm, [f64::to_bits(value)], (result, flags));
    }
}

#[test]
fn to_integer_64_bit_limits_and_special_values() {
    let signed = to_int(F64, Width::B64, true);
    let unsigned = to_int(F64, Width::B64, false);
    let min_i64 = 1u64 << 63;
    let pow63 = 0x43e0_0000_0000_0000;
    let pow64 = 0x43f0_0000_0000_0000;
    for rm in 0..4 {
        check(signed, rm, [F64.sign_mask() | pow63], (min_i64, 0));
        check(
            signed,
            rm,
            [F64.sign_mask() | (pow63 + 1)],
            (min_i64, INVALID),
        );
        check(signed, rm, [pow63 - 1], (min_i64 - 1024, 0));
        check(signed, rm, [pow63], (min_i64, INVALID));
        check(unsigned, rm, [pow64 - 1], (u64::MAX - 2047, 0));
        check(unsigned, rm, [pow64], (u64::MAX, INVALID));
    }
    for raw in [
        f64::MAX.to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_0001,
        0x7ff0_0000_0000_0001,
    ] {
        check(signed, 1, [raw], (min_i64, INVALID));
        check(unsigned, 1, [raw], (u64::MAX, INVALID));
    }
    check(unsigned, 1, [F64.sign_mask() | 1], (0, INEXACT));
    let mut daz = unsigned;
    daz.policy.daz = true;
    check(daz, 1, [F64.sign_mask() | 1], (0, 0));
}

#[test]
fn from_integer_honors_signed_width_and_directed_rounding() {
    check(from_int(F32, Width::B1, true), 0, [1], (0xbf80_0000, 0));
    check(from_int(F32, Width::B1, false), 0, [1], (0x3f80_0000, 0));
    check(from_int(F32, width(9), true), 0, [0x101], (0xc37f_0000, 0));
    let signed32 = from_int(F32, Width::B64, true);
    let signed64 = from_int(F64, Width::B64, true);
    let unsigned64 = from_int(F64, Width::B64, false);
    let midpoint = (1 << 24) + 1;
    let pow64 = 0x43f0_0000_0000_0000;
    let neg_pow63 = 0xc3e0_0000_0000_0000;
    for rm in 0..4 {
        check(
            signed32,
            rm,
            [midpoint],
            (0x4b80_0000 + u64::from(rm == 3), INEXACT),
        );
        check(
            signed32,
            rm,
            [midpoint.wrapping_neg()],
            (0xcb80_0000 + u64::from(rm == 2), INEXACT),
        );
        check(signed64, rm, [i64::MIN as u64], (neg_pow63, 0));
        check(
            signed64,
            rm,
            [(i64::MIN + 1) as u64],
            (neg_pow63 - u64::from(rm == 1 || rm == 3), INEXACT),
        );
        check(
            unsigned64,
            rm,
            [u64::MAX],
            (pow64 - u64::from(rm == 1 || rm == 2), INEXACT),
        );
    }
}

#[test]
fn standard_format_and_integer_conversions_match_host_precision() {
    let widen = fp(F32, Convert(F64));
    let narrow = fp(F64, Convert(F32));
    let to_unsigned = to_int(F64, Width::B64, false);
    let from_signed = from_int(F32, Width::B64, true);
    let from_unsigned = from_int(F64, Width::B64, false);
    let mut raw = 0x64ca_fe32_f00d_u64;
    for sample in [0.0, -0.0, f64::INFINITY, f64::NEG_INFINITY] {
        let single = sample as f32;
        check(
            narrow,
            0,
            [sample.to_bits()],
            (u64::from(single.to_bits()), 0),
        );
        check(
            widen,
            0,
            [u64::from(single.to_bits())],
            (sample.to_bits(), 0),
        );
    }
    for _ in 0..256 {
        raw ^= raw << 13;
        raw ^= raw >> 7;
        raw ^= raw << 17;
        let single = f32::from_bits(raw as u32);
        if !single.is_nan() {
            check(
                widen,
                0,
                [u64::from(single.to_bits())],
                (f64::from(single).to_bits(), 0),
            );
        }
        let double = f64::from_bits(raw);
        if !double.is_nan() {
            let single = double as f32;
            let bits = u64::from(single.to_bits());
            let flags = if f64::from(single) == double {
                0
            } else if single.is_infinite() {
                OVERFLOW | INEXACT
            } else if double.abs() < f64::from_bits(F32_MIN_NORMAL_NEAREST) {
                UNDERFLOW | INEXACT
            } else {
                INEXACT
            };
            check(narrow, 0, [raw], (bits, flags));
        }
        let trunc = double.trunc();
        let expected = if (0.0..18_446_744_073_709_551_616.0).contains(&trunc) {
            (trunc as u64, u64::from(double != trunc))
        } else {
            (u64::MAX, INVALID)
        };
        check(to_unsigned, 1, [raw], expected);
        let signed = (raw as i64) as f32;
        let unsigned = raw as f64;
        let flags = u64::from(signed as i128 != i128::from(raw as i64));
        check(from_signed, 0, [raw], (u64::from(signed.to_bits()), flags));
        let flags = u64::from(unsigned as u128 != u128::from(raw));
        check(from_unsigned, 0, [raw], (unsigned.to_bits(), flags));
    }
}
