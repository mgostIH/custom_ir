//! Binary floating-point arithmetic uses only integer operations. The exact finite magnitude at
//! the packing boundary is `(mag + discarded_fraction) * 2^exp`, with the fraction in [0,1).
//! All arithmetic paths round once, after normalization and any gradual underflow.
use crate::pure::PureError;
use ir_core::ast::*;
mod arithmetic;
mod convert;

const INVALID: u8 = 16;
const DIVZERO: u8 = 8;
const OVERFLOW: u8 = 4;
const UNDERFLOW: u8 = 2;
const INEXACT: u8 = 1;
type Answer = Result<(u64, u8), PureError>;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    NearestEven,
    Zero,
    Down,
    Up,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Class {
    Zero,
    Finite { sig: u64, exp: i32 },
    Infinity,
    Nan { signaling: bool },
}
#[derive(Clone, Copy, Debug)]
struct Number {
    sign: bool,
    raw: u64,
    class: Class,
}
fn zero(f: FpFormat, sign: bool) -> u64 {
    if sign { f.sign_mask() } else { 0 }
}
fn infinity(f: FpFormat, sign: bool) -> u64 {
    zero(f, sign) | f.exp_mask()
}
fn decode(f: FpFormat, p: FpPolicy, mut raw: u64) -> Result<Number, PureError> {
    let sign = raw & f.sign_mask() != 0;
    let frac = raw & f.frac_mask();
    let field = raw & f.exp_mask();
    let class = if field == 0 {
        if frac == 0 {
            Class::Zero
        } else if p.trap_subnormal {
            return Err(PureError::Trap(TrapReason::FpSubnormal));
        } else if p.daz {
            raw = zero(f, sign);
            Class::Zero
        } else {
            Class::Finite {
                sig: frac,
                exp: 1 - f.bias() - f.frac() as i32,
            }
        }
    } else if field == f.exp_mask() {
        if frac == 0 {
            Class::Infinity
        } else {
            Class::Nan {
                signaling: frac & f.quiet_mask() == 0,
            }
        }
    } else {
        Class::Finite {
            sig: (1u64 << f.frac()) | frac,
            exp: (field >> f.frac()) as i32 - f.bias() - f.frac() as i32,
        }
    };
    Ok(Number { sign, raw, class })
}
/// A signaling operand or independent invalid operation raises invalid. The policy
/// selects a quieted first NaN (even if a later operand is signaling) or a canonical NaN.
fn nan(
    src: FpFormat,
    dst: FpFormat,
    p: FpPolicy,
    ns: &[Number],
    invalid: bool,
) -> Option<(u64, u8)> {
    let flags = if invalid || ns.iter().any(|n| n.class == Class::Nan { signaling: true }) {
        INVALID
    } else {
        0
    };
    let first = ns.iter().find(|n| matches!(n.class, Class::Nan { .. }));
    if first.is_none() && !invalid {
        return None;
    }
    let mut result = dst.exp_mask() | dst.quiet_mask();
    if let Some(n) = first
        && p.nan != NanPolicy::Canonical
    {
        let payload = n.raw & src.frac_mask();
        result |= zero(dst, n.sign)
            | if dst.frac() > src.frac() {
                payload << (dst.frac() - src.frac())
            } else {
                payload >> (src.frac() - dst.frac())
            };
    } else if p.nan == NanPolicy::FirstNegative {
        result |= dst.sign_mask();
    }
    Some((result, flags))
}
/// Round magnitude right by `shift` bits. For a left shift callers guarantee an exact fit.
fn round_integer(mag: u128, shift: i32, sticky: bool, sign: bool, rm: Mode) -> (u128, bool) {
    if shift < 0 {
        debug_assert!(!sticky);
        return (mag << (-shift), false);
    }
    let (main, guard, tail) = match shift {
        0 => (mag, false, sticky),
        1..=127 => (
            mag >> shift,
            mag >> (shift - 1) & 1 != 0,
            sticky || mag & ((1u128 << (shift - 1)) - 1) != 0,
        ),
        128 => (
            0,
            mag >> 127 != 0,
            sticky || mag & ((1u128 << 127) - 1) != 0,
        ),
        _ => (0, false, sticky || mag != 0),
    };
    let inexact = guard || tail;
    let inc = match rm {
        Mode::NearestEven => guard && (tail || main & 1 != 0),
        Mode::Zero => false,
        Mode::Down => sign && inexact,
        Mode::Up => !sign && inexact,
    };
    (main + u128::from(inc), inexact)
}
fn pack(
    f: FpFormat,
    p: FpPolicy,
    rm: Mode,
    sign: bool,
    mag: u128,
    exp: i32,
    sticky: bool,
) -> Answer {
    if mag == 0 && !sticky {
        return Ok((zero(f, sign), 0));
    }
    debug_assert_ne!(mag, 0, "nonzero tail requires a retained leading bit");
    let top = (127 - mag.leading_zeros()) as i32 + exp;
    let emin = 1 - f.bias();
    let emax = f.bias();
    let frac = f.frac() as i32;
    let mut exponent = top.max(emin);
    let (mut sig, inexact) = round_integer(mag, exponent - frac - exp, sticky, sign, rm);
    let hidden = 1u128 << frac;
    if sig == hidden * 2 {
        sig >>= 1;
        exponent += 1;
    }
    if exponent > emax {
        let infinite = match rm {
            Mode::NearestEven => true,
            Mode::Zero => false,
            Mode::Up => !sign,
            Mode::Down => sign,
        };
        return Ok((
            zero(f, sign)
                | if infinite {
                    f.exp_mask()
                } else {
                    f.exp_mask() - 1
                },
            OVERFLOW | INEXACT,
        ));
    }
    let sub = sig < hidden;
    // IEEE tininess-after uses an unbounded exponent and target precision. At the smallest
    // normal boundary this can be tiny even though final subnormal rounding yields a normal.
    let tiny = inexact
        && top < emin
        && (sub
            || p.tininess == Tininess::Before
            || top < emin - 1
            || round_integer(mag, top - frac - exp, sticky, sign, rm).0 < hidden * 2);
    let flags = if inexact {
        INEXACT | if tiny { UNDERFLOW } else { 0 }
    } else {
        0
    };
    if sub && sig != 0 {
        if p.trap_subnormal {
            return Err(PureError::Trap(TrapReason::FpSubnormal));
        }
        if p.ftz {
            return Ok((zero(f, sign), UNDERFLOW | INEXACT));
        }
    }
    let field = if sub {
        0
    } else {
        ((exponent + f.bias()) as u64) << frac
    };
    Ok((
        zero(f, sign) | field | ((sig as u64) & f.frac_mask()),
        flags,
    ))
}
pub(super) fn evaluate(i: FpInst, args: &[&Bits], out: &mut Vec<Bits>) -> Result<(), PureError> {
    let (mode, raw) = args.split_last().ok_or("missing FP rounding mode")?;
    let rm = match mode.low_u64() {
        0 => Mode::NearestEven,
        1 => Mode::Zero,
        2 => Mode::Down,
        3 => Mode::Up,
        _ => return Err(PureError::Trap(TrapReason::FpRoundingMode)),
    };
    let (bits, flags) = match i.kind {
        FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt | FpKind::Fma => {
            let dec = |v: &&Bits| decode(i.format, i.policy, v.low_u64());
            match raw {
                [a] if i.kind == FpKind::Sqrt => arithmetic::arithmetic(i, rm, &[dec(a)?]),
                [a, b] if !matches!(i.kind, FpKind::Sqrt | FpKind::Fma) => {
                    arithmetic::arithmetic(i, rm, &[dec(a)?, dec(b)?])
                }
                [a, b, c] if i.kind == FpKind::Fma => {
                    arithmetic::arithmetic(i, rm, &[dec(a)?, dec(b)?, dec(c)?])
                }
                _ => return Err("wrong floating arithmetic operand count".into()),
            }
        }
        FpKind::Eq
        | FpKind::Lt
        | FpKind::Le
        | FpKind::Unordered
        | FpKind::Convert(_)
        | FpKind::ToInt { .. }
        | FpKind::FromInt { .. } => convert::convert(i, rm, raw),
    }?;
    out.extend([
        Bits::from_u64(i.result_width(), bits),
        Bits::from_u64(Width::B5, flags.into()),
    ]);
    Ok(())
}
