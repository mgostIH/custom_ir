use super::{CAUSES, FPE, UNIMPLEMENTED_CAUSE, read_fcsr, read_fpr, valid_fpr, write_fpr};
use crate::FCSR;
use crate::build::{Builder, Val, lit};
use ir_core::ast::*;

const CONDITION: u64 = 1 << 23;
const FS: u64 = 1 << 24;
const INVALID: u64 = 1 << 4;
const TINY_FLAGS: u64 = 0b11; // Underflow and inexact.

#[derive(Clone, Copy)]
enum Math {
    Float(FpInst, Option<u64>),
    Sign(FpFormat, Binary),
    Move,
    Compare(FpFormat, u32),
}

fn decode(w: u32) -> Option<Math> {
    use FpFormat::{F32, F64};
    let fmt = (w >> 21) & 31;
    let float = match fmt {
        16 => Some(F32),
        17 => Some(F64),
        _ => None,
    };
    let fun = w & 63;
    let (format, kind, rounding) = match fun {
        0..=3 => (
            float?,
            [FpKind::Add, FpKind::Sub, FpKind::Mul, FpKind::Div][fun as usize],
            None,
        ),
        0x30..=0x3f if (w >> 6) & 31 == 0 => return Some(Math::Compare(float?, fun & 15)),
        // Unary instructions require the ft field to be zero.
        _ if (w >> 16) & 31 != 0 => return None,
        4 => (float?, FpKind::Sqrt, None),
        5 => return Some(Math::Sign(float?, Binary::And)),
        6 if float.is_some() => return Some(Math::Move),
        7 => return Some(Math::Sign(float?, Binary::Xor)),
        8..=15 | 0x24 | 0x25 => {
            let width = if matches!(fun, 8..=11 | 0x25) {
                Width::B64
            } else {
                Width::B32
            };
            // ROUND, TRUNC, CEIL, FLOOR in IR's rounding-mode encoding.
            let rounding = (fun <= 15).then(|| [0, 1, 3, 2][(fun & 3) as usize]);
            (
                float?,
                FpKind::ToInt {
                    width,
                    signed: true,
                },
                rounding,
            )
        }
        0x20 | 0x21 => {
            let dst = if fun == 0x20 { F32 } else { F64 };
            match float {
                Some(src) if src != dst => (src, FpKind::Convert(dst), None),
                None if matches!(fmt, 20 | 21) => {
                    let width = if fmt == 20 { Width::B32 } else { Width::B64 };
                    (
                        dst,
                        FpKind::FromInt {
                            width,
                            signed: true,
                        },
                        None,
                    )
                }
                Some(_) | None => return None,
            }
        }
        _ => return None,
    };
    let policy = FpPolicy {
        nan: NanPolicy::Canonical,
        // For operations that can produce tiny results, the IR must return the
        // result and flags so we can latch Cause.E or apply VR4300's directed FS.
        // Others still guard sources before the FP op to latch Cause.E first.
        trap_subnormal: !allows_tiny_result(kind),
        ..FpPolicy::default()
    };
    Some(Math::Float(
        FpInst {
            kind,
            format,
            policy,
        },
        rounding,
    ))
}

fn allows_tiny_result(kind: FpKind) -> bool {
    matches!(
        kind,
        FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Convert(FpFormat::F32)
    )
}

pub(super) fn lower(b: &mut Builder, w: u32) -> bool {
    let Some(op) = decode(w) else {
        return false;
    };
    let ft = (w >> 16) & 31;
    let fs = (w >> 11) & 31;
    let fd = (w >> 6) & 31;
    let (src, dst, binary) = match op {
        // MOV.S physically copies the entire cell, even in FR=0.
        Math::Move => (Width::B64, Some(Width::B64), false),
        Math::Sign(fmt, _) => (fmt.width(), Some(fmt.width()), false),
        Math::Compare(fmt, _) => (fmt.width(), None, true),
        Math::Float(i, _) => {
            let src = if let FpKind::FromInt { width, .. } = i.kind {
                width
            } else {
                i.format.width()
            };
            (
                src,
                Some(i.result_width()),
                matches!(
                    i.kind,
                    FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div
                ),
            )
        }
    };
    // Chapter 17 leaves odd arithmetic FPR operands undefined in FR=0,
    // including the single-precision forms; word transfers use different rules.
    let valid = |r, width| valid_fpr(b, r, width) && (b.fr1() || r & 1 == 0);
    if !valid(fs, src) || (binary && !valid(ft, src)) || dst.is_some_and(|width| !valid(fd, width))
    {
        b.trap(TrapReason::Unimplemented);
        return true;
    }

    let lhs = read_fpr(b, fs, src);
    if matches!(op, Math::Move) {
        write_fpr(b, fd, lhs);
        return true;
    }
    let rhs = binary.then(|| read_fpr(b, ft, src));
    let csr = Status::read(b);
    let result = match op {
        Math::Move => unreachable!(),
        Math::Sign(fmt, sign_op) => {
            let signaling = check_sources(b, csr, fmt, lhs, None);
            let mask = if sign_op == Binary::Xor {
                fmt.sign_mask()
            } else {
                !fmt.sign_mask()
            };
            let result = b.bin(sign_op, lhs, lit(src, mask));
            let flags = invalid_flag(b, signaling);
            let result = b.select(signaling, legacy_nan(fmt), result);
            csr.complete(b, flags, None);
            result
        }
        Math::Compare(fmt, cond) => {
            compare(b, csr, fmt, cond, lhs, rhs.expect("two compare operands"));
            return true;
        }
        Math::Float(inst, rounding) => compute(b, csr, inst, rounding, lhs, rhs),
    };
    // VR4300 clears the upper word on 32-bit computational writes (the
    // UpperBitsOf32BitOperation{Full,Half} hardware probes in n64-systemtest).
    let cell = b.cast(result, Width::B64, false);
    write_fpr(b, fd, cell);
    true
}

#[derive(Clone, Copy)]
struct Status {
    base: Val,
    enables: Val,
}

impl Status {
    fn read(b: &mut Builder) -> Self {
        let csr = read_fcsr(b);
        let base = b.bin(Binary::And, csr, lit(Width::B32, !CAUSES));
        let enables = b.extract(csr, 7, Width::B5);
        Self { base, enables }
    }

    fn rounding(self, b: &mut Builder) -> Val {
        let rm = b.cast(self.base, Width::B3, false);
        let rm = b.bin(Binary::And, rm, lit(Width::B3, 3));
        // MIPS 2=+inf, 3=-inf; IR swaps those two values.
        let directed = b.extract(rm, 1, Width::B1);
        let directed = b.cast(directed, Width::B3, false);
        b.bin(Binary::Xor, rm, directed)
    }

    fn unimplemented_if(self, b: &mut Builder, when: Val, reason: TrapReason) {
        let (bad, ok) = b.split(when);
        b.at(bad);
        // Appendix B.1.5: E clears the other Cause bits on VR4300.
        let status = b.bin(Binary::Or, self.base, lit(Width::B32, UNIMPLEMENTED_CAUSE));
        b.set_reg(FCSR, status);
        b.trap(reason);
        b.at(ok);
    }

    fn complete(self, b: &mut Builder, flags: Val, condition: Option<Val>) {
        // FP IR and FCSR use the same order within each five-bit field.
        let enabled = b.bin(Binary::And, flags, self.enables);
        let trap = b.bin(Binary::Ne, enabled, lit(Width::B5, 0));
        let flags = b.cast(flags, Width::B32, false);
        let cause = b.bin(Binary::Shl, flags, lit(Width::B32, 12));
        let status = b.bin(Binary::Or, self.base, cause);
        let sticky = b.bin(Binary::Shl, flags, lit(Width::B32, 2));
        let mut completed = b.bin(Binary::Or, status, sticky);
        if let Some(condition) = condition {
            completed = b.bin(Binary::And, completed, lit(Width::B32, !CONDITION));
            let condition = b.cast(condition, Width::B32, false);
            let condition = b.bin(Binary::Shl, condition, lit(Width::B32, 23));
            completed = b.bin(Binary::Or, completed, condition);
        }
        // On a taken exception only Cause changes; neither sticky flags nor C
        // change, even if another exception from the same op was masked (§7.2.4).
        let fcsr = b.select(trap, status, completed);
        b.set_reg(FCSR, fcsr);
        b.trap_if(trap, FPE);
    }
}

fn magnitude(b: &mut Builder, fmt: FpFormat, bits: Val) -> Val {
    b.bin(Binary::And, bits, lit(fmt.width(), !fmt.sign_mask()))
}

fn subnormal(b: &mut Builder, fmt: FpFormat, magnitude: Val) -> Val {
    let tiny = b.bin(Binary::ULe, magnitude, lit(fmt.width(), fmt.frac_mask()));
    let nonzero = b.bin(Binary::Ne, magnitude, lit(fmt.width(), 0));
    b.bin(Binary::And, tiny, nonzero)
}

fn any_operand(
    b: &mut Builder,
    lhs: Val,
    rhs: Option<Val>,
    test: impl Fn(&mut Builder, Val) -> Val,
) -> Val {
    let l = test(b, lhs);
    if let Some(rhs) = rhs {
        let r = test(b, rhs);
        b.bin(Binary::Or, l, r)
    } else {
        l
    }
}

fn check_sources(b: &mut Builder, csr: Status, fmt: FpFormat, lhs: Val, rhs: Option<Val>) -> Val {
    let lhs = magnitude(b, fmt, lhs);
    let rhs = rhs.map(|rhs| magnitude(b, fmt, rhs));
    let subnormal = any_operand(b, lhs, rhs, |b, v| subnormal(b, fmt, v));
    csr.unimplemented_if(b, subnormal, TrapReason::FpSubnormal);

    // VR4300's most-significant fraction bit denotes *signaling*, not quiet.
    let signal_start = lit(fmt.width(), fmt.exp_mask() | fmt.quiet_mask());
    let quiet = any_operand(b, lhs, rhs, |b, v| {
        let nan = b.bin(Binary::ULt, lit(fmt.width(), fmt.exp_mask()), v);
        let not_signaling = b.bin(Binary::ULt, v, signal_start);
        b.bin(Binary::And, nan, not_signaling)
    });
    csr.unimplemented_if(b, quiet, FPE);
    any_operand(b, lhs, rhs, |b, v| b.bin(Binary::ULe, signal_start, v))
}

fn invalid_flag(b: &mut Builder, invalid: Val) -> Val {
    b.select(invalid, lit(Width::B5, INVALID), lit(Width::B5, 0))
}

fn legacy_nan(fmt: FpFormat) -> Val {
    lit(fmt.width(), fmt.exp_mask() | (fmt.quiet_mask() - 1))
}

fn fp(b: &mut Builder, inst: FpInst, lhs: Val, rhs: Option<Val>, rm: Val) -> [Val; 2] {
    let widths = [inst.result_width(), Width::B5];
    if let Some(rhs) = rhs {
        b.multi(Op::Fp(inst), widths, &[lhs, rhs, rm])
    } else {
        b.multi(Op::Fp(inst), widths, &[lhs, rm])
    }
}

fn compare(b: &mut Builder, csr: Status, fmt: FpFormat, cond: u32, lhs: Val, rhs: Val) {
    // Bits [2:0] select {less, equal, unordered}; bit 3 signals on all NaNs.
    // Comparisons, unlike arithmetic, accept subnormal and quiet NaN sources.
    let l = magnitude(b, fmt, lhs);
    let r = magnitude(b, fmt, rhs);
    let unordered = |b: &mut Builder| {
        any_operand(b, l, Some(r), |b, v| {
            b.bin(Binary::ULt, lit(fmt.width(), fmt.exp_mask()), v)
        })
    };
    let (invalid, unordered_match) = if cond & 8 != 0 {
        let unordered = unordered(b);
        (
            unordered,
            if cond & 1 != 0 {
                unordered
            } else {
                lit(Width::B1, 0)
            },
        )
    } else {
        let signal_start = lit(fmt.width(), fmt.exp_mask() | fmt.quiet_mask());
        let invalid = any_operand(b, l, Some(r), |b, v| b.bin(Binary::ULe, signal_start, v));
        (
            invalid,
            if cond & 1 != 0 {
                unordered(b)
            } else {
                lit(Width::B1, 0)
            },
        )
    };
    let condition = match cond & 6 {
        0 => unordered_match,
        k => {
            let kind = match k {
                2 => FpKind::Eq,
                4 => FpKind::Lt,
                _ => FpKind::Le,
            };
            let inst = FpInst {
                kind,
                format: fmt,
                policy: FpPolicy::default(),
            };
            let [ordered_match, _] = fp(b, inst, lhs, Some(rhs), lit(Width::B3, 0));
            if cond & 1 != 0 {
                b.bin(Binary::Or, ordered_match, unordered_match)
            } else {
                ordered_match
            }
        }
    };
    let flags = invalid_flag(b, invalid);
    csr.complete(b, flags, Some(condition));
}

fn compute(
    b: &mut Builder,
    csr: Status,
    i: FpInst,
    rm: Option<u64>,
    lhs: Val,
    rhs: Option<Val>,
) -> Val {
    let rm = match rm {
        Some(rm) => lit(Width::B3, rm),
        None => csr.rounding(b),
    };
    match i.kind {
        FpKind::ToInt { width, .. } => {
            let mag = magnitude(b, i.format, lhs);
            let subnormal = subnormal(b, i.format, mag);
            csr.unimplemented_if(b, subnormal, TrapReason::FpSubnormal);
            let [result, flags] = fp(b, i, lhs, None, rm);
            // Fixed-point conversion signals E (not V) on NaN, infinity, or
            // overflow. Long hardware results must have magnitude below 2^53.
            let invalid = b.extract(flags, 4, Width::B1);
            let bad = if width == Width::B64 {
                let out_of_range = outside_signed_range(b, result, 1 - (1 << 53), 1 << 53);
                b.bin(Binary::Or, invalid, out_of_range)
            } else {
                invalid
            };
            csr.unimplemented_if(b, bad, FPE);
            csr.complete(b, flags, None);
            result
        }
        FpKind::FromInt { width, .. } => {
            if width == Width::B64 {
                // The long input must be sign-extended from 56 bits (§17.5 CVT).
                let out_of_range = outside_signed_range(b, lhs, -(1 << 55), 1 << 55);
                csr.unimplemented_if(b, out_of_range, FPE);
            }
            let [result, flags] = fp(b, i, lhs, None, rm);
            csr.complete(b, flags, None);
            result
        }
        FpKind::Add
        | FpKind::Sub
        | FpKind::Mul
        | FpKind::Div
        | FpKind::Sqrt
        | FpKind::Convert(_) => {
            let signaling = check_sources(b, csr, i.format, lhs, rhs);
            let [result, flags] = fp(b, i, lhs, rhs, rm);
            // IR regards a legacy SNaN as quiet. Restore V explicitly; neither
            // the IR's NaN payload nor its signaling-bit convention is stored.
            let source_invalid = invalid_flag(b, signaling);
            let flags = b.bin(Binary::Or, flags, source_invalid);
            let dst_fmt = if let FpKind::Convert(dst) = i.kind {
                dst
            } else {
                i.format
            };
            let (result, flags) = if allows_tiny_result(i.kind) {
                tiny_result(b, csr, dst_fmt, rm, result, flags)
            } else {
                (result, flags)
            };
            let invalid = b.extract(flags, 4, Width::B1);
            let result = b.select(invalid, legacy_nan(dst_fmt), result);
            csr.complete(b, flags, None);
            result
        }
        FpKind::Fma | FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => {
            unreachable!("not a VR4300 floating computation")
        }
    }
}

fn outside_signed_range(b: &mut Builder, value: Val, lo: i64, hi: i64) -> Val {
    // [lo, hi) becomes [0, hi-lo) after wrapping subtraction, even for negatives.
    let rebased = b.bin(Binary::Sub, value, lit(Width::B64, lo as u64));
    b.bin(Binary::ULe, lit(Width::B64, (hi - lo) as u64), rebased)
}

fn tiny_result(
    b: &mut Builder,
    csr: Status,
    fmt: FpFormat,
    rm: Val,
    result: Val,
    flags: Val,
) -> (Val, Val) {
    // Exact subnormals do not set IR underflow; tiny inexact results can round
    // all the way to zero. Test both the representation and tininess-after flag.
    let mag = magnitude(b, fmt, result);
    let sub = subnormal(b, fmt, mag);
    let underflow = b.extract(flags, 1, Width::B1);
    let tiny = b.bin(Binary::Or, sub, underflow);
    let controls = b.bin(
        Binary::And,
        csr.base,
        lit(Width::B32, FS | (TINY_FLAGS << 7)),
    );
    let flush = b.bin(Binary::Eq, controls, lit(Width::B32, FS));
    let no_flush = b.un(Unary::Not, flush);
    let trap = b.bin(Binary::And, tiny, no_flush);
    csr.unimplemented_if(b, trap, TrapReason::FpSubnormal);

    // FS is not IEEE FTZ: away from zero in a directed mode, return the
    // signed minimum normal; otherwise return signed zero (manual Table 7-2).
    let negative = b.extract(result, fmt.width().bits() - 1, Width::B1);
    let away_rm = b.select(negative, lit(Width::B3, 2), lit(Width::B3, 3));
    let away = b.bin(Binary::Eq, rm, away_rm);
    let minimum = b.select(
        away,
        lit(fmt.width(), fmt.frac_mask() + 1),
        lit(fmt.width(), 0),
    );
    let sign = b.bin(Binary::And, result, lit(fmt.width(), fmt.sign_mask()));
    let flushed = b.bin(Binary::Or, sign, minimum);
    let result = b.select(tiny, flushed, result);
    let flags = b.select(tiny, lit(Width::B5, TINY_FLAGS), flags);
    (result, flags)
}
