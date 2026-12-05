//! `Op::Fp` as `sat-smt` floating-point terms, with `ir-eval`'s exact semantics: the
//! value and the 5-bit flags (`INVALID DIVZERO OVERFLOW UNDERFLOW INEXACT`), the
//! policy's DAZ, FTZ, NaN propagation and tininess, and the conditions under which the
//! operation traps instead (a rounding mode above 3, or a subnormal operand or result
//! under `trap_subnormal`).
//!
//! IEEE results, overflow, underflow, inexact and invalid-operation flags come from
//! `sat-smt` (its reference evaluator and circuits). What IEEE leaves to the
//! implementation is built here on the operands' encodings: the NaN a result carries,
//! invalid for signaling NaN operands, flushing and the traps.
use ir_core::ast::{FpFormat, FpInst, FpKind, NanPolicy, Tininess};
use sat_smt::{Format, Rounded, RoundingMode, Term, Terms};

/// The results of an FP instruction where it does not trap.
pub(crate) struct FpLowering {
    /// The value and the 5-bit flags.
    pub results: Vec<Term>,
    /// A rounding-mode operand above 3 (`TrapReason::FpRoundingMode`).
    pub rounding_trap: Term,
    /// With a valid rounding mode, a subnormal operand or result under
    /// `trap_subnormal` (`TrapReason::FpSubnormal`).
    pub subnormal_trap: Term,
}

const INVALID: u64 = 16;
const INEXACT: u64 = 1;
const UNDERFLOW: u64 = 2;

fn format(f: FpFormat) -> Format {
    match f {
        FpFormat::F32 => Format::F32,
        FpFormat::F64 => Format::F64,
    }
}

/// An operand's encoding after decoding (DAZ applied), with its class tests.
struct Operand {
    bits: Term,
    nan: Term,
    signaling: Term,
    subnormal: Term,
}

fn decode(t: &mut Terms, f: FpFormat, daz: bool, raw: Term) -> Operand {
    let frac_bits = f.frac();
    let width = frac_bits + f.exp_bits();
    let field = t.extract(raw, width - 1, frac_bits);
    let frac = t.extract(raw, frac_bits - 1, 0);
    let (zero_field, ones) = (t.bv_zero(f.exp_bits()), t.bv_ones(f.exp_bits()));
    let zero_frac = t.bv_zero(frac_bits);
    let field_zero = t.eq(field, zero_field);
    let field_ones = t.eq(field, ones);
    let frac_zero = t.eq(frac, zero_frac);
    let frac_set = t.not(frac_zero);
    let subnormal = t.and2(field_zero, frac_set);
    let nan = t.and2(field_ones, frac_set);
    let quiet = t.extract(raw, frac_bits - 1, frac_bits - 1);
    let one = t.bv_u64(1, 1);
    let is_quiet = t.eq(quiet, one);
    let not_quiet = t.not(is_quiet);
    let signaling = t.and2(nan, not_quiet);
    let bits = if daz {
        // A subnormal reads as the zero of its sign.
        let sign = t.extract(raw, width, width);
        let rest = t.bv_zero(width);
        let zero = t.concat(sign, rest);
        t.ite(subnormal, zero, raw)
    } else {
        raw
    };
    Operand { bits, nan, signaling, subnormal }
}

/// The NaN `ir-eval` returns: quiet; the first NaN operand's sign and payload unless the
/// policy is canonical; otherwise positive, or negative under `FirstNegative`.
fn nan_bits(t: &mut Terms, src: FpFormat, dst: FpFormat, policy: NanPolicy, operands: &[Operand]) -> Term {
    let dst_width = u32::from(dst.width().bits());
    let base = dst.exp_mask() | dst.quiet_mask();
    let fallback = if policy == NanPolicy::FirstNegative { base | dst.sign_mask() } else { base };
    let mut result = t.bv_u64(fallback, dst_width);
    if policy == NanPolicy::Canonical {
        return result;
    }
    let src_width = u32::from(src.width().bits());
    for o in operands.iter().rev() {
        let sign = t.extract(o.bits, src_width - 1, src_width - 1);
        let payload = t.extract(o.bits, src.frac() - 1, 0);
        let converted = if dst.frac() >= src.frac() {
            let wide = t.zext(payload, dst.frac() - src.frac());
            let shift = t.bv_u64(u64::from(dst.frac() - src.frac()), dst.frac());
            t.bvshl(wide, shift)
        } else {
            t.extract(payload, src.frac() - 1, src.frac() - dst.frac())
        };
        let head = t.bv_u64(base >> dst.frac(), dst.exp_bits());
        let head = t.concat(sign, head);
        let candidate = t.concat(head, converted);
        let quiet = t.bv_u64(dst.quiet_mask(), dst_width);
        let candidate = t.bvor(candidate, quiet);
        result = t.ite(o.nan, candidate, result);
    }
    result
}

fn rounding_mode(t: &mut Terms, rm: Term) -> Term {
    // ir-eval's 0 nearest-even, 1 toward zero, 2 down, 3 up.
    let mut mode = t.rm(RoundingMode::Rne);
    for (code, m) in [(3, RoundingMode::Rtp), (2, RoundingMode::Rtn), (1, RoundingMode::Rtz)] {
        let k = t.bv_u64(code, 3);
        let hit = t.eq(rm, k);
        let r = t.rm(m);
        mode = t.ite(hit, r, mode);
    }
    mode
}

fn bool_bv(t: &mut Terms, b: Term) -> Term {
    let (one, zero) = (t.bv_u64(1, 1), t.bv_u64(0, 1));
    t.ite(b, one, zero)
}

fn flags_if(t: &mut Terms, b: Term, value: u64) -> Term {
    let (on, off) = (t.bv_u64(value, 5), t.bv_zero(5));
    t.ite(b, on, off)
}

/// Whether `rm`, a `bv3` rounding-mode operand, traps (`TrapReason::FpRoundingMode`).
pub(crate) fn rounding_trap(t: &mut Terms, rm: Term) -> Term {
    let four = t.bv_u64(4, 3);
    t.bvuge(rm, four)
}

/// Whether the data operands of `inst` can make it trap (besides its rounding mode): a
/// subnormal operand or result under `trap_subnormal`, which an integer-to-float
/// conversion never has.
pub(crate) fn data_traps(inst: FpInst) -> bool {
    inst.policy.trap_subnormal && !matches!(inst.kind, FpKind::FromInt { .. })
}

/// Encoding work of `inst`, in the units of a bit-level operation per bit: comparisons
/// are linear in the format, conversions and sums shift by the exponent difference,
/// and products, quotients and roots are quadratic.
pub(crate) fn work(inst: FpInst) -> usize {
    let width = usize::from(inst.format.width().bits());
    match inst.kind {
        FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => width,
        FpKind::Add | FpKind::Sub | FpKind::ToInt { .. } | FpKind::FromInt { .. } | FpKind::Convert(_) => {
            width.saturating_mul(width.ilog2() as usize).saturating_mul(8)
        }
        FpKind::Mul | FpKind::Div | FpKind::Sqrt | FpKind::Fma => width.saturating_mul(width).saturating_mul(8),
    }
}

/// `Op::Fp(inst)` on `args` (operands, then the `bv3` rounding mode).
pub(crate) fn lower(t: &mut Terms, inst: FpInst, args: &[Term]) -> Result<FpLowering, String> {
    let (&rm, raw) = args.split_last().ok_or("missing FP rounding mode")?;
    if t.width(rm) != 3 {
        return Err("FP rounding mode is not bv3".into());
    }
    let FpInst { kind, format: src, policy } = inst;
    let rounding_trap = rounding_trap(t, rm);
    let mode = rounding_mode(t, rm);
    let after = policy.tininess == Tininess::After;
    let f = format(src);
    let arity = match kind {
        FpKind::Sqrt | FpKind::Convert(_) | FpKind::ToInt { .. } | FpKind::FromInt { .. } => 1,
        FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Eq | FpKind::Lt | FpKind::Le
        | FpKind::Unordered => 2,
        FpKind::Fma => 3,
    };
    if raw.len() != arity {
        return Err(format!("{kind:?} expects {arity} operands"));
    }
    if let FpKind::FromInt { width, signed } = kind {
        if t.width(raw[0]) != u32::from(width.bits()) {
            return Err("FromInt operand width".into());
        }
        let value = t.fp_from_int(mode, raw[0], f, signed);
        let of = if signed { Rounded::FromSbv(f) } else { Rounded::FromUbv(f) };
        let flags = t.fp_flags(of, after, &[mode, raw[0]]);
        let bits = t.fp_bits(value);
        let (bits, flags, out_subnormal) = flush(t, src, policy.ftz, value, bits, flags);
        let traps = t.bool_val(policy.trap_subnormal);
        let in_trap = t.and2(out_subnormal, traps);
        let not_rounding = t.not(rounding_trap);
        let subnormal_trap = t.and2(not_rounding, in_trap);
        return Ok(FpLowering { results: vec![bits, flags], rounding_trap, subnormal_trap });
    }
    let width = u32::from(src.width().bits());
    if raw.iter().any(|&a| t.width(a) != width) {
        return Err(format!("{kind:?} operand width"));
    }
    let operands: Vec<Operand> = raw.iter().map(|&r| decode(t, src, policy.daz, r)).collect();
    let subnormals: Vec<Term> = operands.iter().map(|o| o.subnormal).collect();
    let input_subnormal = t.or(&subnormals);
    let signaling: Vec<Term> = operands.iter().map(|o| o.signaling).collect();
    let any_signaling = t.or(&signaling);
    let x: Vec<Term> = operands.iter().map(|o| t.fp_from_ieee(f, o.bits)).collect();
    let (results, output_subnormal) = match kind {
        FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt | FpKind::Fma => {
            let (value, of) = match kind {
                FpKind::Add => (t.fp_add(mode, x[0], x[1]), Rounded::Add),
                FpKind::Sub => (t.fp_sub(mode, x[0], x[1]), Rounded::Sub),
                FpKind::Mul => (t.fp_mul(mode, x[0], x[1]), Rounded::Mul),
                FpKind::Div => (t.fp_div(mode, x[0], x[1]), Rounded::Div),
                FpKind::Sqrt => (t.fp_sqrt(mode, x[0]), Rounded::Sqrt),
                FpKind::Fma | FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered | FpKind::ToInt { .. }
                | FpKind::FromInt { .. } | FpKind::Convert(_) => (t.fp_fma(mode, x[0], x[1], x[2]), Rounded::Fma),
            };
            let mut flag_args = vec![mode];
            flag_args.extend(&x);
            let flags = t.fp_flags(of, after, &flag_args);
            let nan = t.fp_is_nan(value);
            let nan_value = nan_bits(t, src, src, policy.nan, &operands);
            let bits = t.fp_bits(value);
            let (bits, flags, out_subnormal) = flush(t, src, policy.ftz, value, bits, flags);
            let bits = t.ite(nan, nan_value, bits);
            let invalid = flags_if(t, any_signaling, INVALID);
            let flags = t.bvor(flags, invalid);
            (vec![bits, flags], out_subnormal)
        }
        FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => {
            let (nx, ny) = (t.fp_is_nan(x[0]), t.fp_is_nan(x[1]));
            let unordered = t.or2(nx, ny);
            let holds = match kind {
                FpKind::Eq => t.fp_eq(x[0], x[1]),
                FpKind::Lt => t.fp_lt(x[0], x[1]),
                FpKind::Le => t.fp_leq(x[0], x[1]),
                FpKind::Unordered | FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt
                | FpKind::Fma | FpKind::ToInt { .. } | FpKind::FromInt { .. } | FpKind::Convert(_) => unordered,
            };
            // Lt and Le signal on any NaN, every comparison on a signaling one.
            let signals = matches!(kind, FpKind::Lt | FpKind::Le);
            let ordered_only = if signals { unordered } else { t.ff() };
            let invalid = t.or2(ordered_only, any_signaling);
            let flags = flags_if(t, invalid, INVALID);
            let value = bool_bv(t, holds);
            (vec![value, flags], t.ff())
        }
        FpKind::Convert(dst) => {
            let to = format(dst);
            let value = t.fp_to_fp(mode, x[0], to);
            let flags = t.fp_flags(Rounded::ToFp(to), after, &[mode, x[0]]);
            let nan = t.fp_is_nan(x[0]);
            let nan_value = nan_bits(t, src, dst, policy.nan, &operands);
            let bits = t.fp_bits(value);
            let (bits, flags, out_subnormal) = flush(t, dst, policy.ftz, value, bits, flags);
            let bits = t.ite(nan, nan_value, bits);
            let invalid = flags_if(t, any_signaling, INVALID);
            let flags = t.bvor(flags, invalid);
            (vec![bits, flags], out_subnormal)
        }
        FpKind::ToInt { width: w, signed } => {
            let w = u32::from(w.bits());
            let integral = t.fp_round_to_integral(mode, x[0]);
            let power = |t: &mut Terms, k: u32, negative: bool| {
                // 2^k is exact in either format for k < 128.
                let field = u64::try_from(f.bias()).unwrap_or(0) + u64::from(k);
                let bits = (u64::from(negative) << (f.width() - 1)) | field << (f.sb() - 1);
                let v = sat_smt::BvVal::from_u64(bits, f.width());
                t.fp_const(f, &v)
            };
            let in_range = if signed {
                let (lo, hi) = (power(t, w - 1, true), power(t, w - 1, false));
                let above = t.fp_leq(lo, integral);
                let below = t.fp_lt(integral, hi);
                t.and2(above, below)
            } else {
                let zero = t.fp_zero(f, false);
                let hi = power(t, w, false);
                let is_zero = t.fp_eq(integral, zero);
                let positive = t.fp_lt(zero, integral);
                let below = t.fp_lt(integral, hi);
                let inside = t.and2(positive, below);
                t.or2(is_zero, inside)
            };
            let value = t.fp_to_int(mode, x[0], w, signed);
            let indefinite = if signed { 1u64 << (w - 1) } else { u64::MAX >> (64 - w) };
            let indefinite = t.bv_u64(indefinite, w);
            let value = t.ite(in_range, value, indefinite);
            let exact = t.fp_eq(integral, x[0]);
            let (inexact, invalid, none) = (t.bv_u64(INEXACT, 5), t.bv_u64(INVALID, 5), t.bv_zero(5));
            let lost = t.ite(exact, none, inexact);
            let flags = t.ite(in_range, lost, invalid);
            (vec![value, flags], t.ff())
        }
        FpKind::FromInt { .. } => unreachable!("handled above"),
    };
    let subnormal = t.or2(input_subnormal, output_subnormal);
    let traps = t.bool_val(policy.trap_subnormal);
    let trapping = t.and2(subnormal, traps);
    let not_rounding = t.not(rounding_trap);
    let subnormal_trap = t.and2(not_rounding, trapping);
    Ok(FpLowering { results, rounding_trap, subnormal_trap })
}

/// The result after FTZ (a subnormal result is the zero of its sign, with underflow and
/// inexact), and whether the IEEE result is subnormal.
fn flush(t: &mut Terms, f: FpFormat, ftz: bool, value: Term, bits: Term, flags: Term) -> (Term, Term, Term) {
    let subnormal = t.fp_is_subnormal(value);
    if !ftz {
        return (bits, flags, subnormal);
    }
    let width = u32::from(f.width().bits());
    let sign = t.extract(bits, width - 1, width - 1);
    let rest = t.bv_zero(width - 1);
    let zero = t.concat(sign, rest);
    let flushed = t.bv_u64(UNDERFLOW | INEXACT, 5);
    (t.ite(subnormal, zero, bits), t.ite(subnormal, flushed, flags), subnormal)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word::{bits_of, bv_of};
    use ir_core::ast::{Bits, FpPolicy, Op, TrapReason, Width};
    use ir_eval::pure::{PureError, eval_pure};
    use sat_smt::{SolveResult, Solver, Sort};

    /// Boundary encodings of `f`: zeros, extreme subnormals and normals, infinities,
    /// quiet and signaling NaNs with payloads, and a few ordinary values.
    fn specials(f: FpFormat) -> Vec<u64> {
        let (sign, exp, frac, quiet) = (f.sign_mask(), f.exp_mask(), f.frac_mask(), f.quiet_mask());
        let one = (f.bias() as u64) << f.frac();
        vec![
            0,
            sign,
            1,
            sign | frac,
            1 << f.frac(),
            sign | (exp - (1 << f.frac())) | frac,
            exp,
            sign | exp,
            exp | quiet | 5,
            sign | exp | 3,
            one,
            sign | one | quiet,
            one + (1 << f.frac()) + 1,
            (one - (1 << f.frac())) | frac,
        ]
    }

    fn policies() -> Vec<FpPolicy> {
        let ieee = FpPolicy::default();
        vec![
            ieee,
            FpPolicy { daz: true, ..ieee },
            FpPolicy { ftz: true, ..ieee },
            FpPolicy { daz: true, ftz: true, ..ieee },
            FpPolicy { nan: NanPolicy::Canonical, ..ieee },
            FpPolicy { nan: NanPolicy::FirstNegative, ..ieee },
            FpPolicy { tininess: Tininess::Before, ..ieee },
            FpPolicy { trap_subnormal: true, ..ieee },
        ]
    }

    fn kinds(f: FpFormat) -> Vec<FpKind> {
        let other = if f == FpFormat::F32 { FpFormat::F64 } else { FpFormat::F32 };
        let mut kinds = vec![
            FpKind::Add,
            FpKind::Sub,
            FpKind::Mul,
            FpKind::Div,
            FpKind::Sqrt,
            FpKind::Fma,
            FpKind::Eq,
            FpKind::Lt,
            FpKind::Le,
            FpKind::Unordered,
            FpKind::Convert(other),
        ];
        for w in [8, 32, 64] {
            let width = Width::new(w).expect("width");
            for signed in [false, true] {
                kinds.push(FpKind::ToInt { width, signed });
                kinds.push(FpKind::FromInt { width, signed });
            }
        }
        kinds
    }

    fn operand_lists(f: FpFormat, kind: FpKind) -> Vec<Vec<Bits>> {
        let fw = f.width();
        let values = specials(f);
        let bits = |v: u64| Bits::from_u64(fw, v);
        match kind {
            FpKind::Sqrt | FpKind::Convert(_) | FpKind::ToInt { .. } => values.iter().map(|&v| vec![bits(v)]).collect(),
            FpKind::FromInt { width, .. } => {
                let w = width.bits();
                let mask = u64::MAX >> (64 - w);
                [0, 1, mask, mask >> 1, (mask >> 1) + 1, 3, 0x0100_0001 & mask, mask - 2]
                    .into_iter()
                    .map(|v| vec![Bits::from_u64(width, v)])
                    .collect()
            }
            FpKind::Fma => {
                let few: Vec<u64> = values.iter().copied().step_by(2).collect();
                let mut out = Vec::new();
                for &a in &values {
                    for &b in &few {
                        for &c in &few {
                            out.push(vec![bits(a), bits(b), bits(c)]);
                        }
                    }
                }
                out
            }
            FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Eq | FpKind::Lt | FpKind::Le
            | FpKind::Unordered => {
                values.iter().flat_map(|&a| values.iter().map(move |&b| vec![bits(a), bits(b)])).collect()
            }
        }
    }

    /// What `ir-eval` does: results, or the trap it raises.
    fn expected(inst: FpInst, args: &[Bits], rm: u64) -> Result<Vec<Bits>, TrapReason> {
        let mode = Bits::from_u64(Width::B3, rm);
        let mut refs: Vec<&Bits> = args.iter().collect();
        refs.push(&mode);
        let mut out = Vec::new();
        match eval_pure(&Op::Fp(inst), &refs, &mut out) {
            Ok(()) => Ok(out),
            Err(PureError::Trap(reason)) => Err(reason),
            Err(PureError::Invalid(why)) => panic!("{inst:?} {args:?}: {why}"),
        }
    }

    /// Every kind, format, policy and rounding-mode code over boundary operands, folded
    /// to constants: results, flags and trap conditions equal `ir-eval`'s.
    #[test]
    fn lowering_matches_the_interpreter_on_boundary_operands() -> Result<(), String> {
        let mut t = Terms::new();
        let mut checked = 0usize;
        for f in [FpFormat::F32, FpFormat::F64] {
            for kind in kinds(f) {
                let lists = operand_lists(f, kind);
                for policy in policies() {
                    let inst = FpInst { kind, format: f, policy };
                    for rm in 0..8 {
                        let mode = t.bv_u64(rm, 3);
                        for args in &lists {
                            let mut terms: Vec<Term> = args.iter().map(|b| t.bv(bv_of(b))).collect();
                            terms.push(mode);
                            let got = lower(&mut t, inst, &terms)?;
                            let context = format!("{inst:?} rm={rm} {args:?}");
                            let rounding = t.bool_value(got.rounding_trap).ok_or_else(|| format!("{context}: rounding trap did not fold"))?;
                            let subnormal = t.bool_value(got.subnormal_trap).ok_or_else(|| format!("{context}: subnormal trap did not fold"))?;
                            match expected(inst, args, rm) {
                                Err(TrapReason::FpRoundingMode) => assert!(rounding, "{context}"),
                                Err(TrapReason::FpSubnormal) => assert!(!rounding && subnormal, "{context}"),
                                Err(other) => panic!("{context}: unexpected trap {other:?}"),
                                Ok(want) => {
                                    assert!(!rounding && !subnormal, "{context}: traps");
                                    for (k, (w, &r)) in want.iter().zip(&got.results).enumerate() {
                                        let v = t.bv_value(r).ok_or_else(|| format!("{context}: result {k} did not fold"))?;
                                        assert_eq!(&bits_of(v)?, w, "{context}: result {k}");
                                    }
                                }
                            }
                            checked += 1;
                        }
                    }
                }
            }
        }
        assert!(checked > 100_000, "{checked}");
        Ok(())
    }

    /// The same comparison through the solver on symbolic operands (fixed by
    /// uninterpreted constants, so nothing folds): the circuits and the policy logic.
    #[test]
    fn lowering_circuits_match_the_interpreter_on_samples() -> Result<(), String> {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for f in [FpFormat::F32, FpFormat::F64] {
            let samples = if f == FpFormat::F32 { 6 } else { 2 };
            for kind in kinds(f) {
                let lists = operand_lists(f, kind);
                let pols = policies();
                for _ in 0..samples {
                    let args = &lists[(next() % lists.len() as u64) as usize];
                    let policy = pols[(next() % pols.len() as u64) as usize];
                    let rm = next() % 5;
                    let inst = FpInst { kind, format: f, policy };
                    let mut s = Solver::new();
                    let mut terms = Vec::new();
                    for (i, b) in args.iter().chain(std::iter::once(&Bits::from_u64(Width::B3, rm))).enumerate() {
                        let w = u32::from(b.width().bits());
                        let pin = s.declare_fun(&format!("pin{i}"), &[Sort::BitVec(1)], Sort::BitVec(w));
                        let key = s.bv_u64(0, 1);
                        let input = s.apply(pin, &[key]);
                        let value = s.bv(bv_of(b));
                        let fixed = s.eq(input, value);
                        s.assert(fixed);
                        terms.push(input);
                    }
                    let got = lower(&mut s, inst, &terms)?;
                    let context = format!("{inst:?} rm={rm} {args:?}");
                    let goal = match expected(inst, args, rm) {
                        Err(TrapReason::FpRoundingMode) => got.rounding_trap,
                        Err(TrapReason::FpSubnormal) => got.subnormal_trap,
                        Err(other) => panic!("{context}: unexpected trap {other:?}"),
                        Ok(want) => {
                            let mut all = Vec::new();
                            for (w, &r) in want.iter().zip(&got.results) {
                                let value = s.bv(bv_of(w));
                                all.push(s.eq(r, value));
                            }
                            let no_trap = s.or2(got.rounding_trap, got.subnormal_trap);
                            all.push(s.not(no_trap));
                            s.and(&all)
                        }
                    };
                    let refuted = s.not(goal);
                    s.assert(refuted);
                    match s.check_sat() {
                        SolveResult::Unsat(_) => {}
                        other @ (SolveResult::Sat(_) | SolveResult::Unknown(_)) => {
                            return Err(format!("{context}: the lowering can differ ({other:?})"));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
