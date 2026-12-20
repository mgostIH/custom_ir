//! Word-level lowering of pure IR operations into `sat-smt` terms.
//!
//! The semantics are those of `ir-eval` (and the SMT-LIB2 exporter): comparisons
//! yield `bv1`, rotations take their amount modulo the width, division by zero and
//! oversized shifts follow SMT-LIB2, `clz`/`ctz` of zero is the width, `byte_select`
//! reads zero for an index past the source (or past its first 256 bytes).
use ir_core::ast::{Binary, Bits, Op, Unary, Width};
use sat_smt::{BvVal, MAX_WIDTH, Term, Terms};

mod fp;

pub(crate) use fp::{data_traps as fp_data_traps, lower as lower_fp, rounding_trap as fp_rounding_trap, work as fp_work};

pub(crate) fn bv_of(bits: &Bits) -> BvVal {
    BvVal::from_le_bytes(&bits.to_le_bytes(), u32::from(bits.width().bits()))
}

pub(crate) fn bits_of(value: &BvVal) -> Result<Bits, String> {
    let width = u16::try_from(value.width()).ok().and_then(Width::new).ok_or("value width outside the IR")?;
    Ok(Bits::from_le_bytes(width, &value.to_le_bytes()))
}

pub(crate) fn constant(t: &mut Terms, bits: &Bits) -> Term {
    t.bv(bv_of(bits))
}

fn flag(t: &mut Terms, b: Term) -> Term {
    let (one, zero) = (t.bv_u64(1, 1), t.bv_u64(0, 1));
    t.ite(b, one, zero)
}

/// `bv1` operand as a Boolean.
pub(crate) fn is_set(t: &mut Terms, bit: Term) -> Term {
    let one = t.bv_u64(1, 1);
    t.eq(bit, one)
}

fn binary(t: &mut Terms, op: Binary, a: Term, b: Term) -> Term {
    match op {
        Binary::Add => t.bvadd(a, b),
        Binary::Sub => t.bvsub(a, b),
        Binary::Mul => t.bvmul(a, b),
        Binary::UDiv => t.bvudiv(a, b),
        Binary::SDiv => t.bvsdiv(a, b),
        Binary::URem => t.bvurem(a, b),
        Binary::SRem => t.bvsrem(a, b),
        Binary::And => t.bvand(a, b),
        Binary::Or => t.bvor(a, b),
        Binary::Xor => t.bvxor(a, b),
        Binary::Shl => t.bvshl(a, b),
        Binary::LShr => t.bvlshr(a, b),
        Binary::AShr => t.bvashr(a, b),
        Binary::Rol => t.bvrol(a, b),
        Binary::Ror => t.bvror(a, b),
        Binary::Eq => {
            let c = t.eq(a, b);
            flag(t, c)
        }
        Binary::Ne => {
            let e = t.eq(a, b);
            let c = t.not(e);
            flag(t, c)
        }
        Binary::ULt => {
            let c = t.bvult(a, b);
            flag(t, c)
        }
        Binary::ULe => {
            let c = t.bvule(a, b);
            flag(t, c)
        }
        Binary::SLt => {
            let c = t.bvslt(a, b);
            flag(t, c)
        }
        Binary::SLe => {
            let c = t.bvsle(a, b);
            flag(t, c)
        }
    }
}

fn bit(t: &mut Terms, x: Term, i: u32) -> Term {
    let b = t.extract(x, i, i);
    is_set(t, b)
}

fn unary(t: &mut Terms, op: Unary, x: Term) -> Term {
    let w = t.width(x);
    match op {
        Unary::Not => t.bvnot(x),
        Unary::Neg => t.bvneg(x),
        Unary::Popcnt => {
            let mut parts: Vec<Term> = (0..w)
                .map(|i| {
                    let b = t.extract(x, i, i);
                    t.zext(b, w - 1)
                })
                .collect();
            while parts.len() > 1 {
                let next: Vec<Term> = parts.chunks(2).map(|p| if let [a, b] = p { t.bvadd(*a, *b) } else { p[0] }).collect();
                parts = next;
            }
            parts[0]
        }
        Unary::Clz | Unary::Ctz => {
            // Scan from the far end: the first set bit decides the count.
            let mut count = t.bv_u64(u64::from(w), w);
            let order: Vec<u32> = if op == Unary::Clz { (0..w).collect() } else { (0..w).rev().collect() };
            for i in order {
                let zeros = if op == Unary::Clz { w - 1 - i } else { i };
                let set = bit(t, x, i);
                let k = t.bv_u64(u64::from(zeros), w);
                count = t.ite(set, k, count);
            }
            count
        }
    }
}

fn byte_select(t: &mut Terms, source: Term, indices: Term) -> Term {
    // Index bytes reach at most 256 source bytes; at least 16 bits keep `index * 8` exact.
    let sw = t.width(source);
    let bits = sw.clamp(16, 2048);
    let selected = if sw > bits {
        t.extract(source, bits - 1, 0)
    } else {
        t.zext(source, bits - sw)
    };
    let three = t.bv_u64(3, bits);
    let parts: Vec<Term> = (0..t.width(indices) / 8)
        .map(|i| {
            let index = t.extract(indices, 8 * i + 7, 8 * i);
            let index = t.zext(index, bits - 8);
            let shift = t.bvshl(index, three);
            let moved = t.bvlshr(selected, shift);
            t.extract(moved, 7, 0)
        })
        .collect();
    concat_high_first(t, parts.into_iter().rev())
}

/// Concatenates parts given from the most significant to the least.
fn concat_high_first(t: &mut Terms, parts: impl Iterator<Item = Term>) -> Term {
    let mut out: Option<Term> = None;
    for p in parts {
        out = Some(match out {
            None => p,
            Some(acc) => t.concat(acc, p),
        });
    }
    out.unwrap_or_else(|| t.bv_zero(1))
}

fn carry(t: &mut Terms, a: Term, b: Term, input: Term, subtract: bool) -> Result<Vec<Term>, String> {
    let w = t.width(a);
    // The carry out is the top bit of a sum one bit wider.
    if w >= MAX_WIDTH {
        return Err(format!("a {w}-bit carry chain exceeds the solver's width limit"));
    }
    let (wa, wb, wi) = (t.zext(a, 1), t.zext(b, 1), t.zext(input, w));
    let wide = if subtract {
        let d = t.bvsub(wa, wb);
        t.bvsub(d, wi)
    } else {
        let s = t.bvadd(wa, wb);
        t.bvadd(s, wi)
    };
    let result = t.extract(wide, w - 1, 0);
    let out = t.extract(wide, w, w);
    let (sa, sb, sr) = (t.extract(a, w - 1, w - 1), t.extract(b, w - 1, w - 1), t.extract(result, w - 1, w - 1));
    let same = t.eq(sa, sb);
    let related = if subtract { t.not(same) } else { same };
    let flipped = t.eq(sr, sa);
    let flipped = t.not(flipped);
    let overflow = t.and2(related, flipped);
    let overflow = flag(t, overflow);
    Ok(vec![result, out, overflow])
}

/// The results of a total pure operation, in binding order. Floating point lowers with
/// its trap conditions ([`lower_fp`]); architectural operations have no lowering, nor
/// do carry chains as wide as the solver's widest bitvector.
pub(crate) fn lower(t: &mut Terms, op: &Op, args: &[Term]) -> Result<Vec<Term>, String> {
    let arg = |i: usize| args.get(i).copied().ok_or_else(|| format!("missing operand {i}"));
    Ok(vec![match op {
        Op::Const(bits) => constant(t, bits),
        Op::Unary(u) => unary(t, *u, arg(0)?),
        Op::Binary(b) => binary(t, *b, arg(0)?, arg(1)?),
        Op::Adc | Op::Sbb => return carry(t, arg(0)?, arg(1)?, arg(2)?, matches!(op, Op::Sbb)),
        Op::Select => {
            let c = is_set(t, arg(0)?);
            t.ite(c, arg(1)?, arg(2)?)
        }
        Op::Extract { lo, width } => t.extract(arg(0)?, u32::from(*lo) + u32::from(width.bits()) - 1, u32::from(*lo)),
        Op::Concat => t.concat(arg(0)?, arg(1)?),
        Op::ZExt(width) | Op::SExt(width) => {
            let x = arg(0)?;
            let extra = u32::from(width.bits()) - t.width(x);
            if matches!(op, Op::SExt(_)) { t.sext(x, extra) } else { t.zext(x, extra) }
        }
        Op::Trunc(width) => t.extract(arg(0)?, u32::from(width.bits()) - 1, 0),
        Op::LaneMap { lane, op } => {
            let (a, b) = (arg(0)?, arg(1)?);
            let lane = u32::from(lane.bits());
            let lanes: Vec<Term> = (0..t.width(a) / lane)
                .rev()
                .map(|i| {
                    let (x, y) = (t.extract(a, i * lane + lane - 1, i * lane), t.extract(b, i * lane + lane - 1, i * lane));
                    binary(t, *op, x, y)
                })
                .collect();
            concat_high_first(t, lanes.into_iter())
        }
        Op::ByteSelect => byte_select(t, arg(0)?, arg(1)?),
        Op::Fp(_) => return Err("floating point lowers with its trap conditions (`lower_fp`)".into()),
        Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_) | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => return Err("architectural operations have no pure lowering".into()),
    }])
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::{text::parse, verify::result_widths};

    /// Every pure op at boundary inputs agrees with `ir-eval`.
    #[test]
    fn lowering_agrees_with_the_interpreter() -> Result<(), String> {
        let f = parse(include_str!("word/boundaries.ir"))?;
        let mut terms = Terms::new();
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            let args: Vec<Bits> = inst.args.iter().map(|a| match a {
                ir_core::ast::Operand::Imm(bits) => Ok(bits.clone()),
                ir_core::ast::Operand::Value(_) => Err("constant operands only".to_string()),
            }).collect::<Result<_, _>>()?;
            let refs: Vec<&Bits> = args.iter().collect();
            let mut expected = Vec::new();
            ir_eval::pure::eval_pure(&inst.op, &refs, &mut expected).map_err(|e| format!("{e:?}"))?;
            let terms_args: Vec<Term> = args.iter().map(|b| constant(&mut terms, b)).collect();
            let got = lower(&mut terms, &inst.op, &terms_args)?;
            let widths: Vec<Width> = args.iter().map(Bits::width).collect();
            assert_eq!(result_widths(&inst.op, &widths)?.len(), got.len());
            for (want, t) in expected.iter().zip(got) {
                let value = terms.bv_value(t).ok_or_else(|| format!("{:?} did not fold", inst.op))?;
                assert_eq!(&bits_of(value)?, want, "{:?} {args:?}", inst.op);
            }
        }
        Ok(())
    }
}
