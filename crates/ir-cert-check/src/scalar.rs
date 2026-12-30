//! Closed theorem computations. Widths and bit indices are schema fields;
//! values, including ranks and division operands, stay in canonical LE form.
use crate::bitvec::{amount, bit};
use crate::error::{ErrorLocation, Result};
use crate::machine::Operation;
use crate::{CheckedBitVector as Bits, CheckerBudget, Expr, ExprId, Op, Sort};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::num::NonZeroU16;

/// On-demand concrete array views. A seed may come after the predicate in
/// the DAG; its indices and values were checked to be literals.
pub(crate) struct Arrays<'a> {
    pub nodes: &'a [Expr],
    pub values: &'a [Option<Cow<'a, Bits>>],
    pub slots: &'a [Option<ExprId>],
    pub at: ErrorLocation,
}

impl<'a> Arrays<'a> {
    fn word(&self, x: ExprId) -> &'a Bits {
        if let Op::Bits(bits) = &self.nodes[x.0 as usize].op {
            bits
        } else {
            self.values[x.0 as usize]
                .as_deref()
                .expect("reachable scalar")
        }
    }

    fn walk(
        &self,
        mut x: ExprId,
        budget: &mut CheckerBudget,
        mut visit: impl FnMut(&'a Bits, &'a Bits, &mut CheckerBudget) -> Result<bool>,
    ) -> Result<&'a Bits> {
        loop {
            budget.charge(1, self.at)?;
            let e = &self.nodes[x.0 as usize];
            if let Op::Var(d) = e.op {
                x = self.slots[d.0 as usize].ok_or_else(|| self.at.invalid("unbound array"))?;
            } else if e.op == Op::ConstArray {
                return Ok(self.word(e.args[0]));
            } else if e.op == Op::Store {
                let v = self.word(e.args[2]);
                if visit(self.word(e.args[1]), v, budget)? {
                    return Ok(v);
                }
                x = e.args[0];
            } else if e.op == Op::Ite {
                x = e.args[if self.word(e.args[0]).little_endian() == [1] {
                    1
                } else {
                    2
                }];
            } else {
                return Err(self.at.invalid("unknown array constructor"));
            }
        }
    }

    pub fn select(&self, x: ExprId, index: &Bits, budget: &mut CheckerBudget) -> Result<&'a Bits> {
        self.walk(x, budget, |key, _, budget| {
            budget.charge(index.little_endian().len(), self.at)?;
            Ok(key == index)
        })
    }

    pub fn equal(&self, a: ExprId, b: ExprId, budget: &mut CheckerBudget) -> Result<bool> {
        let Sort::Array { index, value } = self.nodes[a.0 as usize].sort else {
            return Err(self.at.invalid("expected array"));
        };
        // Newest override wins. Include both supports, even overrides
        // equal to the default: two different defaults can denote the same
        // array if every point of a small domain was written.
        let mut entries = Vec::new();
        let mut defaults = [None; 2];
        for (i, root) in [a, b].into_iter().enumerate() {
            defaults[i] = Some(self.walk(root, budget, |key, word, budget| {
                let seq = entries.len();
                budget.push(&mut entries, (key.little_endian(), seq, i, word), self.at)?;
                Ok(false)
            })?);
        }
        let bytes = usize::from(index.get()).div_ceil(8);
        let width = usize::from(value.get()).div_ceil(8);
        budget.charge(
            entries
                .len()
                .saturating_mul(bytes * (usize::BITS as usize + 1)),
            self.at,
        )?;
        entries.sort_unstable_by_key(|&(key, seq, _, _)| (key, seq));
        let mut distinct = 0;
        for group in entries.chunk_by(|x, y| x.0 == y.0) {
            let mut values = defaults;
            for &(_, _, side, word) in group.iter().rev() {
                values[side] = Some(word);
            }
            budget.charge(width, self.at)?;
            if values[0] != values[1] {
                return Ok(false);
            }
            distinct += 1;
        }
        budget.charge(width, self.at)?;
        Ok(defaults[0] == defaults[1] || 1usize.checked_shl(index.get().into()) == Some(distinct))
    }
}

fn sign(x: &Bits) -> bool {
    bit(x, x.width().get() - 1)
}

fn mask(bytes: &mut [u8], width: u16) {
    bytes[usize::from((width - 1) / 8)] &= u8::MAX >> (7 - (width - 1) % 8);
}

fn negate(bytes: &mut [u8], width: u16) {
    let mut carry = true;
    for x in bytes.iter_mut() {
        (*x, carry) = (!*x).overflowing_add(u8::from(carry));
    }
    mask(bytes, width);
}

fn compare(a: &[u8], b: &[u8]) -> Ordering {
    a.iter().rev().cmp(b.iter().rev())
}

fn set(out: &mut [u8], i: u16, value: bool) {
    out[usize::from(i / 8)] |= u8::from(value) << (i % 8);
}

/// Restoring division also gives the SMT zero-divisor results: every bit
/// of the unsigned quotient is set and the remainder is the dividend.
fn divide(
    code: u8,
    a: &Bits,
    b: &Bits,
    out: &mut [u8],
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    let width = a.width().get();
    let n = out.len();
    budget.charge(n * usize::from(width) * 3, at)?;
    let signed = matches!(code, 21 | 22);
    let (neg_a, neg_b) = (signed && sign(a), signed && sign(b));
    let mut x = budget.reserve(n, at)?;
    x.extend_from_slice(a.little_endian());
    if neg_a {
        negate(&mut x, width);
    }
    let mut y = budget.reserve(n, at)?;
    y.extend_from_slice(b.little_endian());
    if neg_b {
        negate(&mut y, width);
    }
    let mut rem = budget.filled(n, 0u8, at)?;
    for i in (0..width).rev() {
        let mut carry = (x[usize::from(i / 8)] >> (i % 8)) & 1;
        for r in &mut rem {
            (*r, carry) = ((*r << 1) | carry, *r >> 7);
        }
        if compare(&rem, &y) != Ordering::Less {
            let mut borrow = 0;
            for (r, &v) in rem.iter_mut().zip(&y) {
                let d = i16::from(*r) - i16::from(v) - borrow;
                *r = d as u8;
                borrow = i16::from(d < 0);
            }
            set(out, i, true);
        }
    }
    let remainder = matches!(code, 20 | 22);
    if remainder {
        out.copy_from_slice(&rem);
    }
    if neg_a ^ (!remainder && neg_b) {
        negate(out, width);
    }
    Ok(())
}

/// Operands and result width were type-checked by the instruction or DAG
/// checker. For a unary operation the unused second operand is the first.
pub(crate) fn compute(
    op: Operation,
    width: u16,
    a: &Bits,
    b: &Bits,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<Bits> {
    use Operation::*;
    let n = a.width().get();
    let mut out = budget.filled(usize::from(width).div_ceil(8), 0u8, at)?;
    let (x, y) = (a.little_endian(), b.little_endian());
    budget.charge(x.len() + y.len(), at)?;
    match op {
        Word(9) => out[0] = u8::from(a == b),
        NotEqual => out[0] = u8::from(a != b),
        Word(11) => {
            for (r, &v) in out.iter_mut().zip(x) {
                *r = !v;
            }
        }
        Word(12) => {
            out.copy_from_slice(x);
            negate(&mut out, width);
        }
        Word(code @ 13..=15) => {
            for ((r, a), b) in out.iter_mut().zip(x).zip(y) {
                *r = match code {
                    13 => a & b,
                    14 => a | b,
                    _ => a ^ b,
                };
            }
        }
        Word(code @ (16 | 17)) => return Ok(add(a, b, false, code == 17, out)?.0),
        Word(18) => {
            budget.charge(x.len() * (x.len() + 1) / 2, at)?;
            for (i, &v) in x.iter().enumerate() {
                let mut carry = 0;
                for (r, &w) in out[i..].iter_mut().zip(y) {
                    let sum = u16::from(v) * u16::from(w) + u16::from(*r) + carry;
                    *r = sum as u8;
                    carry = sum >> 8;
                }
            }
        }
        Word(code @ 19..=22) => divide(code, a, b, &mut out, budget, at)?,
        Word(code @ 23..=25) => {
            budget.charge(usize::from(n), at)?;
            let shift = amount(b, budget, at)?;
            for i in 0..n {
                let src = if code == 23 {
                    i.checked_sub(shift)
                } else {
                    i.checked_add(shift)
                };
                set(
                    &mut out,
                    i,
                    src.filter(|&j| j < n)
                        .map_or(code == 25 && sign(a), |j| bit(a, j)),
                );
            }
        }
        Word(code @ 26..=29) => {
            let cmp = if code >= 28 && sign(a) != sign(b) {
                sign(b).cmp(&sign(a))
            } else {
                compare(x, y)
            };
            out[0] = u8::from(cmp == Ordering::Less || (code % 2 == 1 && cmp == Ordering::Equal));
        }
        Word(30) => {
            budget.charge(usize::from(n), at)?;
            out[..y.len()].copy_from_slice(y);
            for i in 0..n {
                set(&mut out, i + b.width().get(), bit(a, i));
            }
        }
        Extract(low) => {
            budget.charge(usize::from(width), at)?;
            for i in 0..width {
                set(&mut out, i, bit(a, low + i));
            }
        }
        Truncate | ZeroExtend | SignExtend => {
            let copy = out.len().min(x.len());
            out[..copy].copy_from_slice(&x[..copy]);
            if op == SignExtend && sign(a) {
                budget.charge(usize::from(width - n), at)?;
                for i in n..width {
                    set(&mut out, i, true);
                }
            }
        }
        PopCount => {
            let count = x.iter().map(|b| b.count_ones()).sum::<u32>().to_le_bytes();
            for (r, v) in out.iter_mut().zip(count) {
                *r = v;
            }
        }
        Word(_)
        | Constant(_)
        | Select
        | AddCarry
        | SubBorrow
        | TrailingZeros
        | ByteSelect
        | LaneMap { .. }
        | ReadInput { .. }
        | ReadReg(_)
        | WriteReg(_)
        | Load(_)
        | Store(_)
        | Trap(_) => return Err(at.invalid("unsupported scalar computation")),
    }
    mask(&mut out, width);
    Bits::new(
        NonZeroU16::new(width).ok_or_else(|| at.invalid("zero result width"))?,
        out,
    )
}

/// Bytewise sum/difference; the last partial byte has its own carry bit.
pub(crate) fn add(
    a: &Bits,
    b: &Bits,
    carry: bool,
    sub: bool,
    mut out: Vec<u8>,
) -> Result<(Bits, bool, bool)> {
    let width = a.width().get();
    let mut c = i16::from(carry);
    let last = out.len() - 1;
    for (i, ((r, &x), &y)) in out
        .iter_mut()
        .zip(a.little_endian())
        .zip(b.little_endian())
        .enumerate()
    {
        let v = i16::from(y) + c;
        let sum = if sub {
            i16::from(x) - v
        } else {
            i16::from(x) + v
        };
        *r = sum as u8;
        let bits = if i == last { (width - 1) % 8 + 1 } else { 8 };
        c = i16::from(sum < 0 || sum >= (1 << bits));
    }
    mask(&mut out, width);
    let result = Bits::new(a.width(), out)?;
    let overflow = (sign(a) == (sign(b) ^ sub)) && sign(a) != sign(&result);
    Ok((result, c != 0, overflow))
}

#[test]
fn signed_division_shifts_and_partial_byte_borrow_keep_high_bits() -> Result<()> {
    let at = ErrorLocation::new(crate::Section::Proofs);
    let mut budget = CheckerBudget::new(crate::CheckerLimits::default());
    let width = NonZeroU16::new(129).expect("width");
    let mut hi = vec![0; 17];
    hi[16] = 1;
    let min = Bits::new(width, hi)?;
    let mut lo = vec![0; 17];
    lo[0] = 1;
    let one = Bits::new(width, lo)?;
    let zero = Bits::new(width, vec![0; 17])?;
    let (minus_one, borrow, overflow) = add(&zero, &one, false, true, vec![0; 17])?;
    assert!(borrow && !overflow);
    assert_eq!(minus_one.little_endian()[16], 1);
    let mut op =
        |code, x: &Bits, y: &Bits| compute(Operation::Word(code), 129, x, y, &mut budget, at);
    assert_eq!(op(21, &min, &minus_one)?, min);
    assert_eq!(op(21, &min, &zero)?, one);
    assert_eq!(op(22, &min, &zero)?, min);
    assert_eq!(op(19, &one, &zero)?, minus_one);
    assert_eq!(op(18, &minus_one, &minus_one)?, one);
    assert_eq!(op(24, &min, &min)?, zero);
    assert_eq!(op(25, &min, &min)?, minus_one);
    let (wrapped, carry, overflow) = add(&min, &min, false, false, vec![0; 17])?;
    assert_eq!(wrapped, zero);
    assert!(carry && overflow);
    Ok(())
}
