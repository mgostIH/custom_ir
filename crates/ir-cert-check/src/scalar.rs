//! Closed theorem computations. Widths and bit indices are schema fields;
//! values, including ranks and division operands, stay in canonical LE form.
use crate::bitvec::{amount, bit};
use crate::error::{ErrorLocation, Result};
use crate::machine::Operation;
use crate::{CheckedBitVector as Bits, CheckerBudget};
use std::cmp::Ordering;
use std::num::NonZeroU16;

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
        Word(_) | Constant(_) | Select | AddCarry | SubBorrow | ReadReg(_) | WriteReg(_)
        | Load(_) | Store(_) | Trap(_) => return Err(at.invalid("unsupported scalar computation")),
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
