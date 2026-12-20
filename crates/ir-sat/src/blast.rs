use std::borrow::Cow;

use ir_core::{
    ast::{Binary, Op, Unary, Width},
    verify::result_widths,
};

use crate::{Aig, Lit, Word};

const WIDTH_BITS: usize = u16::BITS as usize;
// Bound quadratic partial-product construction even for callers with an unbounded AIG.
const MAX_MULTIPLY_CELLS: usize = 1 << 18;

/// Encode a total pure IR operation, returning its little-endian results in binding order.
/// Operand literals must belong to `aig`. Floating-point and architectural operations
/// have no encoding here.
pub fn blast(aig: &mut Aig, op: &Op, args: &[&[Lit]]) -> Result<Vec<Word>, String> {
    let widths = if op.is_total_pure() {
        let mut widths = [Width::B1; 3];
        let widths = widths
            .get_mut(..args.len())
            .ok_or_else(|| format!("too many operands: {}", args.len()))?;
        for (width, arg) in widths.iter_mut().zip(args) {
            *width = u16::try_from(arg.len())
                .ok()
                .and_then(Width::new)
                .ok_or_else(|| format!("invalid operand bit width {}", arg.len()))?;
        }
        result_widths(op, widths)?
    } else {
        Vec::new()
    };
    let multiply_lane = if let Op::Binary(Binary::Mul) = op {
        Some(args[0].len())
    } else if let Op::LaneMap { lane, op: Binary::Mul } = op {
        Some(usize::from(lane.bits()))
    } else {
        None
    };
    if let Some(lane) = multiply_lane
        && args[1].len() * (lane + 1) / 2 > MAX_MULTIPLY_CELLS
    {
        let mut remaining = MAX_MULTIPLY_CELLS;
        for rhs in args[1].chunks_exact(lane) {
            for (shift, &bit) in rhs.iter().enumerate() {
                if bit != Lit::FALSE {
                    remaining = remaining.checked_sub(lane - shift).ok_or_else(|| {
                        format!("bit-blast multiply exceeds the {MAX_MULTIPLY_CELLS} partial-product cell budget")
                    })?;
                }
            }
        }
    }

    let result = match op {
        Op::Const(value) => Aig::constant(value),
        Op::Unary(op) => unary(aig, *op, args[0]),
        Op::Binary(op) => {
            let mut result = Vec::with_capacity(usize::from(widths[0].bits()));
            binary(aig, *op, args[0], args[1], &mut result);
            result
        }
        Op::Adc | Op::Sbb => {
            let results = if matches!(op, Op::Adc) {
                flagged_sum::<false>(aig, args)
            } else {
                flagged_sum::<true>(aig, args)
            };
            aig.complete()?;
            return Ok(results);
        }
        Op::Select => args[1]
            .iter()
            .zip(args[2])
            .map(|(&yes, &no)| aig.mux(args[0][0], yes, no))
            .collect(),
        Op::Extract { lo, width } => {
            let lo = usize::from(*lo);
            args[0][lo..lo + usize::from(width.bits())].to_vec()
        }
        Op::Concat => args[1].iter().chain(args[0]).copied().collect(),
        Op::ZExt(width) => extend(args[0], *width, Lit::FALSE),
        Op::SExt(width) => extend(args[0], *width, args[0][args[0].len() - 1]),
        Op::Trunc(width) => args[0][..usize::from(width.bits())].to_vec(),
        Op::LaneMap { lane, op } => {
            let lane = usize::from(lane.bits());
            let mut result = Vec::with_capacity(args[0].len());
            for (a, b) in args[0].chunks_exact(lane).zip(args[1].chunks_exact(lane)) {
                if aig.exhausted() {
                    break;
                }
                binary(aig, *op, a, b, &mut result);
            }
            result
        }
        Op::ByteSelect => {
            let (source, _) = args[0].as_chunks::<8>();
            let mut result = Vec::with_capacity(args[0].len());
            // An 8-bit index can never address later bytes.
            let source = &source[..source.len().min(256)];
            let stages = stage_count(source.len());
            for index in args[1].as_chunks::<8>().0 {
                if aig.exhausted() {
                    break;
                }
                let (low, high) = index.split_at(stages);
                let valid = !any_bit(aig, high);
                if valid == Lit::FALSE {
                    result.extend([Lit::FALSE; 8]);
                    continue;
                }
                let byte = select_byte(aig, source, low);
                result.extend(if valid == Lit::TRUE {
                    byte
                } else {
                    byte.map(|bit| aig.and(valid, bit))
                });
            }
            result
        }
        Op::Fp(_) => return Err("unsupported floating-point operation in bit blasting".into()),
        Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_) | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => {
            return Err("unsupported architectural operation in bit blasting".into());
        }
    };
    aig.complete()?;
    Ok(vec![result])
}

fn flagged_sum<const SUBTRACT: bool>(aig: &mut Aig, args: &[&[Lit]]) -> Vec<Word> {
    let (a, b, input) = (args[0], args[1], args[2][0]);
    let mut result = Vec::with_capacity(a.len());
    let (carry, overflow) = sum::<SUBTRACT, true>(aig, a, b, input, &mut result);
    vec![result, vec![carry], vec![overflow]]
}

fn extend(input: &[Lit], width: Width, fill: Lit) -> Word {
    let width = usize::from(width.bits());
    let mut result = Vec::with_capacity(width);
    result.extend_from_slice(input);
    result.resize(width, fill);
    result
}

// Append directly to the result word: each lane uses one slice of the same allocation.
fn binary(aig: &mut Aig, op: Binary, a: &[Lit], b: &[Lit], result: &mut Word) {
    use Binary::*;

    let start = result.len();

    match op {
        Add => {
            sum::<false, false>(aig, a, b, Lit::FALSE, result);
        }
        Sub => {
            sum::<true, false>(aig, a, b, Lit::FALSE, result);
        }
        Mul => {
            result.resize(start + a.len(), Lit::FALSE);
            multiply(aig, a, b, &mut result[start..]);
        }
        UDiv => divide(aig, a, b, false, true, result),
        URem => divide(aig, a, b, false, false, result),
        SDiv => divide(aig, a, b, true, true, result),
        SRem => divide(aig, a, b, true, false, result),
        And => zip_bits(aig, a, b, result, Aig::and),
        Or => zip_bits(aig, a, b, result, Aig::or),
        Xor => zip_bits(aig, a, b, result, Aig::xor),
        Shl => {
            result.extend_from_slice(a);
            shift(aig, &mut result[start..], b, true, Lit::FALSE);
        }
        LShr => {
            result.extend_from_slice(a);
            shift(aig, &mut result[start..], b, false, Lit::FALSE);
        }
        AShr => {
            result.extend_from_slice(a);
            shift(aig, &mut result[start..], b, false, a[a.len() - 1]);
        }
        Rol => {
            result.extend_from_slice(a);
            rotate(aig, &mut result[start..], b, true);
        }
        Ror => {
            result.extend_from_slice(a);
            rotate(aig, &mut result[start..], b, false);
        }
        Eq => result.push(!not_equal(aig, a, b)),
        Ne => result.push(not_equal(aig, a, b)),
        ULt => result.push(ordered(aig, a, b, false, false)),
        ULe => result.push(ordered(aig, a, b, false, true)),
        SLt => result.push(ordered(aig, a, b, true, false)),
        SLe => result.push(ordered(aig, a, b, true, true)),
    }
}

pub(crate) fn not_equal(aig: &mut Aig, a: &[Lit], b: &[Lit]) -> Lit {
    a.iter().zip(b).fold(Lit::FALSE, |different, (&a, &b)| {
        let bit = aig.xor(a, b);
        aig.or(different, bit)
    })
}

pub(crate) fn ordered(aig: &mut Aig, a: &[Lit], b: &[Lit], signed: bool, inclusive: bool) -> Lit {
    let mut less = Lit::constant(inclusive);
    for (i, (&a_bit, &b_bit)) in a.iter().zip(b).enumerate() {
        let different = aig.xor(a_bit, b_bit);
        // Signed ordering differs only when the sign bits differ.
        let b_bit = if signed && i + 1 == a.len() { !b_bit } else { b_bit };
        less = aig.mux(different, b_bit, less);
    }
    less
}

fn zip_bits(
    aig: &mut Aig,
    a: &[Lit],
    b: &[Lit],
    result: &mut Word,
    combine: impl Fn(&mut Aig, Lit, Lit) -> Lit,
) {
    result.extend(a.iter().zip(b).map(|(&a, &b)| combine(aig, a, b)));
}

fn unary(aig: &mut Aig, op: Unary, value: &[Lit]) -> Word {
    match op {
        Unary::Not => value.iter().map(|&bit| !bit).collect(),
        Unary::Neg => {
            let mut result = value.to_vec();
            negate_if(aig, &mut result, Lit::TRUE);
            result
        }
        Unary::Clz => count_end_zeros(aig, value, true),
        Unary::Ctz => count_end_zeros(aig, value, false),
        Unary::Popcnt => {
            let mut result = vec![Lit::FALSE; value.len()];
            popcount(aig, value, &mut result[..count_bits(value.len())]);
            result
        }
    }
}

fn count_end_zeros(aig: &mut Aig, value: &[Lit], leading: bool) -> Word {
    let mut result = vec![Lit::FALSE; value.len()];
    let index_bits = stage_count(value.len());
    let found = first_one(aig, value, leading, &mut result[..index_bits]);
    for (i, out) in result[..count_bits(value.len())].iter_mut().enumerate() {
        *out = aig.mux(found, *out, Lit::constant(value.len() & (1 << i) != 0));
    }
    result
}

fn carry_bit<const SUBTRACT: bool>(
    aig: &mut Aig,
    a: Lit,
    b: Lit,
    different: Lit,
    carry: Lit,
) -> Lit {
    if SUBTRACT {
        // If a != b, the borrow is b; otherwise the input borrow propagates.
        aig.mux(different, b, carry)
    } else {
        aig.mux(different, carry, a)
    }
}

fn sum<const SUBTRACT: bool, const FLAGGED: bool>(
    aig: &mut Aig,
    a: &[Lit],
    b: &[Lit],
    mut carry: Lit,
    result: &mut Word,
) -> (Lit, Lit) {
    let msb = a.len() - 1;
    for (i, (&a_bit, &b_bit)) in a.iter().zip(b).enumerate() {
        let different = aig.xor(a_bit, b_bit);
        result.push(aig.xor(different, carry));
        if i < msb {
            carry = carry_bit::<SUBTRACT>(aig, a_bit, b_bit, different, carry);
        } else if FLAGGED {
            let out = carry_bit::<SUBTRACT>(aig, a_bit, b_bit, different, carry);
            // Carry/borrow into and out of the sign bit differ exactly on signed overflow.
            return (out, aig.xor(carry, out));
        }
    }
    (Lit::FALSE, Lit::FALSE)
}

fn multiply(aig: &mut Aig, a: &[Lit], b: &[Lit], result: &mut [Lit]) {
    for (j, &b) in b.iter().enumerate() {
        if aig.exhausted() {
            return;
        }
        if b == Lit::FALSE {
            continue;
        }
        // Add the shifted partial product directly and discard bits above the word width.
        let row = &mut result[j..];
        let len = row.len();
        let mut carry = Lit::FALSE;
        for (i, (out, &a)) in row.iter_mut().zip(a).enumerate() {
            let product = aig.and(a, b);
            let different = aig.xor(*out, product);
            let sum = aig.xor(different, carry);
            if i + 1 < len {
                carry = carry_bit::<false>(aig, *out, product, different, carry);
            }
            *out = sum;
        }
    }
}

fn negate_if(aig: &mut Aig, value: &mut [Lit], condition: Lit) {
    if condition == Lit::FALSE {
        return;
    }
    if let [first, middle @ .., last] = value {
        // Two's-complement negation flips just the bits above the lowest set bit.
        let mut lower_nonzero = *first;
        for out in middle {
            let flip = aig.and(condition, lower_nonzero);
            let bit = *out;
            *out = aig.xor(bit, flip);
            lower_nonzero = aig.or(lower_nonzero, bit);
        }
        let flip = aig.and(condition, lower_nonzero);
        *last = aig.xor(*last, flip);
    }
}

fn divide(aig: &mut Aig, a: &[Lit], b: &[Lit], signed: bool, quotient: bool, result: &mut Word) {
    let start = result.len();
    let a_sign = a[a.len() - 1];
    if b.iter().all(|&bit| bit == Lit::FALSE) {
        if quotient {
            result.push(Lit::TRUE);
            result.resize(start + a.len(), if signed { !a_sign } else { Lit::TRUE });
        } else {
            result.extend_from_slice(a);
        }
        return;
    }
    let mut scratch;
    let (remainder, output_quotient) = if quotient {
        scratch = a.to_vec();
        result.resize(start + a.len(), Lit::FALSE);
        (scratch.as_mut_slice(), Some(&mut result[start..]))
    } else {
        result.extend_from_slice(a);
        (&mut result[start..], None)
    };
    let mut divisor = Cow::Borrowed(b);
    let sign = if signed {
        let b_sign = b[b.len() - 1];
        negate_if(aig, remainder, a_sign);
        if b_sign != Lit::FALSE && b.len() > 1 {
            negate_if(aig, divisor.to_mut(), b_sign);
        }
        if quotient {
            aig.xor(a_sign, b_sign)
        } else {
            a_sign
        }
    } else {
        Lit::FALSE
    };
    // With a zero divisor, restoring division keeps the dividend and sets every quotient
    // bit. Sign correction also gives the signed total quotient (1 for negative dividends).
    unsigned_divide(aig, remainder, &divisor, output_quotient);
    negate_if(aig, &mut result[start..], sign);
}

fn unsigned_divide(
    aig: &mut Aig,
    remainder: &mut [Lit],
    divisor: &[Lit],
    mut quotient: Option<&mut [Lit]>,
) {
    let n = remainder.len();
    let mut upper_nonzero = vec![Lit::FALSE; n];
    for j in (1..n).rev() {
        upper_nonzero[j - 1] = aig.or(upper_nonzero[j], divisor[j]);
    }
    if aig.exhausted() {
        return;
    }
    let mut difference = vec![Lit::FALSE; n - usize::from(quotient.is_some())];
    for i in (0..n).rev() {
        if aig.exhausted() {
            return;
        }
        let high = upper_nonzero[n - i - 1];
        if high == Lit::TRUE {
            if let Some(q) = &mut quotient {
                q[i] = Lit::FALSE;
            }
            continue;
        }
        // The previous remainder lives above i. Including the next untouched dividend bit
        // at i shifts that remainder left and shifts in the new bit, without moving any data.
        let partial = &mut remainder[i..];
        let need_difference = i != 0 || quotient.is_none();
        let mut borrow = Lit::FALSE;
        for (j, (&a, &b)) in partial.iter().zip(divisor).enumerate() {
            let different = aig.xor(a, b);
            if need_difference {
                difference[j] = aig.xor(different, borrow);
            }
            borrow = carry_bit::<true>(aig, a, b, different, borrow);
        }
        // A divisor with any bits outside this partial word cannot be subtracted.
        let take = !aig.or(borrow, high);
        if let Some(q) = &mut quotient {
            q[i] = take;
        }
        if need_difference {
            for (out, &diff) in partial.iter_mut().zip(&difference) {
                *out = aig.mux(take, diff, *out);
            }
        }
    }
}

fn count_bits(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()) as usize
}

fn stage_count(n: usize) -> usize {
    count_bits(n - 1)
}

// Find the first set bit in the requested traversal order. The returned flag makes the
// output index valid; the caller provides the all-zero case separately.
fn first_one(aig: &mut Aig, value: &[Lit], leading: bool, index: &mut [Lit]) -> Lit {
    let Some((high, low)) = index.split_last_mut() else {
        return value[0];
    };
    let half = 1 << low.len();
    if value.len() <= half {
        *high = Lit::FALSE;
        return first_one(aig, value, leading, low);
    }
    let (first, second) = if leading {
        let (second, first) = value.split_at(value.len() - half);
        (first, second)
    } else {
        value.split_at(half)
    };
    let first_found = first_one(aig, first, leading, low);
    let mut other = [Lit::FALSE; WIDTH_BITS];
    let other = &mut other[..low.len()];
    let second_found = first_one(aig, second, leading, other);
    for (out, &fallback) in low.iter_mut().zip(other.iter()) {
        *out = aig.mux(first_found, *out, fallback);
    }
    *high = !first_found;
    aig.or(first_found, second_found)
}

fn popcount(aig: &mut Aig, value: &[Lit], result: &mut [Lit]) {
    if let [bit] = value {
        result[0] = *bit;
        return;
    }
    let (left, right) = value.split_at(value.len() / 2);
    popcount(aig, left, &mut result[..count_bits(left.len())]);
    let mut other = [Lit::FALSE; WIDTH_BITS];
    popcount(aig, right, &mut other[..count_bits(right.len())]);
    let len = result.len();
    let mut carry = Lit::FALSE;
    for (i, (out, &b)) in result.iter_mut().zip(&other).enumerate() {
        let different = aig.xor(*out, b);
        let total = aig.xor(different, carry);
        if i + 1 < len {
            carry = carry_bit::<false>(aig, *out, b, different, carry);
        }
        *out = total;
    }
}

fn any_bit(aig: &mut Aig, value: &[Lit]) -> Lit {
    value.iter().fold(Lit::FALSE, |any, &bit| aig.or(any, bit))
}

fn shift(aig: &mut Aig, value: &mut [Lit], amount: &[Lit], left: bool, fill: Lit) {
    let n = value.len();
    let (low, high) = amount.split_at(stage_count(n));
    let overflow = any_bit(aig, high);
    if overflow == Lit::TRUE {
        value.fill(fill);
        return;
    }
    for (i, &select) in low.iter().enumerate() {
        if aig.exhausted() {
            return;
        }
        if select == Lit::FALSE {
            continue;
        }
        let step = 1 << i;
        let padding = if left {
            for j in (step..n).rev() {
                value[j] = aig.mux(select, value[j - step], value[j]);
            }
            &mut value[..step]
        } else {
            for j in 0..n - step {
                value[j] = aig.mux(select, value[j + step], value[j]);
            }
            &mut value[n - step..]
        };
        for bit in padding {
            *bit = aig.mux(select, fill, *bit);
        }
    }
    if overflow != Lit::FALSE {
        for bit in value {
            *bit = aig.mux(overflow, fill, *bit);
        }
    }
}

fn rotate(aig: &mut Aig, value: &mut [Lit], amount: &[Lit], left: bool) {
    let n = value.len();
    let stages = stage_count(n);
    let mut residue = [Lit::FALSE; WIDTH_BITS];
    let amount = if n.is_power_of_two() {
        &amount[..stages]
    } else {
        let residue = &mut residue[..stages];
        reduce_amount(aig, amount, n, residue);
        residue
    };
    for (i, &select) in amount.iter().enumerate() {
        if aig.exhausted() {
            return;
        }
        let step = 1 << i;
        let offset = if left { n - step } else { step };
        match select.as_const() {
            Some(false) => (),
            Some(true) => value.rotate_left(offset),
            None => rotate_stage(aig, value, offset, select),
        }
    }
}

// Rolling remainder modulo a non-power-of-two constant. A shift and one subtraction
// per amount bit suffices, using only O(log(width)) bits of live state.
fn reduce_amount(aig: &mut Aig, amount: &[Lit], modulus: usize, residue: &mut [Lit]) {
    let bits = residue.len();
    let initial = amount.len() - (bits - 1);
    residue[..bits - 1].copy_from_slice(&amount[initial..]);
    let mut diff = [Lit::FALSE; WIDTH_BITS];
    for &bit in amount[..initial].iter().rev() {
        if aig.exhausted() {
            return;
        }
        let high = residue[bits - 1];
        residue.copy_within(..bits - 1, 1);
        residue[0] = bit;
        let mut borrow = Lit::FALSE;
        for (i, (&r, out)) in residue.iter().zip(&mut diff).enumerate() {
            let set = modulus & (1 << i) != 0;
            *out = aig.xor(if set { !r } else { r }, borrow);
            borrow = if set {
                aig.or(!r, borrow)
            } else {
                aig.and(!r, borrow)
            };
        }
        let reduce = aig.or(high, !borrow);
        for (out, &diff) in residue.iter_mut().zip(&diff) {
            *out = aig.mux(reduce, diff, *out);
        }
    }
}

fn rotate_stage(aig: &mut Aig, value: &mut [Lit], offset: usize, select: Lit) {
    let n = value.len();
    let (mut cycles, mut rest) = (n, offset);
    while rest != 0 {
        (cycles, rest) = (rest, cycles % rest);
    }
    // Walk the rotation's disjoint cycles so we never copy the whole word for a stage.
    for start in 0..cycles {
        let first = value[start];
        let mut dest = start;
        loop {
            let src = if dest < n - offset {
                dest + offset
            } else {
                dest - (n - offset)
            };
            if src == start {
                value[dest] = aig.mux(select, first, value[dest]);
                break;
            }
            value[dest] = aig.mux(select, value[src], value[dest]);
            dest = src;
        }
    }
}

fn select_byte(aig: &mut Aig, source: &[[Lit; 8]], index: &[Lit]) -> [Lit; 8] {
    if source.is_empty() {
        return [Lit::FALSE; 8];
    }
    let Some((&hi, lo)) = index.split_last() else {
        return source[0];
    };
    let (first, second) = source.split_at(source.len().min(1 << lo.len()));
    match hi.as_const() {
        Some(false) => select_byte(aig, first, lo),
        Some(true) => select_byte(aig, second, lo),
        None => {
            let first = select_byte(aig, first, lo);
            let second = select_byte(aig, second, lo);
            std::array::from_fn(|i| aig.mux(hi, second[i], first[i]))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_multiply_preflights_all_lanes_before_emitting_gates() -> Result<(), String> {
        let mut aig = Aig::default();
        let (x, y) = (aig.input(), aig.input());
        let width = 1024;
        let (lhs, rhs) = (vec![x; width], vec![y; width]);
        let lane = Width::new(512).ok_or("test lane")?;
        for op in [Op::Binary(Binary::Mul), Op::LaneMap { lane, op: Binary::Mul }] {
            let err = blast(&mut aig, &op, &[&lhs, &rhs]).expect_err("dense multiply exceeds budget");
            assert!(err.contains("partial-product cell budget"));
            assert_eq!(aig.node_count(), 2);
        }
        let mut one = vec![Lit::FALSE; width];
        one[0] = Lit::TRUE;
        assert_eq!(blast(&mut aig, &Op::Binary(Binary::Mul), &[&lhs, &one])?, [lhs]);
        Ok(())
    }
}
