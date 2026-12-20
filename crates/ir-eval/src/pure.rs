use std::borrow::Cow;
use std::cmp::Ordering;

use ir_core::ast::{Binary, Bits, Op, TrapReason, Unary, Width};
use num_bigint::BigUint;
use num_traits::Zero;

/// An architectural fault is distinct from a malformed request to the pure evaluator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PureError {
    Trap(TrapReason),
    Invalid(String),
}
impl std::fmt::Display for PureError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Trap(reason) => write!(f, "architectural trap: {reason}"),
            Self::Invalid(msg) => f.write_str(msg),
        }
    }
}
impl std::error::Error for PureError {}
impl From<String> for PureError {
    fn from(s: String) -> Self {
        Self::Invalid(s)
    }
}
impl From<&str> for PureError {
    fn from(s: &str) -> Self {
        Self::Invalid(s.into())
    }
}
impl From<PureError> for String {
    fn from(error: PureError) -> Self {
        match error {
            PureError::Invalid(s) => s,
            e @ PureError::Trap(_) => e.to_string(),
        }
    }
}

/// Evaluates a verified pure instruction and appends its results in binding order.
/// Operand widths must satisfy the verifier's rules. Architectural operations return an error.
pub fn eval_pure(op: &Op, args: &[&Bits], out: &mut Vec<Bits>) -> Result<(), PureError> {
    let result = match op {
        Op::Fp(i) => return crate::softfloat::evaluate(*i, args, out),
        Op::Const(value) => {
            let [] = operands(args)?;
            value.clone()
        }
        Op::Unary(op) => {
            let [value] = operands(args)?;
            unary(*op, value)
        }
        Op::Binary(op) => {
            let [a, b] = operands(args)?;
            binary(*op, a, b)
        }
        Op::Adc | Op::Sbb => {
            let [a, b, input] = operands(args)?;
            let subtract = matches!(op, Op::Sbb);
            let (result, carry) = carry_arithmetic(a, b, input.low_u64() != 0, subtract);
            let a_sign = sign(a);
            let b_sign = sign(b);
            let overflow = (a_sign != b_sign) == subtract && sign(&result) != a_sign;
            out.extend([result, flag(carry), flag(overflow)]);
            return Ok(());
        }
        Op::Select => {
            let [cond, yes, no] = operands(args)?;
            if cond.low_u64() != 0 { yes } else { no }.clone()
        }
        Op::Extract { lo, width } => {
            let [value] = operands(args)?;
            extract(value, *lo, *width)
        }
        Op::Concat => {
            let [high, low] = operands(args)?;
            concat(high, low)?
        }
        Op::ZExt(width) | Op::SExt(width) => {
            let [value] = operands(args)?;
            extend(value, *width, matches!(op, Op::SExt(_)))
        }
        Op::Trunc(width) => {
            let [value] = operands(args)?;
            extract(value, 0, *width)
        }
        Op::LaneMap { lane, op } => {
            let [a, b] = operands(args)?;
            lane_map(*op, *lane, a, b)
        }
        Op::ByteSelect => {
            let [source, indices] = operands(args)?;
            byte_select(source, indices)
        }
        Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => return Err("architectural operation is not pure".into()),
        Op::Observe(_) => return Err("observer is not a pure operation".into()),
        Op::Havoc(_) => return Err("havoc has no execution: it stands for any value, and only analyses assume it".into()),
    };
    out.push(result);
    Ok(())
}

fn operands<'a, const N: usize>(args: &[&'a Bits]) -> Result<[&'a Bits; N], String> {
    args.try_into()
        .map_err(|_| format!("expected {N} pure operands, got {}", args.len()))
}

fn flag(value: bool) -> Bits {
    Bits::from_u64(Width::B1, u64::from(value))
}

fn low_mask(bits: u16) -> u64 {
    u64::MAX >> (64 - bits)
}

fn modulus(bits: u16) -> BigUint {
    BigUint::from(1u8) << bits
}

fn wide_mask(bits: u16) -> BigUint {
    modulus(bits) - 1u32
}

fn sign(value: &Bits) -> bool {
    let position = value.width().bits() - 1;
    match value.as_biguint() {
        Some(value) => value.bit(u64::from(position)),
        None => value.low_u64() >> position != 0,
    }
}

fn signed_inline(value: u64, bits: u16) -> i64 {
    let shift = 64 - bits;
    ((value << shift) as i64) >> shift
}

fn unary(op: Unary, value: &Bits) -> Bits {
    let width = value.width();
    let bits = width.bits();
    if let Some(value) = value.as_biguint() {
        return match op {
            Unary::Not => Bits::from_biguint(width, wide_mask(bits) ^ value),
            Unary::Neg => Bits::from_biguint(width, negate_wide(value, bits)),
            Unary::Clz => Bits::from_u64(width, u64::from(bits) - value.bits()),
            Unary::Ctz => Bits::from_u64(width, value.trailing_zeros().unwrap_or(u64::from(bits))),
            Unary::Popcnt => Bits::from_u64(width, value.count_ones()),
        };
    }
    let value = value.low_u64();
    let result = match op {
        Unary::Not => !value,
        Unary::Neg => value.wrapping_neg(),
        Unary::Clz => u64::from(value.leading_zeros() - u32::from(64 - bits)),
        Unary::Ctz => u64::from(value.trailing_zeros().min(u32::from(bits))),
        Unary::Popcnt => u64::from(value.count_ones()),
    };
    Bits::from_u64(width, result)
}

fn binary(op: Binary, a: &Bits, b: &Bits) -> Bits {
    let width = a.width();
    if let (Some(a), Some(b)) = (a.as_biguint(), b.as_biguint()) {
        return wide_binary(op, width, a, b);
    }
    let output_width = if op.is_comparison() { Width::B1 } else { width };
    Bits::from_u64(
        output_width,
        inline_binary(op, width.bits(), a.low_u64(), b.low_u64()),
    )
}

fn inline_binary(op: Binary, bits: u16, a: u64, b: u64) -> u64 {
    use Binary::*;

    match op {
        Add => a.wrapping_add(b),
        Sub => a.wrapping_sub(b),
        Mul => a.wrapping_mul(b),
        UDiv => a.checked_div(b).unwrap_or(u64::MAX),
        URem => a.checked_rem(b).unwrap_or(a),
        SDiv => {
            let a = signed_inline(a, bits);
            let b = signed_inline(b, bits);
            if b == 0 {
                if a < 0 { 1 } else { u64::MAX }
            } else {
                a.wrapping_div(b) as u64
            }
        }
        SRem => {
            if b == 0 {
                a
            } else {
                signed_inline(a, bits).wrapping_rem(signed_inline(b, bits)) as u64
            }
        }
        And => a & b,
        Or => a | b,
        Xor => a ^ b,
        Shl => {
            if b < u64::from(bits) {
                a << b
            } else {
                0
            }
        }
        LShr => {
            if b < u64::from(bits) {
                a >> b
            } else {
                0
            }
        }
        AShr => (signed_inline(a, bits) >> b.min(u64::from(bits - 1))) as u64,
        Rol | Ror => {
            let n = u64::from(bits);
            let r = b % n;
            if r == 0 {
                a
            } else if op == Rol {
                (a << r) | (a >> (n - r))
            } else {
                (a >> r) | (a << (n - r))
            }
        }
        Eq => u64::from(a == b),
        Ne => u64::from(a != b),
        ULt => u64::from(a < b),
        ULe => u64::from(a <= b),
        SLt => u64::from(signed_inline(a, bits) < signed_inline(b, bits)),
        SLe => u64::from(signed_inline(a, bits) <= signed_inline(b, bits)),
    }
}

fn wide_binary(op: Binary, width: Width, a: &BigUint, b: &BigUint) -> Bits {
    use Binary::*;

    let bits = width.bits();
    let value = match op {
        Add => a + b,
        Sub => sub_wide(a, b, false, bits).0,
        Mul => a * b,
        UDiv => {
            if b.is_zero() {
                wide_mask(bits)
            } else {
                a / b
            }
        }
        URem => {
            if b.is_zero() {
                a.clone()
            } else {
                a % b
            }
        }
        SDiv | SRem => signed_div_rem(a, b, bits, op == SDiv),
        And => a & b,
        Or => a | b,
        Xor => a ^ b,
        Shl => shift_amount(b, bits).map_or_else(BigUint::zero, |n| a << n),
        LShr => shift_amount(b, bits).map_or_else(BigUint::zero, |n| a >> n),
        AShr => {
            let negative = a.bit(u64::from(bits - 1));
            match shift_amount(b, bits) {
                Some(n) if negative && n != 0 => (wide_mask(n) << (bits - n)) | (a >> n),
                Some(n) => a >> n,
                None if negative => wide_mask(bits),
                None => BigUint::zero(),
            }
        }
        Rol | Ror => {
            let n = if b.bits() <= 64 {
                b.iter_u64_digits().next().unwrap_or(0) % u64::from(bits)
            } else {
                (b % u32::from(bits)).iter_u64_digits().next().unwrap_or(0)
            } as u16;
            if n == 0 {
                a.clone()
            } else if op == Rol {
                (a << n) | (a >> (bits - n))
            } else {
                (a >> n) | (a << (bits - n))
            }
        }
        Eq => return flag(a == b),
        Ne => return flag(a != b),
        ULt => return flag(a < b),
        ULe => return flag(a <= b),
        SLt => return flag(signed_cmp(a, b, bits).is_lt()),
        SLe => return flag(signed_cmp(a, b, bits).is_le()),
    };
    Bits::from_biguint(width, value)
}

fn shift_amount(value: &BigUint, bits: u16) -> Option<u16> {
    if value.bits() > 16 {
        return None;
    }
    let amount = value.iter_u64_digits().next().unwrap_or(0) as u16;
    (amount < bits).then_some(amount)
}

fn signed_cmp(a: &BigUint, b: &BigUint, bits: u16) -> Ordering {
    let msb = u64::from(bits - 1);
    b.bit(msb).cmp(&a.bit(msb)).then_with(|| a.cmp(b))
}

fn negate_wide(value: &BigUint, bits: u16) -> BigUint {
    if value.is_zero() {
        BigUint::zero()
    } else {
        modulus(bits) - value
    }
}

fn magnitude(value: &BigUint, negative: bool, bits: u16) -> Cow<'_, BigUint> {
    if negative {
        Cow::Owned(negate_wide(value, bits))
    } else {
        Cow::Borrowed(value)
    }
}

fn signed_div_rem(a: &BigUint, b: &BigUint, bits: u16, division: bool) -> BigUint {
    let msb = u64::from(bits - 1);
    let a_negative = a.bit(msb);
    if b.is_zero() {
        // SMT-LIB: sign-dependent quotient; the remainder is the dividend.
        return if !division {
            a.clone()
        } else if a_negative {
            BigUint::from(1u8)
        } else {
            wide_mask(bits)
        };
    }
    let b_negative = b.bit(msb);
    let a = magnitude(a, a_negative, bits);
    let b = magnitude(b, b_negative, bits);
    let (result, negative) = if division {
        (a.as_ref() / b.as_ref(), a_negative != b_negative)
    } else {
        (a.as_ref() % b.as_ref(), a_negative)
    };
    if negative {
        negate_wide(&result, bits)
    } else {
        result
    }
}

fn carry_arithmetic(a: &Bits, b: &Bits, input: bool, subtract: bool) -> (Bits, bool) {
    let width = a.width();
    let bits = width.bits();
    if let (Some(a), Some(b)) = (a.as_biguint(), b.as_biguint()) {
        let (result, carry) = if subtract {
            sub_wide(a, b, input, bits)
        } else {
            let mut sum = a + b;
            if input {
                sum += 1u32;
            }
            let carry = sum.bits() > u64::from(bits);
            (sum, carry)
        };
        return (Bits::from_biguint(width, result), carry);
    }
    let a = a.low_u64();
    let b = b.low_u64();
    let (result, carry) = if subtract {
        (
            a.wrapping_sub(b).wrapping_sub(u64::from(input)),
            a < b || (a == b && input),
        )
    } else {
        let sum = u128::from(a) + u128::from(b) + u128::from(input);
        (sum as u64, sum >> bits != 0)
    };
    (Bits::from_u64(width, result), carry)
}

fn sub_wide(a: &BigUint, b: &BigUint, input: bool, bits: u16) -> (BigUint, bool) {
    let borrow = match a.cmp(b) {
        Ordering::Less => true,
        Ordering::Equal => input,
        Ordering::Greater => false,
    };
    let mut result = if borrow {
        let mut result = modulus(bits);
        result += a;
        result -= b;
        result
    } else {
        a - b
    };
    if input {
        result -= 1u32;
    }
    (result, borrow)
}

fn extract(value: &Bits, lo: u16, width: Width) -> Bits {
    if lo == 0 && width == value.width() {
        return value.clone();
    }
    if let Some(value) = value.as_biguint() {
        let mut reader = BitReader::new(value.iter_u64_digits().skip(usize::from(lo / 64)));
        let remainder = lo % 64;
        if remainder != 0 {
            reader.take(remainder);
        }
        reader.take_bits(width)
    } else {
        Bits::from_u64(width, value.low_u64() >> lo)
    }
}

fn concat(high: &Bits, low: &Bits) -> Result<Bits, String> {
    let shift = low.width().bits();
    let width = high
        .width()
        .bits()
        .checked_add(shift)
        .and_then(Width::new)
        .ok_or_else(|| "concatenated width exceeds the bitvector width limit".to_owned())?;
    if width.bits() <= 64 {
        return Ok(Bits::from_u64(
            width,
            (high.low_u64() << shift) | low.low_u64(),
        ));
    }
    let value = match high.as_biguint() {
        Some(high) => high << shift,
        None => BigUint::from(high.low_u64()) << shift,
    };
    let value = match low.as_biguint() {
        Some(low) => value | low,
        None => value + low.low_u64(),
    };
    Ok(Bits::from_biguint(width, value))
}

fn extend(value: &Bits, width: Width, signed: bool) -> Bits {
    if width == value.width() {
        return value.clone();
    }
    let source = value.width().bits();
    if width.bits() <= 64 {
        let low = value.low_u64();
        return Bits::from_u64(
            width,
            if signed {
                signed_inline(low, source) as u64
            } else {
                low
            },
        );
    }
    match (signed && sign(value), value.as_biguint()) {
        (false, Some(value)) => Bits::from_biguint(width, value.clone()),
        (false, None) => Bits::from_u64(width, value.low_u64()),
        (true, wide) => {
            let high = wide_mask(width.bits() - source) << source;
            let result = match wide {
                Some(value) => high | value,
                None => high + value.low_u64(),
            };
            Bits::from_biguint(width, result)
        }
    }
}

fn lane_map(op: Binary, lane: Width, a: &Bits, b: &Bits) -> Bits {
    let width = a.width();
    if lane == width {
        return binary(op, a, b);
    }
    let offsets = (0..usize::from(width.bits())).step_by(usize::from(lane.bits()));
    if let (Some(a), Some(b)) = (a.as_biguint(), b.as_biguint()) {
        let mut a = BitReader::new(a.iter_u64_digits());
        let mut b = BitReader::new(b.iter_u64_digits());
        let mut words = vec![0; usize::from(width.bits().div_ceil(32))];
        for offset in offsets {
            let lane_result = binary(op, &a.take_bits(lane), &b.take_bits(lane));
            if let Some(value) = lane_result.as_biguint() {
                for (i, digit) in value.iter_u32_digits().enumerate() {
                    put_word(&mut words, offset + i * 32, digit);
                }
            } else {
                let value = lane_result.low_u64();
                put_word(&mut words, offset, value as u32);
                if lane.bits() > 32 {
                    put_word(&mut words, offset + 32, (value >> 32) as u32);
                }
            }
        }
        Bits::from_biguint(width, BigUint::new(words))
    } else {
        let a = a.low_u64();
        let b = b.low_u64();
        let mask = low_mask(lane.bits());
        let mut result = 0;
        for i in offsets {
            let value = inline_binary(op, lane.bits(), (a >> i) & mask, (b >> i) & mask);
            result |= (value & mask) << i;
        }
        Bits::from_u64(width, result)
    }
}

fn put_word(words: &mut [u32], offset: usize, digit: u32) {
    let i = offset / 32;
    let shift = offset % 32;
    words[i] |= digit << shift;
    if shift != 0
        && let Some(next) = words.get_mut(i + 1)
    {
        *next |= digit >> (32 - shift);
    }
}

/// Reads consecutive little-endian bit fields without shifting or copying the input bigint.
struct BitReader<I> {
    words: I,
    buffer: u128,
    available: u16,
}

impl<I: Iterator<Item = u64>> BitReader<I> {
    fn new(words: I) -> Self {
        Self {
            words,
            buffer: 0,
            available: 0,
        }
    }

    fn take(&mut self, bits: u16) -> u64 {
        if self.available < bits {
            self.buffer |= u128::from(self.words.next().unwrap_or(0)) << self.available;
            self.available += 64;
        }
        let value = self.buffer as u64 & low_mask(bits);
        self.buffer >>= bits;
        self.available -= bits;
        value
    }

    fn take_bits(&mut self, width: Width) -> Bits {
        let bits = width.bits();
        if bits <= 64 {
            Bits::from_u64(width, self.take(bits))
        } else {
            let digits = (0..bits)
                .step_by(32)
                .map(|i| self.take((bits - i).min(32)) as u32);
            Bits::from_biguint(width, BigUint::new(digits.collect()))
        }
    }
}

fn byte_select(source: &Bits, indices: &Bits) -> Bits {
    let width = source.width();
    if let Some(source) = source.as_biguint() {
        // An index byte can address only the first 256 source bytes.
        let mut selectable = [0; 256];
        for (slot, word) in selectable
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(source.iter_u64_digits())
        {
            *slot = word.to_le_bytes();
        }
        let mut result = indices.to_le_bytes();
        for index in &mut result {
            *index = selectable[usize::from(*index)];
        }
        Bits::from_le_bytes(width, &result)
    } else {
        let mut result = 0;
        let bytes = width.bits() / 8;
        let source = source.low_u64();
        let indices = indices.low_u64();
        for i in 0..bytes {
            let index = (indices >> (8 * i)) as u8;
            if u16::from(index) < bytes {
                let selected = (source >> (8 * u16::from(index))) & 0xff;
                result |= selected << (8 * i);
            }
        }
        Bits::from_u64(width, result)
    }
}
