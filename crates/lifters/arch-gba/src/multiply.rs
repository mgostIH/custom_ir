use ir_core::ast::{Binary, Op, Unary, Width};
use unarm::{Ins, Reg};

use crate::C;
use crate::build::{Builder, Val, bit, lit, word};

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "non-multiply instructions are dispatched by the lifter"
)]
pub(crate) fn lift(b: &mut Builder, ins: &Ins) -> bool {
    match *ins {
        Ins::Mul { rd, rn, rm, s, .. } => short(b, rd, rn, rm, None, s),
        Ins::Mla {
            rd, rn, rm, ra, s, ..
        } => short(b, rd, rn, rm, Some(ra), s),
        Ins::Umull {
            rd_lo,
            rd_hi,
            rn,
            rm,
            s,
            ..
        }
        | Ins::Umlal {
            rd_lo,
            rd_hi,
            rn,
            rm,
            s,
            ..
        }
        | Ins::Smull {
            rd_lo,
            rd_hi,
            rn,
            rm,
            s,
            ..
        }
        | Ins::Smlal {
            rd_lo,
            rd_hi,
            rn,
            rm,
            s,
            ..
        } => long(
            b,
            [rd_lo, rd_hi],
            rn,
            rm,
            matches!(ins, Ins::Smull { .. } | Ins::Smlal { .. }),
            matches!(ins, Ins::Umlal { .. } | Ins::Smlal { .. }),
            s,
        ),
        _ => return false,
    }
    true
}

// unarm's `rn` is ARM's Rm (multiplicand), and `rm` is ARM's Rs (multiplier).
// Thumb's Rs is the multiplicand and old Rd is the multiplier, in the same decoder fields.
fn short(b: &mut Builder, rd: Reg, rn: Reg, rm: Reg, ra: Option<Reg>, set_flags: bool) {
    if [rd, rn, rm].contains(&Reg::Pc) || ra == Some(Reg::Pc) || (!b.thumb && rd == rn) {
        b.unimplemented();
        return;
    }
    let x = b.read(rn);
    let y = b.read(rm);
    let acc = ra.map(|reg| b.read(reg));
    let mut result = b.bin(Binary::Mul, x, y);
    if let Some(acc) = acc {
        result = b.bin(Binary::Add, result, acc);
    }
    if set_flags {
        let c = multiply_carry(b, x, y, acc, true, false);
        b.nz(result);
        b.set_flag(C, c);
    }
    b.write(rd, result);
}

fn long(
    b: &mut Builder,
    [lo, hi]: [Reg; 2],
    rn: Reg,
    rm: Reg,
    signed: bool,
    accumulate: bool,
    set_flags: bool,
) {
    if [lo, hi, rn, rm].contains(&Reg::Pc) || lo == hi || lo == rn || hi == rn {
        b.unimplemented();
        return;
    }
    let x = b.read(rn);
    let y = b.read(rm);
    let x64 = extend(b, x, Width::B64, signed);
    let y64 = extend(b, y, Width::B64, signed);
    let mut result = b.bin(Binary::Mul, x64, y64);
    let acc = if accumulate {
        let lo = b.read(lo);
        let hi = b.read(hi);
        let acc = b.emit(Op::Concat, Width::B64, &[hi, lo]);
        result = b.bin(Binary::Add, result, acc);
        Some(acc)
    } else {
        None
    };
    if set_flags {
        let c = multiply_carry(b, x, y, acc, signed, true);
        b.nz(result);
        b.set_flag(C, c);
    }
    let result_lo = extract(b, result, 0, Width::B32);
    let result_hi = extract(b, result, 32, Width::B32);
    b.write(lo, result_lo);
    b.write(hi, result_hi);
}

const fn width(bits: u16) -> Width {
    Width::new(bits).expect("positive multiplier datapath width")
}

fn extract(b: &mut Builder, value: Val, lo: u16, w: Width) -> Val {
    b.emit(Op::Extract { lo, width: w }, w, &[value])
}

fn extend(b: &mut Builder, value: Val, w: Width, signed: bool) -> Val {
    b.emit(if signed { Op::SExt(w) } else { Op::ZExt(w) }, w, &[value])
}

// ARM7TDMI C is the multiplier's final barrel-shifter carry, not the ALU carry.
// Project just the required bits of the measured radix-4 carry-save model from
// https://bmchtech.github.io/post/multiply/; the numerical result uses ordinary Mul.
fn multiply_carry(
    b: &mut Builder,
    x: Val,
    y: Val,
    acc: Option<Val>,
    signed: bool,
    long: bool,
) -> Val {
    let x = if long {
        extend(b, x, width(34), signed)
    } else {
        x
    };
    let twice_x = b.bin(Binary::Shl, x, lit(x.width(), 1));
    let not_x = b.un(Unary::Not, x);
    let not_twice_x = b.un(Unary::Not, twice_x);
    // The extra Booth digit for multiplier bit 0 selects the inverted multiplicand.
    // Discard the first bit of each lane: it cannot feed back into the array.
    let mut low = b.bit(y, 0);
    let lane = width(if long { 33 } else { 31 });
    let neg_x_high = extract(b, not_x, 1, lane);
    let mut carry = b.select(low, neg_x_high, lit(lane, 0));
    let mut sum = acc.map_or(lit(lane, 0), |acc| extract(b, acc, 1, lane));

    let mut early = [bit(false); 3];
    let steps = if long { 16 } else { 12 };
    let mut full = bit(false);
    for i in 0..steps {
        let middle = b.bit(y, 2 * i + 1);
        let high = if i < 15 {
            b.bit(y, 2 * i + 2)
        } else if signed {
            middle
        } else {
            bit(false)
        };

        // The Booth window encodes 0, +/-1, +/-2. A negative digit inverts
        // its addend and inserts a one at the bottom of the shifted carry lane.
        let single = b.bin(Binary::Xor, low, middle);
        let high_diff = b.bin(Binary::Xor, middle, high);
        let single_term = b.select(high, not_x, x);
        let double_term = b.select(high, not_twice_x, twice_x);
        let double_or_zero = b.select(high_diff, double_term, lit(x.width(), 0));
        let addend = b.select(single, single_term, double_or_zero);
        low = high;

        let addend_low = extract(b, addend, 0, sum.width());
        let pair = b.bin(Binary::Xor, sum, carry);
        let both = b.bin(Binary::And, sum, carry);
        let either_and_addend = b.bin(Binary::And, pair, addend_low);
        let majority = b.bin(Binary::Or, both, either_and_addend);

        // Each stage shifts out two bits; the carry lane first shifts left by
        // one. Thus its bit j is majority bit j+1, except for the injected MSB.
        // After 4/8/12 stages, global bit 31 is at carry bit 22/14/6.
        if i % 4 == 3 && i < 15 {
            early[usize::from(i / 4)] = b.bit(majority, 23 - 2 * (i - 3));
        }
        if i + 1 == steps {
            if long {
                // Global bit 63 after 16 stages is carry bit 30.
                full = b.bit(majority, 31);
            }
            break;
        }

        let sum_bits = b.bin(Binary::Xor, pair, addend_low);
        if !long {
            // Only global bits through 31 can reach an early short result, so
            // narrow the lanes instead of computing the Booth sign corrections.
            let next_width = width(sum.width().bits() - 2);
            sum = extract(b, sum_bits, 2, next_width);
            carry = extract(b, majority, 1, next_width);
            continue;
        }
        let sum_low = extract(b, sum_bits, 2, width(31));
        let carry_low = extract(b, majority, 1, Width::B32);
        // Instead of sign-extending both Booth inputs beyond the 33-bit CSA,
        // hardware injects the inverted sign bits and two accumulator bits.
        let carry_sign = b.bit(carry, 32);
        let addend_sign = b.bit(addend, 33);
        let carry_sign = b.un(Unary::Not, carry_sign);
        let addend_sign = b.un(Unary::Not, addend_sign);
        let carry_sign = extend(b, carry_sign, width(2), false);
        let addend_sign = extend(b, addend_sign, width(2), false);
        let mut sum_hi = b.bin(Binary::Add, carry_sign, addend_sign);
        let acc_at = 34 + 2 * i;
        let carry_hi = if let Some(acc) = acc {
            let acc_low_bit = b.bit(acc, acc_at);
            let acc_low_bit = extend(b, acc_low_bit, width(2), false);
            sum_hi = b.bin(Binary::Add, sum_hi, acc_low_bit);
            let acc_high_bit = b.bit(acc, acc_at + 1);
            b.un(Unary::Not, acc_high_bit)
        } else {
            bit(true)
        };
        sum = b.emit(Op::Concat, width(33), &[sum_hi, sum_low]);
        carry = b.emit(Op::Concat, width(33), &[carry_hi, carry_low]);
    }
    if !long {
        // With four cycles on a short multiply, bit 31 is the last digit's
        // injected subtraction bit. The last Booth window is negative iff bits 31:30 are 10.
        let top = extract(b, y, 30, width(2));
        full = b.bin(Binary::Eq, top, lit(width(2), 2));
    }

    // A group of four stages completes one byte. Signed forms can also stop
    // when the remaining bits are all ones. Normalize those to zeros.
    let remaining = if signed {
        let sign = b.bin(Binary::AShr, y, word(31));
        b.bin(Binary::Xor, y, sign)
    } else {
        y
    };
    for (bytes, c) in (1u16..=3).zip(early).rev() {
        let top = extract(b, remaining, 8 * bytes, width(32 - 8 * bytes));
        let done = b.bin(Binary::Eq, top, lit(top.width(), 0));
        full = b.select(done, c, full);
    }
    full
}
