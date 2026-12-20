use cranelift_codegen::ir::{
    InstBuilder, Value,
    condcodes::IntCC,
    types::{I8, I16, I32, I64},
};
use cranelift_frontend::FunctionBuilder;
use ir_core::ast::{Binary, Binding, Op, Unary, Width};

/// Whether a verified operation can use only zero-normalized I64 carriers.
pub(crate) fn native(op: &Op, args: &[Width], results: &[Binding]) -> bool {
    if args.iter().any(|w| w.bits() > 64) || results.iter().any(|r| r.width.bits() > 64) {
        return false;
    }
    match op {
        Op::Const(value) => value.width().bits() <= 64,
        Op::Unary(_)
        | Op::Binary(_)
        | Op::Adc
        | Op::Sbb
        | Op::Select
        | Op::Extract { .. }
        | Op::Concat
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_) => true,
        Op::LaneMap { .. }
        | Op::ByteSelect
        | Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => false,
    }
}

/// Lower a verified native operation on normalized inputs, appending its normalized results.
pub(crate) fn emit(
    b: &mut FunctionBuilder<'_>,
    op: &Op,
    args: &[Value],
    widths: &[Width],
    out: &mut Vec<Value>,
) {
    let bits = |i: usize| i64::from(widths[i].bits());
    let result = match op {
        Op::Const(value) => b.ins().iconst(I64, value.low_u64() as i64),
        Op::Unary(op) => unary(b, *op, args[0], bits(0)),
        Op::Binary(op) => binary(b, *op, args[0], args[1], bits(0)),
        Op::Adc | Op::Sbb => {
            out.extend(carry_arithmetic(
                b,
                matches!(op, Op::Sbb),
                args[0],
                args[1],
                args[2],
                bits(0),
            ));
            return;
        }
        Op::Select => b.ins().select(args[0], args[1], args[2]),
        Op::Extract { lo, width } => {
            let lo = i64::from(*lo);
            let value = if lo == 0 {
                args[0]
            } else {
                b.ins().ushr_imm_u(args[0], lo)
            };
            let size = i64::from(width.bits());
            if lo + size == bits(0) {
                value
            } else {
                normalize(b, value, size)
            }
        }
        Op::Concat => {
            let high = b.ins().ishl_imm_u(args[0], bits(1));
            b.ins().bor(high, args[1])
        }
        Op::ZExt(_) => args[0],
        Op::SExt(width) => {
            let size = i64::from(width.bits());
            if bits(0) == size {
                args[0]
            } else {
                let value = sign_extend(b, args[0], bits(0));
                normalize(b, value, size)
            }
        }
        Op::Trunc(width) => {
            let size = i64::from(width.bits());
            if bits(0) == size {
                args[0]
            } else {
                normalize(b, args[0], size)
            }
        }
        Op::LaneMap { .. }
        | Op::ByteSelect
        | Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => unreachable!("non-native operation passed to scalar emitter"),
    };
    out.push(result);
}

fn mask(bits: i64) -> i64 {
    (u64::MAX >> (64 - bits)) as i64
}

fn normalize(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        b.ins().band_imm_s(value, mask(bits))
    }
}

fn align_sign(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        b.ins().ishl_imm_u(value, 64 - bits)
    }
}

fn sign_extend(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        let aligned = align_sign(b, value, bits);
        b.ins().sshr_imm_u(aligned, 64 - bits)
    }
}

fn unary(b: &mut FunctionBuilder<'_>, op: Unary, a: Value, bits: i64) -> Value {
    match op {
        Unary::Not => b.ins().bxor_imm_s(a, mask(bits)),
        Unary::Neg => {
            let value = b.ins().ineg(a);
            normalize(b, value, bits)
        }
        Unary::Clz => {
            let count = b.ins().clz(a);
            if bits == 64 {
                count
            } else {
                b.ins().iadd_imm_s(count, bits - 64)
            }
        }
        Unary::Ctz => {
            // A sentinel just beyond the input makes ctz(0) return its IR width.
            let a = if bits == 64 {
                a
            } else {
                b.ins().bor_imm_s(a, (1u64 << bits) as i64)
            };
            b.ins().ctz(a)
        }
        Unary::Popcnt => b.ins().popcnt(a),
    }
}

fn binary(b: &mut FunctionBuilder<'_>, op: Binary, a: Value, rhs: Value, bits: i64) -> Value {
    use Binary::*;

    let value = match op {
        Add => b.ins().iadd(a, rhs),
        Sub => b.ins().isub(a, rhs),
        Mul => b.ins().imul(a, rhs),
        UDiv | URem | SDiv | SRem => return division(b, op, a, rhs, bits),
        And => return b.ins().band(a, rhs),
        Or => return b.ins().bor(a, rhs),
        Xor => return b.ins().bxor(a, rhs),
        Shl => logical_shift(b, a, rhs, bits, true),
        LShr => return logical_shift(b, a, rhs, bits, false),
        AShr => {
            if bits == 1 {
                return a;
            }
            let limit = b.ins().iconst(I64, bits - 1);
            let shift = b.ins().umin(rhs, limit);
            let a = sign_extend(b, a, bits);
            b.ins().sshr(a, shift)
        }
        Rol | Ror => return rotate(b, a, rhs, bits, op == Rol),
        Eq => return compare(b, IntCC::Equal, a, rhs),
        Ne => return compare(b, IntCC::NotEqual, a, rhs),
        ULt => return compare(b, IntCC::UnsignedLessThan, a, rhs),
        ULe => return compare(b, IntCC::UnsignedLessThanOrEqual, a, rhs),
        SLt | SLe => {
            let cc = if op == SLt {
                IntCC::SignedLessThan
            } else {
                IntCC::SignedLessThanOrEqual
            };
            // Moving the IR sign to bit 63 preserves signed order without sign extension.
            let a = align_sign(b, a, bits);
            let rhs = align_sign(b, rhs, bits);
            return compare(b, cc, a, rhs);
        }
    };
    normalize(b, value, bits)
}

fn compare(b: &mut FunctionBuilder<'_>, cc: IntCC, a: Value, rhs: Value) -> Value {
    let truth = b.ins().icmp(cc, a, rhs);
    b.ins().uextend(I64, truth)
}

fn logical_shift(
    b: &mut FunctionBuilder<'_>,
    a: Value,
    count: Value,
    bits: i64,
    left: bool,
) -> Value {
    let shifted = if left {
        b.ins().ishl(a, count)
    } else {
        b.ins().ushr(a, count)
    };
    // Counts between the IR width and 63 already give zero in the low IR bits.
    // Only counts that wrap in CLIF need an explicit guard.
    if bits <= 6 {
        shifted
    } else {
        let wraps = b
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, count, 64);
        let zero = b.ins().iconst(I64, 0);
        b.ins().select(wraps, zero, shifted)
    }
}

fn rotate(b: &mut FunctionBuilder<'_>, a: Value, count: Value, bits: i64, left: bool) -> Value {
    if bits == 1 {
        return a;
    }
    if bits == 64 {
        return if left {
            b.ins().rotl(a, count)
        } else {
            b.ins().rotr(a, count)
        };
    }
    let ty = match bits {
        8 => Some(I8),
        16 => Some(I16),
        32 => Some(I32),
        _ => None,
    };
    if let Some(ty) = ty {
        let a = b.ins().ireduce(ty, a);
        let count = b.ins().ireduce(ty, count);
        let rotated = if left {
            b.ins().rotl(a, count)
        } else {
            b.ins().rotr(a, count)
        };
        return b.ins().uextend(I64, rotated);
    }

    let shift = if bits & (bits - 1) == 0 {
        b.ins().band_imm_s(count, bits - 1)
    } else {
        b.ins().urem_imm_u(count, bits)
    };
    let width = b.ins().iconst(I64, bits);
    let other = b.ins().isub(width, shift);
    // At shift zero the complementary shift is the IR width. It is still
    // below 64, so that contribution vanishes in the normalized result.
    let (left_shift, right_shift) = if left { (shift, other) } else { (other, shift) };
    let high = b.ins().ishl(a, left_shift);
    let low = b.ins().ushr(a, right_shift);
    let combined = b.ins().bor(high, low);
    normalize(b, combined, bits)
}

fn division(b: &mut FunctionBuilder<'_>, op: Binary, a: Value, rhs: Value, bits: i64) -> Value {
    let signed = matches!(op, Binary::SDiv | Binary::SRem);
    let remainder = matches!(op, Binary::URem | Binary::SRem);
    let (a, rhs) = if signed {
        (sign_extend(b, a, bits), sign_extend(b, rhs, bits))
    } else {
        (a, rhs)
    };
    let zero = b.ins().icmp_imm_u(IntCC::Equal, rhs, 0);
    // Guard the divisor itself: selecting the result would not prevent a CLIF trap.
    // Only I64 signed division can overflow; dividing MIN by 1 already gives
    // the required wrapped value. CLIF signed remainder handles MIN % -1.
    let invalid = if signed && !remainder && bits == 64 {
        let min = b.ins().icmp_imm_s(IntCC::Equal, a, i64::MIN);
        let minus_one = b.ins().icmp_imm_s(IntCC::Equal, rhs, -1);
        let overflow = b.ins().band(min, minus_one);
        b.ins().bor(zero, overflow)
    } else {
        zero
    };
    let one = b.ins().iconst(I64, 1);
    let rhs = b.ins().select(invalid, one, rhs);
    let result = match (signed, remainder) {
        (false, false) => b.ins().udiv(a, rhs),
        (false, true) => b.ins().urem(a, rhs),
        (true, false) => b.ins().sdiv(a, rhs),
        (true, true) => b.ins().srem(a, rhs),
    };
    let on_zero = if remainder {
        a
    } else {
        let ones = b.ins().iconst(I64, mask(bits));
        if signed {
            let negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, a, 0);
            b.ins().select(negative, one, ones)
        } else {
            ones
        }
    };
    let result = b.ins().select(zero, on_zero, result);
    if signed {
        normalize(b, result, bits)
    } else {
        result
    }
}

fn carry_arithmetic(
    b: &mut FunctionBuilder<'_>,
    subtract: bool,
    a: Value,
    rhs: Value,
    input: Value,
    bits: i64,
) -> [Value; 3] {
    let (value, carry) = if bits == 64 {
        // Cranelift does not implement carry-in/borrow-in instructions on
        // every target. Compare the operands before the second wrapped step.
        // For ADD, carry iff a > !rhs (or equal with carry-in).
        let (partial, threshold, cc) = if subtract {
            (b.ins().isub(a, rhs), rhs, IntCC::UnsignedLessThan)
        } else {
            (
                b.ins().iadd(a, rhs),
                b.ins().bnot(rhs),
                IntCC::UnsignedGreaterThan,
            )
        };
        let value = if subtract {
            b.ins().isub(partial, input)
        } else {
            b.ins().iadd(partial, input)
        };
        let strict = compare(b, cc, a, threshold);
        let equal = compare(b, IntCC::Equal, a, threshold);
        let tie = b.ins().band(equal, input);
        (value, b.ins().bor(strict, tie))
    } else if subtract {
        let diff = b.ins().isub(a, rhs);
        let value = b.ins().isub(diff, input);
        // The unwrapped difference fits in i64, so its sign is the borrow.
        (value, b.ins().ushr_imm_u(value, 63))
    } else {
        let sum = b.ins().iadd(a, rhs);
        let value = b.ins().iadd(sum, input);
        (value, b.ins().ushr_imm_u(value, bits))
    };
    let value = normalize(b, value, bits);
    let changed = b.ins().bxor(a, value);
    let unlike = b.ins().bxor(a, rhs);
    // Overflow requires a changed sign, with matching input signs for add
    // or opposite input signs for subtract (including carry/borrow in).
    let overflow_bits = if subtract {
        b.ins().band(changed, unlike)
    } else {
        b.ins().band_not(changed, unlike)
    };
    let overflow = if bits == 1 {
        overflow_bits
    } else {
        b.ins().ushr_imm_u(overflow_bits, bits - 1)
    };
    [value, carry, overflow]
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Bits, FpFormat, FpInst, FpKind, FpPolicy, ValueId};

    #[test]
    fn classifier_checks_immediate_operand_and_binding_widths() {
        let width65 = Width::new(65).expect("positive width");
        let narrow = [Binding {
            id: ValueId(0),
            width: Width::B64,
        }];
        let wide = [Binding {
            id: ValueId(0),
            width: width65,
        }];
        assert!(native(
            &Op::Const(Bits::from_u64(Width::B64, u64::MAX)),
            &[],
            &narrow,
        ));
        assert!(!native(
            &Op::Const(Bits::from_u64(width65, 0)),
            &[],
            &narrow
        ));
        assert!(!native(&Op::Trunc(Width::B64), &[width65], &narrow));
        assert!(!native(&Op::ZExt(width65), &[Width::B64], &wide));
    }

    #[test]
    fn narrow_non_scalar_operations_are_not_native() {
        let results = [Binding {
            id: ValueId(0),
            width: Width::B64,
        }];
        let pair = [Width::B64; 2];
        assert!(!native(
            &Op::LaneMap {
                lane: Width::B8,
                op: Binary::Add,
            },
            &pair,
            &results,
        ));
        assert!(!native(&Op::ByteSelect, &pair, &results));
        let fp = Op::Fp(FpInst {
            kind: FpKind::Add,
            format: FpFormat::F64,
            policy: FpPolicy::default(),
        });
        assert!(!native(&fp, &[Width::B64, Width::B64, Width::B3], &results));
    }
}
