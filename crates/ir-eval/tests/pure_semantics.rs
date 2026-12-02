#![allow(clippy::unwrap_used)]

use ir_core::ast::{
    Access, BarrierReason, Binary, Bits, Endian, Op, RegId, TrapReason, Unary, Width,
};
use ir_eval::pure::eval_pure;
use num_bigint::BigUint;

fn width(bits: u16) -> Width {
    Width::new(bits).unwrap()
}

fn native(bits: u16, value: u64) -> Bits {
    Bits::from_u64(width(bits), value)
}

fn big(bits: u16, value: BigUint) -> Bits {
    Bits::from_biguint(width(bits), value)
}

fn pow2(bit: u16) -> BigUint {
    BigUint::from(1u8) << bit
}

fn eval<const N: usize>(op: &Op, args: [Bits; N]) -> Vec<Bits> {
    let mut out = Vec::new();
    let operands: [&Bits; N] = std::array::from_fn(|i| &args[i]);
    eval_pure(op, &operands, &mut out).unwrap();
    out
}

fn expect<const N: usize>(op: Op, args: [Bits; N], result: Bits) {
    assert_eq!(eval(&op, args), [result], "{op:?}");
}

#[test]
fn unary_counts_and_modular_negation() {
    for bits in [1, 8, 32, 64, 65, 128, 513] {
        let zero = native(bits, 0);
        let one = native(bits, 1);
        let top = big(bits, pow2(bits - 1));
        let ones = big(bits, pow2(bits) - 1u32);
        for (op, input, result) in [
            (Unary::Not, zero.clone(), ones.clone()),
            (Unary::Not, ones.clone(), zero.clone()),
            (Unary::Neg, zero.clone(), zero.clone()),
            (Unary::Neg, one, ones.clone()),
            (Unary::Neg, top.clone(), top.clone()),
            (Unary::Clz, zero.clone(), native(bits, u64::from(bits))),
            (Unary::Clz, top.clone(), zero.clone()),
            (
                Unary::Clz,
                native(bits, 1),
                native(bits, u64::from(bits - 1)),
            ),
            (Unary::Ctz, zero.clone(), native(bits, u64::from(bits))),
            (Unary::Ctz, top, native(bits, u64::from(bits - 1))),
            (Unary::Popcnt, ones, native(bits, u64::from(bits))),
            (Unary::Popcnt, zero.clone(), zero),
        ] {
            expect(Op::Unary(op), [input], result);
        }
    }
}

#[test]
fn modular_arithmetic_bitwise_and_comparisons() {
    use Binary::*;

    for bits in [8, 32, 64, 65, 128, 513] {
        let top = pow2(bits - 1);
        let mask = pow2(bits) - 1u32;
        let zero = native(bits, 0);
        let high = big(bits, &top + 0x33u32);
        let low = native(bits, 0x65);
        for (op, a, b, result) in [
            (
                Add,
                big(bits, mask.clone()),
                native(bits, 7),
                native(bits, 6),
            ),
            (Sub, zero.clone(), native(bits, 7), big(bits, &mask - 6u32)),
            (Sub, native(bits, 7), native(bits, 3), native(bits, 4)),
            (Mul, big(bits, top), native(bits, 2), zero),
            (And, high.clone(), low.clone(), native(bits, 0x21)),
            (
                Or,
                high.clone(),
                low.clone(),
                big(bits, pow2(bits - 1) + 0x77u32),
            ),
            (
                Xor,
                high.clone(),
                low.clone(),
                big(bits, pow2(bits - 1) + 0x56u32),
            ),
            (Eq, high.clone(), high.clone(), native(1, 1)),
            (Eq, high.clone(), low.clone(), native(1, 0)),
            (Ne, high.clone(), low.clone(), native(1, 1)),
            (Ne, low.clone(), low.clone(), native(1, 0)),
            (ULt, low.clone(), high.clone(), native(1, 1)),
            (ULt, high.clone(), low.clone(), native(1, 0)),
            (ULe, high.clone(), low.clone(), native(1, 0)),
            (ULe, high.clone(), high.clone(), native(1, 1)),
            (SLt, high.clone(), low.clone(), native(1, 1)),
            (SLt, low.clone(), high.clone(), native(1, 0)),
            (
                SLt,
                high.clone(),
                big(bits, pow2(bits - 1) + 0x34u32),
                native(1, 1),
            ),
            (SLe, low, high.clone(), native(1, 0)),
            (SLe, high.clone(), high, native(1, 1)),
        ] {
            expect(Op::Binary(op), [a, b], result);
        }
    }

    expect(Op::Binary(Add), [native(1, 1), native(1, 1)], native(1, 0));
    expect(Op::Binary(SLt), [native(1, 1), native(1, 0)], native(1, 1));
    expect(Op::Binary(ULt), [native(1, 1), native(1, 0)], native(1, 0));
}

#[test]
fn division_and_remainder_are_total() {
    use Binary::*;

    for bits in [8, 32, 64, 65, 128, 513] {
        let min = big(bits, pow2(bits - 1));
        let modulus = pow2(bits);
        let ones = big(bits, &modulus - 1u32);
        let neg = |magnitude: u32| big(bits, &modulus - magnitude);
        let zero = native(bits, 0);
        let pos = native(bits, 7);
        let wide_dividend = big(bits, pow2(bits - 1) + 7u32);

        for (op, a, b, result) in [
            (
                UDiv,
                wide_dividend.clone(),
                native(bits, 2),
                big(bits, pow2(bits - 2) + 3u32),
            ),
            (URem, wide_dividend, native(bits, 2), native(bits, 1)),
            (SDiv, pos.clone(), native(bits, 3), native(bits, 2)),
            (SDiv, neg(7), native(bits, 3), neg(2)),
            (SDiv, pos.clone(), neg(3), neg(2)),
            (SDiv, neg(7), neg(3), native(bits, 2)),
            (SDiv, native(bits, 1), neg(3), zero.clone()),
            (SRem, neg(7), native(bits, 3), neg(1)),
            (SRem, pos.clone(), neg(3), native(bits, 1)),
            (SRem, neg(7), neg(3), neg(1)),
            (SDiv, min.clone(), ones.clone(), min.clone()),
            (SRem, min.clone(), ones.clone(), zero.clone()),
            (UDiv, pos.clone(), zero.clone(), ones.clone()),
            (UDiv, zero.clone(), zero.clone(), ones.clone()),
            (URem, pos.clone(), zero.clone(), pos.clone()),
            (SDiv, pos.clone(), zero.clone(), ones.clone()),
            (SDiv, zero.clone(), zero.clone(), ones),
            (SDiv, neg(7), zero.clone(), native(bits, 1)),
            (SRem, pos.clone(), zero.clone(), pos),
            (SRem, min.clone(), zero, min),
        ] {
            expect(Op::Binary(op), [a, b], result);
        }
    }

    expect(Op::Binary(SDiv), [native(1, 1), native(1, 1)], native(1, 1));
    expect(Op::Binary(SDiv), [native(1, 1), native(1, 0)], native(1, 1));
    expect(Op::Binary(SRem), [native(1, 1), native(1, 1)], native(1, 0));
}

#[test]
fn shifts_saturate_and_rotations_reduce_the_full_amount() {
    use Binary::*;

    for bits in [8, 32, 64, 65, 128, 513] {
        let one = native(bits, 1);
        let a = big(bits, pow2(bits - 1) + 2u32);
        let ones = big(bits, pow2(bits) - 1u32);
        let overshift = big(bits, pow2(bits - 1));
        let zero = native(bits, 0);
        for (op, a, amount, result) in [
            (Shl, a.clone(), one.clone(), native(bits, 4)),
            (
                LShr,
                a.clone(),
                one.clone(),
                big(bits, pow2(bits - 2) + 1u32),
            ),
            (
                AShr,
                a.clone(),
                one.clone(),
                big(bits, pow2(bits - 1) + pow2(bits - 2) + 1u32),
            ),
            (AShr, a.clone(), zero.clone(), a.clone()),
            (Shl, a.clone(), native(bits, u64::from(bits)), zero.clone()),
            (LShr, a.clone(), overshift.clone(), zero.clone()),
            (AShr, a.clone(), overshift.clone(), ones),
            (AShr, one.clone(), overshift, zero),
            (Rol, a.clone(), one.clone(), native(bits, 5)),
            (Ror, one.clone(), one.clone(), big(bits, pow2(bits - 1))),
            (Rol, a.clone(), native(bits, u64::from(bits)), a),
            (
                Ror,
                one,
                native(bits, u64::from(bits) + 1),
                big(bits, pow2(bits - 1)),
            ),
        ] {
            expect(Op::Binary(op), [a, amount], result);
        }
    }

    // 2^64 mod 65 == 16. The amount's low 64 bits alone would give a no-op.
    let amount = big(65, pow2(64));
    expect(
        Op::Binary(Rol),
        [native(65, 1), amount.clone()],
        big(65, pow2(16)),
    );
    expect(Op::Binary(Ror), [native(65, 1), amount], big(65, pow2(49)));
    expect(Op::Binary(AShr), [native(1, 1), native(1, 1)], native(1, 1));
    expect(Op::Binary(Shl), [native(1, 1), native(1, 1)], native(1, 0));
    expect(Op::Binary(Ror), [native(1, 1), native(1, 1)], native(1, 1));
}

#[test]
fn adc_and_sbb_exhaustive_at_small_widths() {
    for bits in 1..=4 {
        let modulus = 1i64 << bits;
        let signed = |value: i64| {
            if value >= modulus / 2 {
                value - modulus
            } else {
                value
            }
        };
        for a in 0..modulus {
            for b in 0..modulus {
                for input in 0..=1 {
                    for (op, exact, signed_exact) in [
                        (Op::Adc, a + b + input, signed(a) + signed(b) + input),
                        (Op::Sbb, a - b - input, signed(a) - signed(b) - input),
                    ] {
                        let args = [
                            native(bits, a as u64),
                            native(bits, b as u64),
                            native(1, input as u64),
                        ];
                        let result = native(bits, exact.rem_euclid(modulus) as u64);
                        let carry = native(1, u64::from(!(0..modulus).contains(&exact)));
                        let overflow = native(
                            1,
                            u64::from(!(-modulus / 2..modulus / 2).contains(&signed_exact)),
                        );
                        assert_eq!(
                            eval(&op, args),
                            [result, carry, overflow],
                            "{op:?} bv{bits}: {a}, {b}, {input}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn carry_and_borrow_are_independent_of_overflow() {
    for bits in [8, 32, 64, 65, 128, 513] {
        let min = big(bits, pow2(bits - 1));
        let max = big(bits, pow2(bits - 1) - 1u32);
        let ones = big(bits, pow2(bits) - 1u32);
        let zero = native(bits, 0);
        for (op, a, b, input, result, carry, overflow) in [
            (
                Op::Adc,
                native(bits, 4),
                native(bits, 5),
                0,
                native(bits, 9),
                0,
                0,
            ),
            (Op::Adc, ones.clone(), zero.clone(), 1, zero.clone(), 1, 0),
            (Op::Adc, max.clone(), zero.clone(), 1, min.clone(), 0, 1),
            (Op::Adc, min.clone(), min.clone(), 0, zero.clone(), 1, 1),
            (
                Op::Sbb,
                native(bits, 9),
                native(bits, 4),
                0,
                native(bits, 5),
                0,
                0,
            ),
            (Op::Sbb, zero.clone(), zero.clone(), 1, ones.clone(), 1, 0),
            (Op::Sbb, zero.clone(), ones, 1, zero.clone(), 1, 0),
            (Op::Sbb, min.clone(), zero.clone(), 1, max, 0, 1),
            (Op::Sbb, zero, min.clone(), 0, min, 1, 1),
        ] {
            assert_eq!(
                eval(&op, [a, b, native(1, input)]),
                [result, native(1, carry), native(1, overflow)],
                "{op:?} bv{bits}"
            );
        }
    }
}

#[test]
fn constants_select_and_bitfield_operations() {
    let yes = big(128, pow2(100));
    let no = native(128, 42);
    expect(Op::Const(yes.clone()), [], yes.clone());
    expect(
        Op::Select,
        [native(1, 0), yes.clone(), no.clone()],
        no.clone(),
    );
    expect(Op::Select, [native(1, 1), yes.clone(), no], yes);

    for (high, low) in [(1, 63), (1, 64), (64, 1), (64, 65), (65, 64), (131, 77)] {
        let hi_word = pow2(high - 1);
        let lo_word = pow2(low - 1) | BigUint::from(1u8);
        let hi = big(high, hi_word.clone());
        let lo = big(low, lo_word.clone());
        let joined = big(high + low, (hi_word << low) | lo_word);
        expect(Op::Concat, [hi.clone(), lo.clone()], joined.clone());
        expect(
            Op::Extract {
                lo: low,
                width: width(high),
            },
            [joined.clone()],
            hi,
        );
        expect(Op::Trunc(width(low)), [joined], lo);
    }

    let field = pow2(64) + 0x33u32;
    let source = big(513, ((field.clone() << 61u16) | pow2(126)) + 0x7fu32);
    expect(
        Op::Extract {
            lo: 61,
            width: width(65),
        },
        [source.clone()],
        big(65, field),
    );
    expect(
        Op::Extract {
            lo: 63,
            width: width(8),
        },
        [source],
        native(8, 0x0c),
    );
    expect(
        Op::Extract {
            lo: 2,
            width: width(3),
        },
        [native(8, 0b1101_0101)],
        native(3, 5),
    );

    expect(Op::ZExt(width(32)), [native(8, 0x80)], native(32, 0x80));
    expect(
        Op::SExt(width(32)),
        [native(8, 0x80)],
        native(32, 0xffffff80),
    );
    expect(Op::SExt(width(64)), [native(1, 1)], native(64, u64::MAX));
    expect(
        Op::ZExt(width(65)),
        [native(64, u64::MAX)],
        big(65, pow2(64) - 1u32),
    );
    expect(
        Op::SExt(width(65)),
        [native(64, u64::MAX)],
        big(65, pow2(65) - 1u32),
    );
    expect(
        Op::ZExt(width(513)),
        [big(65, pow2(64))],
        big(513, pow2(64)),
    );
    expect(
        Op::SExt(width(513)),
        [big(65, pow2(64))],
        big(513, pow2(513) - pow2(64)),
    );
    expect(Op::SExt(width(513)), [native(65, 0x55)], native(513, 0x55));
}

fn pack(lane: u16, values: &[BigUint]) -> Bits {
    let value = values
        .iter()
        .rev()
        .fold(BigUint::from(0u8), |acc, v| (acc << lane) | v);
    big(lane * values.len() as u16, value)
}

#[test]
fn lane_map_isolates_lanes_at_word_and_nonword_widths() {
    expect(
        Op::LaneMap {
            lane: width(8),
            op: Binary::Add,
        },
        [native(32, 0x7f00feff), native(32, 0x01000201)],
        native(32, 0x80000000),
    );
    expect(
        Op::LaneMap {
            lane: width(1),
            op: Binary::Add,
        },
        [native(8, 0b0111_1111), native(8, 0b1000_0011)],
        native(8, 0b1111_1100),
    );
    expect(
        Op::LaneMap {
            lane: width(13),
            op: Binary::SDiv,
        },
        [
            pack(
                13,
                &std::array::from_fn::<_, 10, _>(|_| BigUint::from(8185u32)),
            ),
            pack(
                13,
                &std::array::from_fn::<_, 10, _>(|_| BigUint::from(3u32)),
            ),
        ],
        pack(
            13,
            &std::array::from_fn::<_, 10, _>(|_| BigUint::from(8190u32)),
        ),
    );
    expect(
        Op::LaneMap {
            lane: width(65),
            op: Binary::Add,
        },
        [
            pack(65, &[pow2(65) - 1u32, pow2(64), 7u32.into()]),
            pack(65, &[1u32.into(), 5u32.into(), 2u32.into()]),
        ],
        pack(65, &[0u32.into(), pow2(64) + 5u32, 9u32.into()]),
    );
    expect(
        Op::LaneMap {
            lane: width(128),
            op: Binary::Mul,
        },
        [native(128, 11), native(128, 12)],
        native(128, 132),
    );
}

#[test]
fn byte_select_shuffles_and_zeros_out_of_range_indices() {
    let bytes = |data: &[u8]| Bits::from_le_bytes(width(data.len() as u16 * 8), data);
    expect(
        Op::ByteSelect,
        [bytes(&[0x55]), bytes(&[0])],
        bytes(&[0x55]),
    );
    expect(Op::ByteSelect, [bytes(&[0x55]), bytes(&[1])], bytes(&[0]));
    expect(
        Op::ByteSelect,
        [
            bytes(&[1, 2, 3, 4, 5, 6, 7, 8]),
            bytes(&[7, 0, 4, 4, 2, 8, 255, 1]),
        ],
        bytes(&[8, 1, 5, 5, 3, 0, 0, 2]),
    );
    expect(
        Op::ByteSelect,
        [
            bytes(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]),
            bytes(&[15, 14, 16, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
        ],
        bytes(&[16, 15, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
    );

    let mut source = [0; 257];
    source[0] = 0xff;
    source[255] = 0x12;
    source[256] = 0x34;
    let mut indices = [0; 257];
    indices[2] = 255;
    let mut result = [0xff; 257];
    result[2] = 0x12;
    expect(
        Op::ByteSelect,
        [bytes(&source), bytes(&indices)],
        bytes(&result),
    );
}

#[test]
fn evaluation_appends_and_rejects_architectural_ops() {
    let old = native(8, 5);
    let mut out = vec![old.clone()];
    eval_pure(&Op::Const(native(8, 3)), &[], &mut out).unwrap();
    eval_pure(&Op::Adc, &[&old, &old, &native(1, 1)], &mut out).unwrap();
    let expected = [old, native(8, 3), native(8, 11), native(1, 0), native(1, 0)];
    assert_eq!(out, expected);

    let access = Access {
        width: width(8),
        endian: Endian::Little,
        align: 1,
    };
    for op in [
        Op::ReadReg(RegId(3), width(8)),
        Op::WriteReg(RegId(3), width(8)),
        Op::ReadMem(access),
        Op::WriteMem(access),
        Op::ReadInput(0, width(8)),
        Op::Trap(TrapReason::Arch(0)),
        Op::Barrier(BarrierReason::Arch(0)),
        Op::DeviceRead(0, width(8)),
        Op::DeviceWrite(0, width(8)),
    ] {
        assert!(eval_pure(&op, &[], &mut out).is_err());
    }
    assert!(eval_pure(&Op::Binary(Binary::Add), &[], &mut out).is_err());
    assert_eq!(out, expected);
}
