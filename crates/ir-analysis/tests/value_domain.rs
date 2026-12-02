use ir_analysis::value::{AbsVal, transfer};
use ir_core::ast::{Binary, Binding, Bits, Op, Unary, ValueId, Width};
use ir_eval::pure::eval_pure;

fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits())
}

fn signed(width: Width, value: u64) -> i64 {
    let shift = 64 - width.bits();
    ((value << shift) as i64) >> shift
}

fn assert_contains(abs: AbsVal, bits: &Bits) {
    let width = bits.width();
    assert_eq!(abs.width(), width);
    if width.bits() > 64 {
        assert!(abs == AbsVal::top(width), "wide {width} is not Top");
        return;
    }

    let value = bits.low_u64();
    let (lo, hi) = abs.unsigned().expect("inline unsigned interval");
    assert!(
        (lo..=hi).contains(&value),
        "{bits} outside unsigned {lo}..={hi}"
    );
    let (lo, hi) = abs.signed().expect("inline signed interval");
    assert!(
        (lo..=hi).contains(&signed(width, value)),
        "{bits} outside signed {lo}..={hi}"
    );
    let (zero, one) = abs.known_bits().expect("inline known bits");
    assert_eq!(zero & one, 0, "conflicting known bits");
    assert_eq!((zero | one) & !mask(width), 0, "out-of-width known bits");
    assert_eq!(value & zero, 0, "{bits} violates known zeroes {zero:#x}");
    assert_eq!(value & one, one, "{bits} violates known ones {one:#x}");
}

struct Samples {
    abs: AbsVal,
    concrete: Vec<Bits>,
}

impl Samples {
    fn new(abs: AbsVal, concrete: Vec<Bits>) -> Self {
        assert!(!concrete.is_empty());
        for bits in &concrete {
            assert_contains(abs, bits);
        }
        Self { abs, concrete }
    }

    fn unsigned(width: Width, lo: u64, hi: u64) -> Self {
        let abs = AbsVal::top(width)
            .restrict_unsigned(lo, hi)
            .expect("nonempty unsigned restriction");
        Self::new(abs, (lo..=hi).map(|v| Bits::from_u64(width, v)).collect())
    }

    fn signed(width: Width, lo: i64, hi: i64) -> Self {
        let abs = AbsVal::top(width)
            .restrict_signed(lo, hi)
            .expect("nonempty signed restriction");
        Self::new(
            abs,
            (lo..=hi).map(|v| Bits::from_u64(width, v as u64)).collect(),
        )
    }

    fn constant(width: Width, value: u64) -> Self {
        Self::new(
            AbsVal::constant(width, value),
            vec![Bits::from_u64(width, value)],
        )
    }
}

fn differential<const N: usize>(op: Op, inputs: [&Samples; N], widths: &[Width]) -> Vec<AbsVal> {
    let bindings: Vec<_> = widths
        .iter()
        .enumerate()
        .map(|(i, &width)| Binding {
            id: ValueId(i as u32),
            width,
        })
        .collect();
    let abstract_out = transfer(&op, &inputs.map(|input| input.abs), &bindings);
    assert_eq!(abstract_out.len(), bindings.len(), "{op:?}");
    for (abs, binding) in abstract_out.iter().zip(&bindings) {
        assert_eq!(abs.width(), binding.width, "{op:?}");
    }

    // Cartesian product, including one empty tuple for a literal.
    let mut index = [0; N];
    let mut concrete_out = Vec::with_capacity(widths.len());
    loop {
        let operands: [&Bits; N] = std::array::from_fn(|i| &inputs[i].concrete[index[i]]);
        eval_pure(&op, &operands, &mut concrete_out).expect("pure operation at verified widths");
        assert_eq!(concrete_out.len(), bindings.len(), "{op:?}");
        for (binding, (&abs, bits)) in abstract_out.iter().zip(&concrete_out).enumerate() {
            // Preserve the concrete operands/op on failure without formatting them on success.
            let value = bits.low_u64();
            if bits.width().bits() <= 64 {
                assert!(
                    abs.contains(value),
                    "{op:?} with {operands:?}, result {binding}: {bits}"
                );
            }
            assert_contains(abs, bits);
        }
        concrete_out.clear();
        let Some(next) = (0..N).rfind(|&i| index[i] + 1 < inputs[i].concrete.len()) else {
            break;
        };
        index[next] += 1;
        index[next + 1..].fill(0);
    }
    abstract_out
}

fn binary(op: Binary, a: &Samples, b: &Samples) -> AbsVal {
    let width = if op.is_comparison() {
        Width::B1
    } else {
        a.abs.width()
    };
    differential(Op::Binary(op), [a, b], &[width])[0]
}

fn exact(abs: AbsVal, value: u64) {
    let width = abs.width();
    let mask = mask(width);
    assert_eq!(value & !mask, 0);
    assert_eq!(abs.unsigned(), Some((value, value)));
    assert_eq!(
        abs.signed(),
        Some((signed(width, value), signed(width, value)))
    );
    assert_eq!(abs.known_bits(), Some((mask ^ value, value)));
}

#[test]
fn interval_arithmetic_comparisons_and_shifts_match_concrete_evaluation() {
    use Binary::*;
    for width in [
        Width::B1,
        Width::B3,
        Width::B5,
        Width::B8,
        Width::B16,
        Width::B32,
        Width::B64,
    ] {
        let top = mask(width);
        let sign_bit = 1u64 << (width.bits() - 1);
        let near_sign =
            Samples::unsigned(width, sign_bit.saturating_sub(2), (sign_bit + 2).min(top));
        let near_zero = Samples::unsigned(width, 0, 3.min(top));
        let near_max = Samples::unsigned(width, top.saturating_sub(3), top);
        let signed_crossing = Samples::signed(
            width,
            (-2).max(signed(width, sign_bit)),
            2.min((sign_bit - 1) as i64),
        );
        let middle = Samples::unsigned(width, top / 3, (top / 3 + 3).min(top));
        let cases = [&near_sign, &near_zero, &near_max, &signed_crossing, &middle];
        for value in [0, sign_bit, top] {
            exact(
                differential(Op::Const(Bits::from_u64(width, value)), [], &[width])[0],
                value,
            );
        }
        for a in cases {
            for op in [Unary::Not, Unary::Neg] {
                differential(Op::Unary(op), [a], &[width]);
            }
            for b in cases {
                for op in [Add, Sub, Mul, And, Or, Xor, Eq, Ne, ULt, ULe, SLt, SLe] {
                    binary(op, a, b);
                }
            }
            let size = u64::from(width.bits());
            let boundary = Samples::unsigned(width, size - 1, (size + 1).min(top));
            for op in [Shl, LShr, AShr] {
                for b in [&near_zero, &boundary, &near_max] {
                    binary(op, a, b);
                }
            }
        }
    }
}

fn masked_byte() -> Samples {
    let width = Width::B8;
    let bytes = Samples::unsigned(width, 0, 255);
    let mask = Samples::constant(width, 0x34);
    let fixed = Samples::constant(width, 0x81);
    let and = Samples::new(
        binary(Binary::And, &bytes, &mask),
        [0, 4, 16, 20, 32, 36, 48, 52]
            .map(|v| Bits::from_u64(width, v))
            .into(),
    );
    Samples::new(
        binary(Binary::Or, &and, &fixed),
        and.concrete
            .iter()
            .map(|v| Bits::from_u64(width, v.low_u64() | 0x81))
            .collect(),
    )
}

#[test]
fn nonconstant_masks_survive_logic_shifts_and_bit_slicing() {
    let byte = Width::B8;
    let input = masked_byte();
    assert_eq!(input.abs.unsigned(), Some((0x81, 0xb5)));
    assert_eq!(input.abs.signed(), Some((-127, -75)));
    assert_eq!(input.abs.known_bits(), Some((0x4a, 0x81)));
    let toggled = binary(Binary::Xor, &input, &Samples::constant(byte, 0x80));
    assert_eq!(toggled.known_bits(), Some((0xca, 0x01)));
    let inverted = differential(Op::Unary(Unary::Not), [&input], &[byte])[0];
    assert_eq!(inverted.known_bits(), Some((0x81, 0x4a)));
    let inverted = Samples::new(
        inverted,
        input
            .concrete
            .iter()
            .map(|v| Bits::from_u64(byte, !v.low_u64()))
            .collect(),
    );
    for (op, known) in [
        (Binary::And, (0xcb, 0)),
        (Binary::Or, (0, 0xcb)),
        (Binary::Xor, (0, 0xcb)),
    ] {
        assert_eq!(
            binary(op, &input, &inverted).known_bits(),
            Some(known),
            "{op:?}"
        );
    }

    let restricted = input
        .abs
        .restrict_unsigned(0x82, 0xa4)
        .expect("compatible bits remain");
    assert_eq!(restricted.unsigned(), Some((0x85, 0xa1)));
    assert_eq!(restricted.signed(), Some((-123, -95)));
    assert!(input.abs.restrict_signed(-126, -124).is_none());

    let two = Samples::constant(byte, 2);
    for (op, known) in [
        (Binary::Shl, (0x2b, 0x04)),
        (Binary::LShr, (0xd2, 0x20)),
        (Binary::AShr, (0x12, 0xe0)),
    ] {
        assert_eq!(binary(op, &input, &two).known_bits(), Some(known), "{op:?}");
    }
    let oversize = Samples::constant(byte, 9);
    exact(binary(Binary::Shl, &input, &oversize), 0);
    exact(binary(Binary::LShr, &input, &oversize), 0);
    exact(binary(Binary::AShr, &input, &oversize), 255);

    let truncated = differential(Op::Trunc(Width::B5), [&input], &[Width::B5])[0];
    assert_eq!(truncated.known_bits(), Some((0x0a, 0x01)));
    let extract = Op::Extract {
        lo: 4,
        width: Width::B3,
    };
    assert_eq!(
        differential(extract, [&input], &[Width::B3])[0].known_bits(),
        Some((4, 0))
    );
}

#[test]
fn extension_concatenation_and_select_preserve_information() {
    let negative = Samples::signed(Width::B8, -8, -5);
    let crossing = Samples::signed(Width::B8, -2, 2);
    let high = Samples::unsigned(Width::B3, 4, 5);
    let low = Samples::unsigned(Width::B5, 1, 3);
    let packed = differential(Op::Concat, [&high, &low], &[Width::B8])[0];
    assert_eq!(packed.known_bits(), Some((0x5c, 0x80)));

    for width in [Width::B16, Width::B64] {
        let zext = differential(Op::ZExt(width), [&negative], &[width])[0];
        assert_eq!(zext.unsigned(), Some((248, 251)));
        let sext = differential(Op::SExt(width), [&negative], &[width])[0];
        assert_eq!(sext.signed(), Some((-8, -5)));
        let sext = differential(Op::SExt(width), [&crossing], &[width])[0];
        assert_eq!(sext.signed(), Some((-2, 2)));
        differential(Op::ZExt(width), [&crossing], &[width]);
    }

    for v in [0, 1] {
        let cond = Samples::constant(Width::B1, v);
        let selected = differential(Op::Select, [&cond, &negative, &crossing], &[Width::B8])[0];
        assert_eq!(
            selected.signed(),
            Some(if v == 0 { (-2, 2) } else { (-8, -5) })
        );
    }
    let cond = Samples::unsigned(Width::B1, 0, 1);
    let joined = differential(Op::Select, [&cond, &negative, &crossing], &[Width::B8])[0];
    assert_eq!(joined.signed(), Some((-8, 2)));
}

#[test]
fn arithmetic_and_comparisons_keep_precise_ranges_that_do_not_split() {
    let byte = Width::B8;
    let a = Samples::unsigned(byte, 4, 7);
    let b = Samples::unsigned(byte, 1, 2);
    for (op, bounds) in [
        (Binary::Add, (5, 9)),
        (Binary::Sub, (2, 6)),
        (Binary::Mul, (4, 14)),
    ] {
        assert_eq!(binary(op, &a, &b).unsigned(), Some(bounds), "{op:?}");
    }

    let below_zero = Samples::signed(byte, -2, -1);
    let near_max_signed = Samples::signed(byte, 126, 127);
    let negated = differential(Op::Unary(Unary::Neg), [&below_zero], &[byte])[0];
    assert_eq!(negated.unsigned(), Some((1, 2)));
    // Crossing unsigned zero does not split the signed interval, and vice versa.
    assert_eq!(binary(Binary::Add, &below_zero, &b).signed(), Some((-1, 1)));
    assert_eq!(
        binary(Binary::Add, &near_max_signed, &b).unsigned(),
        Some((127, 129))
    );
    for (op, result) in [
        (Binary::Eq, 0),
        (Binary::Ne, 1),
        (Binary::ULt, 0),
        (Binary::ULe, 0),
        (Binary::SLt, 1),
        (Binary::SLe, 1),
    ] {
        exact(binary(op, &below_zero, &b), result);
    }
}

#[test]
fn adc_and_sbb_match_all_three_concrete_results() {
    for width in [Width::B1, Width::B5, Width::B8, Width::B64] {
        let max = mask(width);
        let sign_bit = 1u64 << (width.bits() - 1);
        let low = Samples::unsigned(width, 0, 2.min(max));
        let sign = Samples::unsigned(width, sign_bit - 1, (sign_bit + 2).min(max));
        let high = Samples::unsigned(width, max.saturating_sub(2), max);
        let one = Samples::constant(Width::B1, 1);
        let carry = Samples::unsigned(Width::B1, 0, 1);
        let widths = [width, Width::B1, Width::B1];
        for op in [Op::Adc, Op::Sbb] {
            for a in [&low, &sign, &high] {
                for b in [&low, &sign, &high] {
                    differential(op.clone(), [a, b, &carry], &widths);
                }
            }
            let (a, b, result, unsigned, overflow) = if op == Op::Adc {
                (sign_bit - 1, 0, sign_bit, 0, 1)
            } else {
                (sign_bit, 0, sign_bit - 1, 0, 1)
            };
            let a = Samples::constant(width, a);
            let b = Samples::constant(width, b);
            for (abs, expected) in differential(op, [&a, &b, &one], &widths)
                .into_iter()
                .zip([result, unsigned, overflow])
            {
                exact(abs, expected);
            }
        }
    }

    let byte = Width::B8;
    let carry = Samples::unsigned(Width::B1, 0, 1);
    for (op, a, b, expected, unsigned, overflow) in [
        (Op::Adc, (254, 255), (3, 4), (1, 4), 1, 0),
        (Op::Adc, (125, 127), (4, 5), (129, 133), 0, 1),
        (Op::Sbb, (0, 1), (4, 5), (250, 253), 1, 0),
        (Op::Sbb, (128, 130), (4, 5), (122, 126), 0, 1),
    ] {
        let a = Samples::unsigned(byte, a.0, a.1);
        let b = Samples::unsigned(byte, b.0, b.1);
        let out = differential(op, [&a, &b, &carry], &[byte, Width::B1, Width::B1]);
        assert_eq!(out[0].unsigned(), Some(expected));
        exact(out[1], unsigned);
        exact(out[2], overflow);
    }
}

#[test]
fn values_wider_than_a_machine_word_are_top_without_projecting_low_bits() {
    let wide = Width::new(65).expect("positive width");
    let high = Bits::one_hot(wide, 64).expect("bit 64 fits");
    let all = Bits::low_ones(wide, wide.bits());
    let top = AbsVal::top(wide);
    assert!(AbsVal::constant(wide, 42) == top);
    assert_eq!(top.unsigned(), None);
    assert_eq!(top.signed(), None);
    assert_eq!(top.known_bits(), None);
    differential(Op::Const(high.clone()), [], &[wide]);

    let wide_input = Samples::new(top, vec![high, all, Bits::from_u64(wide, 0)]);
    let low_word = Samples::unsigned(Width::B64, u64::MAX - 2, u64::MAX);
    let flag = Samples::unsigned(Width::B1, 0, 1);
    for op in [Op::ZExt(wide), Op::SExt(wide)] {
        differential(op, [&low_word], &[wide]);
    }
    differential(Op::Concat, [&flag, &low_word], &[wide]);
    differential(Op::Trunc(Width::B64), [&wide_input], &[Width::B64]);
    differential(
        Op::Extract {
            lo: 64,
            width: Width::B1,
        },
        [&wide_input],
        &[Width::B1],
    );
    for op in [
        Binary::Add,
        Binary::And,
        Binary::AShr,
        Binary::Eq,
        Binary::SLt,
    ] {
        binary(op, &wide_input, &wide_input);
    }
    for op in [Op::Adc, Op::Sbb] {
        differential(
            op,
            [&wide_input, &wide_input, &flag],
            &[wide, Width::B1, Width::B1],
        );
    }
}
