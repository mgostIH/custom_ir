use ir_core::ast::{Binary, Binding, Bits, Op, Unary, ValueId, Width};
use ir_core::verify::result_widths;
use ir_eval::pure::eval_pure;

use super::{AbsVal, transfer};

fn u_range(width: Width, lo: u64, hi: u64) -> AbsVal {
    AbsVal::top(width)
        .restrict_unsigned(lo, hi)
        .expect("nonempty unsigned range")
}

fn s_range(width: Width, lo: i64, hi: i64) -> AbsVal {
    AbsVal::top(width)
        .restrict_signed(lo, hi)
        .expect("nonempty signed range")
}

fn evaluate(op: &Op, args: &[AbsVal]) -> Vec<AbsVal> {
    let widths: Vec<_> = args.iter().map(|arg| arg.width()).collect();
    let results: Vec<_> = result_widths(op, &widths)
        .expect("valid operation")
        .into_iter()
        .enumerate()
        .map(|(i, width)| Binding {
            id: ValueId(i as u32),
            width,
        })
        .collect();
    transfer(op, args, &results)
}

fn binary(op: Binary, a: AbsVal, b: AbsVal) -> AbsVal {
    evaluate(&Op::Binary(op), &[a, b])[0]
}

#[test]
fn reduction_matches_concrete_projection() {
    let width = Width::B3;
    for ulo in 0..=7 {
        for uhi in ulo..=7 {
            for slo in -4..=3 {
                for shi in slo..=3 {
                    for zero in 0..=7 {
                        for one in 0..=7 {
                            let val = AbsVal {
                                width,
                                u: (ulo, uhi),
                                s: (slo, shi),
                                zero,
                                one,
                            };
                            let expected = (ulo..=uhi)
                                .filter(|&i| val.contains(i))
                                .map(|i| AbsVal::constant(width, i))
                                .reduce(AbsVal::join);
                            assert_eq!(val.reduce(), expected, "{val:?}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn restrictions_and_widening_combine_the_components() {
    let width = Width::B8;
    let top = AbsVal::top(width);
    let c = |u| AbsVal::constant(width, u);
    let multiple_of_four = binary(Binary::And, top, c(0x7c));
    let small = multiple_of_four
        .restrict_unsigned(3, 14)
        .expect("contains 4, 8, 12");
    assert_eq!(small.unsigned(), Some((4, 12)));
    assert_eq!(small.signed(), Some((4, 12)));
    assert_eq!(small.known_bits(), Some((0xf3, 0)));
    assert!(small.restrict_signed(5, 7).is_none());

    let even = binary(Binary::And, top, c(0xfe));
    let odd = binary(Binary::Or, top, c(1));
    assert!(even.intersect(odd).is_none());
    assert_eq!(
        binary(Binary::Eq, even, odd),
        AbsVal::constant(Width::B1, 0)
    );
    let old = even
        .restrict_unsigned(4, 8)
        .expect("nonempty induction steps");
    let next = even
        .restrict_unsigned(4, 16)
        .expect("nonempty induction steps");
    let widened = old.widen(next);
    assert_eq!(widened.unsigned().map(|(lo, _)| lo), Some(4));
    assert!(widened.known_bits().is_some_and(|(zero, _)| zero & 1 != 0));
    assert_eq!(widened.intersect(next), Some(next));
}

#[test]
fn arithmetic_preserves_wrapped_bounds_low_bits_and_flags() {
    let width = Width::B8;
    let top = AbsVal::top(width);
    let c = |u| AbsVal::constant(width, u);
    let u = |lo, hi| u_range(width, lo, hi);
    let f = |b| AbsVal::constant(Width::B1, b);
    let flag = AbsVal::top(Width::B1);
    assert_eq!(binary(Binary::Add, u(250, 253), c(8)), u(2, 5));
    assert_eq!(
        binary(Binary::Add, u(250, 253), c(4)),
        s_range(width, -2, 1)
    );
    let aligned = binary(Binary::And, top, c(0x78));
    let offset = binary(Binary::Add, aligned, c(3));
    assert_eq!(offset.unsigned(), Some((3, 123)));
    assert_eq!(offset.known_bits(), Some((0x84, 3)));
    let scaled = binary(Binary::Mul, u(0, 63), c(4));
    assert_eq!(scaled.unsigned(), Some((0, 252)));
    assert_eq!(scaled.known_bits(), Some((3, 0)));

    assert_eq!(
        evaluate(&Op::Adc, &[u(250, 254), u(10, 20), flag]),
        [u(4, 19), f(1), f(0)]
    );
    assert_eq!(
        evaluate(&Op::Adc, &[u(120, 127), u(8, 10), flag]),
        [u(128, 138), f(0), f(1)]
    );
    assert_eq!(
        evaluate(&Op::Sbb, &[u(0, 2), u(3, 5), flag]),
        [u(250, 255), f(1), f(0)]
    );
}

#[test]
fn casts_keep_ranges_and_masks() {
    let a = s_range(Width::B8, -4, -2);
    let sign_extended = evaluate(&Op::SExt(Width::B64), &[a])[0];
    assert_eq!(sign_extended.signed(), Some((-4, -2)));
    assert_eq!(sign_extended.unsigned(), Some((u64::MAX - 3, u64::MAX - 1)));
    let zero_extended = evaluate(&Op::ZExt(Width::B64), &[a])[0];
    assert_eq!(zero_extended.unsigned(), Some((252, 254)));
    assert_eq!(zero_extended.known_bits(), Some((!0xff, 0xfc)));
    let a = u_range(Width::B16, 0xfe, 0x102);
    assert_eq!(
        evaluate(&Op::Trunc(Width::B8), &[a]),
        [s_range(Width::B8, -2, 2)]
    );
}

fn check_concrete(op: &Op, args: &[AbsVal]) {
    let result = evaluate(op, args);
    let cases: Vec<Vec<_>> = args
        .iter()
        .map(|arg| {
            let (lo, hi) = arg.unsigned().expect("test value has unsigned bounds");
            (lo..=hi)
                .filter(|&u| arg.contains(u))
                .map(|u| Bits::from_u64(arg.width(), u))
                .collect()
        })
        .collect();
    let exact = cases.iter().all(|arg| arg.len() == 1);
    let mut concrete_result = Vec::new();
    let mut check = |concrete: &[&Bits]| {
        concrete_result.clear();
        eval_pure(op, concrete, &mut concrete_result).expect("concrete transfer succeeds");
        assert_eq!(result.len(), concrete_result.len());
        for (&value, expected) in result.iter().zip(&concrete_result) {
            assert_eq!(value.width(), expected.width());
            assert!(
                value.contains(expected.low_u64()),
                "{op:?} {concrete:?}: {value:?} misses {expected}"
            );
            if exact {
                assert_eq!(value, AbsVal::constant(value.width(), expected.low_u64()));
            }
        }
    };
    match cases.as_slice() {
        [] => check(&[]),
        [a] => a.iter().for_each(|a| check(&[a])),
        [a, b] => {
            for a in a {
                for b in b {
                    check(&[a, b]);
                }
            }
        }
        [a, b, c] => {
            for a in a {
                for b in b {
                    for c in c {
                        check(&[a, b, c]);
                    }
                }
            }
        }
        _ => unreachable!("all supported integer operators take at most three arguments"),
    }
}

#[test]
fn small_integer_transfers_agree_with_the_evaluator() {
    let w = Width::B3;
    let mut cases: Vec<_> = (0..=7)
        .flat_map(|lo| (lo..=7).map(move |hi| u_range(w, lo, hi)))
        .collect();
    cases.extend([s_range(w, -2, 1), s_range(w, -3, 2)]);
    for zero in 0..=7 {
        for one in 0..=7 {
            if zero & one == 0 {
                cases.extend(
                    AbsVal {
                        zero,
                        one,
                        ..AbsVal::top(w)
                    }
                    .reduce(),
                );
            }
        }
    }
    for &a in &cases {
        for &op in Unary::ALL {
            check_concrete(&Op::Unary(op), &[a]);
        }
        check_concrete(
            &Op::Extract {
                lo: 1,
                width: Width::B1,
            },
            &[a],
        );
        check_concrete(&Op::Trunc(Width::B1), &[a]);
        check_concrete(&Op::ZExt(Width::B5), &[a]);
        check_concrete(&Op::SExt(Width::B5), &[a]);
        for &b in &cases {
            for &op in Binary::ALL {
                check_concrete(&Op::Binary(op), &[a, b]);
            }
            check_concrete(&Op::Concat, &[a, b]);
            for op in [Op::Adc, Op::Sbb, Op::Select] {
                let flag = AbsVal::top(Width::B1);
                let args = if op == Op::Select {
                    [flag, a, b]
                } else {
                    [a, b, flag]
                };
                check_concrete(&op, &args);
            }
        }
    }
}

#[test]
fn full_width_and_vectorized_integer_operations_agree_with_the_evaluator() {
    let c = |u| AbsVal::constant(Width::B64, u);
    for &op in Binary::ALL {
        for a in [0, 1u64 << 63, u64::MAX - 1, u64::MAX] {
            for b in [0, 1, 63, 64, 65, u64::MAX] {
                check_concrete(&Op::Binary(op), &[c(a), c(b)]);
            }
        }
    }
    for op in [Op::Adc, Op::Sbb] {
        for a in [0, i64::MAX as u64, i64::MIN as u64, u64::MAX] {
            for b in [0, 1, u64::MAX] {
                for bit in [0, 1] {
                    check_concrete(&op, &[c(a), c(b), AbsVal::constant(Width::B1, bit)]);
                }
            }
        }
    }
    let source = c(0x1234_5678_aabb_ccdd);
    let indices = c(0x0102_0304_0506_0708);
    check_concrete(&Op::ByteSelect, &[source, indices]);
    check_concrete(
        &Op::LaneMap {
            lane: Width::B8,
            op: Binary::Add,
        },
        &[source, indices],
    );
    check_concrete(
        &Op::LaneMap {
            lane: Width::B16,
            op: Binary::Rol,
        },
        &[source, indices],
    );
}

#[test]
fn wide_values_are_opaque_even_with_narrow_results() {
    let wide = Width::new(65).expect("valid width");
    let top = AbsVal::top(wide);
    let value = AbsVal::constant(wide, 42);
    assert_eq!(value, top);
    assert_eq!(
        (value.unsigned(), value.signed(), value.known_bits()),
        (None, None, None)
    );
    assert_eq!(evaluate(&Op::Const(Bits::from_u64(wide, 42)), &[]), [top]);
    assert_eq!(
        evaluate(&Op::Trunc(Width::B64), &[value]),
        [AbsVal::top(Width::B64)]
    );
    assert_eq!(
        evaluate(&Op::Adc, &[value, top, AbsVal::constant(Width::B1, 0)]),
        [top, AbsVal::top(Width::B1), AbsVal::top(Width::B1)],
    );
}
