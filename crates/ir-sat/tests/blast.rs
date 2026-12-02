#![allow(clippy::unwrap_used)]

use ir_core::ast::{
    Access, BarrierReason, Binary, Bits, Endian, FpFormat, FpInst, FpKind, Op, RegId, TrapReason,
    Unary, Width,
};
use ir_eval::pure::eval_pure;
use ir_sat::{Aig, Lit, Word, blast};

const WIDTHS: [u16; 6] = [1, 8, 16, 32, 64, 128];
const PATTERN_A: u128 = 0x9652_3456_89ab_cdef_affe_dcba_7744_2319;
const PATTERN_B: u128 = 0x7234_e567_8613_4ac2_1234_5678_a318_4021;

fn width(n: u16) -> Width {
    Width::new(n).unwrap()
}

fn bits(w: Width, value: u128) -> Bits {
    Bits::from_le_bytes(w, &value.to_le_bytes())
}

fn assignment_bits(value: &Bits) -> impl Iterator<Item = bool> {
    let bytes = value.to_le_bytes();
    (0..usize::from(value.width().bits())).map(move |i| bytes[i / 8] >> (i % 8) & 1 != 0)
}

fn compare(
    op: &Op,
    aig: &Aig,
    outputs: &[Word],
    operands: &[&Bits],
    assignment: impl Iterator<Item = bool>,
) {
    let input: Vec<_> = assignment.collect();
    let model = aig.evaluate(&input).unwrap();
    let actual: Vec<_> = outputs.iter().map(|word| model.bits(word)).collect();
    let mut expected = Vec::new();
    eval_pure(op, operands, &mut expected).unwrap();
    assert_eq!(actual, expected, "{op:?} with operands {operands:?}");
}

fn check<const N: usize>(op: Op, widths: [Width; N], cases: &[[Bits; N]]) {
    let mut aig = Aig::default();
    let words = widths.map(|w| aig.fresh(w));
    let args = words.each_ref().map(Vec::as_slice);
    let outputs = blast(&mut aig, &op, &args).unwrap();
    if N != 0 {
        assert!(
            outputs.iter().flatten().any(|lit| lit.as_const().is_none()),
            "{op:?} unexpectedly has no symbolic results"
        );
    }
    for case in cases {
        compare(
            &op,
            &aig,
            &outputs,
            &case.each_ref(),
            case.iter().flat_map(assignment_bits),
        );
    }
}

fn unary_samples(n: u16) -> [u128; 8] {
    let sign = 1u128 << (n - 1);
    [
        0,
        1,
        sign,
        sign - 1,
        sign | (sign - 1),
        1 << (n / 2),
        PATTERN_A,
        PATTERN_B,
    ]
}

fn binary_cases(n: u16) -> Vec<[Bits; 2]> {
    let sign = 1u128 << (n - 1);
    let max = sign | (sign - 1);
    let w = width(n);
    let n = u128::from(n);
    [
        (0, 0),
        (0, 1),
        (1, 0),
        (1, 1),
        (max, 0),
        (sign, 0),
        (sign, max),
        (sign, 1),
        (sign, sign),
        (sign - 1, 1),
        (max, 1),
        (max - 1, max),
        (max.wrapping_sub(4), 2),
        (max.wrapping_sub(4), max - 1),
        (7, 3),
        (7, max - 1),
        (PATTERN_A, n - 1),
        (PATTERN_A, n),
        (PATTERN_A, n + 1),
        (PATTERN_A, sign | 3),
        (PATTERN_A, max),
        (PATTERN_A, PATTERN_B),
        (PATTERN_B, PATTERN_A),
    ]
    .into_iter()
    .map(|(a, b)| [bits(w, a), bits(w, b)])
    .collect()
}

#[test]
fn unary_and_binary_match_concrete_evaluation_at_standard_widths() {
    for n in WIDTHS {
        let w = width(n);
        let unary = unary_samples(n).map(|a| [bits(w, a)]);
        for &op in Unary::ALL {
            check(Op::Unary(op), [w], &unary);
        }
        let binary = binary_cases(n);
        for &op in Binary::ALL {
            check(Op::Binary(op), [w, w], &binary);
        }
    }
}

#[test]
fn small_non_power_of_two_is_exhaustive() {
    let w = Width::B3;
    let unary: Vec<_> = (0..8).map(|a| [bits(w, a)]).collect();
    for &op in Unary::ALL {
        check(Op::Unary(op), [w], &unary);
    }
    let binary: Vec<_> = (0..8)
        .flat_map(|a| (0..8).map(move |b| [bits(w, a), bits(w, b)]))
        .collect();
    for &op in Binary::ALL {
        check(Op::Binary(op), [w, w], &binary);
    }
}

#[test]
fn shifts_and_rotates_use_full_amount_at_non_power_of_two_widths() {
    for n in [5, 13, 75, 127] {
        let w = width(n);
        let n = u128::from(n);
        let cases: Vec<_> = [
            0,
            1,
            n - 1,
            n,
            n + 1,
            2 * n - 1,
            2 * n,
            2 * n + 1,
            1 << (n - 1),
            u128::MAX,
        ]
        .into_iter()
        .flat_map(|amount| [PATTERN_A, PATTERN_B].map(|a| [bits(w, a), bits(w, amount)]))
        .collect();
        use Binary::{AShr, LShr, Rol, Ror, Shl};
        for op in [Shl, LShr, AShr, Rol, Ror] {
            check(Op::Binary(op), [w, w], &cases);
        }
    }
}

#[test]
fn adc_and_sbb_preserve_result_carry_or_borrow_and_signed_overflow() {
    for n in WIDTHS {
        let w = width(n);
        let cases: Vec<_> = binary_cases(n)
            .into_iter()
            .flat_map(|[a, b]| {
                [
                    [a.clone(), b.clone(), bits(Width::B1, 0)],
                    [a, b, bits(Width::B1, 1)],
                ]
            })
            .collect();
        check(Op::Adc, [w, w, Width::B1], &cases);
        check(Op::Sbb, [w, w, Width::B1], &cases);
    }
}

#[test]
fn shape_operations_preserve_little_endian_order() {
    for n in WIDTHS {
        let w = width(n);
        let narrow = width(n.div_ceil(2));
        let wider = width(n + 5);
        let lo = n / 3;
        let samples = unary_samples(n);
        let unary = samples.map(|a| [bits(w, a)]);
        check(Op::Const(bits(w, PATTERN_A)), [], &[[]]);
        check(Op::ZExt(wider), [w], &unary);
        check(Op::SExt(wider), [w], &unary);
        check(Op::Trunc(narrow), [w], &unary);
        check(
            Op::Extract {
                lo,
                width: width(n - lo),
            },
            [w],
            &unary,
        );
        let concat = samples.map(|a| [bits(w, a), bits(narrow, !a)]);
        check(Op::Concat, [w, narrow], &concat);
        let select: Vec<_> = samples
            .into_iter()
            .flat_map(|a| [0, 1].map(|cond| [bits(Width::B1, cond), bits(w, a), bits(w, !a)]))
            .collect();
        check(Op::Select, [Width::B1, w, w], &select);
    }
}

#[test]
fn lane_map_isolates_each_lane_including_across_limb_boundaries() {
    for (n, lane) in [
        (1, 1),
        (8, 2),
        (16, 4),
        (32, 8),
        (64, 8),
        (128, 16),
        (75, 5),
    ] {
        let w = width(n);
        let lane = width(lane);
        let cases = binary_cases(n);
        for &op in Binary::ALL.iter().filter(|op| !op.is_comparison()) {
            check(Op::LaneMap { lane, op }, [w, w], &cases);
        }
    }
}

#[test]
fn byte_select_handles_mixed_and_out_of_range_indices() {
    for n in [8, 16, 24, 32, 64, 128] {
        let w = width(n);
        let byte_count = (n / 8) as u8;
        let source: Vec<_> = (0..byte_count)
            .map(|i| i.wrapping_mul(37).wrapping_add(1))
            .collect();
        let patterns = [
            (0..byte_count).rev().collect::<Vec<_>>(),
            (0..byte_count)
                .map(|i| (i * 2) % (byte_count + 1))
                .collect(),
            [byte_count - 1, byte_count, 255, 0, 1]
                .into_iter()
                .cycle()
                .take(byte_count.into())
                .collect(),
            vec![0; byte_count.into()],
            vec![255; byte_count.into()],
        ];
        let cases = patterns.map(|indices| {
            [
                Bits::from_le_bytes(w, &source),
                Bits::from_le_bytes(w, &indices),
            ]
        });
        check(Op::ByteSelect, [w, w], &cases);
    }
}

#[test]
fn byte_select_cannot_address_bytes_past_255() {
    let w = width(257 * 8);
    let mut aig = Aig::default();
    let source = aig.fresh(w);
    let mut indices = vec![Lit::FALSE; usize::from(w.bits())];
    indices[..8].copy_from_slice(&aig.fresh(Width::B8));
    indices[8..16].fill(Lit::TRUE);
    let op = Op::ByteSelect;
    let outputs = blast(&mut aig, &op, &[&source, &indices]).unwrap();
    let mut bytes = [0; 257];
    bytes[0] = 0x13;
    bytes[255] = 0xab;
    bytes[256] = 0xef;
    let source = Bits::from_le_bytes(w, &bytes);
    for index in [0, 1, 254, 255] {
        let first = Bits::from_u64(Width::B8, index);
        let indices = Bits::from_le_bytes(w, &[index as u8, 255]);
        compare(
            &op,
            &aig,
            &outputs,
            &[&source, &indices],
            assignment_bits(&source).chain(assignment_bits(&first)),
        );
    }
}

#[test]
fn known_zero_divisor_preserves_symbolic_total_semantics() {
    let w = Width::B8;
    let mut aig = Aig::default();
    let a = aig.fresh(w);
    let zero = bits(w, 0);
    let b = Aig::constant(&zero);
    for op in [Binary::UDiv, Binary::URem, Binary::SDiv, Binary::SRem] {
        let op = Op::Binary(op);
        let outputs = blast(&mut aig, &op, &[&a, &b]).unwrap();
        for value in [0, 1, 0x7f, 0x80, 0xff] {
            let a = bits(w, value);
            compare(&op, &aig, &outputs, &[&a, &zero], assignment_bits(&a));
        }
    }
}

#[test]
fn rejects_invalid_signatures_and_unsupported_operations() {
    let mut aig = Aig::default();
    let word = aig.fresh(Width::B8);
    let bit = [aig.input()];
    assert!(blast(&mut aig, &Op::Unary(Unary::Not), &[]).is_err());
    assert!(blast(&mut aig, &Op::Unary(Unary::Not), &[&[]]).is_err());
    let too_wide = vec![Lit::FALSE; usize::from(u16::MAX) + 1];
    assert!(blast(&mut aig, &Op::Unary(Unary::Not), &[&too_wide]).is_err());
    assert!(blast(&mut aig, &Op::Binary(Binary::Add), &[&word, &bit]).is_err());
    assert!(blast(&mut aig, &Op::Adc, &[&word, &word, &word]).is_err());
    assert!(blast(&mut aig, &Op::Select, &[&word, &word, &word]).is_err());
    assert!(
        blast(
            &mut aig,
            &Op::Extract {
                lo: 1,
                width: Width::B8,
            },
            &[&word],
        )
        .is_err()
    );
    assert!(blast(&mut aig, &Op::ZExt(Width::B1), &[&word]).is_err());
    assert!(blast(&mut aig, &Op::Trunc(Width::B16), &[&word]).is_err());
    assert!(blast(&mut aig, &Op::ByteSelect, &[&bit, &bit]).is_err());
    for (lane, op) in [(Width::B3, Binary::Add), (Width::B1, Binary::Eq)] {
        assert!(blast(&mut aig, &Op::LaneMap { lane, op }, &[&word, &word]).is_err());
    }

    let fp = Op::Fp(FpInst {
        kind: FpKind::Fma,
        format: FpFormat::F32,
        policy: Default::default(),
    });
    let float = aig.fresh(Width::B32);
    let mode = aig.fresh(Width::B3);
    assert!(
        blast(&mut aig, &fp, &[&float, &float, &float, &mode])
            .unwrap_err()
            .contains("floating-point")
    );

    let access = Access {
        width: Width::B8,
        endian: Endian::Little,
        align: 1,
    };
    for op in [
        Op::ReadReg(RegId(0), Width::B8),
        Op::WriteReg(RegId(0), Width::B8),
        Op::ReadMem(access),
        Op::WriteMem(access),
        Op::ReadInput(0, Width::B8),
        Op::Trap(TrapReason::Unimplemented),
        Op::Barrier(BarrierReason::Fence),
        Op::DeviceRead(0, Width::B8),
        Op::DeviceWrite(0, Width::B8),
    ] {
        assert!(
            blast(&mut aig, &op, &[])
                .unwrap_err()
                .contains("architectural")
        );
    }
}
