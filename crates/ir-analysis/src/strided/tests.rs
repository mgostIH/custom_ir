use super::*;
use ir_core::{ast::BlockId, provenance::Site};

fn axis<I>(index: I, stride_bytes: i64, arithmetic: IndexArithmetic) -> StridedAxis<I> {
    StridedAxis { index, stride_bytes, arithmetic, extent: None }
}

fn layout<I>(axes: Vec<StridedAxis<I>>, access_width_bytes: u16) -> StridedLayout<&'static str, I> {
    StridedLayout { base: "base", base_offset_bytes: 8, axes, access_width_bytes }
}

#[test]
fn packed_contiguity_requires_one_forward_axis_of_access_width() {
    for (stride, width, packed) in [(16, 4, false), (12, 2, false), (-8, 8, false), (0, 0, false), (8, 8, true)] {
        let geometry = layout(vec![axis("i", stride, IndexArithmetic::WrapMod(Width::B64))], width).canonicalize();
        assert_eq!(geometry.axes[0].stride_bytes, stride);
        assert_eq!(geometry.access_width_bytes, width);
        assert_eq!(geometry.is_packed_contiguous(), packed, "stride {stride}, width {width}");
    }
    let i = axis("i", 8, IndexArithmetic::AffineExact);
    let j = axis("j", 8, IndexArithmetic::AffineExact);
    assert!(!layout(vec![i, j], 8).is_packed_contiguous());
    assert!(!layout::<&str>(Vec::new(), 8).is_packed_contiguous());
}

#[test]
fn canonicalizes_two_dimensional_geometry_outer_to_inner() {
    let outer = axis("i", 16, IndexArithmetic::WrapMod(Width::B64));
    let inner = axis("j", 4, IndexArithmetic::ZeroExtended(Width::B32));
    let ordered = layout(vec![outer.clone(), inner.clone()], 2);
    assert_eq!(ordered.clone().canonicalize(), ordered);
    assert_eq!(layout(vec![inner, outer], 2).canonicalize(), ordered);
    assert_eq!(ordered.format_honest(), "base + 8 + i*16[wrap:bv64] + j*4[zext:bv32] (access 2B)");
}

#[test]
fn canonicalization_preserves_signed_extreme_zero_and_duplicate_axes() {
    let wide = axis("j", i64::MIN, IndexArithmetic::WrapMod(Width::B64));
    let negative = axis("i", -4, IndexArithmetic::WrapMod(Width::B32));
    let positive = axis("i", 4, IndexArithmetic::WrapMod(Width::B32));
    let exact = axis("i", 4, IndexArithmetic::AffineExact);
    let bounded = StridedAxis { extent: Some(AxisExtent::UpperExclusive(5)), ..exact.clone() };
    let zero = axis("j", 0, IndexArithmetic::AffineExact);
    let expected = vec![wide, negative, positive, exact.clone(), exact, bounded, zero];
    let reverse = expected.iter().rev().cloned().collect();
    assert_eq!(layout(reverse, 4).canonicalize().axes, expected);
}

#[test]
fn arithmetic_modes_are_distinct_in_layout_identity_and_display() {
    let cases = [
        (IndexArithmetic::WrapMod(Width::B32), "wrap:bv32(base + 8 + i*-4) (access 2B)"),
        (IndexArithmetic::WrapMod(Width::B64), "wrap:bv64(base + 8 + i*-4) (access 2B)"),
        (
            IndexArithmetic::SignExtended { word: Width::B32, pointer_width: Width::B64, outer_offset: -2 },
            "wrap:bv64(sext:bv32(wrap:bv32(base + 8 + i*-4)) - 2) (access 2B)",
        ),
        (IndexArithmetic::ZeroExtended(Width::B32), "base + 8 + i*-4[zext:bv32] (access 2B)"),
        (IndexArithmetic::AffineExact, "base + 8 + i*-4[exact] (access 2B)"),
    ];
    for (n, &(arithmetic, expected)) in cases.iter().enumerate() {
        let geometry = layout(vec![axis("i", -4, arithmetic)], 2);
        assert_eq!(geometry.format_honest(), expected);
        for &(other, _) in &cases[..n] {
            let other = layout(vec![axis("i", -4, other)], 2);
            assert_ne!(geometry, other);
            assert!(!geometry.cmp(&other).is_eq());
        }
    }
}

fn indexed_access() -> IndexedAccess {
    IndexedAccess {
        site: Site::Inst(BlockId(0), 0),
        base: Operand::Value(ValueId(0)),
        offset: 8,
        arithmetic: AddressArithmetic::Native,
        stride: 12,
        index: ValueId(1),
        index_kind: IndexKind::Value,
        count_bound: Some((3, 10)),
        symbolic_bound: None,
    }
}

#[test]
fn native_observation_keeps_index_bounds_not_a_length() {
    let mut access = indexed_access();
    let observation = MemoryObservation::from_indexed_access(&access, MemoryAccessKind::Read, 2, Width::B32);
    assert_eq!(observation, MemoryObservation {
        layout: StridedLayout {
            base: access.base.clone(),
            base_offset_bytes: 8,
            axes: vec![StridedAxis {
                index: ValueId(1),
                stride_bytes: 12,
                arithmetic: IndexArithmetic::WrapMod(Width::B32),
                extent: Some(AxisExtent::UnsignedRange { min: 3, max: 10 }),
            }],
            access_width_bytes: 2,
        },
        kind: MemoryAccessKind::Read,
        provenance: AccessProvenance::Observed,
    });
    assert!(!observation.layout.is_packed_contiguous());

    access.count_bound = Some((10, 3));
    assert_eq!(StridedLayout::from_indexed_access(&access, 2, Width::B32).axes[0].extent, None);
}

#[test]
fn recurrence_conversion_keeps_the_sign_extension_boundary() {
    // The first inner displacement crosses the word sign boundary if the
    // outer offset is folded into it. The second cannot even be added in i64.
    for (word, inner_offset) in [(Width::B32, i64::from(i32::MAX)), (Width::B64, i64::MAX)] {
        let access = IndexedAccess {
            offset: inner_offset,
            arithmetic: AddressArithmetic::SignExtended { word, outer_offset: 1 },
            index_kind: IndexKind::Iteration,
            count_bound: None,
            stride: -8,
            ..indexed_access()
        };
        let observation = MemoryObservation::from_indexed_access(&access, MemoryAccessKind::Write, 8, Width::B64);
        assert_eq!(observation.provenance, AccessProvenance::IndexedRecurrence);
        assert_eq!(observation.kind, MemoryAccessKind::Write);
        assert_eq!(observation.layout.base, access.base);
        assert_eq!(observation.layout.access_width_bytes, 8);
        assert!(!observation.layout.is_packed_contiguous());

        let [axis] = observation.layout.axes.as_slice() else { panic!("expected one recurrence axis") };
        let IndexArithmetic::SignExtended { word, pointer_width, outer_offset } = axis.arithmetic else {
            panic!("expected the sign-extension split")
        };
        assert_eq!(pointer_width, Width::B64);
        assert_eq!(AddressArithmetic::SignExtended { word, outer_offset }, access.arithmetic);
        assert_eq!(observation.layout.base_offset_bytes, access.offset);
        assert_eq!((axis.index, axis.stride_bytes, axis.extent), (access.index, access.stride, None));
    }
}

#[test]
fn memory_observation_json_round_trip() {
    let observation = MemoryObservation {
        layout: StridedLayout {
            base: String::from("table"),
            base_offset_bytes: i64::from(i32::MAX),
            axes: vec![
                axis(ValueId(1), -16, IndexArithmetic::SignExtended {
                    word: Width::B32,
                    pointer_width: Width::B64,
                    outer_offset: 8,
                }),
                StridedAxis {
                    extent: Some(AxisExtent::UpperExclusive(17)),
                    ..axis(ValueId(2), 4, IndexArithmetic::ZeroExtended(Width::B32))
                },
            ],
            access_width_bytes: 2,
        },
        kind: MemoryAccessKind::Write,
        provenance: AccessProvenance::Derived,
    };
    let json = serde_json::to_string(&observation).expect("serialize observation");
    let decoded: MemoryObservation<String, ValueId> = serde_json::from_str(&json).expect("deserialize observation");
    assert_eq!(decoded, observation);
}
