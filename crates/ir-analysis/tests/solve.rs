use std::collections::BTreeSet;

use ir_analysis::model::{Affine, AffineKind, TagSet};
use ir_analysis::{AccessKind, Field, Graph, Node, Tag, solve::solve};
use ir_core::ast::Width;

fn load(offset: i64, width: Width) -> Field {
    Field {
        offset,
        width,
        access: AccessKind::Load,
        big_endian: false,
    }
}

fn store(offset: i64, width: Width) -> Field {
    Field {
        offset,
        width,
        access: AccessKind::Store,
        big_endian: false,
    }
}

fn shift(g: &mut Graph, base: Node, result: Node, delta: i64) {
    g.affine(Affine {
        base,
        result,
        delta,
        width: Width::B32,
        kind: AffineKind::Exact,
    });
}

#[test]
fn requirements_and_productions_follow_opposite_directions_on_a_chain() -> Result<(), String> {
    let mut g = Graph::default();
    let [source, middle, sink, isolated] = std::array::from_fn(|_| g.fresh());
    g.flow(source, middle);
    g.flow(middle, sink);
    g.produce(source, Tag::Integer);
    g.require(source, Tag::Boolean);
    g.require(sink, Tag::Pointer);
    g.require(sink, Tag::Signed);
    g.require(sink, Tag::Unsigned);
    g.produce(sink, Tag::Float32);
    g.produce(isolated, Tag::Float64);

    let types = solve(&g)?;
    let common = [Tag::Integer, Tag::Pointer, Tag::Signed, Tag::Unsigned];
    assert_eq!(
        types[source.0].tags,
        TagSet::from_iter(common.into_iter().chain([Tag::Boolean]))
    );
    assert_eq!(types[middle.0].tags, common.into_iter().collect::<TagSet>());
    assert_eq!(
        types[sink.0].tags,
        TagSet::from_iter(common.into_iter().chain([Tag::Float32]))
    );
    assert_eq!(types[isolated.0].tags, TagSet::from_iter([Tag::Float64]));
    Ok(())
}

#[test]
fn long_chain_propagates_sparse_evidence_and_projections() -> Result<(), String> {
    let mut g = Graph::default();
    let first = g.fresh();
    let last = (1..10_000).fold(first, |prev, _| {
        let next = g.fresh();
        g.flow(prev, next);
        next
    });
    let [first_value, last_value] = std::array::from_fn(|_| g.fresh());
    let read = load(-8, Width::B32);
    g.field(first, read, first_value);
    g.field(last, read, last_value);
    g.produce(first, Tag::Integer);
    g.require(last, Tag::Unsigned);
    g.require(first, Tag::Boolean);
    g.produce(last, Tag::Float64);
    g.produce(first_value, Tag::Signed);
    g.require(last_value, Tag::Integer);

    let types = solve(&g)?;
    let inherited = BTreeSet::from([last_value]);
    let common = [Tag::Pointer, Tag::Integer, Tag::Unsigned];
    let common_tags = TagSet::from_iter(common);
    for middle in &types[first.0 + 1..last.0] {
        assert_eq!(middle[&read], inherited);
        assert_eq!(middle.tags, common_tags);
    }
    assert_eq!(types[first.0][&read], BTreeSet::from([first_value, last_value]));
    assert_eq!(types[last.0][&read], BTreeSet::from([last_value]));
    assert_eq!(
        types[first.0].tags,
        TagSet::from_iter(common.into_iter().chain([Tag::Boolean]))
    );
    assert_eq!(
        types[last.0].tags,
        TagSet::from_iter(common.into_iter().chain([Tag::Float64]))
    );
    for value in [first_value, last_value] {
        assert_eq!(
            types[value.0].tags,
            TagSet::from_iter([Tag::Integer, Tag::Signed])
        );
    }
    Ok(())
}

#[test]
fn matching_fields_keep_their_variance_across_a_diamond() -> Result<(), String> {
    let mut g = Graph::default();
    let [
        bottom,
        left,
        right,
        top,
        bottom_read,
        top_read,
        bottom_write,
        top_write,
    ] = std::array::from_fn(|_| g.fresh());
    for (sub, sup) in [(bottom, left), (bottom, right), (left, top), (right, top)] {
        g.flow(sub, sup);
    }
    let read = load(-8, Width::B32);
    let write = store(4, Width::B16);
    g.field(bottom, read, bottom_read);
    g.field(top, read, top_read);
    g.field(bottom, write, bottom_write);
    g.field(top, write, top_write);
    g.produce(bottom_read, Tag::Signed);
    g.require(top_read, Tag::Integer);
    g.produce(top_read, Tag::Float32);
    g.require(bottom_read, Tag::Boolean);
    g.produce(top_write, Tag::Pointer);
    g.require(bottom_write, Tag::Unsigned);
    g.produce(bottom_write, Tag::Float64);
    g.require(top_write, Tag::Boolean);

    let types = solve(&g)?;
    for (node, tags) in [
        (bottom_read, [Tag::Signed, Tag::Integer, Tag::Boolean]),
        (top_read, [Tag::Signed, Tag::Integer, Tag::Float32]),
        (bottom_write, [Tag::Pointer, Tag::Unsigned, Tag::Float64]),
        (top_write, [Tag::Pointer, Tag::Unsigned, Tag::Boolean]),
    ] {
        assert_eq!(types[node.0].tags, TagSet::from_iter(tags));
    }
    for arm in [left, right] {
        assert_eq!(
            types[arm.0][&read],
            BTreeSet::from([top_read])
        );
        assert_eq!(
            types[arm.0][&write],
            BTreeSet::from([top_write])
        );
        assert!(types[arm.0].tags.contains(&Tag::Pointer));
    }
    assert_eq!(types[bottom.0][&read], BTreeSet::from([bottom_read, top_read]));
    assert_eq!(types[top.0][&read], BTreeSet::from([top_read]));
    assert_eq!(solve(&g)?, types);
    Ok(())
}

#[test]
fn stores_flow_to_loads_at_matching_width_and_offset_through_a_shared_subtype() -> Result<(), String>
{
    let mut g = Graph::default();
    let [
        alias,
        write_view,
        read_view,
        writable,
        readable,
        stored,
        loaded,
        wrong_width,
        wrong_offset,
    ] = std::array::from_fn(|_| g.fresh());
    g.flow(alias, write_view);
    g.flow(alias, read_view);
    g.flow(write_view, writable);
    g.flow(read_view, readable);
    let write = store(8, Width::B64);
    let read = load(8, Width::B64);
    g.field(writable, write, stored);
    g.field(readable, read, loaded);
    g.field(readable, load(8, Width::B32), wrong_width);
    g.field(readable, load(0, Width::B64), wrong_offset);
    g.produce(stored, Tag::Signed);
    g.require(loaded, Tag::Integer);
    g.produce(loaded, Tag::Float64);

    let types = solve(&g)?;
    assert_eq!(types[alias.0][&read], BTreeSet::from([loaded]));
    assert_eq!(types[alias.0][&write], BTreeSet::from([stored]));
    assert_eq!(
        types[stored.0].tags,
        TagSet::from_iter([Tag::Signed, Tag::Integer])
    );
    assert_eq!(
        types[loaded.0].tags,
        TagSet::from_iter([Tag::Signed, Tag::Integer, Tag::Float64])
    );
    assert!(types[wrong_width.0].tags.is_empty());
    assert!(types[wrong_offset.0].tags.is_empty());
    Ok(())
}

#[test]
fn read_only_pointers_do_not_gain_store_capabilities_from_loads() {
    let mut g = Graph::default();
    let [read_only, read_value, write_only, write_value] = std::array::from_fn(|_| g.fresh());
    let read = load(0, Width::B32);
    let write = store(0, Width::B32);
    g.field(read_only, read, read_value);
    g.field(write_only, write, write_value);

    let types = solve(&g).expect("solve observed access permissions");
    assert_eq!(types[read_only.0].fields().count(), 1);
    assert_eq!(
        types[read_only.0][&read],
        BTreeSet::from([read_value])
    );
    assert_eq!(types[write_only.0].fields().count(), 1);
    assert_eq!(
        types[write_only.0][&write],
        BTreeSet::from([write_value])
    );
}

#[test]
fn recursive_pointer_sketches_reuse_the_existing_nodes() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, next, payload, view, tail, reached] = std::array::from_fn(|_| g.fresh());
    let link = load(0, Width::B32);
    let data = load(4, Width::B32);
    g.field(root, link, next);
    g.field(root, data, payload);
    g.field(next, link, next);
    g.field(view, link, tail);
    g.field(tail, link, reached);
    g.flow(root, view);
    g.produce(next, Tag::Integer);
    g.require(reached, Tag::Boolean);

    let types = solve(&g)?;
    assert_eq!(types.len(), g.count);
    assert_eq!(types[root.0][&link], BTreeSet::from([next, tail]));
    assert_eq!(types[next.0][&link], BTreeSet::from([next, reached]));
    assert_eq!(types[view.0][&link], BTreeSet::from([tail]));
    assert!(types[view.0].field(&data).is_none());
    // The second projection requires the first projection's newly derived next <: tail.
    assert!(types[reached.0].tags.contains(&Tag::Integer));
    assert!(types[next.0].tags.contains(&Tag::Boolean));
    assert!(types[next.0].tags.contains(&Tag::Pointer));
    Ok(())
}

#[test]
fn unrelated_values_with_a_shared_supertype_do_not_unify() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, joined, lvalue, rvalue] = std::array::from_fn(|_| g.fresh());
    g.flow(left, joined);
    g.flow(right, joined);
    // Sharing a supertype is not evidence that these pointers refer to common storage.
    let read = load(0, Width::B64);
    let write = store(0, Width::B64);
    g.field(left, write, lvalue);
    g.field(right, read, rvalue);
    g.produce(lvalue, Tag::Signed);
    g.require(rvalue, Tag::Unsigned);
    g.produce(left, Tag::Integer);
    g.produce(right, Tag::Boolean);

    let types = solve(&g)?;
    assert_eq!(types[lvalue.0].tags, TagSet::from_iter([Tag::Signed]));
    assert_eq!(types[rvalue.0].tags, TagSet::from_iter([Tag::Unsigned]));
    assert_eq!(
        types[left.0].tags,
        TagSet::from_iter([Tag::Pointer, Tag::Integer])
    );
    assert_eq!(
        types[right.0].tags,
        TagSet::from_iter([Tag::Pointer, Tag::Boolean])
    );
    // Both branches were dereferenced, but neither produces a Pointer and their
    // common supertype was not dereferenced. Inheritance only supplies shape.
    assert_eq!(
        types[joined.0].tags,
        TagSet::from_iter([Tag::Integer, Tag::Boolean])
    );
    assert!(types[joined.0].fields().next().is_none());
    assert!(types[left.0].field(&read).is_none());
    assert!(types[right.0].field(&write).is_none());
    let related = ir_analysis::solve::solve_view(&g, ir_analysis::solve::FieldView::RelatedCandidate)?;
    assert_eq!(related[joined.0][&read], BTreeSet::from([rvalue]));
    assert_eq!(related[joined.0][&write], BTreeSet::from([lvalue]));
    Ok(())
}

#[test]
fn sibling_projections_of_the_same_access_do_not_gain_variance() -> Result<(), String> {
    let mut g = Graph::default();
    let [bottom, left, right, top] = std::array::from_fn(|_| g.fresh());
    for (sub, sup) in [(bottom, left), (bottom, right), (left, top), (right, top)] {
        g.flow(sub, sup);
    }
    let projections = [load(0, Width::B64), store(8, Width::B64)].map(|field| {
        let [left_value, right_value] = std::array::from_fn(|_| g.fresh());
        g.field(left, field, left_value);
        g.field(right, field, right_value);
        g.produce(left_value, Tag::Signed);
        g.produce(right_value, Tag::Unsigned);
        (field, left_value, right_value)
    });
    let types = solve(&g)?;
    for (field, left_value, right_value) in projections {
        assert_eq!(types[bottom.0][&field], BTreeSet::from([left_value, right_value]));
        assert!(types[top.0].field(&field).is_none());
        assert_eq!(types[left_value.0].tags, TagSet::from_iter([Tag::Signed]));
        assert_eq!(types[right_value.0].tags, TagSet::from_iter([Tag::Unsigned]));
    }
    Ok(())
}

#[test]
fn projections_at_the_same_base_participate_in_variance() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, stored, loaded, other_load] = std::array::from_fn(|_| g.fresh());
    let read = load(0, Width::B32);
    g.field(base, read, loaded);
    g.field(base, read, other_load);
    g.field(base, store(0, Width::B32), stored);
    g.produce(stored, Tag::Signed);
    g.produce(loaded, Tag::Integer);
    g.produce(other_load, Tag::Float32);

    let types = solve(&g)?;
    assert_eq!(
        types[base.0][&read],
        BTreeSet::from([loaded, other_load])
    );
    assert_eq!(types[stored.0].tags, TagSet::from_iter([Tag::Signed]));
    for value in [loaded, other_load] {
        assert_eq!(
            types[value.0].tags,
            TagSet::from_iter([Tag::Integer, Tag::Signed, Tag::Float32])
        );
    }
    Ok(())
}

#[test]
fn affine_fields_follow_inherited_variance_evidence() -> Result<(), String> {
    let mut g = Graph::default();
    let [
        base,
        interior,
        slot,
        reloaded,
        view,
        payload,
        sibling,
        other_base,
        other_value,
    ] = std::array::from_fn(|_| g.fresh());
    shift(&mut g, base, interior, 4);
    shift(&mut g, reloaded, view, 8);
    g.field(slot, store(0, Width::B32), interior);
    g.field(slot, load(0, Width::B32), reloaded);
    g.field(view, load(0, Width::B16), payload);
    // Sharing a supertype with the reloaded address does not couple its base.
    shift(&mut g, other_base, sibling, 16);
    let joined = g.fresh();
    g.flow(view, joined);
    g.flow(sibling, joined);
    g.field(other_base, load(16, Width::B32), other_value);
    g.produce(payload, Tag::Signed);

    let types = solve(&g)?;
    for (node, offset) in [(view, 0), (reloaded, 8), (interior, 8), (base, 12)] {
        assert_eq!(
            types[node.0][&load(offset, Width::B16)],
            BTreeSet::from([payload])
        );
    }
    assert!(
        types[other_base.0].field(&load(16, Width::B16)).is_none()
    );
    assert!(types[other_value.0].tags.is_empty());
    Ok(())
}

#[test]
fn affine_demands_do_not_turn_sibling_loads_into_observations() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, derived, left, right, l, r] = std::array::from_fn(|_| g.fresh());
    shift(&mut g, base, derived, 8);
    g.flow(derived, left);
    g.flow(derived, right);
    g.field(left, load(0, Width::B32), l);
    g.field(right, load(0, Width::B32), r);
    g.produce(l, Tag::Signed);
    g.produce(r, Tag::Unsigned);
    let types = solve(&g)?;
    assert_eq!(
        types[base.0][&load(8, Width::B32)],
        BTreeSet::from([l, r])
    );
    assert_eq!(types[l.0].tags, TagSet::from_iter([Tag::Signed]));
    assert_eq!(types[r.0].tags, TagSet::from_iter([Tag::Unsigned]));
    Ok(())
}

#[test]
fn exact_affine_closure_keeps_first_loop_displacements_only() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, by_four, by_eight, first_step, second_step, payload] =
        std::array::from_fn(|_| g.fresh());
    shift(&mut g, base, by_four, 4);
    shift(&mut g, base, by_eight, 8);
    shift(&mut g, base, first_step, 16);
    shift(&mut g, first_step, second_step, 32);
    for predecessor in [by_four, by_eight, second_step] {
        g.flow(predecessor, base);
    }
    g.field(base, load(0, Width::B32), payload);

    let types = solve(&g)?;
    assert_eq!(
        types[base.0]
            .fields().map(|(field, _)| field.offset)
            .collect::<Vec<_>>(),
        [0, 4, 8, 48]
    );
    Ok(())
}

#[test]
fn shared_induction_step_keeps_both_first_pass_offsets() -> Result<(), String> {
    let mut g = Graph::default();
    let [h, a, b, field] = std::array::from_fn(|_| g.fresh());
    shift(&mut g, h, a, 4);
    shift(&mut g, a, b, 8);
    g.flow(a, h);
    g.flow(b, h);
    g.field(h, load(0, Width::B8), field);
    let types = solve(&g)?;
    let sketch = &types[h.0];
    for off in [0, 4, 12] {
        assert!(
            sketch.field(&load(off, Width::B8)).is_some(),
            "missing first-pass offset {off}: {sketch:?}"
        );
    }
    assert!(
        sketch.field(&load(24, Width::B8)).is_none(),
        "must not unroll an induction cycle twice"
    );
    Ok(())
}

#[test]
fn copy_diamonds_in_an_induction_loop_preserve_one_shift() -> Result<(), String> {
    for (reversible, displacements) in [(false, &[4][..]), (true, &[4, 8][..])] {
        let mut g = Graph::default();
        let [header, payload] = std::array::from_fn(|_| g.fresh());
        let mut tail = header;
        for _ in 0..20 {
            let [left, right, join] = std::array::from_fn(|_| g.fresh());
            for (a, b) in [(tail, left), (tail, right), (left, join), (right, join)] {
                g.flow(a, b);
                if reversible {
                    g.flow(b, a);
                }
            }
            tail = join;
        }
        for &delta in displacements {
            shift(&mut g, tail, header, delta);
        }
        // Observe the opposite end as well: copies can cycle before OR after the shift.
        g.field(header, load(0, Width::B8), payload);
        if reversible {
            g.field(tail, load(1, Width::B8), payload);
        }
        let types = solve(&g)?;
        let expected = (0..=i64::from(reversible))
            .flat_map(|base| {
                std::iter::once(&0)
                    .chain(displacements)
                    .map(move |d| base + d)
            })
            .map(|off| (load(off, Width::B8), BTreeSet::from([payload])))
            .collect::<std::collections::BTreeMap<_, _>>();
        assert!(types[header.0].fields().eq(&expected));
    }
    Ok(())
}

#[test]
fn a_cached_join_does_not_hide_an_offset_after_its_blocker_leaves() -> Result<(), String> {
    let mut g = Graph::default();
    let [header, left, right, join, payload] = std::array::from_fn(|_| g.fresh());
    for arm in [left, right] {
        g.flow(arm, header);
        shift(&mut g, join, arm, 4);
    }
    g.flow(left, join);
    shift(&mut g, header, left, 8);
    g.field(header, load(0, Width::B8), payload);

    // Backward projection reaches join+4 on both arms. Only the right arm
    // can then go through left+4 without closing a cycle before the +8 step.
    let types = solve(&g)?;
    assert_eq!(
        types[header.0][&load(12, Width::B8)],
        BTreeSet::from([payload])
    );
    Ok(())
}

#[test]
fn affine_offsets_are_modular_and_zero_is_value_flow() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, copy, shifted, restored, payload] = std::array::from_fn(|_| g.fresh());
    shift(&mut g, base, copy, 1 << 32);
    shift(&mut g, copy, shifted, i64::from(i32::MAX));
    shift(&mut g, shifted, restored, -i64::from(i32::MAX));
    g.produce(base, Tag::Signed);
    g.field(shifted, load(8, Width::B16), payload);

    let types = solve(&g)?;
    let wrapped = load(i64::from(i32::MIN) + 7, Width::B16);
    assert_eq!(types[base.0][&wrapped], BTreeSet::from([payload]));
    assert_eq!(types[copy.0][&wrapped], BTreeSet::from([payload]));
    assert!(!types[shifted.0].tags.contains(&Tag::Signed));
    assert!(types[copy.0].tags.contains(&Tag::Signed));
    assert!(types[restored.0].tags.contains(&Tag::Signed));
    Ok(())
}

#[test]
fn rejects_out_of_range_ids_in_all_input_relations() -> Result<(), String> {
    let g = Graph {
        count: 1,
        ..Graph::default()
    };
    let (valid, bad) = (Node(0), Node(1));

    for (sub, sup) in [(valid, bad), (bad, valid)] {
        let mut malformed = g.clone();
        malformed.flow(sub, sup);
        assert!(solve(&malformed).is_err());
    }
    for (base, target) in [(valid, bad), (bad, valid)] {
        let mut malformed = g.clone();
        malformed.fields.insert((base, load(0, Width::B8), target));
        assert!(solve(&malformed).is_err());
    }
    for (base, result) in [(valid, bad), (bad, valid)] {
        let mut malformed = g.clone();
        shift(&mut malformed, base, result, 4);
        assert!(solve(&malformed).is_err());
    }
    let mut malformed = g.clone();
    malformed.require(bad, Tag::Pointer);
    assert!(solve(&malformed).is_err());
    let mut malformed = g;
    malformed.produce(bad, Tag::Integer);
    assert!(solve(&malformed).is_err());
    assert!(solve(&Graph::default())?.is_empty());
    Ok(())
}
