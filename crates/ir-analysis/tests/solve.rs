use std::collections::BTreeSet;

use ir_analysis::{AccessKind, Field, Graph, Node, Tag, solve::solve};
use ir_core::ast::Width;

fn load(offset: i64, width: Width) -> Field {
    Field {
        offset,
        width,
        access: AccessKind::Load,
    }
}

fn store(offset: i64, width: Width) -> Field {
    Field {
        offset,
        width,
        access: AccessKind::Store,
    }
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
        BTreeSet::from_iter(common.into_iter().chain([Tag::Boolean]))
    );
    assert_eq!(types[middle.0].tags, BTreeSet::from(common));
    assert_eq!(
        types[sink.0].tags,
        BTreeSet::from_iter(common.into_iter().chain([Tag::Float32]))
    );
    assert_eq!(types[isolated.0].tags, BTreeSet::from([Tag::Float64]));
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
    let inherited = BTreeSet::from([first_value, last_value]);
    let common = [Tag::Pointer, Tag::Integer, Tag::Unsigned];
    let common_tags = BTreeSet::from(common);
    for middle in &types[first.0 + 1..last.0] {
        assert_eq!(middle.fields[&read], inherited);
        assert_eq!(middle.tags, common_tags);
    }
    assert_eq!(types[first.0].fields[&read], BTreeSet::from([first_value]));
    assert_eq!(types[last.0].fields[&read], BTreeSet::from([last_value]));
    assert_eq!(
        types[first.0].tags,
        BTreeSet::from_iter(common.into_iter().chain([Tag::Boolean]))
    );
    assert_eq!(
        types[last.0].tags,
        BTreeSet::from_iter(common.into_iter().chain([Tag::Float64]))
    );
    for value in [first_value, last_value] {
        assert_eq!(
            types[value.0].tags,
            BTreeSet::from([Tag::Integer, Tag::Signed])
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
        assert_eq!(types[node.0].tags, BTreeSet::from(tags));
    }
    for arm in [left, right] {
        assert_eq!(
            types[arm.0].fields[&read],
            BTreeSet::from([bottom_read, top_read])
        );
        assert_eq!(
            types[arm.0].fields[&write],
            BTreeSet::from([bottom_write, top_write])
        );
        assert!(types[arm.0].tags.contains(&Tag::Pointer));
    }
    assert_eq!(types[bottom.0].fields[&read], BTreeSet::from([bottom_read]));
    assert_eq!(types[top.0].fields[&read], BTreeSet::from([top_read]));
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
    assert_eq!(types[alias.0].fields[&read], BTreeSet::from([loaded]));
    assert_eq!(types[alias.0].fields[&write], BTreeSet::from([stored]));
    assert_eq!(
        types[stored.0].tags,
        BTreeSet::from([Tag::Signed, Tag::Integer])
    );
    assert_eq!(
        types[loaded.0].tags,
        BTreeSet::from([Tag::Signed, Tag::Integer, Tag::Float64])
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
    assert_eq!(types[read_only.0].fields.len(), 1);
    assert_eq!(
        types[read_only.0].fields[&read],
        BTreeSet::from([read_value])
    );
    assert_eq!(types[write_only.0].fields.len(), 1);
    assert_eq!(
        types[write_only.0].fields[&write],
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
    assert_eq!(types[root.0].fields[&link], BTreeSet::from([next]));
    assert_eq!(types[next.0].fields[&link], BTreeSet::from([next]));
    assert_eq!(types[view.0].fields[&link], BTreeSet::from([tail]));
    assert_eq!(types[view.0].fields[&data], BTreeSet::from([payload]));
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
    assert_eq!(types[lvalue.0].tags, BTreeSet::from([Tag::Signed]));
    assert_eq!(types[rvalue.0].tags, BTreeSet::from([Tag::Unsigned]));
    assert_eq!(
        types[left.0].tags,
        BTreeSet::from([Tag::Pointer, Tag::Integer])
    );
    assert_eq!(
        types[right.0].tags,
        BTreeSet::from([Tag::Pointer, Tag::Boolean])
    );
    assert_eq!(
        types[joined.0].tags,
        BTreeSet::from([Tag::Pointer, Tag::Integer, Tag::Boolean])
    );
    assert_eq!(types[joined.0].fields[&read], BTreeSet::from([rvalue]));
    assert_eq!(types[joined.0].fields[&write], BTreeSet::from([lvalue]));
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
        for bridge in [bottom, top] {
            assert_eq!(
                types[bridge.0].fields[&field],
                BTreeSet::from([left_value, right_value])
            );
        }
        assert_eq!(types[left_value.0].tags, BTreeSet::from([Tag::Signed]));
        assert_eq!(types[right_value.0].tags, BTreeSet::from([Tag::Unsigned]));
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
        types[base.0].fields[&read],
        BTreeSet::from([loaded, other_load])
    );
    assert_eq!(types[stored.0].tags, BTreeSet::from([Tag::Signed]));
    for value in [loaded, other_load] {
        assert_eq!(
            types[value.0].tags,
            BTreeSet::from([Tag::Integer, Tag::Signed, Tag::Float32])
        );
    }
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
    let mut malformed = g.clone();
    malformed.require(bad, Tag::Pointer);
    assert!(solve(&malformed).is_err());
    let mut malformed = g;
    malformed.produce(bad, Tag::Integer);
    assert!(solve(&malformed).is_err());
    assert!(solve(&Graph::default())?.is_empty());
    Ok(())
}
