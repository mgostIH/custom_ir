use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{
    AccessKind, Analysis, Field, Graph, Node, StridedAccess, Tag, analyze, analyze_with_provenance,
    layout::{FieldAccess, FieldGroup, InteriorView, Layout, ScalarKind, ShapeId},
    model::{Affine, AffineKind, Claim, Direction, Strength, Witnesses},
    solve::solve,
    stride::IndexKind,
    value::AbsVal,
};
use ir_core::{
    ast::{BlockId, ValueId, Width},
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

const ENTRY: Address = Address {
    context: ARM,
    pc: 0x1000,
};

fn inst(block: u32, i: usize) -> Site {
    Site::Inst(BlockId(block), i)
}

fn field(offset: i64, width: Width, access: AccessKind) -> Field {
    Field {
        offset,
        width,
        access,
        big_endian: false,
    }
}

fn exact(base: Node, result: Node, delta: i64, width: Width) -> Affine {
    Affine {
        base,
        result,
        delta,
        width,
        kind: AffineKind::Exact,
    }
}

fn replace_fields(ty: &mut ir_analysis::Inferred, fields: impl IntoIterator<Item = (Field, Node)>) {
    let previous = std::mem::take(ty);
    for (field, target) in fields {
        ty.insert_own_field(field, target, previous.field_origins(field, target));
    }
    ty.tags = previous.tags;
    ty.evidence = previous.evidence;
}

fn from_graph(graph: Graph) -> Result<Analysis, String> {
    let types = solve(&graph)?;
    let widths = (0..graph.count).map(|i| (Node(i), Width::B32)).collect();
    Ok(Analysis {
        signed_pointer_word: None,
        types,
        widths,
        facts: BTreeMap::new(),
        values: BTreeMap::new(),
        signatures: BTreeMap::new(),
        return_stack_deltas: BTreeMap::new(),
        closed_writes: Default::default(),
        returning_preserved: Default::default(),
        fixed_writes: Default::default(),
        frames: BTreeMap::new(),
        scoped_nodes: BTreeMap::new(),
        calls: BTreeMap::new(),
        constant_accesses: BTreeMap::new(),
        immutable_literals: BTreeMap::new(),
        ranges: BTreeMap::new(),
        receipt_types: Default::default(),
        inductions: BTreeMap::new(),
        strided: BTreeMap::new(),
        strided_arguments: BTreeMap::new(),
        return_values: BTreeMap::new(),
        declared_noreturn: Default::default(),
        unmodeled: Default::default(),
        unmodeled_calls: Default::default(),
        constraints: graph,
    })
}

#[test]
fn recursive_lists_share_a_shape_across_scalar_interpretations() -> Result<(), String> {
    let mut g = Graph::default();
    let [single, ring_a, ring_b, mixed_a, mixed_b] = std::array::from_fn(|_| g.fresh());
    let [signed_self, signed_a, signed_b, signed_mixed, unsigned] =
        std::array::from_fn(|_| g.fresh());
    for node in [signed_self, signed_a, signed_b, signed_mixed] {
        g.require(node, Tag::Signed);
    }
    g.observe(
        signed_a,
        Claim {
            direction: Direction::Requires,
            strength: Strength::Weak,
            tag: Tag::Integer,
        },
        &Witnesses::default(),
    );
    g.require(unsigned, Tag::Unsigned);
    let next = field(0, Width::B32, AccessKind::Load);
    let data = field(4, Width::B32, AccessKind::Load);
    for (base, successor, payload) in [
        (single, single, signed_self),
        (ring_a, ring_b, signed_a),
        (ring_b, ring_a, signed_b),
        (mixed_a, mixed_b, signed_mixed),
        (mixed_b, mixed_a, unsigned),
    ] {
        g.field(base, next, successor);
        g.field(base, data, payload);
    }
    let [opaque_a, opaque_b, wrapper_a, wrapper_b] = std::array::from_fn(|_| g.fresh());
    g.require(opaque_a, Tag::Pointer);
    g.require(opaque_b, Tag::Pointer);
    g.field(wrapper_a, next, opaque_a);
    g.field(wrapper_b, next, opaque_b);

    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    let shape = |node| layout.shape(node).expect("structured node").id;
    assert_eq!(shape(single), ShapeId(0));
    assert_eq!(shape(single), shape(ring_a));
    assert_eq!(shape(single), shape(ring_b));
    assert_eq!(shape(single), shape(mixed_a));
    assert_eq!(shape(single), shape(mixed_b));
    assert_ne!(shape(wrapper_a), shape(wrapper_b));
    for node in [single, ring_a, ring_b, mixed_a, mixed_b] {
        assert!(layout.shape(node).expect("structured node").recursive);
    }
    for node in [wrapper_a, wrapper_b] {
        assert!(!layout.shape(node).expect("wrapper").recursive);
    }
    assert!(layout.shape(opaque_a).is_none());
    assert!(layout.shape(signed_a).is_none());
    assert_eq!(
        layout.render_shape(ShapeId(0)),
        "Shape#0 (recursive) {\n  +0 bv32 R: ptr -> Shape#0\n  +4 bv32 R: s32 | u32\n}"
    );
    assert_eq!(Layout::build(&analysis)?, layout);
    Ok(())
}

#[test]
fn recursive_shapes_require_a_return_path_through_any_alternative() -> Result<(), String> {
    let mut g = Graph::default();
    let [tail, left, right, a, b, entry, scalar] = std::array::from_fn(|_| g.fresh());
    let next = field(0, Width::B32, AccessKind::Load);
    let back = field(4, Width::B32, AccessKind::Load);
    for (base, field, target) in [
        (tail, next, scalar),
        (left, next, tail),
        (right, back, tail),
        (a, next, b),
        (b, back, a),
        (entry, next, b),
    ] {
        g.field(base, field, target);
    }
    let mut analysis = from_graph(g)?;
    // Keep the terminal and cyclic payloads distinct so layout sees both alternatives.
    analysis.types[a.0].insert_own_field(next, tail, None);
    let layout = Layout::build(&analysis)?;
    let shape = |node| layout.shape(node).expect("structured node");
    assert_ne!(shape(a).id, shape(b).id);
    assert!(shape(a).recursive);
    assert!(shape(b).recursive);
    for node in [entry, left, right, tail] {
        let shape = shape(node);
        assert!(!shape.recursive);
        assert!(!layout.render_shape(shape.id).contains("(recursive)"));
    }
    Ok(())
}

#[test]
fn linked_list_traversal_recovers_a_recursive_layout() -> Result<(), String> {
    let f = parse(
        "fn @list(%head: bv32) -> () {
        entry:
            jump loop(%head)
        loop(%current: bv32):
            %done: bv1 = eq %current, 0:bv32
            br_if %done, exit, step
        step:
            %next: bv32 = read_mem[bv32, le, align=4] %current
            jump loop(%next)
        exit:
            ret
        }",
    )?;
    let current = f.blocks[1].params[0].id;
    let next = f.blocks[2].insts[0].results[0].id;
    let analysis = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let layout = Layout::build(&analysis)?;
    let shape = layout
        .shape(analysis.signatures[&ENTRY].params[0])
        .expect("list head has a shape");
    assert!(shape.recursive);
    for value in [current, next] {
        assert_eq!(
            layout.shape(analysis.values[&(ENTRY, value)]).map(|s| s.id),
            Some(shape.id),
        );
    }
    Ok(())
}

#[test]
fn width_known_bit_leaves_share_layouts_without_aliasing_payloads() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, store, shifted, a, b] = std::array::from_fn(|_| g.fresh());
    let load = field(4, Width::B16, AccessKind::Load);
    g.field(left, load, a);
    g.field(right, load, b);
    g.field(store, field(4, Width::B16, AccessKind::Store), a);
    g.field(shifted, field(6, Width::B16, AccessKind::Load), a);
    let witness_a = Witnesses::at(ENTRY, inst(0, 0), None);
    let witness_b = Witnesses::at(ENTRY, inst(0, 1), None);
    g.field_origins.insert((left, load, a), witness_a.clone());
    g.field_origins.insert((right, load, b), witness_b.clone());

    let mut analysis = from_graph(g)?;
    analysis.widths.remove(&a);
    analysis.widths.insert(b, Width::B16);
    analysis.facts.insert(b, AbsVal::constant(Width::B16, 42));
    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(left).expect("left layout");
    assert_eq!(Some(shape), layout.shape(right));
    assert_ne!(Some(shape), layout.shape(store));
    assert_ne!(Some(shape), layout.shape(shifted));
    let [FieldGroup::Field(field)] = &shape.fields[..] else {
        panic!("one field");
    };
    assert_eq!(
        field.reads,
        BTreeMap::from([(a, witness_a), (b, witness_b)])
    );
    assert_eq!(layout.render_node(a), "bits16");
    assert_eq!(layout.render_node(b), "bits16 const 0x002a");
    Ok(())
}

#[test]
fn battle_pokemon_layout_shares_signed_and_unsigned_hp_reads() -> Result<(), String> {
    // Independent readers of a BattlePokemon-like record use the same halfword
    // at +0x28 as either signed or unsigned. Species and level stay separate fields.
    let signed = ENTRY;
    let unsigned = Address { pc: 0x2000, ..ENTRY };
    let mut funcs = BTreeMap::new();
    let mut provenance = BTreeMap::new();
    let mut payloads = Vec::new();
    for (entry, op, kind, tag) in [
        (signed, "slt", ScalarKind::Signed, Tag::Signed),
        (unsigned, "ult", ScalarKind::Unsigned, Tag::Unsigned),
    ] {
        let f = parse(&format!(
            "fn @battle_stats(%mon: bv32) -> (bv1, bv16, bv8) {{
            entry:
                %species: bv16 = read_mem[bv16, le, align=2] %mon
                %hp_addr: bv32 = add %mon, 40:bv32
                %hp: bv16 = read_mem[bv16, le, align=2] %hp_addr
                %level_addr: bv32 = add %mon, 42:bv32
                %level: bv8 = read_mem[bv8, le, align=1] %level_addr
                %low_hp: bv1 = {op} %hp, 10:bv16
                ret %low_hp, %species, %level
            }}"
        ))?;
        payloads.push((entry, f.blocks[0].insts[2].results[0].id, kind, tag));
        funcs.insert(entry, f);
        provenance.insert(
            entry,
            Provenance::from(std::array::from_fn::<_, 6, _>(|i| {
                let address = Address {
                    pc: entry.pc + 4 * i as u64,
                    ..entry
                };
                let source = SourceInst {
                    address,
                    bytes: vec![0; 4].into_boxed_slice(),
                };
                (inst(0, i), [source].into())
            })),
        );
    }

    let analysis = analyze_with_provenance(&funcs, &AAPCS, &provenance)?;
    let layout = Layout::build(&analysis)?;
    let node = |entry| analysis.signatures[&entry].params[0];
    let shape = layout.shape(node(signed)).expect("BattlePokemon shape");
    assert_eq!(Some(shape), layout.shape(node(unsigned)));
    let [
        FieldGroup::Field(species),
        FieldGroup::Field(hp),
        FieldGroup::Field(level),
    ] = &shape.fields[..]
    else {
        panic!("one species, HP, and level field");
    };
    assert_eq!((species.offset, hp.offset, level.offset), (0, 0x28, 0x2a));
    assert_eq!(hp.reads.len(), 2);
    for (entry, value, kind, tag) in payloads {
        let node = analysis.values[&(entry, value)];
        let scalar = layout.scalar(node).expect("HP scalar");
        assert_eq!(scalar.kind, kind);
        assert_eq!(
            scalar.evidence[&Claim {
                direction: Direction::Requires,
                strength: Strength::Strong,
                tag,
            }],
            Witnesses::at(entry, inst(0, 5), provenance.get(&entry))
        );
        assert_eq!(
            hp.reads[&node],
            Witnesses::at(entry, inst(0, 2), provenance.get(&entry))
        );
    }
    assert!(layout.render_shape(shape.id).contains("+40 bv16 R: s16 | u16"));
    Ok(())
}

#[test]
fn nested_payloads_preserve_pointer_and_field_structure() -> Result<(), String> {
    let mut g = Graph::default();
    let [a, b, scalar, opposite, wider, shifted] = std::array::from_fn(|_| g.fresh());
    for (base, nested_field, tag) in [
        (a, Some(field(4, Width::B16, AccessKind::Load)), Tag::Signed),
        (b, Some(field(4, Width::B16, AccessKind::Load)), Tag::Unsigned),
        (scalar, None, Tag::Unsigned),
        (opposite, Some(field(4, Width::B16, AccessKind::Store)), Tag::Unsigned),
        (wider, Some(field(4, Width::B32, AccessKind::Load)), Tag::Unsigned),
        (shifted, Some(field(8, Width::B16, AccessKind::Load)), Tag::Unsigned),
    ] {
        let payload = g.fresh();
        g.field(base, field(0, Width::B32, AccessKind::Load), payload);
        let scalar = if let Some(nested_field) = nested_field {
            let leaf = g.fresh();
            g.field(payload, nested_field, leaf);
            leaf
        } else {
            payload
        };
        g.require(scalar, tag);
    }

    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    let shape = |node| layout.shape(node).expect("root shape").id;
    assert_eq!(shape(a), shape(b));
    for different in [scalar, opposite, wider, shifted] {
        assert_ne!(shape(a), shape(different));
    }
    Ok(())
}

#[test]
fn merging_shapes_keeps_both_directions_and_each_payloads_bounded_witnesses() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, lr, lw, rr, rw] = std::array::from_fn(|_| g.fresh());
    let read = field(4, Width::B32, AccessKind::Load);
    let write = field(4, Width::B32, AccessKind::Store);
    let mut expected = BTreeMap::new();
    for (base, field, payload, direction, tag, first) in [
        (left, read, lr, Direction::Requires, Tag::Signed, 0),
        (left, write, lw, Direction::Produces, Tag::Signed, 10),
        (right, read, rr, Direction::Requires, Tag::Unsigned, 20),
        (right, write, rw, Direction::Produces, Tag::Unsigned, 30),
    ] {
        let mut origins = Witnesses::default();
        for i in first..first + Witnesses::LIMIT {
            origins.merge(&Witnesses::at(ENTRY, inst(0, i), None));
        }
        let claim = Claim { direction, strength: Strength::Strong, tag };
        g.observe(payload, claim, &origins);
        g.field(base, field, payload);
        g.field_origins.insert((base, field, payload), origins.clone());
        expected.insert(payload, (claim, origins));
    }

    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(left).expect("read/write shape");
    assert_eq!(Some(shape), layout.shape(right));
    let [FieldGroup::Field(field)] = &shape.fields[..] else {
        panic!("one read/write field");
    };
    assert_eq!(field.access(), FieldAccess::ReadWrite);
    for (payload, evidence) in [
        (lr, &field.reads),
        (lw, &field.writes),
        (rr, &field.reads),
        (rw, &field.writes),
    ] {
        let (claim, origins) = &expected[&payload];
        assert_eq!(&evidence[&payload], origins);
        assert_eq!(
            &layout.scalar(payload).expect("scalar").evidence[claim],
            origins
        );
    }
    assert_eq!((field.reads.len(), field.writes.len()), (2, 2));
    assert!(layout.render_shape(shape.id).contains("R/W: s32 | u32"));
    Ok(())
}

#[test]
fn structural_identity_does_not_conflate_pointer_claims_or_widths() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, also_signed, wide, element] = std::array::from_fn(|_| g.fresh());
    for pointer in [base, also_signed, wide] {
        g.field(pointer, field(12, Width::B32, AccessKind::Load), element);
    }
    g.require(also_signed, Tag::Signed);
    let mut analysis = from_graph(g)?;
    analysis.widths.insert(wide, Width::B64);
    let layout = Layout::build(&analysis)?;
    let id = |n| layout.shape(n).expect("pointee shape").id;
    assert_eq!(id(base), id(also_signed));
    assert_ne!(id(base), id(wide));
    assert_eq!(layout.scalar(base).expect("base").kind, ScalarKind::Pointer);
    assert_eq!(
        layout.scalar(also_signed).expect("conflicting scalar").conflicts().collect::<Vec<_>>(),
        [Tag::Pointer, Tag::Signed],
    );
    Ok(())
}

#[test]
fn conflicting_field_widths_do_not_supply_a_definition_width() -> Result<(), String> {
    let mut g = Graph::default();
    let [wrapper_a, wrapper_b, a, b, typed, factual] = std::array::from_fn(|_| g.fresh());
    let load = field(0, Width::B32, AccessKind::Load);
    g.field(wrapper_a, load, a);
    g.field(wrapper_b, load, b);
    for payload in [a, b, typed, factual] {
        let base = g.fresh();
        g.field(base, load, payload);
        g.field(base, field(4, Width::B16, AccessKind::Load), payload);
        g.field(base, field(8, Width::B32, AccessKind::Store), payload);
    }

    let mut analysis = from_graph(g)?;
    for node in [a, b, factual] {
        analysis.widths.remove(&node);
    }
    analysis
        .facts
        .insert(factual, AbsVal::constant(Width::B64, 42));
    let layout = Layout::build(&analysis)?;
    assert_eq!(layout.render_node(a), "unknown");
    assert_eq!(layout.render_node(b), "unknown");
    assert_ne!(layout.shape(wrapper_a), layout.shape(wrapper_b));
    assert_eq!(layout.render_node(typed), "bits32");
    assert_eq!(
        layout.render_node(factual),
        "bits64 const 0x000000000000002a"
    );
    Ok(())
}

#[test]
fn access_directions_merge_without_losing_payloads_or_overlap_alternatives() -> Result<(), String> {
    let mut g = Graph::default();
    let [base, loaded, stored] = std::array::from_fn(|_| g.fresh());
    g.require(loaded, Tag::Signed);
    g.require(stored, Tag::Unsigned);
    let load = field(-6, Width::B32, AccessKind::Load);
    let store = field(-6, Width::B32, AccessKind::Store);
    g.field(base, load, loaded);
    g.field(base, store, stored);
    let read_witness = Witnesses::at(ENTRY, inst(0, 0), None);
    let write_witness = Witnesses::at(ENTRY, inst(0, 1), None);
    g.field_origins
        .insert((base, load, loaded), read_witness.clone());
    g.field_origins
        .insert((base, store, stored), write_witness.clone());
    for offset in [-3, -2, 0] {
        g.field(base, field(offset, Width::B16, AccessKind::Load), loaded);
    }
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(base).expect("base has layout");
    let [
        FieldGroup::Overlap { bytes, fields },
        FieldGroup::Field(adjacent),
    ] = &shape.fields[..]
    else {
        panic!("expected a connected overlap and a non-overlapping adjacent field");
    };
    assert_eq!(bytes.clone(), -6..0);
    assert_eq!(
        fields.iter().map(|f| f.offset).collect::<Vec<_>>(),
        [-6, -3, -2]
    );
    let rw = &fields[0];
    assert_eq!(rw.access(), FieldAccess::ReadWrite);
    assert_eq!(rw.reads[&loaded], read_witness);
    assert_eq!(rw.writes[&stored], write_witness);
    assert_eq!(adjacent.access(), FieldAccess::ReadOnly);
    assert_eq!(adjacent.offset, 0);
    let text = layout.render_shape(shape.id);
    assert!(text.contains("overlap [-6..+0)"));
    // The signed load demands Signed from the stored value too; its independent
    // Unsigned demand must survive the field merge as a conflict, not a u32 guess.
    assert_eq!(
        layout.scalar(stored).expect("stored payload").kind,
        ScalarKind::Conflict
    );
    Ok(())
}

#[test]
fn indexed_fields_keep_per_access_bounds_and_attach_to_the_base() -> Result<(), String> {
    let f = parse(
        "fn @table(%base: bv32, %i: bv32) -> () {
        entry:
            %ok: bv1 = ult %i, 8:bv32
            br_if %ok, lookup, join
        lookup:
            %scaled: bv32 = shl %i, 2:bv32
            %addr: bv32 = add %base, %scaled
            %old: bv32 = read_mem[bv32, le, align=4] %addr
            jump join
        join:
            %scaled2: bv32 = shl %i, 2:bv32
            %addr2: bv32 = add %base, %scaled2
            write_mem[bv32, le, align=4] %addr2, 3:bv32
            ret
        }",
    )?;
    let i = f.params[1].id;
    let mut analysis = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let indexed_payload = analysis.strided[&(ENTRY, inst(1, 2))].payload;
    analysis.widths.remove(&indexed_payload);
    let base = analysis.signatures[&ENTRY].params[0];
    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(base).expect("array base has a shape");
    let &[region_id] = &shape.regions[..] else {
        panic!("one indexed expression")
    };
    let region = &layout.regions()[region_id];
    assert_eq!(region.key.base, base);
    assert_eq!(region.key.stride, 4);
    assert_eq!(
        (region.key.index_kind, region.key.index),
        (IndexKind::Value, i)
    );
    let [FieldGroup::Field(element)] = &region.fields[..] else {
        panic!("one element field")
    };
    assert_eq!((element.offset, element.width), (0, Width::B32));
    assert_eq!(element.access(), FieldAccess::ReadWrite);
    assert_eq!(region.accesses[0].site, inst(1, 2));
    assert_eq!(region.accesses[0].index_bound, Some((0, 7)));
    assert_eq!(region.accesses[1].site, inst(2, 2));
    assert_eq!(layout.render_node(indexed_payload), "bits32");
    assert_eq!(region.accesses[1].index_bound, None);
    assert!(layout.render_shape(shape.id).contains("strided +4"));
    assert!(layout.render_region(region).contains("b1.i2, index [0..7]"));
    Ok(())
}

#[test]
fn indexed_shapes_share_scalar_variants_but_keep_their_own_accesses() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, opposite, wider, different_stride, shifted, a, b] =
        std::array::from_fn(|_| g.fresh());
    g.require(a, Tag::Signed);
    g.require(b, Tag::Unsigned);
    let mut analysis = from_graph(g)?;
    for node in [a, b] {
        analysis.widths.insert(node, Width::B16);
    }
    for (i, (base, payload, offset, width, access, stride)) in [
        (left, a, 40, Width::B16, AccessKind::Load, 88),
        (right, b, 40, Width::B16, AccessKind::Load, 88),
        (opposite, b, 40, Width::B16, AccessKind::Store, 88),
        (wider, b, 40, Width::B32, AccessKind::Load, 88),
        (different_stride, b, 40, Width::B16, AccessKind::Load, 92),
        (shifted, b, 42, Width::B16, AccessKind::Load, 88),
    ]
    .into_iter()
    .enumerate()
    {
        analysis.strided.insert(
            (ENTRY, inst(0, i)),
            StridedAccess {
                base,
                constant_base: None,
                offset,
                arithmetic: Default::default(),
                stride,
                index: ValueId(i as u32),
                index_kind: IndexKind::Value,
                count_bound: Some((0, i as u64 + 4)),
                symbolic_bound: None,
                field: field(offset, width, access),
                payload,
            },
        );
    }

    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(left).expect("indexed shape");
    assert_eq!(Some(shape), layout.shape(right));
    for different in [opposite, wider, different_stride, shifted] {
        assert_ne!(Some(shape), layout.shape(different));
    }
    let &[left_id, right_id] = &shape.regions[..] else {
        panic!("two separately witnessed indexed regions");
    };
    for (i, (id, base, payload)) in [(left_id, left, a), (right_id, right, b)]
        .into_iter()
        .enumerate()
    {
        let region = &layout.regions()[id];
        assert_eq!((region.key.base, region.key.index), (base, ValueId(i as u32)));
        let [access] = &region.accesses[..] else {
            panic!("one access");
        };
        assert_eq!((access.payload, access.site), (payload, inst(0, i)));
        assert_eq!(access.index_bound, Some((0, i as u64 + 4)));
    }
    let text = layout.render_shape(shape.id);
    assert!(text.contains("+40 bv16 R: s16"));
    assert!(text.contains("+40 bv16 R: u16"));
    Ok(())
}

#[test]
fn a_strong_conflict_names_both_sites_but_a_weak_extension_is_not_unsigned() -> Result<(), String> {
    let f = parse(
        "fn @conflict(%addr: bv32) -> (bv32, bv1) {
        entry:
            %word: bv16 = read_mem[bv16, le, align=2] %addr
            %wide: bv32 = zext[bv32] %word
            %negative: bv1 = slt %addr, 0:bv32
            ret %wide, %negative
        }",
    )?;
    let word = f.blocks[0].insts[0].results[0].id;
    let origin = |pc| SourceInst {
        address: Address { pc, ..ENTRY },
        bytes: vec![0; 4].into_boxed_slice(),
    };
    let provenance = Provenance::from([
        (inst(0, 0), [origin(0x1000)].into()),
        (inst(0, 2), [origin(0x1008)].into()),
    ]);
    let analysis = analyze_with_provenance(
        &BTreeMap::from([(ENTRY, f)]),
        &AAPCS,
        &BTreeMap::from([(ENTRY, provenance)]),
    )?;
    let addr = analysis.signatures[&ENTRY].params[0];
    let word = analysis.values[&(ENTRY, word)];
    let layout = Layout::build(&analysis)?;
    let scalar = layout.scalar(addr).expect("address scalar");
    assert_eq!(scalar.kind, ScalarKind::Conflict);
    assert_eq!(
        scalar.conflicts().collect::<Vec<_>>(),
        [Tag::Pointer, Tag::Signed]
    );
    let summary = layout.render_node(addr);
    assert!(summary.contains("conflict(Pointer vs Signed)"));
    assert!(summary.contains("requires strong Pointer @ 0x1000/ctx"));
    assert!(summary.contains("b0.i0 (guest 0x1000/ctx"));
    assert!(summary.contains("requires strong Signed @ 0x1000/ctx"));
    assert!(summary.contains("b0.i2 (guest 0x1008/ctx"));
    let word_scalar = layout.scalar(word).expect("load scalar");
    assert_eq!(word_scalar.kind, ScalarKind::Unknown);
    assert!(word_scalar.evidence.contains_key(&Claim {
        direction: Direction::Requires,
        strength: Strength::Weak,
        tag: Tag::Unsigned
    }));
    assert_eq!(layout.render_node(word), "bits16");
    assert!(
        layout
            .render_evidence(word)
            .contains("requires weak Unsigned")
    );
    Ok(())
}

#[test]
fn display_only_fields_do_not_turn_a_constant_bit_pattern_into_a_pointer() -> Result<(), String> {
    let mut g = Graph::default();
    let [constant, pointer, payload] = std::array::from_fn(|_| g.fresh());
    let access = field(4, Width::B32, AccessKind::Load);
    g.field(pointer, access, payload);
    let mut analysis = from_graph(g)?;
    // A sketch merge can expose someone else's fields here, but it doesn't establish a
    // directional pointer capability on this particular value.
    analysis.types[constant.0].insert_own_field(field(4, Width::B16, AccessKind::Load), payload, None);
    analysis.types[constant.0].tags.insert(Tag::Pointer);
    analysis.widths.remove(&payload);
    analysis
        .facts
        .insert(constant, AbsVal::constant(Width::B32, 0x0123_4567));
    let layout = Layout::build(&analysis)?;
    assert!(layout.shape(pointer).is_some());
    assert!(layout.shape(constant).is_none());
    assert_eq!(
        layout.scalar(constant).expect("scalar").kind,
        ScalarKind::Unknown
    );
    assert_eq!(layout.render_node(constant), "bits32 const 0x01234567");
    assert_eq!(layout.render_node(payload), "bits32");
    Ok(())
}

#[test]
fn scalar_ranges_do_not_imply_a_signedness() -> Result<(), String> {
    let f = parse(
        "fn @mask(%unknown: bv32) -> (bv32) {
        entry:
            %narrowed: bv32 = and %unknown, 15:bv32
            ret %narrowed
        }",
    )?;
    let narrowed = f.blocks[0].insts[0].results[0].id;
    let analysis = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let node = analysis.values[&(ENTRY, narrowed)];
    let layout = Layout::build(&analysis)?;
    assert_eq!(
        layout.scalar(node).expect("scalar").kind,
        ScalarKind::Unknown
    );
    assert_eq!(layout.render_node(node), "bits32 range [0..15]");
    Ok(())
}

#[test]
fn scoped_locals_show_live_blocks_and_keep_reused_storage_separate() -> Result<(), String> {
    let f = parse(
        "fn @reuse(%pointer: bv32, %integer: bv32) -> (bv8, bv1) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %pointer
            jump body
        body:
            %reload_pointer: bv32 = read_mem[bv32, le, align=4] %slot
            %field: bv32 = add %reload_pointer, 4:bv32
            %byte: bv8 = read_mem[bv8, le, align=1] %field
            write_mem[bv32, le, align=4] %slot, %integer
            %reload_integer: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %reload_integer, 0:bv32
            ret %byte, %negative
        }",
    )?;
    let analysis = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let layout = Layout::build(&analysis)?;
    let [a, b] = layout.locals(ENTRY) else {
        panic!("two stack webs")
    };
    let (ptr, signed) = if a.slot.writes == [inst(0, 3)] {
        (a, b)
    } else {
        (b, a)
    };
    assert_eq!(ptr.slot.offset, signed.slot.offset);
    assert_eq!(
        ptr.slot.live_blocks,
        BTreeSet::from([BlockId(0), BlockId(1)])
    );
    assert_eq!(signed.slot.live_blocks, BTreeSet::from([BlockId(1)]));
    assert_eq!(
        layout.scalar(ptr.node).expect("pointer type").kind,
        ScalarKind::Pointer
    );
    assert_eq!(
        layout.scalar(signed.node).expect("signed type").kind,
        ScalarKind::Signed
    );
    let text = layout.render_locals(ENTRY);
    assert!(text.contains("entry SP-16 bv32"));
    assert!(text.contains("live {b0, b1}"));
    assert!(text.contains(": s32; live {b1}"));
    Ok(())
}

#[test]
fn shifted_views_keep_independent_shapes_and_field_witnesses() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, tail, before, independent, root_value, view_value, other_value, byte] =
        std::array::from_fn(|_| g.fresh());
    g.affine(exact(root, tail, 0xff0, Width::B32));
    g.affine(exact(root, before, -8, Width::B32));
    let halfword = field(0, Width::B16, AccessKind::Load);
    let root_field = field(0xff0, Width::B16, AccessKind::Load);
    let root_origin = Witnesses::at(ENTRY, inst(0, 0), None);
    let view_origin = Witnesses::at(ENTRY, inst(0, 1), None);
    let other_origin = Witnesses::at(ENTRY, inst(0, 2), None);
    for (node, field, value, origin) in [
        (root, root_field, root_value, &root_origin),
        (tail, halfword, view_value, &view_origin),
        (independent, halfword, other_value, &other_origin),
    ] {
        g.field(node, field, value);
        g.field_origins.insert((node, field, value), origin.clone());
    }
    g.field(before, field(0, Width::B8, AccessKind::Load), byte);

    let mut analysis = from_graph(g)?;
    for node in [root_value, view_value, other_value] {
        analysis.widths.insert(node, Width::B16);
    }
    // Only the equivalent payload is already recorded at the root. Collapsing
    // the view must not lose the original payload node or its independent site.
    let remaining: Vec<_> = analysis.types[root.0].fields().flat_map(|(&field, targets)| {
        targets.iter().map(move |&target| (field, target))
    }).filter(|&(field, target)| field != root_field || target == root_value).collect();
    replace_fields(&mut analysis.types[root.0], remaining);
    let raw = analysis.types.clone();
    let layout = Layout::build(&analysis)?;
    let whole = layout.shape(root).expect("the root stays named");
    assert!(!whole.recursive);
    let standalone = layout.shape(independent).expect("still used independently");
    assert_eq!(layout.shapes().len(), 2);
    assert_ne!(whole.id, standalone.id);
    for (node, offset) in [(tail, 0xff0), (before, -8)] {
        assert_eq!(
            layout.interior_view(node),
            Some(InteriorView {
                root: whole.id,
                offset,
            })
        );
        assert!(layout.shape(node).is_none());
    }
    assert_eq!(
        layout.render_node(tail),
        format!("ptr -> {} + 0xff0", whole.id)
    );
    assert_eq!(
        layout.render_node(before),
        format!("ptr -> {} - 0x8", whole.id)
    );
    let [FieldGroup::Field(first), FieldGroup::Field(last)] = &whole.fields[..] else {
        panic!("one leading byte and one trailing halfword");
    };
    assert_eq!(first.offset, -8);
    assert_eq!(last.offset, 0xff0);
    assert_eq!(
        last.reads,
        BTreeMap::from([(root_value, root_origin), (view_value, view_origin)])
    );
    let [FieldGroup::Field(standalone_field)] = &standalone.fields[..] else {
        panic!("one independent halfword");
    };
    assert_eq!(
        standalone_field.reads,
        BTreeMap::from([(other_value, other_origin)])
    );
    assert_eq!(analysis.types, raw);
    Ok(())
}

#[test]
fn references_to_compacted_interior_views_can_close_a_cycle() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, view, scalar] = std::array::from_fn(|_| g.fresh());
    let load = field(0, Width::B32, AccessKind::Load);
    g.affine(exact(root, view, 4, Width::B32));
    g.field(root, load, view);
    g.field(view, load, scalar);
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    let shape = layout.shape(root).expect("layout root");
    assert_eq!(
        layout.interior_view(view),
        Some(InteriorView {
            root: shape.id,
            offset: 4,
        }),
    );
    assert!(shape.recursive);
    Ok(())
}

#[test]
fn exact_affine_diamond_agrees_on_the_root_and_total_shift() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, left, right, join, payload] = std::array::from_fn(|_| g.fresh());
    for (base, result, shift) in [
        (root, left, 4),
        (root, right, 12),
        (left, join, 4),
        (right, join, -4),
    ] {
        g.affine(exact(base, result, shift, Width::B32));
    }
    g.field(join, field(0, Width::B32, AccessKind::Load), payload);
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    assert_eq!(layout.shapes().len(), 1);
    assert_eq!(
        layout.interior_view(join),
        Some(InteriorView {
            root: layout.shape(root).expect("root shape").id,
            offset: 8,
        })
    );
    Ok(())
}

#[test]
fn shift_after_a_real_join_keeps_the_join_as_its_own_root() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, join, tail, payload] = std::array::from_fn(|_| g.fresh());
    g.flow(left, join);
    g.flow(right, join);
    g.affine(exact(join, tail, 4, Width::B32));
    g.field(left, field(1, Width::B8, AccessKind::Load), payload);
    g.field(right, field(2, Width::B16, AccessKind::Load), payload);
    g.field(tail, field(0, Width::B32, AccessKind::Load), payload);
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    assert_eq!(layout.interior_view(join), None);
    assert_eq!(
        layout.interior_view(tail),
        Some(InteriorView {
            root: layout.shape(join).expect("join shape").id,
            offset: 4,
        })
    );
    Ok(())
}

#[test]
fn independent_roots_different_shifts_and_opaque_alternatives_are_not_views() -> Result<(), String> {
    let mut g = Graph::default();
    let [left, right, root_join, shift_join, flow_join, align_join, opaque, payload] =
        std::array::from_fn(|_| g.fresh());
    let access = field(0, Width::B32, AccessKind::Load);
    for node in [root_join, shift_join, flow_join, align_join] {
        g.field(node, access, payload);
        g.affine(exact(left, node, 4, Width::B32));
    }
    g.affine(exact(right, root_join, 4, Width::B32));
    g.affine(exact(left, shift_join, 8, Width::B32));
    g.flow(opaque, flow_join);
    g.affine(Affine {
        kind: AffineKind::Alignment,
        ..exact(opaque, align_join, 0, Width::B32)
    });
    // Even identical root shapes cannot prove one root value.
    g.field(right, field(8, Width::B32, AccessKind::Load), payload);
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    assert_eq!(layout.shape(left), layout.shape(right));
    for node in [root_join, shift_join, flow_join, align_join] {
        assert_eq!(layout.interior_view(node), None);
        assert!(layout.shape(node).is_some());
    }
    Ok(())
}

#[test]
fn affine_cycles_are_not_presented_as_interior_views() -> Result<(), String> {
    let mut g = Graph::default();
    let [a, b, phi, next, payload] = std::array::from_fn(|_| g.fresh());
    for node in [a, b, phi, next] {
        g.field(node, field(0, Width::B32, AccessKind::Load), payload);
    }
    g.affine(exact(a, b, 4, Width::B32));
    g.affine(exact(b, a, -4, Width::B32));
    g.affine(exact(phi, next, 4, Width::B32));
    g.flow(next, phi);
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    for node in [a, b, phi, next] {
        assert_eq!(layout.interior_view(node), None);
        assert!(layout.shape(node).is_some());
    }
    Ok(())
}

#[test]
fn translated_field_labels_and_payload_shapes_must_match() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, derived, pointer, other_pointer, leaf] = std::array::from_fn(|_| g.fresh());
    let load = |offset| field(offset, Width::B32, AccessKind::Load);
    g.affine(exact(root, derived, 4, Width::B32));
    g.field(derived, load(0), pointer);
    g.field(pointer, load(0), leaf);
    g.field(other_pointer, load(4), leaf);
    let mut analysis = from_graph(g)?;
    for (label, payload) in [
        (load(8), pointer),
        (field(4, Width::B16, AccessKind::Load), pointer),
        (field(4, Width::B32, AccessKind::Store), pointer),
        (load(4), other_pointer),
    ] {
        replace_fields(&mut analysis.types[root.0], [(label, payload)]);
        let layout = Layout::build(&analysis)?;
        assert_eq!(layout.interior_view(derived), None);
        assert!(layout.shape(derived).is_some());
    }
    Ok(())
}

#[test]
fn wrapped_coordinates_and_different_address_widths_keep_standalone_shapes() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, almost, wrapped_field, wrapped_delta, narrow, payload] =
        std::array::from_fn(|_| g.fresh());
    g.affine(exact(root, wrapped_field, i64::from(i32::MAX), Width::B32));
    g.affine(exact(root, almost, i64::from(i32::MAX), Width::B32));
    g.affine(exact(almost, wrapped_delta, 1, Width::B32));
    g.affine(exact(root, narrow, 4, Width::B16));
    for (node, offset) in [(wrapped_field, 1), (wrapped_delta, 0), (narrow, 0)] {
        g.field(node, field(offset, Width::B32, AccessKind::Load), payload);
    }
    let analysis = from_graph(g)?;
    let layout = Layout::build(&analysis)?;
    for node in [wrapped_field, wrapped_delta, narrow] {
        assert_eq!(layout.interior_view(node), None);
        assert!(layout.shape(node).is_some());
    }
    Ok(())
}

#[test]
fn an_indexed_region_at_a_shifted_base_keeps_its_own_shape() -> Result<(), String> {
    let mut g = Graph::default();
    let [root, tail, payload] = std::array::from_fn(|_| g.fresh());
    let access = field(0, Width::B32, AccessKind::Load);
    g.affine(exact(root, tail, 4, Width::B32));
    g.field(tail, access, payload);
    let mut analysis = from_graph(g)?;
    analysis.strided.insert(
        (ENTRY, inst(0, 0)),
        StridedAccess {
            base: tail,
            constant_base: None,
            offset: 0,
            arithmetic: Default::default(),
            stride: 8,
            index: ValueId(0),
            index_kind: IndexKind::Value,
            count_bound: Some((0, 13)),
            symbolic_bound: None,
            field: access,
            payload,
        },
    );
    let layout = Layout::build(&analysis)?;
    assert_eq!(layout.interior_view(tail), None);
    let &[region] = &layout.shape(tail).expect("indexed shape").regions[..] else {
        panic!("one indexed region");
    };
    assert_eq!(layout.regions()[region].key.base, tail);
    assert_eq!(
        layout.regions()[region].accesses[0].index_bound,
        Some((0, 13))
    );
    assert!(layout.shape(root).expect("base shape").regions.is_empty());
    Ok(())
}

#[test]
fn distant_load_offsets_share_one_layout_after_ir_analysis() -> Result<(), String> {
    let f = parse(
        "fn @distant(%base: bv32) -> (bv32, bv16) {
        entry:
            %head: bv32 = read_mem[bv32, le, align=4] %base
            %tail: bv32 = add %base, 4080:bv32
            %flags: bv32 = add %tail, 8:bv32
            %field: bv16 = read_mem[bv16, le, align=2] %flags
            ret %head, %field
        }",
    )?;
    let base = f.params[0].id;
    let tail = f.blocks[0].insts[2].results[0].id;
    let analysis = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let layout = Layout::build(&analysis)?;
    let root = layout.shape(analysis.values[&(ENTRY, base)]).expect("base");
    assert_eq!(layout.shapes().len(), 1);
    assert_eq!(
        layout.render_node(analysis.values[&(ENTRY, tail)]),
        format!("ptr -> {} + 0xff8", root.id),
    );
    assert!(layout.render_shape(root.id).contains("+4088 bv16 R: bits16"));
    Ok(())
}
