use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    AccessKind, Analysis, Field, Graph, Node, Tag, analyze, analyze_with_provenance,
    layout::{FieldAccess, FieldGroup, Layout, ScalarKind, ShapeId},
    model::{Claim, Direction, Strength, Witnesses},
    solve::solve,
    stride::IndexKind,
    value::AbsVal,
};
use ir_core::{
    ast::{BlockId, Width},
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
    }
}

fn from_graph(graph: Graph) -> Result<Analysis, String> {
    let types = solve(&graph)?;
    let widths = (0..graph.count).map(|i| (Node(i), Width::B32)).collect();
    Ok(Analysis {
        types,
        widths,
        facts: BTreeMap::new(),
        values: BTreeMap::new(),
        signatures: BTreeMap::new(),
        frames: BTreeMap::new(),
        scoped_nodes: BTreeMap::new(),
        calls: BTreeMap::new(),
        constant_accesses: BTreeMap::new(),
        ranges: BTreeMap::new(),
        inductions: BTreeMap::new(),
        strided: BTreeMap::new(),
        constraints: graph,
    })
}

#[test]
fn recursive_lists_share_a_shape_only_when_payloads_are_equivalent() -> Result<(), String> {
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
    // mixed_a has a signed *immediate* field; the difference is one edge farther away.
    assert_ne!(shape(single), shape(mixed_a));
    assert_ne!(shape(mixed_a), shape(mixed_b));
    assert_ne!(shape(wrapper_a), shape(wrapper_b));
    assert!(layout.shape(opaque_a).is_none());
    assert!(layout.shape(signed_a).is_none());
    assert_eq!(
        layout.render_shape(ShapeId(0)),
        "Shape#0 {\n  +0 bv32 R: ptr -> Shape#0\n  +4 bv32 R: s32\n}"
    );
    assert_eq!(Layout::build(&analysis)?, layout);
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
    analysis.types[constant.0].fields.insert(
        field(4, Width::B16, AccessKind::Load),
        BTreeSet::from([payload]),
    );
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
