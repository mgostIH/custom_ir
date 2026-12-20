use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{
    AccessKind, Analysis, Field, Tag, analyze, frame::SlotLifetime,
    slice::{MemoryPolicy, Seed, SliceGraph},
};
use ir_core::{
    ast::{BlockId, Width},
    provenance::{Address, Site},
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

const FUNCTION: Address = Address {
    context: ARM,
    pc: 0x1000,
};

fn analyze_fixture(text: &str) -> Result<Analysis, String> {
    analyze(&BTreeMap::from([(FUNCTION, parse(text)?)]), &AAPCS)
}

fn inst(block: u32, index: usize) -> Site {
    Site::Inst(BlockId(block), index)
}

fn has_field(analysis: &Analysis, offset: i64, width: Width, access: AccessKind) -> bool {
    let expected = Field {
        offset,
        width,
        access,
        big_endian: false,
    };
    analysis
        .constraints
        .fields
        .iter()
        .any(|(_, field, _)| *field == expected)
}

#[test]
fn a_pointer_spill_and_signed_reuse_of_the_same_slot_have_disjoint_types() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @reuse(%pointer: bv32, %integer: bv32) -> (bv8, bv1) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %pointer
            %reload_pointer: bv32 = read_mem[bv32, le, align=4] %slot
            %field: bv32 = add %reload_pointer, 4:bv32
            %byte: bv8 = read_mem[bv8, le, align=1] %field
            write_mem[bv32, le, align=4] %slot, %integer
            %reload_integer: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %reload_integer, 0:bv32
            ret %byte, %negative
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    assert_eq!(frame.slots.len(), 1);
    let physical = &frame.slots[&(-16, Width::B32)];
    assert_eq!(physical.lifetime, SlotLifetime::NonEscaping);
    assert_eq!(physical.writes, [inst(0, 3), inst(0, 7)]);
    assert_eq!(physical.reads, [inst(0, 4), inst(0, 8)]);
    assert_eq!(analysis.scoped_nodes.len(), 2);
    let [first, second] = frame.scoped.as_slice() else {
        panic!("expected separate pointer and integer webs");
    };
    for (id, web) in frame.scoped.iter().enumerate() {
        assert_eq!((web.offset, web.width, web.web_id), (-16, Width::B32, id));
        assert_eq!(web.live_blocks, BTreeSet::from([BlockId(0)]));
    }
    let (pointer, integer) = if first.writes == [inst(0, 3)] {
        (first, second)
    } else {
        (second, first)
    };
    assert_eq!(pointer.writes, [inst(0, 3)]);
    assert_eq!(pointer.reads, [inst(0, 4)]);
    assert_eq!(integer.writes, [inst(0, 7)]);
    assert_eq!(integer.reads, [inst(0, 8)]);
    let field = Field {
        offset: 4,
        width: Width::B8,
        access: AccessKind::Load,
        big_endian: false,
    };
    let pointer_node = analysis.scoped_nodes[&(FUNCTION, pointer.web_id)];
    let integer_node = analysis.scoped_nodes[&(FUNCTION, integer.web_id)];
    assert_ne!(pointer_node, integer_node);
    let pointer_type = &analysis.types[pointer_node.0];
    assert!(pointer_type.tags.contains(&Tag::Pointer));
    assert!(!pointer_type.tags.contains(&Tag::Signed));
    assert!(pointer_type.field(&field).is_some());
    let integer_type = &analysis.types[integer_node.0];
    assert!(integer_type.tags.contains(&Tag::Signed));
    assert!(!integer_type.tags.contains(&Tag::Pointer));
    assert!(integer_type.field(&field).is_none());
    assert!(!has_field(&analysis, -16, Width::B32, AccessKind::Load));
    assert!(!has_field(&analysis, -16, Width::B32, AccessKind::Store));
    Ok(())
}

#[test]
fn stores_on_both_arms_of_a_diamond_reach_one_web() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @diamond(%choose_left: bv1, %left_value: bv32, %right_value: bv32) -> bv1 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            br_if %choose_left, left, right
        left:
            write_mem[bv32, le, align=4] %slot, %left_value
            jump join
        right:
            write_mem[bv32, le, align=4] %slot, %right_value
            jump join
        join:
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %reload, 0:bv32
            ret %negative
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    let [web] = frame.scoped.as_slice() else {
        panic!("expected both branch stores to join in one web");
    };
    assert_eq!((web.offset, web.width, web.web_id), (-16, Width::B32, 0));
    assert_eq!(web.writes, [inst(1, 0), inst(2, 0)]);
    assert_eq!(web.reads, [inst(3, 0)]);
    for block in [BlockId(1), BlockId(2), BlockId(3)] {
        assert!(web.live_blocks.contains(&block));
    }
    assert_eq!(analysis.scoped_nodes.len(), 1);
    let node = analysis.scoped_nodes[&(FUNCTION, web.web_id)];
    assert!(analysis.types[node.0].tags.contains(&Tag::Signed));
    let [_, left, right] = analysis.signatures[&FUNCTION].params.as_slice() else {
        panic!("expected a condition and two candidate values");
    };
    for input in [left, right] {
        assert!(analysis.types[input.0].tags.contains(&Tag::Signed));
    }
    Ok(())
}

#[test]
fn a_join_merges_its_conditional_store_with_the_entry_version() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @maybe_initialize(%initialize: bv1, %value: bv32) -> (bv1, bv8) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            %before: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %before, 0:bv32
            br_if %initialize, set, skip
        set:
            write_mem[bv32, le, align=4] %slot, %value
            jump join
        skip:
            jump join
        join:
            %joined: bv32 = read_mem[bv32, le, align=4] %slot
            %byte: bv8 = read_mem[bv8, le, align=1] %joined
            ret %negative, %byte
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    let [web] = frame.scoped.as_slice() else {
        panic!("expected the store and the implicit entry version in one web");
    };
    assert_eq!((web.offset, web.width, web.web_id), (-16, Width::B32, 0));
    assert_eq!(web.writes, [inst(1, 0)]);
    assert_eq!(web.reads, [inst(0, 3), inst(3, 0)]);
    assert_eq!(
        web.live_blocks,
        BTreeSet::from([BlockId(0), BlockId(1), BlockId(2), BlockId(3)])
    );
    assert_eq!(analysis.scoped_nodes.len(), 1);
    let node = analysis.scoped_nodes[&(FUNCTION, web.web_id)];
    let tags = &analysis.types[node.0].tags;
    assert!(tags.contains(&Tag::Signed));
    assert!(tags.contains(&Tag::Pointer));
    Ok(())
}

#[test]
fn reads_before_the_first_store_share_one_entry_web() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @entry_version(%new: bv32) -> (bv1, bv8, bv1) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            %first: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %first, 0:bv32
            jump later
        later:
            %second: bv32 = read_mem[bv32, le, align=4] %slot
            %byte: bv8 = read_mem[bv8, le, align=1] %second
            write_mem[bv32, le, align=4] %slot, %new
            %after: bv32 = read_mem[bv32, le, align=4] %slot
            %small: bv1 = ult %after, 8:bv32
            ret %negative, %byte, %small
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    let [first, second] = frame.scoped.as_slice() else {
        panic!("expected the two early reads to share a web separate from the store");
    };
    let (entry, after_store) = if first.writes.is_empty() {
        (first, second)
    } else {
        (second, first)
    };
    assert!(entry.writes.is_empty());
    assert_eq!(entry.reads, [inst(0, 3), inst(1, 0)]);
    assert_eq!(entry.live_blocks, BTreeSet::from([BlockId(0), BlockId(1)]));
    assert_eq!(after_store.writes, [inst(1, 2)]);
    assert_eq!(after_store.reads, [inst(1, 3)]);
    assert_eq!(after_store.live_blocks, BTreeSet::from([BlockId(1)]));
    assert_eq!(analysis.scoped_nodes.len(), 2);
    let entry_node = analysis.scoped_nodes[&(FUNCTION, entry.web_id)];
    let store_node = analysis.scoped_nodes[&(FUNCTION, after_store.web_id)];
    assert_ne!(entry_node, store_node);
    let entry_tags = &analysis.types[entry_node.0].tags;
    let store_tags = &analysis.types[store_node.0].tags;
    assert!(entry_tags.contains(&Tag::Signed));
    assert!(entry_tags.contains(&Tag::Pointer));
    assert!(!entry_tags.contains(&Tag::Unsigned));
    assert!(store_tags.contains(&Tag::Unsigned));
    assert!(!store_tags.contains(&Tag::Signed));
    assert!(!store_tags.contains(&Tag::Pointer));
    Ok(())
}

#[test]
fn a_loop_load_sees_both_the_preheader_store_and_the_backedge_update() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @loop_web(%initial: bv32) -> () {
        preheader:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %initial
            jump header
        header:
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            %negative: bv1 = slt %reload, 0:bv32
            br_if %negative, exit, latch
        latch:
            %next: bv32 = sub %reload, 1:bv32
            write_mem[bv32, le, align=4] %slot, %next
            jump header
        exit:
            ret
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    let [web] = frame.scoped.as_slice() else {
        panic!("expected a web spanning the loop initialization and update");
    };
    assert_eq!((web.offset, web.width, web.web_id), (-16, Width::B32, 0));
    assert_eq!(web.writes, [inst(0, 3), inst(2, 1)]);
    assert_eq!(web.reads, [inst(1, 0)]);
    for block in [BlockId(0), BlockId(1), BlockId(2)] {
        assert!(web.live_blocks.contains(&block));
    }
    assert_eq!(analysis.scoped_nodes.len(), 1);
    let node = analysis.scoped_nodes[&(FUNCTION, web.web_id)];
    assert!(analysis.types[node.0].tags.contains(&Tag::Signed));
    let initial = analysis.signatures[&FUNCTION].params[0];
    assert!(analysis.types[initial.0].tags.contains(&Tag::Signed));
    Ok(())
}

#[test]
fn passing_a_slot_address_to_a_call_keeps_its_accesses_coarse() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @escaped(%value: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %value
            write_reg[0, bv32] %slot
            call 0:bv32, 0x2000:bv32, resume
        resume:
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            ret %reload
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    let physical = &frame.slots[&(-16, Width::B32)];
    assert_eq!(physical.lifetime, SlotLifetime::Escaping);
    assert_eq!(physical.writes, [inst(0, 3)]);
    assert_eq!(physical.reads, [inst(1, 0)]);
    assert!(frame.scoped.is_empty());
    assert!(analysis.scoped_nodes.is_empty());
    assert!(has_field(&analysis, -16, Width::B32, AccessKind::Load));
    assert!(has_field(&analysis, -16, Width::B32, AccessKind::Store));
    Ok(())
}

#[test]
fn dynamic_stack_indexing_prevents_scoping_an_exact_slot() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @dynamic(%value: bv32, %index: bv32) -> (bv32, bv8) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %value
            %indexed: bv32 = add %slot, %index
            %byte: bv8 = read_mem[bv8, le, align=1] %indexed
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            ret %reload, %byte
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    assert_eq!(frame.slots.len(), 1);
    let physical = &frame.slots[&(-16, Width::B32)];
    assert_eq!(physical.lifetime, SlotLifetime::Escaping);
    assert_eq!(physical.writes, [inst(0, 3)]);
    assert_eq!(physical.reads, [inst(0, 6)]);
    assert!(frame.scoped.is_empty());
    assert!(analysis.scoped_nodes.is_empty());
    assert!(has_field(&analysis, -16, Width::B32, AccessKind::Load));
    assert!(has_field(&analysis, -16, Width::B32, AccessKind::Store));
    Ok(())
}

#[test]
fn a_partially_overlapping_store_prevents_scoping() -> Result<(), String> {
    let analysis = analyze_fixture(
        "fn @overlap(%word: bv32, %half: bv16) -> (bv32, bv16) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 8:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %word
            %overlap: bv32 = add %slot, 2:bv32
            write_mem[bv16, le, align=2] %overlap, %half
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            %reload_half: bv16 = read_mem[bv16, le, align=2] %overlap
            ret %reload, %reload_half
        }",
    )?;
    let frame = &analysis.frames[&FUNCTION];
    assert_eq!(frame.slots.len(), 2);
    let wide = &frame.slots[&(-8, Width::B32)];
    let narrow = &frame.slots[&(-6, Width::B16)];
    assert_eq!(wide.lifetime, SlotLifetime::Escaping);
    assert_eq!(narrow.lifetime, SlotLifetime::Escaping);
    assert_eq!(wide.writes, [inst(0, 3)]);
    assert_eq!(wide.reads, [inst(0, 6)]);
    assert_eq!(narrow.writes, [inst(0, 5)]);
    assert_eq!(narrow.reads, [inst(0, 7)]);
    assert!(frame.scoped.is_empty());
    assert!(analysis.scoped_nodes.is_empty());
    assert!(has_field(&analysis, -8, Width::B32, AccessKind::Load));
    assert!(has_field(&analysis, -8, Width::B32, AccessKind::Store));
    assert!(has_field(&analysis, -6, Width::B16, AccessKind::Load));
    assert!(has_field(&analysis, -6, Width::B16, AccessKind::Store));
    Ok(())
}

#[test]
fn stack_byte_dependencies_do_not_copy_types_across_endian_reinterpretation() -> Result<(), String> {
    let field = Field { offset: 4, width: Width::B8, access: AccessKind::Load, big_endian: false };
    for (store_order, reverse_order) in [("le", "be"), ("be", "le")] {
        for load_order in [store_order, reverse_order] {
            for escaping in [false, true] {
                let expose = if escaping { "write_reg[0, bv32] %slot" } else { "" };
                let f = parse(&format!(
                    "fn @reinterpret(%dead: bv32, %value: bv32) -> (bv1, bv8) {{
                    entry:
                        %sp: bv32 = read_reg[13, bv32]
                        %slot: bv32 = sub %sp, 16:bv32
                        write_mem[bv32, {store_order}, align=4] %slot, %dead
                        write_mem[bv32, {store_order}, align=4] %slot, %value
                        %same: bv32 = read_mem[bv32, {store_order}, align=4] %slot
                        %negative: bv1 = slt %same, 0:bv32
                        %address: bv32 = read_mem[bv32, {load_order}, align=4] %slot
                        %field: bv32 = add %address, 4:bv32
                        %byte: bv8 = read_mem[bv8, le, align=1] %field
                        {expose}
                        ret %negative, %byte
                    }}"
                ))?;
                let fs = BTreeMap::from([(FUNCTION, f)]);
                let f = &fs[&FUNCTION];
                let analysis = analyze(&fs, &AAPCS)?;
                let params = &analysis.signatures[&FUNCTION].params;
                let stored = &analysis.types[params[1].0];
                let copies_value = store_order == load_order;
                assert!(stored.tags.contains(&Tag::Signed), "{store_order}/{load_order}, escaping={escaping}");
                assert_eq!(
                    (stored.tags.contains(&Tag::Pointer), stored.field(&field).is_some()),
                    (copies_value, copies_value),
                    "{store_order}/{load_order}, escaping={escaping}",
                );
                let frame = &analysis.frames[&FUNCTION];
                assert_eq!(
                    frame.slots[&(-16, Width::B32)].lifetime,
                    if escaping { SlotLifetime::Escaping } else { SlotLifetime::NonEscaping },
                );
                if !escaping {
                    let graph = SliceGraph::with_policy(f, MemoryPolicy::PlainRam { frame: Some(frame) })?;
                    let load = graph.backward(Seed::Site(inst(0, 6)))?;
                    assert_eq!(load.params, BTreeSet::from([f.params[1].id]));
                    assert!(load.sites.contains(&inst(0, 3)));
                    assert!(!load.sites.contains(&inst(0, 2)));
                    assert!(!load.entry_memory);
                }
            }
        }
    }
    Ok(())
}
