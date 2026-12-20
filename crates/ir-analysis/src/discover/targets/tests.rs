use super::*;

mod concrete_oracle;

fn query(text: &str, ranges: &[(u64, &[u8])]) -> TargetSet {
    let f = ir_core::text::parse(text).expect("parse target fixture");
    let facts = crate::value::analyze(&f).expect("analyze target fixture");
    let image = ReadOnlyImage::new(ranges).expect("valid image ranges");
    let (index, context, target) = f.blocks.iter().enumerate().find_map(|(i, b)| {
        let Term::IndirectJump { context, target } = &b.term else { return None };
        Some((i, context, target))
    }).expect("indirect jump in fixture");
    Definitions::new(&f).targets(&facts, BlockId(index as u32), &image, context, target, &Sections::default())
}

fn addresses(pairs: &[(u32, u64)]) -> BTreeSet<Address> {
    pairs.iter().map(|&(context, pc)| Address { context: ContextId(context), pc }).collect()
}

fn assert_targets(found: &TargetSet, pairs: &[(u32, u64)]) {
    assert_eq!(found.targets.iter().copied().collect::<BTreeSet<_>>(), addresses(pairs));
}

fn complete(found: TargetSet, pairs: &[(u32, u64)]) {
    assert_targets(&found, pairs);
    assert!(found.exhaustive && !found.missing_memory && !found.truncated);
}

#[test]
fn same_negated_and_unrelated_conditions() {
    for (selector, arms, expected) in [
        ("%c", "100:bv32, 200:bv32", &[(1, 100), (2, 200)][..]),
        ("%not", "200:bv32, 100:bv32", &[(1, 100), (2, 200)][..]),
        ("%d", "100:bv32, 200:bv32", &[(1, 100), (1, 200), (2, 100), (2, 200)][..]),
    ] {
        let text = format!("fn @f(%c: bv1, %d: bv1) -> () {{
        entry:
            %not: bv1 = not %c
            %ctx: bv32 = select %c, 1:bv32, 2:bv32
            %pc: bv32 = select {selector}, {arms}
            indirect_jump %ctx, %pc
        }}");
        complete(query(&text, &[]), expected);
    }
}

#[test]
fn reachable_incoming_edge_tuples_and_expressions() {
    for expr in ["", "%addr: bv32 = add %pc, 100:bv32"] {
        let (pc, expected) = if expr.is_empty() { ("%pc", [(1, 10), (2, 20)]) }
            else { ("%addr", [(1, 110), (2, 120)]) };
        let text = format!("fn @f(%c: bv1) -> () {{
        entry:
            br_if 1:bv1, split, impossible
        split:
            br_if %c, join(1:bv32, 10:bv32), join(2:bv32, 20:bv32)
        impossible:
            jump join(3:bv32, 30:bv32)
        join(%ctx: bv32, %pc: bv32):
            {expr}
            indirect_jump %ctx, {pc}
        }}");
        complete(query(&text, &[]), &expected);
    }
}

#[test]
fn dispatch_guards_bound_wide_incoming_operands() {
    let text = "fn @f(%x: bv32, %y: bv32) -> () {
    entry:
        jump join(%x, %y)
    join(%ctx: bv32, %pc: bv32):
        %valid_context: bv1 = ule %ctx, 1:bv32
        br_if %valid_context, check_pc, stop
    check_pc:
        %valid_pc: bv1 = ule %pc, 1:bv32
        br_if %valid_pc, dispatch, stop
    dispatch:
        indirect_jump %ctx, %pc
    stop:
        ret
    }";
    complete(query(text, &[]), &[(0, 0), (0, 1), (1, 0), (1, 1)]);
}

#[test]
fn dispatch_bounds_intersect_incoming_bounds_before_enumeration() {
    let text = "fn @f(%x: bv11) -> () {
    entry:
        %low: bv1 = ule %x, 2046:bv11
        br_if %low, lower, upper
    lower:
        jump join(1:bv32, %x)
    upper:
        jump join(2:bv32, %x)
    join(%ctx: bv32, %pc: bv11):
        %valid: bv1 = ule 2046:bv11, %pc
        br_if %valid, dispatch, stop
    dispatch:
        %target: bv32 = zext[bv32] %pc
        indirect_jump %ctx, %target
    stop:
        ret
    }";
    complete(query(text, &[]), &[(1, 2046), (2, 2047)]);
}

#[test]
fn dispatch_bounds_reach_pure_inputs_on_incoming_edges() {
    for producer in [
        "%arg: bv32 = zext[bv32] %x",
        "%offset: bv11 = add %x, 17:bv11
         %restored: bv11 = sub %offset, 17:bv11
         %arg: bv32 = zext[bv32] %restored",
        "%wide: bv12 = zext[bv12] %x
         %narrow: bv11 = trunc[bv11] %wide
         %arg: bv32 = zext[bv32] %narrow",
    ] {
        let text = format!("fn @f(%x: bv11) -> () {{
        entry:
            {producer}
            %low: bv1 = ule %x, 2046:bv11
            br_if %low, lower, upper
        lower:
            jump join(1:bv32, %arg)
        upper:
            jump join(2:bv32, %arg)
        join(%ctx: bv32, %pc: bv32):
            %valid: bv1 = ule 2046:bv32, %pc
            br_if %valid, dispatch, stop
        dispatch:
            indirect_jump %ctx, %pc
        stop:
            ret
        }}");
        complete(query(&text, &[]), &[(1, 2046), (2, 2047)]);
    }
}

#[test]
fn dispatch_bounds_count_distinct_extracted_values_on_each_predecessor() {
    for (producer, slice) in [
        ("", "extract[10, bv2] %x"),
        ("%sum: bv12 = add %x, 1:bv12", "extract[10, bv2] %sum"),
        ("%sum: bv12 = add %x, 1:bv12", "trunc[bv2] %sum"),
    ] {
        let text = format!("fn @f(%x: bv12, %side: bv1) -> () {{
    entry:
        br_if %side, left, right
    left:
        {producer}
        %part: bv2 = {slice}
        jump join(1:bv32, %part)
    right:
        %high: bv1 = ule 3072:bv12, %x
        br_if %high, upper, stop
    upper:
        %top: bv2 = extract[10, bv2] %x
        jump join(2:bv32, %top)
    join(%ctx: bv32, %pc: bv2):
        %valid: bv1 = ule 2:bv2, %pc
        br_if %valid, dispatch, stop
    dispatch:
        %target: bv32 = zext[bv32] %pc
        indirect_jump %ctx, %target
    stop:
        ret
    }}");
        complete(query(&text, &[]), &[(1, 2), (1, 3), (2, 3)]);
    }
}

#[test]
fn dispatch_bounds_a_slice_of_a_two_input_sum() {
    let text = "fn @f(%x: bv11, %y: bv11) -> () {
    entry:
        %a: bv12 = zext[bv12] %x
        %b: bv12 = zext[bv12] %y
        %sum: bv12 = add %a, %b
        %part: bv2 = extract[10, bv2] %sum
        %valid: bv1 = ule 2:bv2, %part
        br_if %valid, dispatch, stop
    dispatch:
        %target: bv32 = zext[bv32] %part
        indirect_jump 0:bv32, %target
    stop:
        ret
    }";
    complete(query(text, &[]), &[(0, 2), (0, 3)]);
}

#[test]
fn dispatch_bounds_a_slice_when_the_product_exceeds_budget() {
    let text = "fn @f(%x: bv10, %y: bv10) -> () {
    entry:
        %a: bv12 = zext[bv12] %x
        %b: bv12 = zext[bv12] %y
        %sum: bv12 = add %a, %b
        %part: bv2 = extract[9, bv2] %sum
        %valid: bv1 = ule 2:bv2, %part
        br_if %valid, dispatch, stop
    dispatch:
        %target: bv32 = zext[bv32] %part
        indirect_jump 0:bv32, %target
    stop:
        ret
    }";
    complete(query(text, &[]), &[(0, 2), (0, 3)]);
}

#[test]
fn a_slice_cover_does_not_preempt_a_product_that_fits_the_work_ceiling() {
    let text = "fn @f(%x: bv6, %y: bv6) -> () {
    entry:
        %xw: bv14 = zext[bv14] %x
        %yw: bv14 = zext[bv14] %y
        %a: bv14 = add %xw, 2:bv14
        %b: bv14 = add %yw, 2:bv14
        %product: bv14 = mul %a, %b
        %slice: bv13 = trunc[bv13] %product
        %valid: bv1 = ule %slice, 132:bv13
        br_if %valid, dispatch, stop
    dispatch:
        %target: bv32 = zext[bv32] %slice
        indirect_jump 0:bv32, %target
    stop:
        ret
    }";
    let expected: Vec<_> = (2..=65).flat_map(|x| (2..=65).map(move |y| x * y))
        .filter(|&pc| pc <= 132).collect::<BTreeSet<_>>()
        .into_iter().map(|pc| (0, pc)).collect();
    complete(query(text, &[]), &expected);
}

#[test]
fn dispatch_bounds_a_slice_when_recursive_entries_exceed_budget() {
    let text = "fn @f(%x: bv10, %y: bv3) -> () {
    entry:
        %valid: bv1 = ult %x, 768:bv10
        br_if %valid, dispatch, stop
    dispatch:
        %a: bv12 = zext[bv12] %x
        %b: bv12 = zext[bv12] %y
        %sum: bv12 = add %a, %b
        %part: bv10 = trunc[bv10] %sum
        %target: bv32 = zext[bv32] %part
        indirect_jump 0:bv32, %target
    stop:
        ret
    }";
    complete(query(text, &[]), &(0..=774).map(|pc| (0, pc)).collect::<Vec<_>>());
}

#[test]
fn a_slice_cover_fits_after_operand_enumeration_spends_product_fuel() {
    let text = "fn @f(%x: bv10, %y: bv3) -> () {
    entry:
        %valid: bv1 = ult %x, 900:bv10
        br_if %valid, dispatch, stop
    dispatch:
        %a: bv12 = zext[bv12] %x
        %b: bv12 = zext[bv12] %y
        %sum: bv12 = add %a, %b
        %slice: bv4 = extract[6, bv4] %sum
        %target: bv32 = zext[bv32] %slice
        indirect_jump 0:bv32, %target
    stop:
        ret
    }";
    // The full 8,101-visit product fits in the initial budget, but not after
    // enumerating its operands. The final bucket starts at 896.
    complete(query(text, &[]), &(0..=14).map(|pc| (0, pc)).collect::<Vec<_>>());
}

#[test]
fn predecessor_edge_arguments_exhaust_the_query_budget() {
    use std::fmt::Write as _;

    let mut args = String::new();
    let mut params = String::new();
    for i in 0..MAX_WORK {
        args.push_str(", 0:bv1");
        write!(params, ", %p{i}: bv1").expect("write fixture parameter");
    }
    let text = format!("fn @f(%c: bv1) -> () {{
    entry:
        br_if %c, join(1:bv32, 10:bv32{args}), join(2:bv32, 20:bv32{args})
    join(%ctx: bv32, %pc: bv32{params}):
        indirect_jump %ctx, %pc
    }}");
    let found = query(&text, &[]);
    assert!(found.targets.is_empty());
    assert!(found.truncated && !found.exhaustive && !found.missing_memory);
}

#[test]
fn predecessor_use_list_visits_exhaust_the_query_budget() {
    use std::fmt::Write as _;

    let mut text = "fn @f(%c: bv1) -> () {
    entry:
        br_if %c, join(1:bv32, 10:bv32), other
    other:
    ".to_owned();
    for i in 0..MAX_WORK {
        writeln!(text, "%u{i}: bv1 = not %c").expect("write fixture instruction");
    }
    text.push_str("
        jump join(2:bv32, 20:bv32)
    join(%ctx: bv32, %pc: bv32):
        indirect_jump %ctx, %pc
    }");
    let found = query(&text, &[]);
    assert!(found.targets.is_empty());
    assert!(found.truncated && !found.exhaustive && !found.missing_memory);
}

#[test]
fn loop_predecessor_uses_its_own_parameter_values() {
    let text = "fn @f() -> () {
    entry:
        jump head(0:bv32, 100:bv32)
    head(%ctx: bv32, %pc: bv32):
        %again: bv1 = havoc[bv1]
        br_if %again, next, exit
    next:
        %pred: bv32 = add %ctx, 200:bv32
        jump head(1:bv32, %pred)
    exit:
        indirect_jump %ctx, %pc
    }";
    // The backedge's address uses the prior context (0 or 1), not the
    // context it is about to pass to the header (always 1).
    complete(query(text, &[]), &[(0, 100), (1, 200), (1, 201)]);
}

#[test]
fn table_word_bits_compose_with_a_shared_select() {
    let text = "fn @f(%c: bv1, %i: bv1) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %off: bv32 = shl %index, 2:bv32
        %addr: bv32 = add %off, 4096:bv32
        %word: bv32 = read_mem[bv32, le, align=4] %addr
        %ctx0: bv32 = and %word, 1:bv32
        %pc0: bv32 = and %word, 4294967294:bv32
        %ctx: bv32 = select %c, %ctx0, 3:bv32
        %pc: bv32 = select %c, %pc0, 300:bv32
        indirect_jump %ctx, %pc
    }";
    let words = [100u32, 201].map(u32::to_le_bytes).concat();
    complete(query(text, &[(4096, &words)]), &[(0, 100), (1, 200), (3, 300)]);
    let optional = text.replace("%pc: bv32 = select %c, %pc0, 300:bv32", "%pc: bv32 = add %pc0, 0:bv32");
    complete(query(&optional, &[(4096, &words)]), &[(0, 100), (1, 200), (3, 100), (3, 200)]);
    let found = query(text, &[(4096, &words[..4])]);
    assert_targets(&found, &[(0, 100), (3, 300)]);
    assert!(!found.exhaustive && found.missing_memory && !found.truncated);
}

#[test]
fn slices_reuse_complete_table_words() {
    use std::fmt::Write as _;

    let mut text = "fn @f(%i: bv9) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %off: bv32 = shl %index, 2:bv32
        %addr: bv32 = add 4096:bv32, %off
        %word: bv32 = read_mem[bv32, le, align=4] %addr
        %fold0: bv1 = extract[0, bv1] %word
    ".to_owned();
    for bit in 1..16 {
        writeln!(text, "%bit{bit}: bv1 = extract[{bit}, bv1] %word
            %fold{bit}: bv1 = or %fold{}, %bit{bit}", bit - 1).expect("write fixture instruction");
    }
    text.push_str("
        %target: bv32 = zext[bv32] %fold15
        indirect_jump 0:bv32, %target
    }");
    // Only the last slice varies; representatives of any earlier slice
    // cannot stand in for all the original words.
    let words: Vec<_> = (0..512u32).flat_map(|i| ((i << 16) | ((i & 1) << 15)).to_le_bytes()).collect();
    complete(query(&text, &[(4096, &words)]), &[(0, 0), (0, 1)]);
}

#[test]
fn incomplete_load_address_predicate_keeps_both_slots_and_status() {
    // A wide span can still have a finite cover: 4096 and 1 << 20
    // differ in only two bits. The 4092 case exceeds the free-bit cap.
    for (base, other, closes) in [(4096, 4100, true), (4096, 1 << 20, true), (4092, 1 << 20, false)] {
        let text = format!("fn @f() -> () {{
        entry:
            %byte: bv8 = read_mem[bv8, le, align=1] 256:bv32
            %bit: bv1 = extract[0, bv1] %byte
            %addr: bv32 = select %bit, {base}:bv32, {other}:bv32
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }}");
        let first = 100u32.to_le_bytes();
        let second = 200u32.to_le_bytes();
        let found = query(&text, &[(base, &first), (other, &second)]);
        if closes {
            complete(found, &[(0, 100), (0, 200)]);
        } else {
            assert_targets(&found, &[(0, 100), (0, 200)]);
            assert!(!found.exhaustive && found.missing_memory && !found.truncated);
        }
        for (slot, word, target) in [(base, &first, 100), (other, &second, 200)] {
            let found = query(&text, &[(slot, word)]);
            assert_targets(&found, &[(0, target)]);
            assert!(!found.exhaustive && found.missing_memory && !found.truncated);
        }
    }
}

#[test]
fn a_load_below_the_section_start_cannot_close_a_projection() {
    let f = ir_core::text::parse("fn @table(%x: bv1) -> () {
        entry:
        %addr: bv32 = select %x, 4092:bv32, 4096:bv32
        %pc: bv32 = read_mem[bv32, le, align=4] %addr
        indirect_jump 0:bv32, %pc
    }").expect("fixture");
    let Term::IndirectJump { context, target: target @ Operand::Value(id) } = &f.blocks[0].term else { unreachable!() };
    let words = [100u32, 200].map(u32::to_le_bytes).concat();
    let ranges = [(4092, words.as_slice())];
    let image = ReadOnlyImage::new(&ranges).expect("valid ranges");
    let result = Definitions::new(&f).targets(&crate::value::analyze(&f).expect("value facts"), BlockId(0), &image,
        context, target, &Sections { loads: [(*id, (4096, 4100))].into(), ..Sections::default() });
    assert_targets(&result, &[(0, 200)]);
    assert!(!result.exhaustive && result.missing_memory && result.immutable_read);
}

#[test]
fn guarded_mutable_selector_requires_all_immutable_table_slots() {
    let text = "fn @f() -> () {
    entry:
        %idx: bv32 = read_mem[bv32, le, align=4] 256:bv32
        %valid: bv1 = ult %idx, 3:bv32
        br_if %valid, dispatch, stop
    dispatch:
        %off: bv32 = shl %idx, 2:bv32
        %addr: bv32 = add 4096:bv32, %off
        %pc: bv32 = read_mem[bv32, le, align=4] %addr
        indirect_jump 0:bv32, %pc
    stop:
        ret
    }";
    let words = [100u32, 200, 300].map(u32::to_le_bytes).concat();
    complete(query(text, &[(4096, &words)]), &[(0, 100), (0, 200), (0, 300)]);
    let found = query(text, &[(4096, &words[..4]), (4104, &words[8..])]);
    assert_targets(&found, &[(0, 100), (0, 300)]);
    assert!(!found.exhaustive && found.missing_memory && !found.truncated);
}

#[test]
fn guarded_load_address_cover_survives_expensive_selector_product() {
    let text = "fn @f(%x: bv10, %y: bv10) -> () {
    entry:
        %lhs: bv32 = zext[bv32] %x
        %rhs: bv32 = zext[bv32] %y
        %idx: bv32 = mul %lhs, %rhs
        %valid: bv1 = ult %idx, 12:bv32
        br_if %valid, dispatch, stop
    dispatch:
        %off: bv32 = shl %idx, 2:bv32
        %addr: bv32 = add 4096:bv32, %off
        %pc: bv32 = read_mem[bv32, le, align=4] %addr
        indirect_jump 0:bv32, %pc
    stop:
        ret
    }";
    let words: Vec<_> = (100..112u32).flat_map(u32::to_le_bytes).collect();
    let expected: Vec<_> = (100..112).map(|pc| (0, pc)).collect();
    complete(query(text, &[(4096, &words)]), &expected);
}

#[test]
fn finite_address_operand_cover_allows_a_cheaper_slice() {
    let text = "fn @f(%x: bv11, %y: bv7) -> () {
    entry:
        %valid: bv1 = ult %y, 74:bv7
        br_if %valid, dispatch, stop
    dispatch:
        %lhs: bv11 = and %x, 63:bv11
        %rhs: bv11 = zext[bv11] %y
        %sum: bv11 = add %lhs, %rhs
        %index: bv7 = extract[0, bv7] %sum
        %off: bv32 = zext[bv32] %index
        %addr: bv32 = add 4096:bv32, %off
        %byte: bv8 = read_mem[bv8, le, align=1] %addr
        %pc: bv32 = zext[bv32] %byte
        indirect_jump 0:bv32, %pc
    stop:
        ret
    }";
    let bytes: Vec<_> = (0..128u8).collect();
    let expected: Vec<_> = (0..128).map(|pc| (0, pc)).collect();
    complete(query(text, &[(4096, &bytes)]), &expected);
}

#[test]
fn partial_shared_predicate_keeps_the_unobserved_pair() {
    let text = "fn @f() -> () {
    entry:
        %unread: bv8 = read_mem[bv8, le, align=1] 256:bv32
        %index: bv1 = extract[0, bv1] %unread
        %slot: bv32 = select %index, 4096:bv32, 4097:bv32
        %byte: bv8 = read_mem[bv8, le, align=1] %slot
        %bit: bv1 = extract[0, bv1] %byte
        %ctx: bv32 = select %bit, 1:bv32, 2:bv32
        %pc: bv32 = select %bit, 100:bv32, 200:bv32
        indirect_jump %ctx, %pc
    }";
    for bytes in [&[][..], &[(4096, &[0][..])][..]] {
        let found = query(text, bytes);
        assert_targets(&found, &[(1, 100), (2, 200)]);
        assert!(!found.exhaustive && found.missing_memory && !found.truncated);
    }
}

#[test]
fn observed_arm_survives_the_value_and_pair_caps() {
    let text = "fn @f(%i: bv1, %c: bv1, %p: bv10) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %slot: bv32 = add 4096:bv32, %index
        %byte: bv8 = read_mem[bv8, le, align=1] %slot
        %bit: bv1 = extract[0, bv1] %byte
        %speculative: bv32 = zext[bv32] %p
        %pc: bv32 = select %bit, 8192:bv32, %speculative
        %target: bv32 = add %pc, 2:bv32
        %ctx: bv32 = zext[bv32] %c
        indirect_jump %ctx, %target
    }";
    let found = query(text, &[(4096, &[1])]);
    for context in [ContextId(0), ContextId(1)] {
        assert!(found.targets.contains(&Address { context, pc: 8194 }));
    }
    assert_eq!(found.targets.len(), MAX_CELLS);
    assert!(!found.exhaustive && found.missing_memory && found.truncated);
}

#[test]
fn speculative_context_does_not_displace_backed_pairs() {
    let text = "fn @f(%i: bv1, %p: bv10) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %slot: bv32 = add 4096:bv32, %index
        %byte: bv8 = read_mem[bv8, le, align=1] %slot
        %bit: bv1 = extract[0, bv1] %byte
        %ctx: bv32 = select %bit, 1:bv32, 2:bv32
        %pc: bv32 = zext[bv32] %p
        indirect_jump %ctx, %pc
    }";
    let found = query(text, &[(4096, &[1])]);
    let expected = (0..1024).map(|pc| Address { context: ContextId(1), pc }).collect::<Vec<_>>();
    assert_eq!(found.targets, expected);
    assert!(!found.exhaustive && found.missing_memory && found.truncated);
}

#[test]
fn context_cap_keeps_backed_pair_before_eight_speculative_contexts() {
    let text = "fn @f(%i: bv1, %c: bv3) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %slot: bv32 = add 4096:bv32, %index
        %byte: bv8 = read_mem[bv8, le, align=1] %slot
        %bit: bv1 = extract[0, bv1] %byte
        %speculative: bv32 = zext[bv32] %c
        %ctx: bv32 = select %bit, 9:bv32, %speculative
        indirect_jump %ctx, 100:bv32
    }";
    let found = query(text, &[(4096, &[1])]);
    let expected = [9, 0, 1, 2, 3, 4, 5, 6].map(|ctx| Address { context: ContextId(ctx), pc: 100 });
    assert_eq!(found.targets, expected);
    assert!(!found.exhaustive && found.missing_memory && found.truncated);
}

#[test]
fn saturated_product_emits_retained_targets() {
    let text = "fn @f(%x: bv10, %y: bv10) -> () {
    entry:
        %a: bv32 = zext[bv32] %x
        %b: bv32 = zext[bv32] %y
        %sum: bv32 = add %a, %b
        indirect_jump 0:bv32, %sum
    }";
    let found = query(text, &[]);
    let expected = (0..MAX_CELLS as u64).map(|pc| Address { context: ContextId(0), pc }).collect::<Vec<_>>();
    assert_eq!(found.targets, expected);
    assert!(!found.exhaustive && !found.missing_memory && found.truncated);

    // The wrapping product can still improve its retained set when
    // evaluation exhausts the budget. Its recovered targets still emit.
    let wrapping = text.replace("add %a", "sub %a");
    let found = query(&wrapping, &[]);
    assert_eq!(found.targets.len(), MAX_CELLS);
    assert_eq!(found.targets[0], Address { context: ContextId(0), pc: 0 });
    assert!(!found.exhaustive && !found.missing_memory && found.truncated);
}

#[test]
fn full_product_domain_closes_masked_targets() {
    let text = "fn @f(%x: bv10, %bit: bv1) -> () {
    entry:
        %y: bv10 = zext[bv10] %bit
        %sum: bv10 = add %x, %y
        %masked: bv10 = and %sum, 512:bv10
        %target: bv32 = zext[bv32] %masked
        indirect_jump 0:bv32, %target
    }";
    complete(query(text, &[]), &[(0, 0), (0, 512)]);
}

#[test]
fn separate_tables_use_the_same_index() {
    let text = "fn @f(%i: bv1) -> () {
    entry:
        %index: bv32 = zext[bv32] %i
        %off: bv32 = shl %index, 2:bv32
        %ctx_addr: bv32 = add %off, 4096:bv32
        %ctx: bv32 = read_mem[bv32, le, align=4] %ctx_addr
        %pc_addr: bv32 = add %off, 8192:bv32
        %pc: bv32 = read_mem[bv32, le, align=4] %pc_addr
        indirect_jump %ctx, %pc
    }";
    let contexts = [1u32, 2].map(u32::to_le_bytes).concat();
    let targets = [100u32, 200].map(u32::to_le_bytes).concat();
    complete(query(text, &[(4096, &contexts), (8192, &targets)]), &[(1, 100), (2, 200)]);
    // The target transfer may consume independent sections. Structural
    // projection knows each producer, but an image-only resolver does not.
    let f = ir_core::text::parse(text).expect("tables");
    let defs = Definitions::new(&f);
    let Term::IndirectJump { context, target } = &f.blocks[0].term else { unreachable!() };
    let policy = super::super::LocalTables { instruction_starts: &|_| None, data_range: &|base, _| Some((base, base + 8)) };
    let sections = defs.sections(Some(policy), context, target, None);
    let ranges = [(4096, contexts.as_slice()), (8192, targets.as_slice())];
    let image = ReadOnlyImage::new(&ranges).expect("data");
    complete(defs.targets(&crate::value::analyze(&f).expect("ranges"), BlockId(0), &image, context, target, &sections),
        &[(1, 100), (2, 200)]);
    assert!(super::super::resolver_ranges(&ranges, sections.common()).is_empty());
}

#[test]
fn unresolved_arms_keep_the_other_pairs_and_status() {
    for (insts, unknown, missing, truncated) in [
        (String::new(), "%x".to_owned(), false, false),
        ("%missing: bv32 = read_mem[bv32, le, align=4] 4096:bv32\n".to_owned(),
            "%missing".to_owned(), true, false),
        ((0..MAX_DEPTH).fold(String::new(), |mut insts, i| {
            use std::fmt::Write as _;
            let prev = if i == 0 { "%x".to_owned() } else { format!("%v{}", i - 1) };
            writeln!(insts, "%v{i}: bv32 = add {prev}, 1:bv32").expect("write fixture instruction");
            insts
        }), format!("%v{}", MAX_DEPTH - 1), false, true),
    ] {
        let text = format!("fn @f(%c: bv1, %x: bv32) -> () {{
        entry:
            {insts}
            %ctx: bv32 = select %c, 1:bv32, 2:bv32
            %pc: bv32 = select %c, {unknown}, 200:bv32
            indirect_jump %ctx, %pc
        }}");
        let found = query(&text, &[]);
        assert_targets(&found, &[(2, 200)]);
        assert!(!found.exhaustive);
        assert_eq!(found.missing_memory, missing);
        assert_eq!(found.truncated, truncated);
    }
}

#[test]
fn pair_and_context_caps_are_global() {
    for bits in [3, 4] {
        let text = format!("fn @f(%c: bv{bits}, %p: bv11) -> () {{
        entry:
            %ctx: bv32 = zext[bv32] %c
            %pc: bv32 = zext[bv32] %p
            indirect_jump %ctx, %pc
        }}");
        let found = query(&text, &[]);
        assert_eq!(found.targets.len(), MAX_CELLS);
        assert!(!found.exhaustive && found.truncated && !found.missing_memory);
    }
}

#[test]
fn ram_struct_array_index_does_not_exhaust_switch_budget() {
    // Mirrors Task_MysteryGift: `idx = *(u8*)(0x03005e10 + 40 * taskId)` with
    // `taskId: bv8` (256 * 256 Cartesian product if address arithmetic is evaluated).
    let mut table = Vec::new();
    for target in [0x0801_9300u32, 0x0801_9320, 0x0801_9340, 0x0801_9360] {
        table.extend_from_slice(&target.to_le_bytes());
    }
    let text = "fn @f(%task_raw: bv8) -> () {
    entry:
        %id: bv32 = zext[bv32] %task_raw
        %id4: bv32 = shl %id, 2:bv32
        %id5: bv32 = add %id4, %id
        %off: bv32 = shl %id5, 3:bv32
        %ram: bv32 = add 0x03005e10:bv32, %off
        %idx8: bv8 = read_mem[bv8, le, align=1] %ram
        %ok: bv1 = ule %idx8, 3:bv8
        br_if %ok, switch, exit
    switch:
        %idx: bv32 = zext[bv32] %idx8
        %scaled: bv32 = shl %idx, 2:bv32
        %slot: bv32 = add 0x08019220:bv32, %scaled
        %pc: bv32 = read_mem[bv32, le, align=4] %slot
        indirect_jump 1:bv32, %pc
    exit:
        ret
    }";
    let found = query(text, &[(0x0801_9220, &table)]);
    assert_targets(&found, &[(1, 0x0801_9300), (1, 0x0801_9320), (1, 0x0801_9340), (1, 0x0801_9360)]);
    assert!(found.exhaustive && !found.missing_memory && !found.truncated);
}

#[test]
fn load_disjointness_check_respects_boundary_overlap_and_empty_sections() {
    // Upper byte of 4-byte read touches the first byte of the ROM range at 0x1000.
    let mut table = Vec::new();
    table.extend_from_slice(&0x0000_0200u32.to_le_bytes());
    let text = "fn @f(%pick: bv1) -> () {
    entry:
        %addr: bv32 = select %pick, 0x0ffd:bv32, 0x1000:bv32
        %pc: bv32 = read_mem[bv32, le, align=1] %addr
        indirect_jump 1:bv32, %pc
    }";
    let found = query(text, &[(0x1000, &table)]);
    assert_targets(&found, &[(1, 0x0200)]);
    assert!(!found.exhaustive && found.missing_memory && !found.truncated);

    // An explicit empty load range skips the load without truncating budget.
    let f = ir_core::text::parse(text).expect("parse fixture");
    let facts = crate::value::analyze(&f).expect("analyze fixture");
    let ranges = [(0x1000, table.as_slice())];
    let image = ReadOnlyImage::new(&ranges).expect("image");
    let Term::IndirectJump { context, target } = &f.blocks[0].term else { unreachable!() };
    let load_id = f.blocks[0].insts[1].results[0].id;
    let sections = Sections { loads: HashMap::from([(load_id, (0, 0))]), incomplete: false };
    let blocked = Definitions::new(&f).targets(&facts, BlockId(0), &image, context, target, &sections);
    assert!(blocked.targets.is_empty());
    assert!(!blocked.exhaustive && blocked.missing_memory && !blocked.truncated);

    // `sections.incomplete` alone on an unbounded pointer must not emit a spurious missing_memory.
    let unb = "fn @g(%p: bv32) -> () {
    entry:
        %pc: bv32 = read_mem[bv32, le, align=1] %p
        indirect_jump 1:bv32, %pc
    }";
    let fu = ir_core::text::parse(unb).expect("parse unbounded");
    let factsu = crate::value::analyze(&fu).expect("analyze unbounded");
    let Term::IndirectJump { context: cu, target: tu } = &fu.blocks[0].term else { unreachable!() };
    let incomplete = Sections { incomplete: true, ..Sections::default() };
    let res = Definitions::new(&fu).targets(&factsu, BlockId(0), &image, cu, tu, &incomplete);
    assert!(res.targets.is_empty());
    assert!(!res.exhaustive && !res.missing_memory && !res.truncated);
}
