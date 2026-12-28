#[test]
fn structures_reducible_cfg_and_leaves_two_entry_cycles_as_gotos() {
    let diamond = Fixture::new(
        "fn @diamond(%c: bv1, %addr: bv64) -> () {
entry:
    br_if %c, yes, no
yes:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump join
no:
    write_mem[bv8, le, align=1] %addr, 2:bv8
    jump join
join:
    ret
}",
    )
    .show(false);
    assert!(
        diamond.contains("if (%0) {")
            && diamond.contains("} else {")
            && !diamond.contains("goto bb1")
            && !diamond.contains("goto bb2")
    );
    let pre = Fixture::new(
        "fn @pre(%c: bv1, %addr: bv64) -> () {
entry:
    jump test
test:
    br_if %c, work, done
work:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump test
done:
    ret
}",
    )
    .show(false);
    assert!(
        pre.contains("while (%0) {") && pre.matches("*(bv8*)").count() == 1
            && !pre.contains("bb2:") && !pre.contains("goto bb2") && !pre.contains("bb3:"),
        "{pre}"
    );
    let post = Fixture::new(
        "fn @post(%c: bv1, %addr: bv64) -> () {
entry:
    jump work
work:
    write_mem[bv8, le, align=1] %addr, 1:bv8
    jump test
test:
    br_if %c, work, done
done:
    ret
}",
    )
    .show(false);
    assert!(
        post.contains("do {")
            && post.contains("} while (%0);")
            && post.matches("*(bv8*)").count() == 1
            && !post.contains("bb2:") && !post.contains("goto bb2") && !post.contains("bb3:"),
        "{post}"
    );
    let cycle = Fixture::new(
        "fn @cycle(%c: bv1, %d: bv1) -> () {
entry:
    br_if %c, a, b
a:
    barrier[1]
    jump b
b:
    barrier[2]
    br_if %d, a, done
done:
    ret
}",
    )
    .show(false);
    assert!(
        !cycle.contains("while") && cycle.contains("goto bb1;") && cycle.contains("goto bb2;"),
        "{cycle}"
    );
    for item in ["bb1:", "bb2:", "barrier[1]", "barrier[2]"] {
        assert_eq!(cycle.matches(item).count(), 1, "{cycle}");
    }
    let switch = Fixture::new(
        "fn @dispatch(%selector: bv32) -> bv32 {
entry:
    %c1: bv1 = eq %selector, 0:bv32
    br_if %c1, zero, next
next:
    %c2: bv1 = eq %selector, 1:bv32
    br_if %c2, one, fallback
zero:
    ret 10:bv32
one:
    ret 20:bv32
fallback:
    ret 30:bv32
}",
    )
    .pc(inst(1, 0), 0x1101)
    .pc(term(1), 0x1102)
    .show(false);
    assert!(
        switch.contains("switch (%0)") && switch.contains("case 0x1: // L1 bb1 @0x1101 @0x1102"),
        "{switch}"
    );
    assert!(!switch.contains("bb1:"), "{switch}");
    let paired = Fixture::new(
        "fn @dispatch(%ctx: bv32, %pc: bv64) -> () {
entry:
    %c1: bv1 = eq %ctx, 0:bv32
    %p1: bv1 = eq %pc, 0x3000:bv64
    %hit1: bv1 = and %c1, %p1
    br_if %hit1, first, next
next:
    %c2: bv1 = eq %ctx, 1:bv32
    %p2: bv1 = eq %pc, 0x3000:bv64
    %hit2: bv1 = and %c2, %p2
    br_if %hit2, second, fallback
first:
    ret
second:
    ret
fallback:
    indirect_jump %ctx, %pc
}",
    )
    .show(false);
    for fragment in [
        "switch ((%0, %1))",
        "case (0x0, 0x3000):",
        "case (0x1, 0x3000):",
        "jump_indirect(%0, %1)",
    ] {
        assert!(paired.contains(fragment), "{paired}");
    }
}

#[test]
fn equality_infers_width_but_keeps_extensions_and_ordered_comparisons() {
    let source = "fn @widths(%a: bv32, %b: bv64) -> (bv1, bv1, bv1, bv1) {
entry:
    %low: bv32 = trunc[bv32] %b
    %high: bv32 = extract[32, bv32] %b
    %negative: bv64 = sext[bv64] %a
    %unsigned: bv64 = zext[bv64] %a
    %eq: bv1 = eq %low, 0:bv32
    %ne: bv1 = ne %a, %high
    %lt: bv1 = slt %negative, %b
    %le: bv1 = ule %unsigned, %b
    ret %eq, %ne, %lt, %le
}";
    let fixture = Fixture::new(source);
    let text = fixture.show(false);
    for expected in ["(trunc32(%1) == 0)", "(%0 != extract<32, bv32>(%1))",
        "(sext64(%0) <s %1)", "(zext64(%0) <=u %1)"]
    {
        assert!(text.contains(expected), "{expected}: {text}");
    }
    let strict = fixture.render(&PseudoOptions { strict: true, infix: true, ..Default::default() },
        MemoryContract::Normal, None, None);
    assert!(strict.contains("u32(%2) == u32(0x0:bv32)"), "{strict}");
}

#[test]
fn only_a_single_use_return_merge_can_disappear() {
    let source = |extra| format!("fn @choose(%a: bv1, %b: bv1, %p: bv64) -> bv64 {{
entry:
    br_if %a, done(11:bv64), test
test:
    br_if %b, left, right
left:
    write_mem[bv64, le, align=1] %p, 1:bv64
    jump done(22:bv64)
right:
    write_reg[3, bv64] %p
    jump done(33:bv64)
done(%x: bv64):
    {extra}
    ret %x
}}");
    let text = Fixture::new(&source("")).show(false);
    for expected in ["return 0xb:bv64;", "return 0x16:bv64;", "return 0x21:bv64;",
        " = 0x1:bv64;", "rbx = %2;"] {
        assert_eq!(text.matches(expected).count(), 1, "{text}");
    }
    assert!(text.contains("} else if (") && !text.contains("bb4"), "{text}");
    for extra in ["write_mem[bv64, le, align=1] %p, 7:bv64", "write_reg[3, bv64] %x",
        "trap[2]", "%y: bv64 = add %x, 1:bv64", "%y: bv64 = read_mem[bv64, le, align=1] %p"] {
        let text = Fixture::new(&source(extra)).show(false);
        assert!(text.contains("bb4(%3: bv64):") && text.contains("return (%3);"), "{extra}: {text}");
        assert_eq!(text.matches("bind bb4(").count(), 3, "{text}");
    }
}

#[test]
fn bounded_switch_preserves_the_outer_guard_load_and_unequal_default() {
    let source = |context| format!("fn @bounded(%i: bv64, %table: bv64) -> bv64 {{
entry:
    %outside: bv1 = ult 2:bv64, %i
    br_if %outside, outside, load
load:
    %addr: bv64 = add %table, %i
    %target: bv64 = read_mem[bv64, le, align=1] %addr
    %one: bv1 = eq %target, 16:bv64
    %first: bv1 = and {context}:bv1, %one
    br_if %first, a, next
next:
    %two: bv1 = eq %target, 32:bv64
    %second: bv1 = and %two, {context}:bv1
    br_if %second, b, fallback
outside:
    ret 99:bv64
a:
    write_reg[3, bv64] 1:bv64
    jump join
b:
    write_reg[3, bv64] 2:bv64
    jump join
fallback:
    write_reg[3, bv64] 3:bv64
    jump join
join:
    ret %target
}}");
    let text = Fixture::new(&source(1)).show(false);
    let guard = text.find("if (%0 >u 2)").expect(&text);
    let load = text.find("%4: bv64 = *").expect(&text);
    let switch = text.find("switch (").expect(&text);
    assert!(guard < load && load < switch && text.contains("return (0x63:bv64);"), "{text}");
    let (_, cases) = text.split_once("case 0x10:").expect(&text);
    let (a, cases) = cases.split_once("case 0x20:").expect(&text);
    let (b, default) = cases.split_once("default:").expect(&text);
    for (arm, value) in [(a, 1), (b, 2), (default, 3)] {
        assert!(arm.contains(&format!("rbx = 0x{value};")) && arm.contains("break;"), "{text}");
    }
    assert_eq!(text.matches("return (%4);").count(), 1, "{text}");
    let disabled = Fixture::new(&source(0)).show(false);
    assert!(!disabled.contains("switch ("), "{disabled}");
    let nested = source(1).replace("ret 99:bv64", "jump join").replace("ret %target", "ret %i");
    let nested = Fixture::new(&nested).show(false);
    let guard = nested.find("if (%0 <=u 2) {").expect(&nested);
    let switch = nested.find("switch (%4)").expect(&nested);
    let default = nested.find("default:").expect(&nested);
    assert!(guard < switch && switch < default && nested.matches("break;").count() == 2, "{nested}");
}

#[test]
fn switch_binds_parallel_arguments_in_each_edges_own_order() {
    let text = Fixture::new("fn @permute(%key: bv32, %x: bv64, %y: bv64) -> (bv64, bv64) {
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, join(%x, %y), next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, join(%y, %x), fallback
fallback:
    jump join(7:bv64, 8:bv64)
join(%a: bv64, %b: bv64):
    ret %a, %b
}").show(false);
    let (_, cases) = text.split_once("case 0x1:").expect(&text);
    let (a, cases) = cases.split_once("case 0x2:").expect(&text);
    let (b, default) = cases.split_once("default:").expect(&text);
    for (arm, args) in [(a, "%1, %2"), (b, "%2, %1"), (default, "0x7:bv64, 0x8:bv64")] {
        assert!(arm.contains(&format!("bind bb3({args});\n        break;")), "{text}");
    }
    assert_eq!(text.matches("bind bb3(").count(), 3, "{text}");
    assert!(text.contains("bb3(%5: bv64, %6: bv64):\n    return (%5, %6);"), "{text}");
}

#[test]
fn switch_does_not_route_a_nonterminating_default_to_the_cases_exit() {
    let text = Fixture::new("fn @partial(%key: bv32) -> bv32 {
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, a, next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, b, spin
a:
    barrier[1]
    jump done
b:
    barrier[2]
    jump done
spin:
    barrier[3]
    jump spin
done:
    ret %key
}").show(false);
    let (cases, rest) = text.split_once("default:").expect(&text);
    assert_eq!(cases.matches("goto bb5;").count(), 2, "{text}");
    let (default, later) = rest.split_once('}').expect(&text);
    assert_eq!(default.trim(), "goto bb4;", "{text}");
    assert!(later.contains("bb4:\n    barrier[3]();\n    goto bb4;"), "{text}");
    assert_eq!(text.matches("barrier[3]();").count(), 1, "{text}");
    assert!(!text.contains("break;") && !text.contains("while ("), "{text}");
}

#[test]
fn switch_stops_before_a_duplicate_key_or_effectful_test() {
    for (third, effect) in [(2, ""), (3, "barrier[7]")] {
        let text = Fixture::new(&format!("fn @partial(%key: bv32) -> bv32 {{
entry:
    %first: bv1 = eq %key, 1:bv32
    br_if %first, a, next
next:
    %second: bv1 = eq %key, 2:bv32
    br_if %second, b, last
last:
    {effect}
    %third: bv1 = eq %key, {third}:bv32
    br_if %third, c, other
a:
    ret 11:bv32
b:
    ret 22:bv32
c:
    ret 33:bv32
other:
    ret 44:bv32
}}")).show(false);
        let (cases, rest) = text.split_once("default:").expect(&text);
        assert_eq!(cases.matches("case 0x2:").count(), 1, "{text}");
        assert!(cases.contains("return (0x16:bv32);") && !cases.contains("case 0x3:"), "{text}");
        let (default, later) = rest.split_once('}').expect(&text);
        assert_eq!(default.trim(), "goto bb2;", "{text}");
        let (before, after) = later.split_once(&format!("if (%0 == {third})")).expect(&text);
        assert!(before.contains("bb2:") && after.contains("return (0x21:bv32);")
            && after.contains("return (0x2c:bv32);"), "{text}");
        let count = usize::from(!effect.is_empty());
        assert_eq!(before.matches("barrier[7]();").count(), count, "{text}");
        assert_eq!(text.matches("barrier[7]();").count(), count, "{text}");
    }
}

#[test]
fn dead_flag_input_still_orders_the_captured_call_target() {
    let fixture = Fixture::new("fn @dispatch(%object: bv64) -> () {
entry:
    %slot: bv64 = add %object, 0x60:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %u
    write_reg[19, bv1] %af
    call 0:bv32, %target, done
done:
    ret
}").source(inst(0, 2), 0x1110, &[0x85, 0xc0]);
    let text = fixture.show(false);
    assert!(!text.contains("read_input[0, bv16]()"), "{text}");
    let capture = text.find("%2: bv64 = %0->field_60;").expect(&text);
    assert!(capture < text.find("%2(").expect(&text), "{text}");
    assert!(text.contains("captured dispatch: %0->field_60"), "{text}");
}

#[test]
fn same_named_overlay_callbacks_preserve_their_byte_displacements() {
    struct Aliases;
    impl PresentationOverlay for Aliases {
        fn struct_field(&self, hint: &str, off: i64) -> Option<(&str, Option<&str>)> {
            (hint == "rcx" && matches!(off, 0x28 | 0x38)).then_some(("callback", None))
        }
        fn struct_access(
            &self,
            hint: &str,
            off: i64,
            access_bits: u16,
            _endian: ir_core::ast::Endian,
        ) -> Option<ir_report::pseudo::FieldMatch<'_>> {
            (hint == "rcx" && matches!(off, 0x28 | 0x38) && access_bits == 64).then_some(
                ir_report::pseudo::FieldMatch::Exact(ir_report::pseudo::FieldCandidate {
                    name: "callback",
                    offset: off,
                    width_bits: 64,
                    type_hint: None,
                }),
            )
        }
    }
    for offset in [0x28, 0x38] {
        let text = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %receiver: bv64 = read_reg[1, bv64]
    %slot: bv64 = add %receiver, {offset}:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    call 0:bv32, %target, done
done:
    ret
}}")).render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Aliases), None);
        assert!(text.contains(&format!("%2: bv64 = entry_rcx->callback /* +{offset:#x}:bv64 (overlay)")), "{text}");
        assert!(text.contains("%2(rcx = entry_rcx);") && !text.contains("field_N:"), "{text}");
    }
}

#[test]
fn dispatch_never_delays_a_load_across_an_observable_operation() {
    let source = |between, after| format!("fn @call(%object: bv64) -> () {{
entry:
    %table: bv64 = read_mem[bv64, le, align=1] %object
    {between}
    %slot: bv64 = add %table, 0x60:bv64
    %method: bv64 = read_mem[bv64, le, align=1] %slot
    {after}
    call 0:bv32, %method, done
done:
    ret
}}");
    let mut fixture = Fixture::new(&source("", "")).pc(inst(0, 0), 0x1110).pc(inst(0, 2), 0x1120)
        .pc(term(1), 0x1120);
    fixture.provenance.get_mut(&ENTRY).unwrap().insert(term(0), Arc::from([
        SourceInst { address: address(0x1120), bytes: Box::default() },
        SourceInst { address: Address { context: ContextId(1), pc: 0x1120 }, bytes: Box::default() },
        SourceInst { address: address(0x1110), bytes: Box::default() },
    ]));
    let compact = fixture.show(false);
    assert!(compact.contains("%0->vtable->slot_60(") && !compact.contains(" = *%0;")
        && !compact.contains("%3: bv64 =") && !compact.contains("field_N:"), "{compact}");
    let call = compact.lines().find(|line| line.contains("->slot_60(")).expect(&compact);
    assert!(call.ends_with(" // @0x1110 @0x1120 @0x1120:c1"), "{compact}");
    assert!(compact.contains("return; // @0x1120"), "{compact}");
    let precise = fixture.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(precise.contains("%1: bv64 = *%0;") && precise.contains("%3: bv64 ="), "{precise}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(verbose.contains("/* +0x60:bv64 (Retypd); base=%1 */") && verbose.contains("captured dispatch:"), "{verbose}");
    for (barrier, marker) in [
        ("write_mem[bv64, le, align=1] %object, 0:bv64", " = 0x0:bv64;"),
        ("trap[3]", "trap[3]();"),
        ("call 0:bv32, 0x2000:bv64, resume\nresume:", "sub_2000("),
    ] {
        for first in [true, false] {
            let code = if first { source(barrier, "") } else { source("", barrier) };
            let text = Fixture::new(&code).show(false);
            let capture = text.find(if first { "%1: bv64 = *%0;" } else { "%3: bv64 =" }).expect(&text);
            assert!(capture < text.find(marker).expect(&text), "{text}");
            assert!(!text.lines().any(|line| line.trim_start().starts_with("%0->vtable->slot_60(")), "{text}");
            if !first { assert!(text.contains("%3("), "{text}"); }
        }
    }
    let saved = Fixture::new(&source("", "write_reg[3, bv64] %table")).show(false);
    assert!(saved.contains("%1: bv64 = *%0;") && saved.contains("rbx = %1;")
        && saved.contains("%1->slot_60("), "{saved}");
}
