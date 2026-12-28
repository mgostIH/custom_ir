#[test]
fn modular_subtraction_does_not_rewrite_the_signed_minimum() {
    for (width, negative, minimum, magnitude) in [
        (32, "0xffffff78", "0x80000000", "0x88"),
        (64, "0xffffffffffffffff", "0x8000000000000000", "0x1"),
        (128, "0xffffffffffffffffffffffffffffffff", "0x80000000000000000000000000000000", "0x1"),
    ] {
        let text = Fixture::new(&format!("fn @wrap(%x: bv{width}) -> (bv{width}, bv{width}) {{
entry:
    %a: bv{width} = add %x, {negative}:bv{width}
    %b: bv{width} = add %x, {minimum}:bv{width}
    ret %a, %b
}}")).show(false);
        assert!(text.contains(&format!("(%0 - {magnitude})"))
            && text.contains(&format!("(%0 + {minimum})")), "{text}");
    }
}

#[test]
fn typed_entry_store_and_displacement_preserve_access_details() {
    let f = Fixture::new("fn @place() -> bv64 {
        entry:
          %p:bv64 = read_reg[1, bv64]
          write_mem[bv64, be, align=8] %p, 7:bv64
          %prev:bv64 = add %p, 0xfffffffffffffff8:bv64
          ret %prev
    }");
    let text = f.show(false);
    assert!(text.contains("bv64 *entry_rcx /* be align=8 */ = 0x7:bv64"), "{text}");
    assert!(text.contains(" - 0x8)"), "{text}");
    let strict = f.show(true);
    assert!(strict.contains("*(bv64*)(%0) /* be align=8 */") && strict.contains("0xfffffffffffffff8:bv64"), "{strict}");
}

#[test]
fn struct_field_rewrite_uses_offset_zero_and_removes_address_only_producers() {
    let text = Fixture::new("fn @fields() -> (bv64, bv64) {
entry:
    %base: bv64 = read_reg[1, bv64]
    %field: bv64 = add %base, 0x18:bv64
    %first: bv64 = read_mem[bv64, le, align=1] %base
    %second: bv64 = read_mem[bv64, le, align=1] %field
    write_mem[bv64, le, align=1] %field, %first
    ret %first, %second
}").show(false);
    assert!(!text.contains("->field_0") && text.matches("->field_18").count() == 2, "{text}");
    assert_eq!(text.matches("field_N: inferred hex byte offset N").count(), 1, "{text}");
    assert!(!text.contains("= bv64(") && text.contains("= *entry_rcx;"), "{text}");
}

#[test]
fn parallel_loop_latch_swap_does_not_change_exit_parameters() {
    let text = Fixture::new("fn @swap(%x: bv64, %y: bv64) -> (bv64, bv64) {
entry:
    jump loop(%x, %y)
loop(%a: bv64, %b: bv64):
    %again: bv1 = ult %a, %b
    br_if %again, loop(%b, %a), done(%a, %b)
done(%left: bv64, %right: bv64):
    ret %left, %right
}").show(false);
    assert!(text.contains("bind bb1(%0, %1);") && text.contains("loop {"), "{text}");
    let (body, exit) = text.split_once("break;").unwrap();
    assert!(body.contains("if (%2 <u %3) {\n        continue bb1(%3, %2); // parallel"), "{text}");
    assert!(exit.contains("return (%2, %3);"), "{text}");
}

#[test]
fn else_if_chain_stays_exclusive_and_merges_after_all_arms() {
    let text = Fixture::new("fn @cascade(%first: bv1, %second: bv1, %out: bv64) -> () {
entry:
    br_if %first, a, other
other:
    br_if %second, b, c
a:
    write_mem[bv64, le, align=1] %out, 1:bv64
    jump done
b:
    write_mem[bv64, le, align=1] %out, 2:bv64
    jump done
c:
    write_mem[bv64, le, align=1] %out, 3:bv64
    jump done
done:
    ret
}").show(false);
    assert!(text.contains("if (%0) {") && text.contains("} else if (%1) {")
        && text.contains("} else {") && text.matches("return;").count() == 1, "{text}");
}

#[test]
fn shrink_wrapped_shared_restore_requires_an_untouched_fast_path() {
    for (fast, elides) in [("", true), ("write_reg[3, bv64] 0x41:bv64", false)] {
        let text = Fixture::new(&format!("fn @shrink(%slow: bv1, %x: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, slow, fast
fast:
    {fast}
    jump done(%old)
slow:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] %x
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}}")).pc(inst(2, 0), ENTRY.pc + 8).show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), !elides, "{text}");
        assert_eq!(text.contains("rbx ="), !elides, "{text}");
    }
}

#[test]
fn indexed_wrapper_local_restore_cannot_disprove_a_child_clobber() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    let child = address(0x3000);
    for (failure, unknown_call, unresolved_indirect) in [
        (None, false, false), (None, true, false), (None, false, true), (Some("analysis failed"), false, false),
    ] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "wrapper".into();
                fixture.edit_transfers().preserved = vec![3];
                fixture.edit_machine().effects = ir_index::EffectFlags {
                    unknown_call, unresolved_indirect, host_observer: unknown_call || unresolved_indirect,
                    ..Default::default()
                };
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: child.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
                    reads: None, location: None, args: vec![],
                }];
                if let Some(error) = failure.map(str::to_owned) { fixture.fixture_failure(error); }
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = child.into();
                fixture.edit_local().outputs = vec![3];
                fixture.edit_transfers().must_write_regs = vec![3];
                fixture
            },
        ]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.contains("rbx = wrapper(") && !text.contains("ABI preservation assumed"), "{text}");
    }
}

#[test]
fn synthesized_tail_return_keeps_secondary_lane_unless_definitely_overwritten() {
    let abi = Abi { results: &[RegId(0), RegId(2)], ..ABI };
    let mut f = Fixture::new("fn @wrapper() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}").source(term(0), ENTRY.pc, &[0xeb, 0]).source(term(1), ENTRY.pc, &[0xeb, 0]);
    for (second_write, keep) in [("", true), ("write_reg[2, bv64] 12:bv64", false)] {
        f.functions.insert(CALLEE, parse(&format!("fn @tail() -> () {{
entry:
    write_reg[0, bv64] 42:bv64
    {second_write}
    ret
}}")).unwrap());
        let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rdx = 0x9;"), keep, "{text}");
    }
}

#[test]
fn folded_terminal_callback_observes_callee_flag_and_undefined_input() {
    let mut f = Fixture::new("fn @producer() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %bit: bv1 = extract[0, bv1] %u
    write_reg[17, bv1] %bit
    ret
}").source(inst(0, 0), ENTRY.pc, &[0x85, 0xc0]);
    for (callback, observes) in [("trap[7]", true), ("", false)] {
        f.functions.insert(CALLEE, parse(&format!("fn @caller(%bad: bv1) -> () {{
entry:
    call 0:bv32, 0x1000:bv64, test
test:
    br_if %bad, fault, done
fault:
    {callback}
    trap_exit[7]
done:
    ret
}}")).unwrap());
        let text = f.show(false);
        assert!(text.contains("require("), "{text}");
        assert_eq!(text.contains("trap[7]();"), observes, "{text}");
        for observed in ["cf = producer(", "cf = ", "= read_input[0, bv16]()"] {
            assert_eq!(text.contains(observed), observes, "{text}");
        }
    }
}

#[test]
fn exact_open_callee_witness_binds_preceding_output_in_live_and_indexed_bodies() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    let consumer = address(0x3000);
    let indexed: Vec<_> = [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory].into_iter().map(|frame| {
        let index = observer_index_with_frame(ir_index::SnapshotView::Canonical, false, "fixture", frame, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = consumer.into();
            fixture.edit_identity().name = "consumer".into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call: true, ..Default::default() };
            fixture
        }]);
        f.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index), frame)
    }).collect();
    f.functions.insert(consumer, parse("fn @consumer(%target: bv64) -> () {
entry:
    %payload: bv64 = read_reg[2, bv64]
    %addr: bv64 = read_reg[1, bv64]
    write_mem[bv64, le, align=1] %addr, %payload
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    for text in indexed {
        assert!(text.contains("rdx = producer("), "{text}");
    }
    let text = f.show(false);
    assert!(text.contains("rdx = producer("), "{text}");
    assert!(text.lines().any(|line| line.contains("consumer(") && line.contains("open call: arity unproved")), "{text}");
}

#[test]
fn only_definite_call_overwrite_kills_direct_continuation_demand() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    %result: bv64 = read_reg[2, bv64]
    ret %result
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    for (other, possible_forward) in [("", true), ("write_reg[2, bv64] 17:bv64", false)] {
        f.functions.insert(address(0x3000), parse(&format!("fn @relay(%sometimes: bv1) -> () {{
entry:
    br_if %sometimes, overwrite, other
overwrite:
    write_reg[2, bv64] 42:bv64
    ret
other:
    {other}
    ret
}}")).unwrap());
        let text = f.show(false);
        assert_eq!(text.contains("rdx = producer("), possible_forward, "{text}");
        assert!(text.contains("rdx = relay("), "{text}");
    }
}

#[test]
fn indexed_overwrite_cannot_elide_live_preparation_under_mismatched_premises() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv64 = read_reg[1, bv64]
    ret %value
}");
    use ir_index::SnapshotView::{Canonical, FactGuided};
    for (replacement, view, mxcsr, prose, keep) in [
        (0, Canonical, false, "fixture", false),
        (0, Canonical, false, "unrelated replacement prose", false),
        (1, Canonical, false, "fixture", true),
        (2, Canonical, false, "fixture", true),
        (3, Canonical, false, "fixture", true),
        (4, Canonical, false, "fixture", true),
        (5, Canonical, false, "fixture", true),
        (0, FactGuided, false, "fixture", true),
        (0, Canonical, true, "fixture", true),
    ] {
        let index = observer_index_with_contract(view, mxcsr, prose, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_transfers().must_write_regs = vec![1];
            fixture.edit_local().outputs = vec![1];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture.edit_machine().declared = replacement == 1;
            fixture.edit_joined().declared_here = replacement == 2;
            fixture.edit_local().proved_receipt = replacement == 3;
            fixture.edit_joined().proved_receipt_here = replacement == 4;
            fixture.edit_local().linked_library = replacement == 5;
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rcx = 0x9;"), keep, "{text}");
    }
}

#[test]
fn indexed_register_proofs_require_same_readonly_code_and_bus() {
    use ir_analysis::project::CodeRange;
    use ir_index::{ImageAdmission, MemoryBusPolicy, SemanticContract};
    let fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv64 = read_reg[1, bv64]
    ret %value
}");
    let same = ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    let shorter = ImageAdmission::from_ranges(&[], &[(FIXTURE_READONLY[0].0, &FIXTURE_READONLY[0].1[..3])]);
    let restricted = ImageAdmission::from_ranges(&[CodeRange { context: 0, start: 0x1000, end: 0x2004 }], FIXTURE_READONLY);
    for (admission, bus, retain) in [
        (same, MemoryBusPolicy::PlainRam, false),
        (shorter, MemoryBusPolicy::PlainRam, true),
        (restricted, MemoryBusPolicy::PlainRam, true),
        (same, MemoryBusPolicy::GenericBus, true),
    ] {
        let mut semantic = SemanticContract::new(DIGEST, "x86", "win64", Default::default());
        semantic.admission = admission;
        semantic.assumptions.memory_bus = bus;
        let index = observer_index_with_semantics(semantic, "fixture", vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_transfers().must_write_regs = vec![1];
            fixture.edit_local().outputs = vec![1];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rcx = 0x9;"), retain, "{text}");
    }
}

#[test]
fn mismatched_readonly_snapshot_keeps_unlisted_argument_preparation() {
    let fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[1, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    for matches in [true, false] {
        let mut semantic = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
        let (base, bytes) = FIXTURE_READONLY[0];
        semantic.admission = ir_index::ImageAdmission::from_ranges(
            &[], &[(base, if matches { bytes } else { &bytes[..3] })],
        );
        let index = observer_index_with_semantics(semantic, "fixture", vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_target".into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("rdx = entry_rdx"), matches, "{text}");
        assert_eq!(text.contains("rdx = incoming(rdx)"), !matches, "{text}");
        assert_eq!(text.contains("0x9:bv64"), !matches, "{text}");
        assert_eq!(text.contains("open call: arity unproved"), !matches, "{text}");
    }
}

#[test]
fn named_private_vtable_load_does_not_orphan_its_captured_dispatch_base() {
    let text = Fixture::new("fn @vcall(%out: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    %table: bv64 = read_mem[bv64, le, align=1] %slot
    %method: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %method
    write_mem[bv64, le, align=1] %out, 1:bv64
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("= local_0;"), "{text}");
    let (_, annotated) = text.split_once("captured dispatch: ").unwrap();
    let (base, _) = annotated.split_once("->vtable_m8").unwrap();
    assert!(if base.starts_with('%') { text.contains(&format!("{base}: bv64 =")) } else { base == "rsp:bv64" },
        "{text}");
}

#[test]
fn only_wholly_private_nonescaping_stack_bytes_get_slot_names() {
    for (offset, transfer, private) in [
        (8, "", true),
        (1, "", false),
        (8, "write_reg[1, bv64] %slot\n    call 0:bv32, 0x2000:bv64, done\ndone:", false),
    ] {
        let text = Fixture::new(&format!("fn @slot() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %slot, 42:bv64
    {transfer}
    %value: bv64 = read_mem[bv64, le, align=1] %slot
    ret %value
}}")).show(false);
        assert_eq!(text.contains("local_0"), private, "{text}");
        assert!(!text.contains("frame_0"), "{text}");
        if !private { assert!(text.contains("*(bv64*)("), "{text}"); }
    }
}

#[test]
fn guarded_header_with_unconditional_backedge_never_branches_to_hidden_trap() {
    let text = Fixture::new("fn @walk() -> () {
entry:
    jump loop
loop:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, step, fault
step:
    jump loop
fault:
    write_reg[17, bv1] 1:bv1
    trap[fp_control_state]
    trap_exit[fp_control_state]
}").show(false);
    assert!(text.contains("require_default_mxcsr(") && text.contains("goto bb1;"), "{text}");
    assert!(text.contains("require_default_mxcsr() else trap_exit[fp_control_state];")
        && text.contains("trap[fp_control_state](); snapshot: { cf = 0x1;"), "{text}");
    assert!(!text.contains("while (") && !text.contains("goto bb3;"), "{text}");
}

#[test]
fn overwrite_after_bypass_phi_keeps_shared_spill_restore() {
    for (overwrite, slow_observer, keep) in [
        ("", "", false),
        ("write_reg[3, bv64] 65:bv64", "", true),
        ("", "%computed: bv64 = read_reg[3, bv64]\n    write_mem[bv64, le, align=1] %out, %computed", true),
    ] {
        let f = Fixture::new(&format!("fn @shrink(%slow: bv1, %out: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, slow, fast(%old)
fast(%entry_value: bv64):
    {overwrite}
    %visible: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %out, %visible
    jump done(%entry_value)
slow:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    {slow_observer}
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    ret
}}")).pc(inst(2, 0), ENTRY.pc + 8);
        let text = f.show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), keep, "{text}");
        if keep { assert!(text.contains("rbx = %"), "{text}"); }
    }
}
