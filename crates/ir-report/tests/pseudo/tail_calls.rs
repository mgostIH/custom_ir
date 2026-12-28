#[test]
fn virtual_tail_requires_the_entry_stack_and_intact_return_address() {
    for (restore, tail) in [("write_reg[4, bv64] %sp", true), ("", false),
        ("write_reg[4, bv64] %sp\nwrite_mem[bv64, le, align=1] %sp, 0:bv64", false)]
    {
        let fixture = Fixture::new(&format!("fn @tail() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %local: bv64 = sub %sp, 32:bv64
    write_reg[4, bv64] %local
    %this: bv64 = read_reg[1, bv64]
    %table: bv64 = read_mem[bv64, le, align=1] %this
    %slot: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[2, bv64] 0:bv64
    {restore}
    indirect_jump 0:bv32, %target
}}"));
        let abi = Abi { callee_saved: &[RegId(3), RegId(4)], ..ABI };
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("return tail_call "), tail, "{text}");
        assert_eq!(text.contains("jump_indirect("), !tail, "{text}");
        if tail { assert!(text.contains("rcx = entry_rcx, rdx = 0x0:bv64") && !text.contains("rsp:bv64 ="), "{text}"); }
        assert!(fixture.show(true).contains("jump_indirect("));
    }
}

#[test]
fn latch_with_live_backedge_bindings_updates_only_the_continuing_edge() {
    let text = Fixture::new("fn @count(%initial: bv64) -> bv64 {
entry:
    jump loop(%initial)
loop(%i: bv64):
    %next: bv64 = sub %i, 1:bv64
    %more: bv1 = ne %next, 0:bv64
    br_if %more, loop(%next), done(%i)
done(%last: bv64):
    ret %last
}").show(false);
    assert_eq!(text.matches("bb1(%1: bv64):").count(), 1, "{text}");
    assert!(text.contains("bind bb1(%0);") && text.contains("continue bb1((%1 - 1));"), "{text}");
    assert!(text.contains("break;") && !text.contains("while (") && text.contains("return (%1);")
        && !text.contains("goto bb1("), "{text}");
}

#[test]
fn multi_exit_and_effectful_pretest_loops_keep_gotos() {
    for (header, end, extra) in [
        ("", "br_if %second, test, early", "early:\n    barrier[2]\n    ret"),
        ("barrier[3]", "jump test", ""),
    ] {
        let text = Fixture::new(&format!("fn @walk(%first: bv1, %second: bv1) -> () {{
entry:
    jump test
test:
    {header}
    br_if %first, body, done
body:
    barrier[1]
    {end}
{extra}
done:
    ret
}}")).show(false);
        assert!(text.contains("goto bb1;") && text.contains("goto bb2;")
            && !text.contains("while (") && !text.contains("do {") && !text.contains("break;"), "{text}");
    }
}

#[test]
fn modeled_callee_control_reads_do_not_observe_caller_mxcsr_status() {
    let mut fixture = Fixture::new("fn @caller(%bits: bv6) -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %merged: bv32 = or %state, %sticky
    write_reg[23, bv32] %merged
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    for (bit, mask, observed) in [(0, 0x3f, true), (13, 0xffc0, false), (0, 0xffc0, false)] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @reader() -> bv1 {{
entry:
    %state: bv32 = read_reg[23, bv32]
    %keep: bv32 = and %state, {mask}:bv32
    %wide: bv64 = zext[bv64] %keep
    %bit: bv1 = extract[{bit}, bv1] %wide
    ret %bit
}}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("reader(mxcsr = (%1 | zext32(%0)))"), observed, "{text}");
        assert_eq!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), !observed, "{text}");
    }
}

#[test]
fn preserving_call_does_not_absorb_a_mixed_path_open_argument_assignment() {
    let mut fixture = Fixture::new("fn @caller(%target: bv64, %local: bv1) -> () {
entry:
    br_if %local, setup, invoke
setup:
    write_reg[1, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @preserves() -> bv64 {
entry:
    %read: bv64 = read_reg[1, bv64]
    ret %read
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("rcx = 0x7;") && text.contains("preserves(rcx);"), "{text}");
    assert!(text.lines().any(|line| line.contains("indirect(") && line.contains(")();")), "{text}");
}

#[test]
fn mxcsr_status_write_remains_visible_at_an_explicit_trap_exit() {
    let text = Fixture::new("fn @write(%bits: bv6) -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %merged: bv32 = or %state, %sticky
    write_reg[23, bv32] %merged
    trap_exit[fp_control_state]
}").show(false);
    assert!(text.contains("mxcsr = ") && text.contains("trap_exit[fp_control_state]"), "{text}");
    assert!(!text.contains("MXCSR sticky writes:"), "{text}");
}

#[test]
fn mxcsr_status_read_after_call_keeps_the_producer_write() {
    let mut fixture = Fixture::new("fn @observer(%dest: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %value
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("mxcsr = producer(") && text.contains("mxcsr = "), "{text}");
    assert!(!text.contains("MXCSR sticky writes:"), "{text}");
}

#[test]
fn mxcsr_status_copied_into_a_reset_word_keeps_the_producer_write() {
    let mut fixture = Fixture::new("fn @observer(%dest: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %value: bv32 = read_reg[23, bv32]
    %saved: bv1 = extract[0, bv1] %value
    write_reg[23, bv32] 0x1f80:bv32
    %reset: bv32 = read_reg[23, bv32]
    %bit: bv32 = zext[bv32] %saved
    %merged: bv32 = or %reset, %bit
    write_reg[23, bv32] %merged
    %stored: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %stored
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %old: bv32 = read_reg[23, bv32]
    %set: bv32 = or %old, 1:bv32
    write_reg[23, bv32] %set
    ret
}").unwrap());
    let text = fixture.show(false);
    let (_, producer) = text.split_once("fn producer(").unwrap();
    assert!(text.contains("mxcsr = producer(") && producer.contains("mxcsr = "), "{text}");
}

#[test]
fn unresolved_jump_after_call_keeps_the_producer_mxcsr_status() {
    let mut fixture = Fixture::new("fn @observer(%target: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    indirect_jump 0:bv32, %target
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("jump_indirect(") && text.contains("mxcsr = producer(")
        && text.contains("mxcsr = "), "{text}");
}

#[test]
fn a_table_jump_at_entry_sp_does_not_imply_a_function_transfer() {
    let text = Fixture::new("fn @dispatch(%idx: bv64) -> () {
entry:
    %off: bv64 = shl %idx, 3:bv64
    %addr: bv64 = add %off, 0x5000:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %addr
    indirect_jump 0:bv32, %target
}").show(false);
    assert!(text.contains("jump_indirect(") && !text.contains("tail_call"), "{text}");
}

#[test]
fn virtual_jump_with_unrestored_callee_saved_register_is_not_a_tail_call() {
    let text = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    write_reg[3, bv64] 5:bv64
    {TAIL_DISPATCH}
}}")).show(false);
    assert!(text.contains("rbx = 0x5;") && text.contains("jump_indirect(")
        && !text.contains("tail_call"), "{text}");
}

#[test]
fn opaque_sysv_tail_preserves_unprinted_variadic_al() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, ..ABI };
    let fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    write_reg[0, bv64] 1:bv64
    {TAIL_DISPATCH}
}}"));
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.contains("rax = 0x1;") && text.contains("return tail_call "), "{text}");
}

#[test]
fn opaque_tail_preserves_conditional_abi_setup() {
    let text = Fixture::new(&format!("fn @dispatch(%local: bv1) -> () {{
entry:
    br_if %local, setup, invoke
setup:
    write_reg[2, bv64] 9:bv64
    jump invoke
invoke:
    {TAIL_DISPATCH}
}}")).show(false);
    assert!(text.contains("rdx = 0x9;"), "{text}");
    let tail = text.lines().find(|line| line.contains("return tail_call ")).expect(&text);
    assert!(tail.contains("rcx = entry_rcx") && !tail.contains("rdx"), "{text}");
}

#[test]
fn corroborated_tail_reads_keep_flag_and_spill_restore_inputs() {
    let fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %local: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %local, %save
    write_reg[4, bv64] %local
    write_reg[3, bv64] 5:bv64
    %restore: bv64 = read_mem[bv64, le, align=1] %local
    write_reg[3, bv64] %restore
    write_reg[4, bv64] %sp
    write_reg[17, bv1] 1:bv1
    {TAIL_DISPATCH}
}}")).pc(term(0), ENTRY.pc);
    for (saved_input, real_read, preserved, observed) in [
        (false, false, false, false),
        (true, true, false, true),
        (true, false, true, false),
        (true, true, true, true),
        (true, false, false, true),
    ] {
        let inputs = if saved_input { vec![3, 17] } else { vec![17] };
        let direct_inputs = if real_read { vec![3, 17] } else { vec![17] };
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().inputs = inputs;
                fixture.edit_local().direct_inputs = direct_inputs;
                fixture.edit_transfers().preserved = if preserved { vec![3] } else { vec![] };
                fixture.edit_local().outputs = if saved_input && !preserved && !real_read { vec![3] } else { vec![] };
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("return tail_call ")).expect(&text);
        assert!(call.contains("cf = 0x1:bv1"), "{text}");
        assert_eq!(call.contains("rbx = ") || text.lines().any(|line| {
            line.contains("rbx = ") && !line.contains(" = 0x5:")
        }), observed, "{text}");
        assert_eq!(text.contains("bv64 local_0 ="), observed, "{text}");
    }
}

#[test]
fn resident_candidate_with_open_inputs_keeps_the_register_forwarded_to_an_indexed_callee() {
    let mut fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %local: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %local, %save
    write_reg[4, bv64] %local
    write_reg[3, bv64] 5:bv64
    %restore: bv64 = read_mem[bv64, le, align=1] %local
    write_reg[3, bv64] %restore
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).pc(term(0), ENTRY.pc);
    let child = address(0x2100);
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %saved: bv64 = read_reg[3, bv64]
    call 0:bv32, 0x2100:bv64, done
done:
    write_reg[3, bv64] %saved
    ret
}").unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = child.into();
            fixture.edit_local().inputs = vec![3];
            fixture.edit_local().direct_inputs = vec![3];
            fixture
        },
    ]);
    let analysis = ir_analysis::analyze_with_options(
        &fixture.functions, &ABI, 100_000, &fixture.provenance, FrameContract::AbiPrivateLocals,
    ).unwrap();
    let effects = ir_analysis::effects::summarize_with_memory(&fixture.functions, &analysis, &ABI, MemoryContract::Normal).unwrap();
    let wrapper = &effects[&CALLEE];
    let saved = RegId(3);
    // Isolate openness: the restoration is proved and the save is the only
    // locally visible input witness for this lane.
    assert!(wrapper.preserves(saved) && wrapper.preserved_registers.contains(&saved)
        && wrapper.register_inputs_open && !wrapper.direct_inputs_incomplete
        && wrapper.raw_register_inputs.contains(&saved) && !wrapper.direct_inputs.contains(&saved)
        && !wrapper.register_inputs.contains(&saved) && !wrapper.register_outputs.contains(&saved), "{wrapper:?}");
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let caller = text.split("fn wrapper(").next().unwrap();
    assert!(caller.contains("return tail_call") && caller.lines().any(|line| {
        line.contains("rbx = ") && !line.contains(" = 0x5:")
    }), "{text}");
}
