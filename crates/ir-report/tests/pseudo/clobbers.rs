#[test]
fn open_receiver_tail_discloses_the_unproved_function_transfer() {
    let text = Fixture::new(&format!("fn @dispatch() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).show(false);
    assert!(text.contains("return tail_call ") && text.contains("frame-ready; open dispatch target (tail transfer assumed under ABI)")
        && !text.contains("frame-verified"), "{text}");
}

#[test]
fn witnessed_returning_clobbers_prevent_saved_lane_tail_certification() {
    let mut fixture = Fixture::new(&format!("fn @dispatch() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x2000:bv64, invoke
invoke:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}"));
    let before = fixture.show(false);
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    write_reg[3, bv64] 5:bv64
    ret
}").unwrap());
    let resident = fixture.show(false);
    fixture.functions.remove(&CALLEE);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_local().outputs = vec![3];
        fixture.edit_machine().local_unresolved = true;
        fixture
    }]);
    let indexed = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(before.contains("return tail_call"), "{before}");
    for text in [resident, indexed] {
        assert!(text.contains("jump_indirect(") && !text.contains("return tail_call"), "{text}");
    }
}

#[test]
fn open_indexed_writes_do_not_override_disclosed_saved_lane_preservation() {
    let fixture = Fixture::new("fn @caller(%out: bv64) -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %result: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %both: bv64 = add %saved, %result
    write_mem[bv64, le, align=1] %out, %both
    ret
}");
    for unknown_call in [true, false] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().outputs = vec![0, 3];
            fixture.edit_transfers().must_write_regs = vec![3];
            fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call, ..Default::default() };
            fixture
        }]);
        let text = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("callee: 0x2000")).expect(&text);
        assert_eq!(call.contains("assumed preserved: rbx"), unknown_call, "{text}");
        assert_eq!(call.contains("(rax, rbx) = "), !unknown_call, "{text}");
        if unknown_call { assert!(call.contains("rax = "), "{text}"); }
    }
}

#[test]
fn resident_open_spill_restore_is_not_a_returning_clobber() {
    let mut fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %result: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %both: bv64 = add %saved, %result
    ret %both
}");
    let template = "fn @partial(%target: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 48:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, %target, done
done:
    write_reg[4, bv64] %sp
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] RESTORE
    write_reg[0, bv64] 9:bv64
    ret
}";
    for (restore, clobber) in [("%restored", false), ("5:bv64", true)] {
        fixture.functions.insert(CALLEE, parse(&template.replace("RESTORE", restore)).unwrap());
        let text = fixture.show(false);
        let call = text.lines().find(|line| line.contains("partial(") && !line.trim_start().starts_with("fn ")).expect(&text);
        assert!(call.contains("arity unproved"), "{text}");
        assert_eq!(call.contains("(rax, rbx) = partial("), clobber, "{text}");
        if !clobber { assert!(call.contains("rax = partial("), "{text}"); }
    }
}

#[test]
fn folded_call_continuation_discloses_the_exact_assumed_saved_lane() {
    let mut fixture = Fixture::new("fn @caller(%skip: bv1) -> bv64 {
entry:
    br_if %skip, done(0:bv64), invoke
invoke:
    %saved: bv64 = read_reg[3, bv64]
    call 0:bv32, 0x2000:bv64, done(%saved)
done(%old: bv64):
    write_reg[0, bv64] %old
    ret %old
}");
    let text = fixture.show(false);
    assert!(text.contains("ABI preservation assumed") && text.contains("bb2(rbx)"), "{text}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(verbose.contains("assumed preserved: rbx"), "{verbose}");
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64) -> () {
entry:
    write_reg[3, bv64] 5:bv64
    call 0:bv32, %target, next
next:
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("read_reg<bv64>(rbx);") && text.contains("bb2(%1)") && !text.lines().any(|line| {
        line.contains("partial(") && line.contains("ABI preservation assumed")
    }), "{text}");
}

#[test]
fn open_call_can_inline_argument_setup_with_only_implicit_forward_demand() {
    let text = Fixture::new("fn @caller(%target: bv64, %next: bv64) -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, %target, invoke
invoke:
    call 0:bv32, %next, done
done:
    ret
}").show(false);
    assert!(text.contains("rdx = 0x9:bv64") && !text.contains("rdx:bv64 = "), "{text}");
}

#[test]
fn callback_observes_producer_outputs_before_overwrite() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    barrier[1]
    write_reg[2, bv64] 0:bv64
    write_reg[17, bv1] 0:bv1
    ret 0:bv64
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
    let text = f.show(false);
    assert!(text.contains("(rdx, cf) = producer(") && text.contains("cf = 0x1;"), "{text}");
}

#[test]
fn indexed_mxcsr_input_preserves_producer_status() {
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
    %state: bv32 = read_reg[23, bv32]
    %sticky: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %sticky
    write_reg[17, bv1] 1:bv1
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    for (barrier, unknown_call, inputs) in [(true, false, vec![]), (false, true, vec![23]), (false, false, vec![23])] {
        let host_observer = barrier || unknown_call;
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().direct_inputs = inputs.clone();
            fixture.edit_local().inputs = inputs;
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer, arch_host_observer: barrier, unknown_call, ..Default::default() };
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.contains("mxcsr = ") && text.lines().any(|line| line.contains("producer(") && line.contains("mxcsr")), "{text}");
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
        assert_eq!(text.contains("rdx = 0x9;"), barrier, "{text}");
        assert_eq!(text.lines().any(|line| line.contains("producer(") && line.contains("rdx")), barrier, "{text}");
        if unknown_call { assert!(text.lines().any(|line| line.contains("sub_3000(") && line.contains("arity unproved")), "{text}"); }
    }
    f.functions.insert(address(0x3000), parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x4000).into();
        fixture.edit_local().inputs = vec![23];
        fixture.edit_local().direct_inputs = vec![23];
        fixture.edit_machine().effects = ir_index::EffectFlags { unknown_call: true, host_observer: true, ..Default::default() };
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("mxcsr = producer(") && text.contains("mxcsr = "), "{text}");
}

#[test]
fn precise_snapshot_binds_a_modeled_write_without_a_register_read() {
    let mut f = Fixture::new("fn @caller(%ptr: bv64) -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %data: bv64 = read_mem[bv64, le, align=1] %ptr
    write_reg[0, bv64] 0:bv64
    ret %data
}");
    f.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 9:bv64
    ret
}").unwrap());
    let text = f.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(text.contains("rax = producer("), "{text}");
    f.functions.insert(ENTRY, parse("fn @caller(%ptr: bv64, %target: bv64) -> bv64 {
entry:
    call 0:bv32, %target, next
next:
    %data: bv64 = read_mem[bv64, le, align=1] %ptr
    write_reg[0, bv64] 0:bv64
    ret %data
}").unwrap());
    f = f.pc(term(0), ENTRY.pc);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]),
    ]);
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, Some(&index));
    assert!(text.contains("rax = indirect("), "{text}");
}

#[test]
fn observed_carry_at_tail_site_binds_the_preceding_producer() {
    let mut f = Fixture::new("fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).unwrap());
    f.functions.insert(address(0x3000), parse("fn @producer() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
    f.functions.insert(address(0x4000), parse("fn @leaf() -> () {
entry:
    ret
}").unwrap());
    f.provenance.entry(CALLEE).or_default().insert(term(1), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &[address(0x4000)]),
    ]);
        fixture
    }]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("cf = producer("), "{text}");
}

#[test]
fn resident_wrapper_forwards_corroborated_returning_clobber() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse("fn @wrapper(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    f.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let leaf = address(0x3000);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(CALLEE.pc, SiteKind::ComputedCall, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper("), "{text}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("rbx = wrapper("), "{text}");
}

#[test]
fn frame_restore_before_call_does_not_hide_a_nested_tail_clobber() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %save: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %save
    write_reg[3, bv64] 5:bv64
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, done
done:
    write_reg[4, bv64] %sp
    ret
}").unwrap());
    let thunk = address(0x3000);
    let leaf = address(0x4000);
    f.functions.insert(thunk, parse(&format!("fn @thunk() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    f.provenance.entry(thunk).or_default().insert(term(0), Arc::from([SourceInst { address: thunk, bytes: [].into() }]));
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = thunk.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(thunk.pc, SiteKind::IndirectJump, &[leaf]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("rbx = wrapper("), "{text}");
}

#[test]
fn host_snapshot_observes_indexed_writes_through_a_resident_wrapper() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().outputs = vec![2];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x4000).into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, arch_host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = wrapper(") && text.lines().any(|line| {
        line.contains("rdx = ") && line.contains("sub_3000(")
    }), "{text}");
}

#[test]
fn returning_clobber_walk_includes_the_path_before_a_preserving_tail() {
    check_returning_clobber_before_tail(true);
}

#[test]
fn returning_clobber_walk_includes_the_path_before_an_open_tail() {
    check_returning_clobber_before_tail(false);
}

fn check_returning_clobber_before_tail(named_tail: bool) {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x3000:bv64, done
done:
    write_reg[4, bv64] %sp
    {TAIL_DISPATCH}
}}")).unwrap());
    let thunk = address(0x3000);
    let clobber = address(0x4000);
    let preserve = address(0x5000);
    f.functions.insert(thunk, parse(&format!("fn @thunk() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    for (owner, block) in [(CALLEE, 1), (thunk, 0)] {
        f.provenance.entry(owner).or_default().insert(term(block), Arc::from([SourceInst { address: owner, bytes: [].into() }]));
    }
    let mut rows = vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = thunk.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(thunk.pc, SiteKind::IndirectJump, &[clobber]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = clobber.into();
            fixture.edit_local().outputs = vec![3];
            fixture
        },
    ];
    if named_tail {
        rows.extend([
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(CALLEE.pc, SiteKind::IndirectJump, &[preserve]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = preserve.into();
                fixture.edit_transfers().preserved = vec![3];
                fixture
            },
        ]);
    }
    let index = observer_index(rows);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper(") && text.contains("jump_indirect("), "{text}");
}

#[test]
fn uncertified_virtual_tail_exposes_the_resident_callees_own_clobber() {
    let mut fixture = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %saved: bv64 = read_reg[3, bv64]
    ret %saved
}");
    fixture.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry:
    write_reg[3, bv64] 5:bv64
    {TAIL_DISPATCH}
}}")).unwrap());
    let leaf = address(0x3000);
    fixture.functions.insert(leaf, parse("fn @leaf() -> () { entry: ret }").unwrap());
    fixture.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst { address: CALLEE, bytes: [].into() }]));
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]),
    ]);
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rbx = wrapper(") && text.contains("jump_indirect(")
        && !text.contains("ABI preservation assumed") && !text.contains("return tail_call"), "{text}");
}

#[test]
fn indexed_leaf_preservation_requires_closed_nonobserving_coverage() {
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %x: bv64 = read_reg[1, bv64]
    ret %x
}");
    for (trap, unmodeled, failure, keeps_entry) in [
        (false, false, false, true), (true, false, false, false),
        (false, true, false, false), (false, false, true, false),
    ] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "target".into();
            fixture.edit_local().unmodeled = unmodeled;
            fixture.edit_transfers().preserved = vec![1];
            fixture.edit_local().machine_returns = 1;
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture.edit_machine().effects = ir_index::EffectFlags { trap, ..Default::default() };
            if let Some(error) = failure.then(|| "failed".into()) { fixture.fixture_failure(error); }
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("entry_rcx: bv64"), keeps_entry, "{text}");
        assert_eq!(text.contains("return (entry_rcx);"), keeps_entry, "{text}");
        assert_eq!(text.lines().any(|line| line.trim_start().starts_with("rcx = ")), !keeps_entry, "{text}");
        if keeps_entry { assert!(text.contains("rest on the matched canonical snapshot"), "{text}"); }
    }
}

#[test]
fn secondary_return_remains_a_lane_even_when_it_feeds_the_primary_result() {
    let abi = Abi { results: &[RegId(0), RegId(2)], ..ABI };
    let body = "fn @callee(%x: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    %secondary: bv64 = xor %x, 0x33:bv64
    %primary: bv64 = add SOURCE, 2:bv64
    write_reg[2, bv64] %secondary
    write_reg[0, bv64] %primary
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}";
    let render = |f: &Fixture| f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    let returns_pair = |text: &str| text.lines().any(|line| {
        line.trim_start().starts_with("return_state { rax: ") && line.contains(", rdx: ")
    });
    for (src, tuple) in [("%secondary", false), ("%x", true)] {
        let text = render(&Fixture::new(&body.replace("SOURCE", src)));
        assert_eq!(returns_pair(&text), tuple, "{text}");
        assert_eq!(text.contains("rdx ="), !tuple, "{text}");
    }
    let indexed_caller = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().calls = vec![
        ir_index::CallEdge { target: ENTRY.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
            reads: Some(vec![0, 2]), location: None, args: vec![] },
    ];
        fixture
    }]);
    let indexed = Fixture::new(&body.replace("SOURCE", "%secondary")).render_abi(
        &PseudoOptions::default(), MemoryContract::Normal, None, Some(&indexed_caller),
        (FrameContract::AbiPrivateLocals, &abi),
    );
    assert!(!returns_pair(&indexed) && indexed.contains("rdx ="), "{indexed}");
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %second: bv64 = read_reg[2, bv64]
    ret %second
}");
    f.functions.insert(CALLEE, parse(&body.replace("SOURCE", "%secondary")).unwrap());
    let text = render(&f);
    assert!(text.contains("rdx = callee(") && returns_pair(&text), "{text}");
    f.functions.insert(ENTRY, parse("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %first: bv64 = read_reg[0, bv64]
    ret %first
}").unwrap());
    let text = render(&f);
    let (_, callee) = text.split_once("fn callee(").unwrap();
    assert!(!text.contains("rdx = callee(") && callee.contains("rdx =") && !returns_pair(callee), "{text}");
}

#[test]
fn candidate_input_keeps_preparation_without_binding_a_preceding_call_result() {
    let f = Fixture::new("fn @chain(%first: bv64, %second: bv64, %out: bv64) -> () {
entry:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, %first, next
next:
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %out, %value
    call 0:bv32, %second, done
done:
    ret
}").pc(term(1), ENTRY.pc + 4);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().direct_inputs = vec![2];
            fixture
        },
    ]);
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = 0x9;"), "{text}");
    assert!(text.lines().any(|line| line.trim_start().starts_with("rax = indirect(0x0:bv32, %0)("))
        && text.contains("indirect(0x0:bv32, %1)(rdx);")
        && !text.contains("(rax, rdx) ="), "{text}");
}

#[test]
fn candidate_host_observer_keeps_writes_without_binding_preceding_output() {
    let producer = address(0x3000);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    for (target, binds_output) in [("%second", false), ("0x2000:bv64", true)] {
        let mut f = Fixture::new(&format!("fn @chain(%second: bv64) -> () {{
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, {target}, done
done:
    ret
}}")).pc(term(1), ENTRY.pc + 4);
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }

    // Resident wrapper calling an unresolved site with a barrier-bearing candidate
    // preserves host visibility and write retention, without binding producer output.
    let wrapper = address(0x4000);
    let wrapper_index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = wrapper.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(wrapper.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
            fixture
        },
    ]);
    for (wrapper_target, binds_output) in [("%cb", false), ("0x2000:bv64", true)] {
        let mut f = Fixture::new("fn @chain(%cb: bv64) -> () {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        f.functions.insert(wrapper, parse(&format!("fn @wrapper(%cb: bv64) -> () {{
entry:
    call 0:bv32, {wrapper_target}, done
done:
    ret
}}")).unwrap());
        f.provenance.entry(wrapper).or_default().insert(
            term(0),
            Arc::from([SourceInst { address: address(wrapper.pc + 4), bytes: [].into() }]),
        );
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&wrapper_index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }

    // Indexed/snapshot wrapper with only an indirect candidate to a barrier-bearing
    // callee likewise preserves visibility & writes without binding producer output.
    for (direct_edge, binds_output) in [(false, false), (true, true)] {
        let snap_index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = wrapper.into();
                fixture.edit_joined().calls = if direct_edge { vec![ir_index::CallEdge {
                    target: CALLEE.into(), kind: ir_index::EdgeKind::Direct, source: wrapper.into(),
                    reads: None, location: None, args: vec![],
                }] } else { vec![] };
                fixture.edit_joined().indirect_sites = (!direct_edge).then(|| vec![
                    observer_site(wrapper.pc + 4, SiteKind::ComputedCall, &[CALLEE]),
                ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags { barrier: true, host_observer: true, ..Default::default() };
                fixture
            },
        ]);
        let mut f = Fixture::new("fn @chain() -> () {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    write_reg[2, bv64] 9:bv64
    call 0:bv32, 0x4000:bv64, done
done:
    ret
}");
        f.functions.insert(producer, parse("fn @producer() -> () {
entry:
    write_reg[0, bv64] 7:bv64
    write_reg[17, bv1] 1:bv1
    ret
}").unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snap_index));
        let chain = text.split("fn producer(").next().unwrap();
        assert!(chain.contains("rdx = 0x9;"), "{chain}");
        assert!(chain.contains("host observes state"), "{chain}");
        assert_eq!(chain.lines().any(|line| line.contains("= producer(")), binds_output, "{chain}");
    }
}
