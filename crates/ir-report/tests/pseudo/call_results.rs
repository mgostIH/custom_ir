#[test]
fn retained_call_push_rejects_modified_ret_or_unusual_delta() {
    let build = |ret_pc: u64, delta: u64, prefix_write: &str, push_prov: bool, sp_prov: Option<u64>| {
        let mut fixture = Fixture::new(&format!("fn @caller() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    {prefix_write}
    %next: bv64 = sub %sp, {delta}:bv64
    write_mem[bv64, le, align=1] %next, {ret_pc:#x}:bv64
    write_reg[4, bv64] %next
    write_reg[16, bv64] 0x2000:bv64
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}}"));
        let push_idx = usize::from(!prefix_write.is_empty()) + 2;
        let source = SourceInst { address: address(0x1000), bytes: Box::from([0xe8, 0, 0, 0, 0]) };
        let prov = fixture.provenance.entry(ENTRY).or_default();
        if push_prov {
            prov.insert(Site::Inst(BlockId(0), push_idx), Arc::from([source.clone()]));
        }
        if let Some(sp_pc) = sp_prov {
            prov.insert(Site::Inst(BlockId(0), push_idx + 1), Arc::from([SourceInst { address: address(sp_pc), bytes: Box::from([0x48, 0x83, 0xec, 0x08]) }]));
        }
        prov.insert(Site::Term(BlockId(0)), Arc::from([source]));
        fixture
    };
    let mut row = PublishedSummary::fixture();
    row.edit_identity().entry = CALLEE.into();
    row.fixture_failure("analysis failed".into());
    let index = observer_index(vec![row]);

    let fixture = build(0x1005, 8, "", true, None);
    let exact = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(exact.contains("push_return64.le(0x1005);"), "{exact}");
    assert!(exact.contains("*(bvN*)(sp - N/8) = ret; sp -= N/8"), "{exact}");
    assert!(exact.contains("commit {"), "{exact}");
    assert!(exact.contains("state-retained: failed-analysis"), "{exact}");

    let overlay = anchored_locals::overlay(vec![anchored_locals::local(-8, "saved_return")]);
    let annotated = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), Some(&index));
    assert!(annotated.contains("push_return64.le(0x1005);"), "{annotated}");
    assert!(annotated.contains("saved_return [overlay:analyst]; orphaned (AmbiguousDerived)"), "{annotated}");
    assert!(!annotated.contains("// local_N:"), "{annotated}");
    // With summaries disabled the same slot really is visible.
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() },
        MemoryContract::Normal, Some(&overlay), Some(&index));
    assert!(verbose.contains("saved_return [overlay:analyst]; remapped") && verbose.contains("bv64 saved_return = "), "{verbose}");
    let strict = PseudoOptions { strict: true, ..Default::default() };
    assert_eq!(fixture.render(&strict, MemoryContract::Normal, Some(&overlay), Some(&index)),
        fixture.render(&strict, MemoryContract::Normal, None, Some(&index)));

    let bad_ret = build(0x1006, 8, "", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!bad_ret.contains("push_return64.le("), "{bad_ret}");
    assert!(bad_ret.contains("0x1006"), "{bad_ret}");

    let bad_delta = build(0x1005, 16, "", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!bad_delta.contains("push_return64.le("), "{bad_delta}");
    assert!(bad_delta.contains("0x1005"), "{bad_delta}");

    // A write preceding the push that reads pre-push SP must stay before push_return64.le.
    let pre_write = build(0x1005, 8, "write_reg[1, bv64] %sp", true, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let push_pos = pre_write.find("push_return64.le(0x1005);").unwrap_or_else(|| panic!("{pre_write}"));
    let rcx_pos = pre_write.find("rcx = ").unwrap_or_else(|| panic!("{pre_write}"));
    assert!(rcx_pos < push_pos, "write before push moved past push_return64.le:\n{pre_write}");

    // Missing push provenance or distinct SP-write provenance must reject push collapsing.
    let no_prov = build(0x1005, 8, "", false, None).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!no_prov.contains("push_return64.le("), "{no_prov}");
    let split_prov = build(0x1005, 8, "", true, Some(0x0ff8)).render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!split_prov.contains("push_return64.le("), "{split_prov}");

    // PreciseFaults retention must be labeled as a contract reason, not failed-analysis.
    let precise = build(0x1005, 8, "", true, None).render(&PseudoOptions::default(), MemoryContract::PreciseFaults, None, None);
    assert!(precise.contains("state-retained: contract"), "{precise}");
    assert!(!precise.contains("state-retained: failed-analysis"), "{precise}");
    assert!(precise.contains("*(bvN*)(sp - N/8) = ret; sp -= N/8"), "{precise}");

    // An intervening memory read between push store and SP write rejects push collapsing.
    let mut mem_between = Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %next: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %next, 0x1005:bv64
    %obs: bv64 = read_mem[bv64, le, align=1] %next
    write_reg[4, bv64] %next
    write_reg[1, bv64] %obs
    write_reg[16, bv64] 0x2000:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    let source = SourceInst { address: address(0x1000), bytes: Box::from([0xe8, 0, 0, 0, 0]) };
    let prov = mem_between.provenance.entry(ENTRY).or_default();
    prov.insert(Site::Inst(BlockId(0), 2), Arc::from([source.clone()]));
    prov.insert(Site::Term(BlockId(0)), Arc::from([source]));
    let mem_text = mem_between.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(!mem_text.contains("push_return64.le("), "{mem_text}");
    assert!(mem_text.contains("0x1005"), "{mem_text}");
}

#[test]
fn nonresident_unsourced_indirect_candidate_keeps_mxcsr_sticky_write() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    call 0:bv32, %target, done
done:
    ret
}");
    let mut caller_row = PublishedSummary::fixture();
    caller_row.edit_identity().entry = ENTRY.into();
    caller_row.edit_joined().calls.push(ir_index::CallEdge {
        target: CALLEE.into(),
        kind: ir_index::EdgeKind::IndirectField,
        source: ENTRY.into(),
        reads: None,
        location: None,
        args: Vec::new(),
    });
    let mut callee_row = PublishedSummary::fixture();
    callee_row.edit_identity().entry = CALLEE.into();
    callee_row.edit_local().inputs = vec![23];
    let index = observer_index(vec![caller_row, callee_row]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("mxcsr = "), "expected sticky write kept for nonresident unsourced candidate:\n{text}");
    assert!(!text.contains("MXCSR sticky writes: 1 elided"), "{text}");
}

#[test]
fn known_callee_keeps_stack_pointer_when_returned_as_data() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @capture() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    ret %sp
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("capture(rsp);") && !text.contains("open call: arity unproved"), "{text}");

    fixture.functions.insert(CALLEE, parse("fn @frame_only() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %post: bv64, %carry: bv1, %overflow: bv1 = adc %sp, 8:bv64, 0:bv1
    write_reg[4, bv64] %post
    write_reg[17, bv1] %carry
    indirect_jump 0:bv32, %retaddr
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("frame_only();"), "{text}");
}

#[test]
fn semantic_stack_port_flows_through_a_known_wrapper() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap());
    fixture.functions.insert(address(0x3000), parse("fn @capture() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    ret %sp
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("wrapper(rsp);") && text.contains("capture(rsp);"), "{text}");
}

#[test]
fn corroborated_argument_snapshot_discloses_target_contracts_in_both_modes() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE, address(0x3000)]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![1];
            fixture.edit_joined().declared_here = true;
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_joined().proved_receipt_here = true;
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    for verbose in [false, true] {
        let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("rcx = incoming(rcx), rdx = incoming(rdx)")
            && line.contains("snapshot arguments: index ABI/memory; declared-contract; proved-receipt; linked-library")), "{text}");
    }
}

#[test]
fn partial_resident_callee_keeps_its_witnessed_non_abi_argument() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[0, bv64] 9:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @partial(%target: bv64, %dest: bv64) -> () {
entry:
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %dest, %value
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("partial(rax = 0x9:bv64);") && text.lines().any(|line| {
        line.contains("partial(rax") && line.contains("open call: arity unproved")
    }), "{text}");
}

#[test]
fn indexed_consumer_input_keeps_the_producer_register_write() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    ret
}").unwrap());
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x3000).into();
        fixture.edit_local().inputs = vec![2];
        fixture.edit_local().direct_inputs = vec![2];
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("rdx = producer();") && text.contains("rdx = 0x9;"), "{text}");
}

#[test]
fn corroborated_dynamic_tails_forward_all_observed_register_returns() {
    let mut fixture = Fixture::new("fn @caller(%dest: bv64) -> bv1 {
entry:
    call 0:bv32, 0x2000:bv64, done
done:
    %state: bv32 = read_reg[23, bv32]
    write_mem[bv32, le, align=1] %dest, %state
    %data: bv64 = read_reg[2, bv64]
    write_mem[bv64, le, align=1] %dest, %data
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}");
    fixture.functions.insert(CALLEE, parse(&format!("fn @dispatch() -> () {{\nentry:\n{TAIL_DISPATCH}\n}}")).unwrap());
    fixture.provenance.entry(CALLEE).or_default().insert(term(0), Arc::from([SourceInst {
        address: CALLEE, bytes: [].into(),
    }]));
    let targets = [address(0x3000), address(0x4000)];
    for (target, val) in targets.into_iter().zip([9, 10]) {
        fixture.functions.insert(target, parse(&format!("fn @producer() -> () {{
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    write_reg[2, bv64] {val}:bv64
    write_reg[17, bv1] 1:bv1
    ret
}}")).unwrap());
    }
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(CALLEE.pc, SiteKind::IndirectJump, &targets),
    ]);
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("return tail_call") && text.contains("open dispatch target (tail transfer assumed under ABI)"), "{text}");
    assert!(text.contains("rdx = 0x9;") && text.contains("rdx = 0xa;"), "{text}");
    assert_eq!(text.matches("cf = 0x1;").count(), 2, "{text}");
    assert_eq!(text.matches("mxcsr = ").count(), 2, "{text}");
}

#[test]
fn precise_load_observes_open_call_result_before_overwrite() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %addr: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    %loaded: bv64 = read_mem[bv64, le, align=1] %addr
    write_reg[0, bv64] %loaded
    %value: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %addr, %value
    ret
}");
    for (memory, live) in [(MemoryContract::Normal, false), (MemoryContract::PreciseFaults, true)] {
        let text = fixture.render(&PseudoOptions::default(), memory, None, None);
        let call = text.lines().find(|line| line.contains("open call: arity unproved")).expect(&text);
        assert_eq!(call.split(" = indirect").next().unwrap().contains("rax"), live, "{text}");
    }
}

#[test]
fn mxcsr_status_survives_local_and_interprocedural_snapshot_callbacks() {
    for (callback, observes) in [
        ("barrier[1]\n    ret", true),
        ("%fp: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, 7:bv3\n    write_reg[0, bv32] %fp\n    ret", true),
        ("%fp: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, 0:bv3\n    write_reg[0, bv32] %fp\n    ret", false),
        ("%mask: bv64 = and %ptr, 15:bv64\n    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, done
fault:
    trap[2]
    jump done
done:
    ret", true),
        ("%mask: bv64 = and %ptr, 15:bv64\n    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, done
fault:
    trap_exit[2]
done:
    ret", false),
    ] {
        let sticky = "%state: bv32 = read_reg[23, bv32]\n    %merged: bv32 = or %state, 1:bv32\n    write_reg[23, bv32] %merged";
        for nested in [false, true] {
            let mut fixture = Fixture::new(&format!("fn @caller(%ptr: bv64, %input: bv32) -> () {{
entry:
    {}
    {callback}
}}", if nested { "call 0:bv32, 0x2000:bv64, next\nnext:" } else { sticky }));
            if nested {
                fixture.functions.insert(CALLEE, parse(&format!("fn @producer() -> () {{\nentry:\n    {sticky}\n    ret\n}}")).unwrap());
            }
            let text = fixture.show(false);
            // A bare exit observes local reaching commits but does not
            // introduce a host callback across the call boundary.
            let local_exit = !nested && callback.contains("trap_exit[2]");
            assert_eq!(text.contains("mxcsr = "), observes || local_exit, "{text}");
            if callback.contains("fault:") { assert!(text.contains("require_aligned"), "{text}"); }
        }
    }
}

#[test]
fn resuming_guard_cannot_prove_an_open_argument_is_untouched_entry_state() {
    let text = Fixture::new("fn @caller(%ptr: bv64, %target: bv64) -> () {
entry:
    %mask: bv64 = and %ptr, 15:bv64
    %bad: bv1 = ne %mask, 0:bv64
    br_if %bad, fault, invoke
fault:
    trap[2]
    jump invoke
invoke:
    write_reg[2, bv64] 1:bv64
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("require_aligned") && text.contains("rdx = 0x1:bv64")
        && !text.contains("rcx = entry_rcx"), "{text}");
}
