#[test]
fn exact_indexed_inputs_distinguish_direct_and_speculative_lanes() {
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
    write_reg[1, bv64] 8:bv64
    write_reg[2, bv64] 9:bv64
    write_reg[17, bv1] 1:bv1
    write_reg[20, bv1] 1:bv1
    ret
}").unwrap());
    let consumer = address(0x3000);
    for incomplete in [false, true] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = consumer.into();
            fixture.edit_identity().name = "consumer".into();
            fixture.edit_local().inputs = vec![1, 2, 17, 20];
            fixture.edit_local().direct_inputs = vec![1, 17];
            fixture.edit_local().direct_inputs_incomplete = incomplete;
            fixture
        }]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let output = text.lines().find(|line| line.contains("producer(") && !line.trim_start().starts_with("fn ")).unwrap();
        // Exhaustion can widen direct_inputs to the entire inventory.
        // None of those lanes witnesses an output until collection completes.
        for lane in ["rcx", "cf"] { assert_eq!(output.contains(lane), !incomplete, "{text}"); }
        assert!(!output.contains("rdx") && !output.contains("zf"), "{text}");
        assert!(text.contains("rcx = 0x8;"), "{text}");
        assert!(text.contains("cf = 0x1;"), "{text}");
        assert!(text.contains("zf = 0x1;"), "{text}");
        assert!(text.contains("rdx = 0x9;"), "{text}");
    }
}

#[test]
fn ambiguous_resident_return_does_not_project_continuation_rsp() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2000:bv64, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 16:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %slot
    ret %v
}").source(inst(0, 2), 0x1000, &[0xe8, 0, 0, 0, 0])
        .source(term(0), 0x1000, &[0xe8, 0, 0, 0, 0]);
    f.functions.insert(CALLEE, parse("fn @callee(%choose: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    br_if %choose, short, long
short:
    %a: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %a
    indirect_jump 0:bv32, %pc
long:
    %b: bv64 = add %sp, 24:bv64
    write_reg[4, bv64] %b
    indirect_jump 0:bv32, %pc
}").unwrap());
    let text = f.show(false);
    let caller = text.split("fn callee(").next().unwrap();
    let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp") && !caller.contains("local_"), "{text}");
}

#[test]
fn computed_call_with_adjusting_candidate_keeps_actual_continuation_rsp() {
    let mut f = Fixture::new("fn @caller(%target: bv64) -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1002:bv64
    write_reg[4, bv64] %push
    call 0:bv32, %target, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %sp, 16:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %slot
    ret %v
}").source(inst(0, 2), 0x1000, &[0xff, 0xd0])
        .source(term(0), 0x1000, &[0xff, 0xd0]);
    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    %delta: bv64 = add %sp, 24:bv64
    write_reg[4, bv64] %delta
    indirect_jump 0:bv32, %pc
}").unwrap());
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1000, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture
        },
    ]);
    let base = f.show(false);
    let base_load = base.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(base_load.contains("entry_rsp"), "{base}");
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    let caller = text.split("fn candidate(").next().unwrap();
    let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp") && !caller.contains("local_"), "{text}");

    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x2005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2100:bv64, next
next:
    %sp: bv64 = read_reg[4, bv64]
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}").unwrap());
    for delta in [8, 24] {
        f.functions.insert(address(0x2100), parse(&format!("fn @nested() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %delta: bv64 = add %sp, {delta}:bv64
    write_reg[4, bv64] %delta
    ret
}}")).unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        let caller = text.split("fn candidate(").next().unwrap();
        let load = caller.lines().find(|line| line.contains("= *(")).unwrap();
        assert_eq!(load.contains("entry_rsp"), delta == 8, "{text}");
    }

    f.functions.insert(CALLEE, parse("fn @candidate() -> () {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %return_sp: bv64 = add %incoming, 8:bv64
    write_reg[3, bv64] %return_sp
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x2005:bv64
    write_reg[4, bv64] %push
    call 0:bv32, 0x2100:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    write_reg[4, bv64] %saved
    ret
}").unwrap());
    f.functions.insert(address(0x2100), parse("fn @nested() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %clobber: bv64 = add %sp, 32:bv64
    write_reg[3, bv64] %clobber
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}").unwrap());
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    let load = text.lines().find(|line| line.contains("= *(")).unwrap();
    assert!(load.contains("rsp") && !load.contains("entry_rsp"), "{text}");
}

#[test]
fn computed_candidate_clobber_keeps_continuation_load_through_rbx() {
    let mut f = Fixture::new("fn @caller(%target: bv64) -> bv64 {
entry:
    %incoming: bv64 = read_reg[4, bv64]
    %slot: bv64 = sub %incoming, 16:bv64
    write_reg[3, bv64] %slot
    %push: bv64 = sub %incoming, 8:bv64
    write_mem[bv64, le, align=1] %push, 0x1002:bv64
    write_reg[4, bv64] %push
    call 0:bv32, %target, next
next:
    %addr: bv64 = read_reg[3, bv64]
    %v: bv64 = read_mem[bv64, le, align=1] %addr
    ret %v
}").source(inst(0, 4), 0x1000, &[0xff, 0xd0])
        .source(term(0), 0x1000, &[0xff, 0xd0]);
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1000, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture
        },
    ]);
    for clobber in ["", "write_reg[3, bv64] %sp"] {
        f.functions.insert(CALLEE, parse(&format!("fn @candidate() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    {clobber}
    %delta: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %delta
    ret
}}")).unwrap());
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        let continuation = text.split("indirect(").nth(1).unwrap().split("fn candidate(").next().unwrap();
        assert_eq!(continuation.contains("entry_rsp"), clobber.is_empty(), "{text}");
        if !clobber.is_empty() { assert!(continuation.contains("rbx"), "{text}"); }
    }
}

#[test]
fn wrapper_preserves_possible_flag_without_binding_a_witnessed_output() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    call 0:bv32, 0x2000:bv64, consume
consume:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    f.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    call 0:bv32, 0x2100:bv64, done
done:
    ret
}").unwrap());
    f.functions.insert(address(0x2100), parse("fn @producer() -> () {
entry:
    write_reg[2, bv64] 9:bv64
    write_reg[20, bv1] 1:bv1
    ret
}").unwrap());
    for (compatible, failed, direct) in [
        (true, false, false), (true, false, true), (true, true, false), (false, false, true),
    ] {
        let snapshot = graph_index(&ABI, vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = address(0x3000).into();
            fixture.edit_local().inputs = if failed { vec![] } else { vec![2, 20] };
            fixture.edit_local().direct_inputs = if direct { vec![2, 20] } else { vec![] };
            if let Some(error) = failed.then(|| "lift failed".into()) { fixture.fixture_failure(error); }
            fixture
        }], compatible);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
        for call in ["producer(", "wrapper("] {
            let line = text.lines().find(|line| line.starts_with("    ") && line.contains(call)).unwrap();
            for lane in ["zf", "rdx"] {
                assert_eq!(line.contains(lane), direct && compatible, "{text}");
            }
        }
        assert!(text.contains("zf = 0x1;") && text.contains("rdx = 0x9;"), "{text}");
        assert!(!text.contains("host observes state"), "{text}");
    }
}

#[test]
fn entry_alias_cannot_shadow_architectural_register() {
    struct Collision(std::cell::Cell<usize>);
    impl PresentationOverlay for Collision {
        fn param_name(&self, _: Address, register: &str) -> Option<&str> {
            (register == "rcx").then(|| {
                self.0.set(self.0.get() + 1);
                "rax"
            })
        }
    }
    let f = Fixture::new("fn @caller() -> bv64 {
entry:
    %original: bv64 = read_reg[1, bv64]
    write_reg[0, bv64] 9:bv64
    %new: bv64 = read_reg[0, bv64]
    %out: bv64 = xor %original, %new
    ret %out
}");
    let overlay = Collision(std::cell::Cell::new(0));
    let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);
    assert_eq!(overlay.0.get(), 1, "{text}");
    assert!(text.contains("fn caller(entry_rcx: bv64") && text.contains("entry_rcx"), "{text}");
    assert!(!text.contains("fn caller(rax:"), "{text}");
}

#[test]
fn captured_call_proof_stays_inside_one_comment() {
    let f = Fixture::new("fn @caller(%context: bv32) -> () {
entry:
    %object: bv64 = read_reg[1, bv64]
    %ptr: bv64 = add %object, 0x28:bv64
    %target: bv64 = read_mem[bv64, le, align=8] %ptr
    call %context, %target, done
done:
    ret
}");
    let module = ir_analysis::view::PreparedModule::single(
        ENTRY,
        f.functions[&ENTRY].clone(),
        f.provenance.get(&ENTRY).cloned().unwrap_or_default(),
    )
    .unwrap();
    let body_id = module.bodies[&ENTRY].id();
    let proofs = BTreeMap::from([(ENTRY, ir_report::pseudo::FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ir_report::pseudo::ProofAuthority::sat_smt(
            None,
            ir_report::pseudo::ProofCompleteness::Complete,
            Vec::new(),
        ),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 0))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let options = PseudoOptions { proofs: Some(&proofs), verbose: true, ..Default::default() };
    let (_, text) = f.render_with_body_id(&options, MemoryContract::Normal, Some(&Overlay), None);
    let site = text.lines().find(|line| line.contains("captured context=")).unwrap();
    assert_eq!(site.matches("/*").count(), 1, "{text}");
    assert_eq!(site.matches("*/").count(), 1, "{text}");
    assert!(site.contains("(proved by sat-smt), target="), "{text}");
}

#[test]
fn split_prologue_can_hide_a_save_that_dominates_every_return() {
    let text = Fixture::new("fn @split(%out: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    jump save
save:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    %value: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %out, %value
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %saved
    ret
}").pc(inst(1, 0), ENTRY.pc + 8).show(false);
    assert!(!spill_store_at(&text, "@0x1008"), "{text}");
    assert!(text.contains("Prologue saves and exit restores are implicit for: rbx"), "{text}");
    assert!(text.contains("rbx = 0x4d;"), "{text}");
}

#[test]
fn resuming_guard_binds_the_register_value_captured_before_the_callback() {
    let text = Fixture::new("fn @resume(%bad: bv1) -> bv64 {
entry:
    %saved: bv64 = read_reg[0, bv64]
    %result: bv64 = add %saved, 1:bv64
    br_if %bad, fault, done(%result)
fault:
    trap[7]
    jump done(%result)
done(%value: bv64):
    ret %value
}").show(false);
    let (before, after) = text.split_once("trap[7]();").unwrap();
    assert!(before.contains("%2: bv64 = (rax + 1);"), "{text}");
    assert!(after.contains("return (%2);") && !after.contains("rax:bv64"), "{text}");
}

#[test]
fn shrink_wrapped_restore_cancels_a_child_clobber_before_return() {
    let mut f = Fixture::new("fn @shrink(%slow: bv1) -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, save, fast
save:
    write_mem[bv64, le, align=1] %slot, %old
    call 0:bv32, 0x2000:bv64, restore
restore:
    %changed: bv64 = read_reg[3, bv64]
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %saved
    ret %changed
fast:
    ret 0:bv64
}").pc(inst(1, 0), ENTRY.pc + 8);
    f.functions.insert(CALLEE, parse("fn @child() -> () {
entry:
    write_reg[3, bv64] 77:bv64
    ret
}").unwrap());
    let text = f.show(false);
    assert!(spill_store_at(&text, "@0x1008"), "{text}");
    assert!(text.contains("rbx = child(") && text.contains("rbx = %"), "{text}");

    f.functions.remove(&CALLEE);
    let open = f.show(false);
    assert!(open.contains("open call: arity unproved"), "{open}");
    assert!(spill_store_at(&open, "@0x1008") && open.contains("rbx = %"), "{open}");
}

#[test]
fn caller_observing_saved_lane_keeps_shared_restore_explicit() {
    let mut f = Fixture::new("fn @callee(%slow: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    br_if %slow, save, done(%old)
save:
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[3, bv64] 77:bv64
    %saved: bv64 = read_mem[bv64, le, align=1] %slot
    jump done(%saved)
done(%restore: bv64):
    write_reg[3, bv64] %restore
    ret
}").pc(inst(1, 0), ENTRY.pc + 8);
    assert!(!spill_store_at(&f.show(false), "@0x1008"));
    f.functions.insert(CALLEE, parse("fn @caller() -> bv64 {
entry:
    call 0:bv32, 0x1000:bv64, done
done:
    %value: bv64 = read_reg[3, bv64]
    ret %value
}").unwrap());
    let text = f.show(false);
    assert!(spill_store_at(&text, "@0x1008") && text.contains("rbx = %"), "{text}");
}

#[test]
fn terminating_mxcsr_callback_observes_callee_carry() {
    let mut f = Fixture::new("fn @producer() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    ret
}");
    f.functions.insert(CALLEE, parse("fn @caller() -> () {
entry:
    call 0:bv32, 0x1000:bv64, test
test:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, done, fault
fault:
    trap[fp_control_state]
    trap_exit[fp_control_state]
done:
    ret
}").unwrap());
    let text = f.show(false);
    assert!(text.contains("cf = producer(") && text.contains("cf = 0x1;"), "{text}");
    assert!(text.contains("require_default_mxcsr() else {") && text.contains("trap[fp_control_state]();"), "{text}");
}

#[test]
fn v20_exact_indexed_calls_respect_win64_and_sysv_contracts() {
    let fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    let sysv = Abi {
        name: "sysv", arg_banks: ArgBankLayout::Independent,
        args: &[RegId(7), RegId(6), RegId(2), RegId(1)],
        call_stack_home: 0,
        ..ABI
    };
    for (abi, other, reg, name) in [(&ABI, &sysv, 1, "rcx"), (&sysv, &ABI, 7, "rdi")] {
        let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "x86", abi.name, Default::default());
        semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
        let snapshot = Index {
            header: Header { semantic_contract, ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "callee".into();
                fixture.edit_local().inputs = vec![reg, 17];
                fixture.edit_local().direct_inputs = vec![reg, 17];
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture
            }],
            ..Default::default()
        };
        assert!(CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", other.name).is_err());
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", abi.name).unwrap();
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index),
            (FrameContract::AbiPrivateLocals, abi));
        let call = text.lines().find(|line| line.contains("callee(")).unwrap();
        assert!(call.contains(&format!("{name} = entry_{name}")) && call.contains("cf"), "{text}");
        assert!(!call.contains("arity unproved"), "{text}");
    }
}
