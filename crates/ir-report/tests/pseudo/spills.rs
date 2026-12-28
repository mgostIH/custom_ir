#[test]
fn receiver_hint_survives_preserving_calls_but_not_overwritten_copies() {
    let fixture = Fixture::new("fn @alias() -> () {
entry:
    %receiver: bv64 = read_reg[1, bv64]
    write_reg[3, bv64] %receiver
    call 0:bv32, 0x2000:bv64, next
next:
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = add %saved, 0x128:bv64
    write_mem[bv64, le, align=1] %slot, 42:bv64
    %other: bv64 = read_reg[2, bv64]
    write_reg[3, bv64] %other
    %changed: bv64 = read_reg[3, bv64]
    %changed_slot: bv64 = add %changed, 0x128:bv64
    write_mem[bv64, le, align=1] %changed_slot, 24:bv64
    ret
}");
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Overlay), None);
    assert_eq!(text.matches("receiver->callback").count(), 1, "{text}");
    assert!(text.contains("= 0x2a:bv64") && text.contains("= 0x18:bv64"), "{text}");
}

#[test]
fn machine_return_uses_abi_result_and_hides_only_proved_private_spill() {
    let fixture = Fixture::new("fn @spill(%value: bv64, %dest: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    write_mem[bv64, le, align=1] %dest, %value
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    write_reg[0, bv64] %value
    indirect_jump 0:bv32, %addr
}").pc(term(0), 0x1010);
    let text = fixture.show(false);
    assert!(text.contains("return %0; // @0x1010") && text.contains("*(bv64*)(%1) = %0"), "{text}");
    assert_eq!(text.matches("*(bv64*)(").count(), 1, "{text}");
    let strict = fixture.show(true);
    assert!(strict.contains("jump_indirect") && strict.matches("*(bv64*)(").count() == 4, "{strict}");
}

#[test]
fn private_spill_restore_stays_when_its_register_is_read_before_return() {
    let text = Fixture::new("fn @observed_restore(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %observed: bv64 = read_reg[3, bv64]
    write_reg[0, bv64] %observed
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}").show(false);
    assert!(text.contains("bv64 local_0 = %2;") && text.contains("rbx = %2;")
        && text.contains("%2: bv64 = read_reg<bv64>(rbx);"), "{text}");
    assert_eq!(text.matches("rbx = ").count(), 2, "{text}");
    assert!(text.contains("return ") && !text.contains("jump_indirect"), "{text}");
}

#[test]
fn copied_return_target_load_stays_visible_without_proved_alignment() {
    for (offset, hidden) in [(9, false), (16, true)] {
        let text = Fixture::new(&format!("fn @copied_return() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %slot: bv64 = sub %sp, {offset}:bv64
    write_mem[bv64, le, align=1] %slot, %addr
    %copy: bv64 = read_mem[bv64, le, align=8] %slot
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %copy
}}")).show(false);
        assert!(text.contains("return;") && !text.contains("jump_indirect"), "{text}");
        assert_eq!(text.contains("le align=8"), !hidden, "{text}");
    }
}

#[test]
fn hoisted_guard_trap_can_observe_private_spill_bytes() {
    for trap in ["trap[2]\n    trap_exit[2]", "trap_exit[2]"] {
        let text = Fixture::new(&format!("fn @guarded_spill(%bad: bv1, %value: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    br_if %bad, fault, done
fault:
    {trap}
done:
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}}")).show(false);
        let (before, after) = text.split_once("require(").unwrap();
        assert!(before.contains("bv64 local_0 ="), "{text}");
        assert!(after.contains("return;"), "{text}");
    }
}

#[test]
fn implicit_fp_trap_can_observe_private_spill_bytes() {
    for (mode, observes_spill) in [(0, false), (7, true)] {
        let text = Fixture::new(&format!("fn @fp_spill(%input: bv32, %value: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %saved
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %answer: bv32, %flags: bv5 = fsqrt[f32, ieee] %input, {mode}:bv3
    write_reg[0, bv32] %answer
    %restored: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restored
    %addr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %addr
}}")).show(false);
        let (before_fp, _) = text.split_once("fsqrt[").unwrap();
        assert_eq!(before_fp.contains("bv64 local_0 ="), observes_spill, "{text}");
    }
}

#[test]
fn nested_host_observers_keep_the_callers_saved_rbx() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    call 0:bv32, 0x2000:bv64, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}").pc(inst(0, 3), 0x1008);
    fixture.functions.insert(CALLEE, parse("fn @relay() -> () {
        entry: indirect_jump 0:bv32, 0x2100:bv64
    }").unwrap());
    for (event, observes) in [("", false), ("barrier[fence]", true),
        ("%v: bv32, %flags: bv5 = fsqrt[f32, ieee] 0:bv32, 7:bv3", false)]
    {
        fixture.functions.insert(address(0x2100), parse(&format!("fn @leaf() -> () {{
            entry: {event}\n ret
        }}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
    }
}

const COMPUTED_SPILL: &str = "fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    %selector: bv64 = read_reg[1, bv64]
    %choice: bv1 = extract[0, bv1] %selector
    %target: bv64 = select %choice, 0x2000:bv64, 0x2100:bv64
    call 0:bv32, %target, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}";

#[test]
fn computed_call_to_resident_host_observer_keeps_saved_rbx() {
    let mut fixture = Fixture::new(COMPUTED_SPILL).pc(inst(0, 3), 0x1008).pc(term(0), 0x1010);
    fixture.functions.insert(CALLEE, parse("fn @plain() -> () { entry: ret }").unwrap());
    for (event, observes) in [("", false), ("barrier[fence]", true)] {
        fixture.functions.insert(address(0x2100), parse(&format!("fn @leaf() -> () {{
            entry: {event}\n ret
        }}")).unwrap());
        let text = fixture.discover().show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
    }
}

fn remapped_computed_spill(source: &str, call_pc: Option<u64>, event: &str) -> Fixture {
    let source = source.replace("entry:", "entry:\n    call 0:bv32, 0x2200:bv64, dispatch\ndispatch:");
    let mut fixture = Fixture::new(&source).pc(inst(1, 3), 0x1008);
    if let Some(pc) = call_pc { fixture = fixture.pc(term(1), pc); }
    for (pc, event) in [(0x2000, ""), (0x2100, event), (0x2200, "")] {
        fixture.functions.insert(address(pc), parse(&format!("fn @leaf() -> () {{ entry: {event}\n ret }}")).unwrap());
    }
    let mut live = fixture.discover();
    let caller = live.functions.get_mut(&ENTRY).unwrap();
    let Term::Call { continuation, .. } = &caller.blocks[0].term else { panic!("missing preceding call") };
    // Model substitution of the first call by a no-op summary, then fuse its continuation.
    caller.blocks[0].term = Term::Jump(continuation.clone());
    let image = ir_passes::ReadOnlyImage::new(&[]).unwrap();
    let input = ir_passes::VerifiedBody::canonical(caller.clone(), live.provenance[&ENTRY].clone()).unwrap();
    let view = ir_passes::canonicalize(input, &image).unwrap();
    assert_eq!(view.terminators[0], BlockId(1));
    let (body, source) = view.transformed.body.into_parts();
    *caller = body;
    let pc = source.get(&term(0)).and_then(|b| b.first()).map(|inst| inst.address);
    assert_eq!(pc, call_pc.map(address));
    live.provenance.insert(ENTRY, source);
    live
}

#[test]
fn remapped_computed_call_keeps_saved_rbx_in_the_canonical_view() {
    let text = remapped_computed_spill(COMPUTED_SPILL, Some(0x1010), "barrier[fence]").show(false);
    assert!(spill_store_at(&text, "@0x1008"), "{text}");
}

#[test]
fn remapped_unsourced_discovery_call_keeps_saved_rbx() {
    for (event, observes) in [("", false), ("barrier[fence]", true)] {
        let text = remapped_computed_spill(COMPUTED_SPILL, None, event).show(false);
        assert_eq!(spill_store_at(&text, "@0x1008"), observes, "{text}");
    }
}

#[test]
fn remapped_unsourced_snapshot_call_keeps_saved_rbx() {
    let source = COMPUTED_SPILL.replace("select %choice, 0x2000:bv64, 0x2100:bv64", "read_reg[2, bv64]");
    let live = remapped_computed_spill(&source, None, "");
    let leaf = address(0x2300);
    for barrier in [false, true] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                block: Some(1), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Param,
                completeness: Completeness::Corroborated, location: None, targets: vec![leaf.into()],
                reason: None, evidence: IndirectEvidence::default(),
            }]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default()
            };
                fixture
            },
        ]);
        let text = live.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(spill_store_at(&text, "@0x1008"), barrier, "{text}");
    }
}

#[test]
fn unsourced_computed_call_keeps_carry_for_edge_only_indexed_observer() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }");
    for barrier in [false, true] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: CALLEE.into(), kind: ir_index::EdgeKind::StaticCall, source: address(0x1080).into(),
                reads: None, location: None, args: vec![],
            }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
    }
}

#[test]
fn snapshot_only_host_observer_keeps_carry_before_call() {
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }");
    for barrier in [false, true] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_target".into();
            fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
    }
}

#[test]
fn computed_call_to_snapshot_only_host_observer_keeps_carry() {
    let source = address(0x1010);
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }").pc(term(0), source.pc);
    let observer = address(0x2100);
    for (records, edges) in [(true, false), (false, true), (true, true)] {
        for barrier in [false, true] {
            let targets = if edges { vec![CALLEE.into()] } else { vec![CALLEE.into(), observer.into()] };
            let index = observer_index(vec![
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = ENTRY.into();
                        fixture.edit_joined().indirect_sites = records.then(|| vec![IndirectRecord {
                            block: Some(0), source: Some(source.into()), kind: SiteKind::ComputedCall,
                            origin: SiteOrigin::Table, completeness: Completeness::Corroborated,
                            location: None, targets, reason: None, evidence: IndirectEvidence::default(),
                        }]);
                        fixture.edit_joined().calls = if edges { vec![ir_index::CallEdge {
                            target: observer.into(), kind: ir_index::EdgeKind::StaticCall, source: source.into(),
                            reads: None, location: None, args: vec![],
                        }] } else { vec![] };
                        fixture
                    },
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = CALLEE.into();
                        fixture
                    },
                    {
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = observer.into();
                        fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
                        fixture
                    },
            ]);
            let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
            assert_eq!(text.contains("cf = 0x1;"), barrier, "{text}");
        }
    }
}
