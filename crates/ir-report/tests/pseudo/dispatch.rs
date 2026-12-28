#[test]
fn trap_arm_with_memory_or_io_is_not_rewritten_as_a_guard() {
    let fixture = Fixture::new("fn @fault(%bad: bv1, %ptr: bv64) -> () {
entry:
    br_if %bad, fault, done
fault:
    write_mem[bv8, le, align=1] %ptr, 7:bv8
    trap[2]
    trap_exit[2]
done:
    ret
}");
    let text = fixture.show(false);
    assert!(text.contains("*(bv8*)(%1) = 0x7:bv8") && text.contains("trap_exit[2]"), "{text}");
    assert!(!text.contains("require("), "{text}");
}

#[test]
fn overlays_immutable_strings_and_indirect_index_evidence() {
    let mut fixture = Fixture::new(
        "fn @entry() -> () {
entry:
    %base: bv64 = read_reg[1, bv64]
    %addr: bv64 = add %base, 0x128:bv64
    %f: bv64 = read_mem[bv64, le, align=1] %addr
    write_reg[2, bv64] 0x3000:bv64
    write_mem[bv64, le, align=1] 0x3090:bv64, 0x3008:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    call 0:bv32, %f, done
done:
    ret
}",
    )
    .pc(inst(0, 2), 0x1020)
    .pc(term(0), 0x1040)
    .pc(term(1), 0x1050);
    fixture.functions.insert(CALLEE, parse("fn @callee() -> () {\nentry:\n%a: bv64 = read_reg[2, bv64]\nwrite_reg[0, bv64] %a\nret\n}").unwrap());
    let other = Pc(0, 0x2100);
    let snapshot = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()),
            ..Header::default()
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_identity().name = "entry".into();
                fixture.edit_identity().blocks = 3;
                fixture.edit_identity().ops = 5;
                fixture.edit_joined().calls = vec![ir_index::CallEdge { kind: ir_index::EdgeKind::IndirectField, ..joined_edge(0x1050, other) }];
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                    block: Some(1),
                    source: Some(Pc(0, 0x1050)),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Field,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![other],
                    reason: None,
                    evidence: IndirectEvidence::default(),
                }]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "fixture.dll!?get@Record@@YAXXZ".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_local().inputs = vec![2];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = other;
                fixture.edit_identity().name = "fixture.dll!_ZN6Record7handlerEv".into();
                fixture.edit_identity().blocks = 1;
                fixture
            },
        ],
        ..Index::default()
    };
    let mut bytes = Vec::new();
    snapshot.write(&mut bytes).unwrap();
    let index = CalleeIndex::read(Cursor::new(bytes), DIGEST, "x86", "win64").unwrap();
    let opts = PseudoOptions {
        max_inline_callees: 1,
        ..PseudoOptions::default()
    };
    let text = fixture.render(&opts, MemoryContract::Normal, Some(&Overlay), Some(&index));
    for fragment in [
        "fn named_entry(receiver: bv64",
        "// function comment",
        "receiver->callback /* +0x128:bv64",
        "[analyst note]",
        "global_slot:bv64 /* 0x3090 */",
        "0x3000 /* readonly: \"immutable text\" */",
        "0x3008:bv64 /* .rdata: \"decoded string\" */",
        "Record::get(rdx",
        "@0x1040",
        "corroborated -> Record::handler (0x2100) field",
        "unknown effects",
        "@0x1050",
    ] {
        assert!(text.contains(fragment), "missing {fragment}: {text}");
    }
    let capped = fixture.render(
        &PseudoOptions {
            max_inline_callees: 0,
            ..opts
        },
        MemoryContract::Normal,
        None,
        Some(&index),
    );
    assert!(
        !capped.contains("via modeled calls:") && capped.contains("corroborated -> Record::handler (0x2100)"),
        "{capped}"
    );
    let verbose = fixture.render(
        &PseudoOptions {
            verbose: true,
            max_inline_callees: 0,
            ..opts
        },
        MemoryContract::Normal,
        None,
        Some(&index),
    );
    assert!(
        verbose.contains("via modeled calls: 1: Record::get") && verbose.contains("Record::handler"),
        "{verbose}"
    );
}

#[test]
fn repeated_dispatch_contracts_are_scoped_once_and_strict_keeps_per_site_evidence() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc).pc(term(1), ENTRY.pc + 8);
    let sites = (0..2).map(|i| {
        let mut s = observer_site(ENTRY.pc + i * 8, SiteKind::ComputedCall, &[CALLEE]);
        s.block = Some(i as u32);
        s.evidence.conditions.stack_frame = true;
        s.evidence.conditions.declared_body = true;
        s.reason = Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride);
        s.evidence.boot_memory = Some(ir_index::BootMemory::ImmutablePayload);
        s
    }).collect();
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into()), joined_edge(ENTRY.pc + 8, CALLEE.into())];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "callback".into();
            fixture
        },
    ]);
    let render = |strict| fixture.render(&PseudoOptions { strict, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
    let compact = render(false);
    assert_eq!(compact.matches("corroborated -> callback (0x2000)").count(), 2, "{compact}");
    assert_eq!(compact.matches("found in a row resting on a declared body").count(), 1);
    assert!(compact.find("[frame] ABI-conditional").unwrap() < compact.find("bb0:").unwrap());
    assert_eq!(compact.matches("[frame] [declared-contract]").count(), 2);
    assert_eq!(compact.matches("no_external_runtime_registration_override").count(), 1);
    assert_eq!(compact.matches("immutable_boot_rodata_contract").count(), 1);
    assert_eq!(compact.matches("[boot] [registration]").count(), 2);
    let strict = render(true);
    assert_eq!(strict.matches("corroborated: 1 table targets").count(), 2, "{strict}");
    assert_eq!(strict.matches("found in a row resting on a declared body").count(), 2);
    assert!(!strict.contains("[frame]") && !strict.contains("corroborated ->"));
}

#[test]
fn verbose_exhaustive_singleton_keeps_the_explicit_target_and_context() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let mut record = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    record.completeness = Completeness::Exhaustive;
    record.evidence.derivation = Some(ir_index::TargetDerivation::All);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![record]);
        fixture
    }]);
    let render = |verbose| fixture.render(&PseudoOptions { verbose, ..Default::default() },
        MemoryContract::Normal, None, Some(&index));
    let compact = render(false);
    assert!(compact.contains("exhaustive -> 0x2000 table"), "{compact}");
    let verbose = render(true);
    assert!(verbose.contains("exhaustive: 1 table targets: sub_2000 (0x2000:c0)"), "{verbose}");
}

#[test]
fn trace_only_singleton_is_not_a_static_call_derivation() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let site = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    let trace = ir_index::CallEdge { kind: ir_index::EdgeKind::TraceCall, ..joined_edge(ENTRY.pc, CALLEE.into()) };
    for (calls, supported) in [(vec![trace.clone(), joined_edge(ENTRY.pc + 1, CALLEE.into())], false),
        (vec![trace, joined_edge(ENTRY.pc, CALLEE.into())], true)] {
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = calls;
            fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("corroborated ->"), supported, "{text}");
        assert_eq!(text.contains("no independent static derivation"), !supported, "{text}");
    }
}

#[test]
fn compact_dispatch_partitions_observations_and_scopes_static_premises() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let mut site = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE, address(0x3000)]);
    site.evidence.conditions.stack_frame = true;
    for derived in [false, true] {
        let mut calls: Vec<_> = site.targets.iter().map(|&target| ir_index::CallEdge {
            kind: ir_index::EdgeKind::TraceCall, ..joined_edge(ENTRY.pc, target)
        }).collect();
        if derived { calls.push(joined_edge(ENTRY.pc, CALLEE.into())); }
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = calls;
            fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
            fixture
        }]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        let call = text.lines().find(|line| line.contains("indirect(")).expect("call");
        assert_eq!(text.contains("[frame]"), derived, "{text}");
        assert_eq!(call.contains("corroborated"), derived, "{text}");
        let (proof, observation) = call.split_once("observed: ").expect("separate observation");
        assert_eq!(proof.contains("0x2000"), derived, "{text}");
        assert_eq!(observation.contains("0x2000"), !derived, "{text}");
        assert!(observation.contains("0x3000") && !observation.contains("[frame]"), "{text}");
        let strict = fixture.render(&PseudoOptions { strict: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
        assert!(strict.contains("corroborated: 2 table targets") && !strict.contains("observed: "), "{strict}");
    }
}

#[test]
fn a_jump_certificate_cannot_name_a_call_at_the_same_pc() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    let call = observer_site(ENTRY.pc, SiteKind::ComputedCall, &[CALLEE]);
    let mut jump = observer_site(ENTRY.pc, SiteKind::IndirectJump, &[CALLEE]);
    jump.block = Some(1);
    jump.evidence.derivation = Some(ir_index::TargetDerivation::All);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![call, jump]);
        fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into())];
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("no independent static derivation") && !text.contains("corroborated ->"), "{text}");
}

#[test]
fn compact_unresolved_call_states_its_corroborating_premise() {
    let fixture = Fixture::new("fn @dispatch(%target: bv64) -> () {
entry:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(0), ENTRY.pc);
    for (conditions, premise) in [
        (ir_index::CodePtrConditions { linked_library: true, ..Default::default() }, "linked-library"),
        (ir_index::CodePtrConditions { declared_body: true, ..Default::default() }, "declared-contract"),
    ] {
        let snapshot = Index {
            header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().calls = vec![joined_edge(ENTRY.pc, CALLEE.into())];
                fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                    block: Some(0),
                    source: Some(ENTRY.into()),
                    kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Table,
                    completeness: Completeness::Corroborated,
                    location: Some(0x3090),
                    targets: vec![CALLEE.into()],
                    reason: conditions.linked_library.then_some(IndirectReason::LinkedReadonlyDispatchSlot),
                    evidence: IndirectEvidence {
                        conditions,
                        slot: conditions.linked_library.then_some(ir_index::DispatchSlot { offset: 0, vptr: Some(0) }),
                        linked_table: conditions.linked_library.then_some(0x3090),
                        ..Default::default()
                    },
                }]);
                fixture
            }, {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().inputs = vec![1, 3];
                fixture
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        for verbose in [false, true] {
            let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
            let line = text.lines().find(|line| line.contains("indirect(") && line.contains("(rcx = incoming(rcx), rbx);")).expect(&text);
            assert_eq!(line.matches("/*").count(), 1, "{text}");
            assert_eq!(line.matches("*/").count(), 1, "{text}");
            assert!(line.contains("arity unproved") && line.contains("corroborated -> 0x2000 table")
                && line.contains(premise), "{text}");
            assert_eq!(line.contains("from 0x3090"), verbose, "{text}");
            assert_eq!(line.matches("0x2000").count(), 1, "{text}");
        }
    }
}

#[test]
fn compact_direct_indexed_call_states_its_argument_premises() {
    let mut fixture = Fixture::new("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: ret }");
    fixture.discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
        Ok(fixture.functions.get(&entry).cloned().map(|body| arch_common::Lifted::new(body, Provenance::default(), 1)))
    }, None).unwrap();
    for (declared, premise) in [(true, "declared-contract"), (false, "proved-receipt")] {
        let snapshot = Index {
            header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "indexed_target".into();
                fixture.edit_local().inputs = vec![2];
                fixture.edit_machine().declared = declared;
                fixture.edit_joined().declared_here = declared;
                fixture.edit_local().proved_receipt = !declared;
                fixture.edit_joined().proved_receipt_here = !declared;
                fixture.edit_local().linked_library = true;
                fixture
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert!(text.lines().any(|line| line.contains("indexed_target(rdx = incoming(rdx));")
            && line.contains("snapshot arguments: index ABI/memory")
            && line.contains(premise) && line.contains("linked-library")), "{text}");
    }
}

#[test]
fn resident_unmodeled_callee_keeps_arguments_open() {
    let mut fixture = Fixture::new("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: ret }");
    for body in ["trap_exit[unimplemented]", "trap[unimplemented]\nret"] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @callee() -> () {{ entry: {body} }}")).unwrap());
        let text = fixture.show(false);
        assert!(text.contains("callee(); /* open call: arity unproved; suspected win64"), "{text}");
    }
}

#[test]
fn resident_indexed_call_states_linked_library_premise() {
    let external = address(0x4000);
    let functions: BTreeMap<_, _> = [
        (ENTRY, parse("fn @entry() -> () { entry: call 0:bv32, 0x2000:bv64, next\nnext: call 0:bv32, 0x4000:bv64, done\ndone: ret }").unwrap()),
        (CALLEE, parse("fn @callee() -> () { entry: ret }").unwrap()),
    ].into();
    let discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
        Ok(functions.get(&entry).cloned().map(|body| arch_common::Lifted::new(body, Provenance::default(), 1)))
    }, None).unwrap();
    let fixture = Fixture { functions, provenance: BTreeMap::new(), discovery,
        view: IrView::Canonical, placement: ir_index::ImagePlacement::Unmapped, readonly_contract: ReadonlyContract::Supplied };
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()), ..Header::default() },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "indexed_callee".into();
                fixture.edit_local().inputs = vec![2];
                fixture.edit_local().linked_library = true;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = external.into();
                fixture.edit_identity().name = "external".into();
                fixture.edit_local().linked_library = true;
                fixture
            },
        ],
        ..Index::default()
    };
    let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "x86", "win64").unwrap();
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.contains("indexed_callee();"), "{text}");
    assert!(text.contains("linked-library premise:") && !text.contains("indexed callee 0x4000"), "{text}");
    let verbose = fixture.render(&PseudoOptions { verbose: true, ..Default::default() }, MemoryContract::Normal, None, Some(&index));
    let (listing, external) = verbose.split_once("indexed callee 0x4000").unwrap();
    assert!(listing.contains("linked-library premise:"), "{text}");
    assert!(external.contains("linked-library premise:"), "{text}");
}

#[test]
fn callback_and_vtable_spelling_keep_captured_loads_and_strict_dereferences() {
    let fixture = Fixture::new(
        "fn @dispatches() -> () {
entry:
    %receiver: bv64 = read_reg[1, bv64]
    %member: bv64 = add %receiver, 0x28:bv64
    %callback: bv64 = read_mem[bv64, be, align=8] %member
    %vptr: bv64 = add %receiver, 0x10:bv64
    %table: bv64 = read_mem[bv64, le, align=8] %vptr
    %slot: bv64 = add %table, 0x58:bv64
    %method: bv64 = read_mem[bv64, le, align=8] %slot
    call 0:bv32, %callback, next
next:
    call 0:bv32, %method, done
done:
    ret
}",
    )
    .pc(inst(0, 2), 0x1010)
    .pc(inst(0, 6), 0x1020)
    .pc(term(0), 0x1030)
    .pc(term(1), 0x1040);
    let pretty = fixture.show(false);
    assert!(
        pretty.contains("entry_rcx->field_28 /* be align=8 */") && !pretty.contains("(Retypd)"),
        "{pretty}"
    );
    assert!(pretty.contains("be align=8 */; // @0x1010"), "{pretty}");
    assert!(
        pretty.contains("%2(rcx = entry_rcx); /* [O,U]; captured dispatch: entry_rcx->field_28"),
        "{pretty}"
    );
    assert!(
        pretty.contains("%6(); /* [O,U]; captured dispatch: entry_rcx->vtable_10->slot_58"),
        "{pretty}"
    );
    assert!(
        pretty.find("@0x1020").unwrap() < pretty.find("@0x1030").unwrap(),
        "{pretty}"
    );
    let strict = fixture.show(true);
    assert_eq!(strict.matches("*(bv64*)(").count(), 3, "{strict}");
    assert_eq!(strict.matches("indirect(").count(), 2, "{strict}");
    assert!(
        !strict.contains("->field_") && !strict.contains("->vtable_"),
        "{strict}"
    );
}
