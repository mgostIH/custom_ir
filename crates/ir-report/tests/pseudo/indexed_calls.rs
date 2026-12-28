#[test]
fn only_policy_compatible_fault_observations_are_host_evidence() {
    let mut fixture = Fixture::new("fn @caller() -> () {
        entry: write_reg[17, bv1] 1:bv1
        call 0:bv32, 0x2000:bv64, done
        done: ret
    }");
    for view in fixture_views(&ABI) {
        fixture.prepare_view(&ABI, view);
        for (frame, memory, mxcsr) in [
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, false),
            (FrameContract::StrictFlatMemory, MemoryContract::Normal, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::PreciseFaults, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, true),
        ] {
            for barrier in [true, false] {
                let mut contract = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
                contract.assumptions.frame = frame;
                contract.assumptions.memory = memory;
                if mxcsr { contract.assumptions.assume_default_mxcsr = ir_index::MxcsrAssumption::DefaultControlsAtOpSites; }
                let index = observer_index_with_semantics(contract, "fault visibility", vec![{
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = CALLEE.into();
                    fixture.edit_machine().effects = ir_index::EffectFlags {
                        barrier, trap: true, host_observer: true, arch_host_observer: true, ..Default::default()
                    };
                    fixture
                }]);
                let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
                let claims_host = barrier || frame == FrameContract::AbiPrivateLocals && memory == MemoryContract::Normal && !mxcsr;
                assert_eq!(text.contains("host observes state"), claims_host, "{text}");
                assert_eq!(text.contains(" = 0x1;"), claims_host, "{text}");
            }
        }
    }
}

#[test]
fn resident_candidate_reads_cross_wrappers_but_not_overwrites() {
    let x86 = Abi { program_counter: Some(RegId(16)), ..ABI };
    for (abi, reg, width) in [(&ABI, ABI.open_call_flags[0].0, 1),
        (&arch_common::abi::AAPCS, arch_common::abi::AAPCS.open_call_flags[0].0, 1), (&x86, 16, 64)] {
        let w = abi.pointer_width.bits();
        for overwrite in [false, true] {
            let mut f = Fixture::new(&format!("fn @root() -> () {{
                entry: write_reg[{reg}, bv{width}] 1:bv{width}
                call 0:bv32, 0x2000:bv{w}, done
                done: ret
            }}"));
            let write = if overwrite { format!("write_reg[{reg}, bv{width}] 0:bv{width}") } else { String::new() };
            f.functions.insert(CALLEE, parse(&format!("fn @wrapper(%target: bv{w}) -> () {{
                entry: {write}
                call 0:bv32, %target, done
                done: ret
            }}")).unwrap());
            let leaf = address(0x2100);
            f.functions.insert(leaf, parse(&format!("fn @reader() -> bv{width} {{
                entry: %f: bv{width} = read_reg[{reg}, bv{width}]\nret %f
            }}")).unwrap());
            f.provenance.insert(CALLEE, ir_core::provenance::Provenance::from([(term(0), Arc::from([SourceInst {
                address: CALLEE, bytes: Box::new([]),
            }]))]));
            let index = graph_index(abi, vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().indirect_sites = Some(vec![observer_site(CALLEE.pc, SiteKind::ComputedCall, &[leaf])]);
                fixture
            }], true);
            for view in fixture_views(abi) {
                f.prepare_view(abi, view);
                for snapshot in [None, Some(&index)] {
                    let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                        (FrameContract::AbiPrivateLocals, abi));
                    let root = text.split_once("fn root(").unwrap().1.split("\n}").next().unwrap();
                    assert_eq!(root.contains(" = 0x1;"), snapshot.is_some() && !overwrite, "{text}");
                    if overwrite && snapshot.is_some() { assert!(text.contains("0x0"), "{text}"); }
                }
            }
        }
    }
}

#[test]
fn returned_lanes_cross_snapshot_wrappers_and_immediate_trampolines_as_possible_only() {
    for abi in [&ABI, &arch_common::abi::AAPCS, &arch_common::abi::O32] {
        let w = abi.pointer_width.bits();
        let (reg, width) = abi.open_call_flags.first().map_or((5, w), |reg| (reg.0, 1));
        for trampoline in [false, true] {
            let mut f = Fixture::new(&format!("fn @root() -> bv{width} {{
                entry: call 0:bv32, 0x2000:bv{w}, done
                done: %f: bv{width} = read_reg[{reg}, bv{width}]\nret %f
            }}")).pc(term(0), ENTRY.pc);
            let bridge = address(0x2100);
            f.functions.insert(bridge, parse(&format!("fn @bridge() -> () {{
                entry: call 0:bv32, 0x2200:bv{w}, done
                done: ret
            }}")).unwrap());
            f.functions.insert(address(0x2200), parse(&format!("fn @producer() -> () {{
                entry: write_reg[{reg}, bv{width}] 1:bv{width}\nret
            }}")).unwrap());
            let row = if trampoline {
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = ENTRY.into();
                    fixture.edit_joined().indirect_sites = Some(vec![
                    observer_site(ENTRY.pc, SiteKind::TrampolineCall, &[bridge]),
                ]);
                    fixture
                }
            } else {
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = CALLEE.into();
                    fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    kind: ir_index::EdgeKind::Direct, ..joined_edge(CALLEE.pc, bridge.into())
                }];
                    fixture
                }
            };
            let matched = graph_index(abi, vec![row.clone()], true);
            let mismatched = graph_index(abi, vec![row], false);
            for view in fixture_views(abi) {
                f.prepare_view(abi, view);
                for snapshot in [None, Some(&matched), Some(&mismatched)] {
                    let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                        (FrameContract::AbiPrivateLocals, abi));
                    let producer = text.split_once("fn producer(").unwrap().1.split("\n}").next().unwrap();
                    assert_eq!(producer.contains(" = 0x1;"), snapshot.is_some(), "{text}");
                    assert!(!text.contains(" = producer("), "{text}");
                }
            }
        }
    }
}

#[test]
fn failed_snapshot_retains_the_call_push_without_asserting_a_callback_only_when_matched() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let mut fixture = Fixture::new("fn @caller() -> () {
        entry:
            %incoming: bv64 = read_reg[4, bv64]
            %push: bv64 = sub %incoming, 8:bv64
            write_mem[bv64, le, align=1] %push, 0x1005:bv64
            write_reg[4, bv64] %push
            write_reg[16, bv64] 0x2000:bv64
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").source(inst(0, 2), 0x1000, &[0xe8, 0xfb, 0xf, 0, 0])
        .source(term(0), 0x1000, &[0xe8, 0xfb, 0xf, 0, 0]);
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.fixture_failure("analysis failed".into());
        fixture
    }]);
    for view in fixture_views(&abi) {
        fixture.prepare_view(&abi, view);
        for snapshot in [None, Some(&index)] {
            let retain = snapshot.is_some() && view == IrView::Canonical;
            let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                (FrameContract::AbiPrivateLocals, &abi));
            assert!(!text.contains("host observes state"), "{text}");
            assert_eq!(text.contains("state-retained: failed-analysis"), retain, "{text}");
            for write in ["0x1005", "rip=", "cf="] {
                assert_eq!(text.contains(write), retain, "{write}: {text}");
            }
            if retain {
                assert!(text.contains("push_return64.le(0x1005);"), "{text}");
                assert!(text.contains("commit {"), "{text}");
            }
        }
    }
}

#[test]
fn indexed_register_proofs_are_not_transferred_to_clean_or_mismatched_views() {
    for preserves in [true, false] {
        let preparation = if preserves { "" } else { "write_reg[1, bv64] 9:bv64" };
        for compatible in [true, false] {
            let mut fixture = Fixture::new(&format!("fn @caller() -> bv64 {{
                entry: {preparation}\ncall 0:bv32, 0x2000:bv64, next
                next: %x: bv64 = read_reg[1, bv64]\nret %x
            }}"));
            let row = {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_local().machine_returns = 1;
                fixture.edit_joined().indirect_sites = Some(vec![]);
                fixture.edit_transfers().preserved = if preserves { vec![1] } else { vec![] };
                fixture.edit_local().outputs = if preserves { vec![] } else { vec![1] };
                fixture.edit_transfers().must_write_regs = if preserves { vec![] } else { vec![1] };
                fixture
            };
            let index = graph_index(&ABI, vec![row], compatible);
            for view in fixture_views(&ABI) {
                fixture.prepare_view(&ABI, view);
                for snapshot in [None, Some(&index)] {
                    let proof = snapshot.is_some() && compatible && view == IrView::Canonical;
                    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot);
                    assert!(!text.contains("host observes state"), "{text}");
                    if preserves {
                        assert_eq!(text.contains("return (entry_rcx);"), proof, "{text}");
                    } else {
                        assert_eq!(text.contains("0x9"), !proof, "{text}");
                    }
                }
            }
        }
    }
}

#[test]
fn compact_image_contract_tracks_numeric_admission_not_dispatch_placement() {
    use ir_index::{ElfPlacement, ImagePlacement, PeLoaderModel, PltGotModel, RelroModel};
    let mut fixture = Fixture::new("fn @leaf() -> () { entry: ret }");
    let elf = |relro| ImagePlacement::Elf64 {
        mode: ElfPlacement::Fixed, load_base: 0, relro, pltgot: PltGotModel::BoundPltMutableResolverSlots,
    };
    let pe = ImagePlacement::Pe32Plus { load_base: 0x1000, loader: PeLoaderModel::BoundIatMutableDelayAndLoaderSlots };
    for placement in [pe, elf(RelroModel::NotAssumed), elf(RelroModel::ProtectedFullPages)] {
        fixture.placement = placement;
        fixture.readonly_contract = ReadonlyContract::LoadBound;
        let text = fixture.show(false);
        assert_eq!(text.contains("PT_LOAD/RELRO"), placement == elf(RelroModel::ProtectedFullPages), "{text}");
        assert_eq!(text.contains("load-bound IAT"), placement == pe, "{text}");
        assert_eq!(text.contains("bound imports immutable"), placement != pe, "{text}");
        for initial_data in [false, true] {
            for relro in [false, true] {
                if relro && placement != elf(RelroModel::ProtectedFullPages) { continue; }
                fixture.readonly_contract = ReadonlyContract::Eval { relro, initial_data };
                let text = fixture.show(false);
                assert!(text.contains("eval immutable mappings only; no synthetic import bytes"), "{text}");
                assert!(!text.contains("load-bound IAT") && !text.contains("bound imports immutable"), "{text}");
                assert_eq!(text.contains("RELRO"), relro, "{text}");
                assert_eq!(text.contains("initial data assumed at entry only"), initial_data, "{text}");
            }
        }
    }
}

#[test]
fn v20_bare_trap_is_not_a_host_observer_but_real_hosts_keep_state() {
    let fixture = indexed_spill_caller();
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let concrete = ir_index::EffectFlags { host_observer: true, arch_host_observer: true, ..Default::default() };
    for (effects, unmodeled, open) in [
        (ir_index::EffectFlags { trap: true, ..Default::default() }, false, false),
        (ir_index::EffectFlags { trap: true, ..concrete }, false, true),
        (ir_index::EffectFlags { barrier: true, ..concrete }, false, true),
        (ir_index::EffectFlags { device_read: true, ..concrete }, false, true),
        (ir_index::EffectFlags { device_write: true, ..concrete }, false, true),
        (ir_index::EffectFlags { trap: true, trap_resumes: true, ..concrete }, false, true),
        (ir_index::EffectFlags { trap: true, unknown_call: true, host_observer: true, ..Default::default() }, false, true),
        (ir_index::EffectFlags { trap: true, host_observer: true, ..Default::default() }, true, true),
    ] {
        let host = effects.arch_host_observer;
        let index = observer_index(vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "indexed_trap_target".into();
            fixture.edit_machine().effects = effects;
            fixture.edit_local().unmodeled = unmodeled;
            fixture.edit_local().unmodeled_here = unmodeled;
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }]);
        for (frame, memory, strict) in [
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, false),
            (FrameContract::StrictFlatMemory, MemoryContract::Normal, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::PreciseFaults, false),
            (FrameContract::AbiPrivateLocals, MemoryContract::Normal, true),
        ] {
            let conservative = frame == FrameContract::StrictFlatMemory || memory != MemoryContract::Normal || strict;
            let text = fixture.render_abi(
                &PseudoOptions { strict, ..PseudoOptions::default() },
                memory, None, Some(&index), (frame, &abi),
            );
            assert_eq!(spill_store_at(&text, "@0x1008"), conservative || host, "{text}");
            let carry = if strict { "write_reg[cf, bv1] 1:bv1;" } else { "cf=0x1:bv1" };
            let pc = if strict { "write_reg[rip, bv64]" } else { "rip=0x1010:bv64" };
            assert_eq!(text.contains(carry), conservative || host, "{text}");
            assert_eq!(text.contains(pc), conservative || host, "{text}");
            if !conservative {
                let call = text.lines().find(|line| line.contains("indexed_trap_target(")).unwrap();
                assert_eq!(call.contains("host observes state"), host, "{text}");
                assert!(!(host && call.contains("state-retained: failed-analysis")), "{text}");
                assert_eq!(call.contains("open call: arity unproved"), open, "{text}");
            }
        }
    }
}

fn indexed_spill_caller() -> Fixture {
    Fixture::new("fn @caller() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %slot: bv64 = add %sp, 16:bv64
    %saved: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %slot, %saved
    %call_sp: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %call_sp
    write_reg[17, bv1] 1:bv1
    write_reg[16, bv64] 4112:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    %restore: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %restore
    %ret: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %ret
}").pc(inst(0, 3), 0x1008)
}

#[test]
fn snapshot_only_relay_cycle_keeps_saved_rbx_and_carry_when_it_reaches_a_barrier() {
    let fixture = indexed_spill_caller();
    let relay = address(0x2100);
    let leaf = address(0x2200);
    for barrier in [false, true] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: relay.into(), kind: ir_index::EdgeKind::Direct, source: CALLEE.into(),
                reads: None, location: None, args: vec![],
            }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = relay.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(relay.pc, SiteKind::ComputedCall, &[CALLEE, leaf]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags { barrier, host_observer: barrier, arch_host_observer: barrier, ..Default::default() };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(spill_store_at(&text, "@0x1008"), barrier, "{text}");
        assert_eq!(text.contains("cf=0x1:bv1"), barrier, "{text}");
    }
}

#[test]
fn record_only_indexed_tail_reaches_a_barrier() {
    let fixture = indexed_spill_caller();
    let leaf = address(0x2200);
    let mut tail = observer_site(CALLEE.pc, SiteKind::IndirectJump, &[leaf]);
    tail.source = None;
    let snapshot = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_joined().indirect_sites = Some(vec![tail]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = leaf.into();
            fixture.edit_machine().effects = ir_index::EffectFlags {
            barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
        };
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&snapshot));
    assert!(spill_store_at(&text, "@0x1008") && text.contains("cf=0x1:bv1"), "{text}");
}

#[test]
fn immediate_call_to_indexed_trampoline_keeps_carry() {
    let source = 0x1010;
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").pc(term(0), source);
    let leaf = address(0x2100);
    for (kind, observes) in [(SiteKind::ComputedCall, false), (SiteKind::TrampolineCall, true)] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(source, kind, &[leaf]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
    }
}

#[test]
fn shared_call_provenance_does_not_supply_fixed_call_arguments() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    br_if %p, taken, skipped
taken:
    call 0:bv32, %target, done
skipped:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}");
    let source = address(0x1010);
    let fixed = address(0x3000);
    let veneer = address(0x4000);
    let bundle = Arc::from([SourceInst { address: source, bytes: [].into() }]);
    fixture.provenance.insert(ENTRY, [(term(1), Arc::clone(&bundle)), (term(2), bundle)].into());
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: fixed.into(), kind: ir_index::EdgeKind::Direct, source: source.into(),
                reads: None, location: None, args: vec![],
            }];
            fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(source.pc, SiteKind::ComputedCall, &[CALLEE]),
                observer_site(source.pc, SiteKind::TrampolineCall, &[veneer]),
            ]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = veneer.into();
            fixture.edit_local().inputs = vec![1];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let computed = text.lines().find(|line| line.contains("indirect(")).unwrap();
    assert!(computed.contains("rdx") && computed.contains("linked-library") && !computed.contains("rcx"), "{text}");
    let fixed = text.lines().find(|line| line.contains("sub_3000(")).unwrap();
    assert!(fixed.contains("sub_3000();") && !fixed.contains("linked-library"), "{text}");
}

#[test]
fn renumbered_computed_call_keeps_indexed_arguments_and_corroboration() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    jump taken
taken:
    call 0:bv32, %target, done
done:
    ret
}").pc(term(1), 0x1010);
    // SMT pruning removes `skipped`, remapping the computed call to block 1.
    let bundle = &fixture.provenance[&ENTRY][&term(1)];
    fixture.discovery = Discovery::default();
    fixture.discovery.insert_standalone(ENTRY, parse("fn @caller(%p: bv1, %target: bv64) -> () {
entry:
    br_if %p, taken, skipped
skipped:
    call 0:bv32, 0x3000:bv64, done
taken:
    call 0:bv32, %target, done
done:
    ret
}").unwrap(), [(term(1), bundle.clone()), (term(2), bundle.clone())].into()).expect("verified fixture");
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().indirect_sites = Some(vec![
            observer_site(0x1010, SiteKind::ComputedCall, &[CALLEE]),
        ]);
            fixture.edit_joined().calls = vec![joined_edge(0x1010, CALLEE.into())];
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let call = text.lines().find(|line| line.contains("indirect(")).unwrap();
    assert!(call.contains("rdx = incoming(rdx)") && call.contains("linked-library")
        && call.contains("corroborated -> 0x2000 table"), "{text}");
}

#[test]
fn renumbered_trampoline_call_keeps_indexed_arguments_and_corroboration() {
    let mut fixture = Fixture::new("fn @caller(%p: bv1) -> () {
entry:
    jump taken
taken:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").pc(term(1), 0x1010);
    use ir_core::provenance::{ExitRole, MachineOrigin, SiteOrigin as Origin};
    let origin = Origin::Original(MachineOrigin { window_address: address(0x1010), original_local_site: term(2), phase: 0 });
    let live = fixture.provenance.get_mut(&ENTRY).unwrap();
    live.set_term_origin(BlockId(1), origin, Some(ExitRole::Call));
    let mut canonical = Provenance::new();
    canonical.copy_site(live, term(1), term(2));
    fixture.discovery = Discovery::default();
    fixture.discovery.insert_standalone(ENTRY, parse("fn @caller(%p: bv1) -> () {
entry:
    br_if %p, taken, skipped
skipped:
    ret
taken:
    call 0:bv32, 0x3000:bv64, done
done:
    ret
}").unwrap(), canonical).expect("verified fixture");
    let index = observer_index(vec![
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_joined().calls = vec![ir_index::CallEdge {
                target: address(0x3000).into(), kind: ir_index::EdgeKind::Direct, source: address(0x1010).into(),
                reads: None, location: None, args: vec![],
            }, joined_edge(0x1010, CALLEE.into())];
            fixture.edit_joined().indirect_sites = Some(vec![observer_site(0x1010, SiteKind::TrampolineCall, &[CALLEE])]);
            fixture
        },
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_local().inputs = vec![2];
            fixture.edit_local().linked_library = true;
            fixture
        },
    ]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    let call = text.lines().find(|line| line.contains("sub_3000(")).unwrap();
    assert!(call.contains("rdx = incoming(rdx)") && call.contains("linked-library")
        && call.contains("corroborated -> 0x2000 table"), "{text}");
}

#[test]
fn immediate_call_to_edge_only_indexed_trampoline_keeps_carry() {
    use ir_index::EdgeKind::{IndirectField, StaticCall};

    let source = address(0x1010);
    let fixture = Fixture::new("fn @caller() -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, 0x2000:bv64, next
        next: ret
    }").pc(term(0), source.pc);
    let leaf = address(0x2100);
    for (kind, has_inventory, observes) in [(StaticCall, false, false), (IndirectField, true, false), (IndirectField, false, true)] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = has_inventory.then(Vec::new);
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: leaf.into(), kind, source: source.into(), reads: None, location: None, args: vec![],
                }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
    }
}

#[test]
fn first_pc_of_an_indirect_call_bundle_matches_indexed_host_observer() {
    let mut fixture = Fixture::new("fn @caller(%target: bv64) -> () {
        entry:
            write_reg[17, bv1] 1:bv1
            call 0:bv32, %target, next
        next: ret
    }");
    fixture.provenance.entry(ENTRY).or_default().insert(term(0), [0x1010, 0x1014].map(|pc| SourceInst {
        address: address(pc), bytes: Box::new([]),
    }).into());
    for (pc, observes) in [(0x1008, false), (0x1010, true), (0x1014, true)] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(pc, SiteKind::ComputedCall, &[CALLEE]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_machine().effects = ir_index::EffectFlags {
                barrier: true, host_observer: true, arch_host_observer: true, ..Default::default()
            };
                fixture
            },
        ]);
        let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("cf = 0x1;"), observes, "{text}");
    }
}
