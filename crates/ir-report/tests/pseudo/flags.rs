#[test]
fn return_flags_follow_live_callers_and_strict_flat_snapshot_reads() {
    let mut fixture = Fixture::new(
        "fn @callee() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    write_reg[18, bv1] 1:bv1
    write_reg[20, bv1] 1:bv1
    write_reg[21, bv1] 1:bv1
    ret
}",
    );
    let caller = "fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x1000:bv64, next
next:
    %flag: bv1 = read_reg[20, bv1]
    ret %flag
}";
    let snapshot = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default()),
            ..Header::default()
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_identity().name = "callee".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 4;
                fixture.edit_local().outputs = vec![21];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = CALLEE.into();
                fixture.edit_identity().name = "caller".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 1;
                fixture.edit_joined().calls = vec![ir_index::CallEdge {
                    target: ENTRY.into(),
                    kind: ir_index::EdgeKind::Direct,
                    source: CALLEE.into(),
                    reads: Some(vec![17]),
                    location: None,
                    args: vec![],
                }];
                fixture
            },
        ],
        ..Index::default()
    };
    let mut bytes = Vec::new();
    snapshot.write(&mut bytes).unwrap();
    let index = CalleeIndex::read(Cursor::new(bytes), DIGEST, "x86", "win64").unwrap();
    let text = fixture.render_frame(
        &PseudoOptions::default(),
        MemoryContract::Normal,
        None,
        Some(&index),
        FrameContract::StrictFlatMemory,
    );
    for flag in ["cf", "sf"] {
        assert!(text.contains(&format!("{flag} = ")), "{text}");
    }
    assert!(
        !text.contains("pf = ") && !text.contains("zf = "),
        "{text}"
    );
    assert!(
        text.contains("ABI-dead flags elided (assumes ABI-conforming callers)"),
        "{text}"
    );
    fixture.functions.insert(CALLEE, parse(caller).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf = 0x1;") && text.contains("zf = callee();"), "{text}");
}

#[test]
fn caller_snapshots_observe_return_flags_before_overwrite() {
    let mut fixture = Fixture::new("fn @callee() -> () {
entry:
    write_reg[20, bv1] 1:bv1
    ret
}");
    for continuation in [
        "device_write[3, bv32] 1:bv32\n    ret",
        "barrier[fence]\n    ret",
        "trap[2]\n    ret",
        "trap_exit[unimplemented]",
        "ret",
    ] {
        fixture.functions.insert(CALLEE, parse(&format!("fn @caller() -> () {{
entry:
    call 0:bv32, 0x1000:bv64, next
next:
    {continuation}
}}")).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("zf = 0x1;"), continuation != "ret", "{text}");
    }
}

#[test]
fn resident_callee_host_events_observe_incoming_flags() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[17, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}");
    let barrier = "fn @barrier() -> () { entry: barrier[fence]\nret }";
    let wrapper = "fn @wrapper() -> () { entry: call 0:bv32, 0x3000:bv64, next\nnext: ret }";
    let leaf = address(0x3000);
    for (callee_body, leaf_body, observes_flags) in [
        (barrier, None, true),
        ("fn @terminal_fault() -> () { entry: trap[4]\ntrap_exit[4] }", None, false),
        (wrapper, Some(barrier), true),
        (wrapper, Some("fn @recursive() -> () {
entry:
    barrier[fence]
    call 0:bv32, 0x2000:bv64, next
next:
    ret
}"), true),
        (wrapper, Some("fn @quiet() -> () { entry: ret }"), false),
    ] {
        fixture.functions.insert(CALLEE, parse(callee_body).unwrap());
        if let Some(body) = leaf_body {
            fixture.functions.insert(leaf, parse(body).unwrap());
        }
        let text = fixture.show(false);
        assert_eq!(text.contains("cf = 0x1;"), observes_flags, "{text}");
    }
}

#[test]
fn open_calls_do_not_export_volatile_flag_writes_from_possible_callees() {
    let mut fixture = Fixture::new(
        "fn @caller(%target: bv64) -> bv1 {
entry:
    call 0:bv32, %target, next
next:
    jump read
read:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    for (entry, bit) in [(CALLEE, 0), (address(0x3000), 1)] {
        fixture.functions.insert(
            entry,
            parse(&format!(
                "fn @candidate() -> () {{
entry:
    write_reg[17, bv1] {bit}:bv1
    write_reg[20, bv1] 1:bv1
    ret
}}"
            ))
            .unwrap(),
        );
    }
    let text = fixture.show(false);
    assert!(!text.contains("cf:bv1 = ") && !text.contains("zf:bv1 = "), "{text}");
    assert!(text.contains("cf = indirect(") && text.contains("read_reg<bv1>(cf)"), "{text}");
}

#[test]
fn observed_flags_follow_resolved_tail_transfers() {
    let mut fixture = Fixture::new(
        "fn @caller() -> bv1 {
entry:
    call 0:bv32, 0x5000:bv64, next
next:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    for (entry, body) in [
        (
            0x5000,
            "fn @outer() -> () {\nentry:\nindirect_jump 0:bv32, 0x4000:bv64\n}",
        ),
        (
            0x2000,
            "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 1:bv1\nret\n}",
        ),
        (
            0x3000,
            "fn @unrelated() -> () {\nentry:\nwrite_reg[17, bv1] 0:bv1\nret\n}",
        ),
    ] {
        fixture
            .functions
            .insert(address(entry), parse(body).unwrap());
    }
    for load in ["%target: bv64 = const 0x2000", "%target: bv64 = read_reg[1, bv64]"] {
        fixture.functions.insert(
            address(0x4000),
            parse(&format!(
                "fn @inner() -> () {{
entry:
    {load}
    indirect_jump 0:bv32, %target
}}"
            ))
            .unwrap(),
        );
        let text = fixture.show(false);
        assert_eq!(text.contains("cf = 0x1;"), load.contains("const"), "{text}");
        assert!(!text.contains("cf:bv1 = 0x0:bv1;"), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn return_flag_propagation_stops_at_continuation_overwrites() {
    let mut fixture = Fixture::new(
        "fn @observer() -> bv1 {
entry:
    call 0:bv32, 0x3000:bv64, next
next:
    %carry: bv1 = read_reg[17, bv1]
    ret %carry
}",
    );
    fixture.functions.insert(CALLEE, parse(
        "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 1:bv1\nret\n}",
    ).unwrap());
    for (setup, target, overwrite) in [
        ("", "0x2000:bv64", ""),
        ("%target: bv64 = read_reg[1, bv64]", "%target", ""),
        ("", "0x2000:bv64", "write_reg[17, bv1] 0:bv1"),
        ("%target: bv64 = read_reg[1, bv64]", "%target", "write_reg[17, bv1] 0:bv1"),
    ] {
        fixture.functions.insert(address(0x3000), parse(&format!(
            "fn @wrapper() -> () {{
entry:
    {setup}
    call 0:bv32, {target}, next
next:
    jump done
done:
    {overwrite}
    ret
}}",
        )).unwrap());
        let text = fixture.show(false);
        assert_eq!(text.contains("cf = 0x1;"), setup.is_empty() && overwrite.is_empty(), "{text}");
        assert_eq!(text.contains("cf = leaf();"), setup.is_empty() && overwrite.is_empty(), "{text}");
        assert!(!text.contains("zf:bv1 = "), "{text}");
    }
}

#[test]
fn known_later_call_reads_keep_the_producers_flag_output() {
    let mut fixture = Fixture::new("fn @initial() -> () {\nentry:\nret\n}");
    fixture.functions.insert(CALLEE, parse(
        "fn @producer() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nret\n}",
    ).unwrap());
    fixture.functions.insert(address(0x3000), parse(
        "fn @consumer() -> bv1 {\nentry:\n%carry: bv1 = read_reg[17, bv1]\nret %carry\n}",
    ).unwrap());
    for (setup, target, overwrite) in [
        ("", "0x3000:bv64", ""),
        ("%target: bv64 = read_reg[1, bv64]", "%target", ""),
        ("", "0x3000:bv64", "write_reg[17, bv1] 0:bv1"),
        ("%target: bv64 = read_reg[1, bv64]", "%target", "write_reg[17, bv1] 0:bv1"),
    ] {
        fixture.functions.insert(ENTRY, parse(&format!(
            "fn @chain() -> () {{
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    {overwrite}
    jump use_flag
use_flag:
    {setup}
    call 0:bv32, {target}, done
done:
    ret
}}",
        )).unwrap());
        let text = fixture.show(false);
        let observed = setup.is_empty() && overwrite.is_empty();
        assert_eq!(text.contains("cf = 0x1;"), observed, "{text}");
        assert_eq!(text.contains("cf = producer();"), observed, "{text}");
    }
}

#[test]
fn linked_tail_transfers_keep_the_flag_the_caller_reads() {
    let mut fixture = Fixture::new(
        "fn @observer() -> bv1 {
entry:
    call 0:bv32, 0x4000:bv64, next
next:
    %zero: bv1 = read_reg[20, bv1]
    ret %zero
}",
    );
    fixture.functions.insert(address(0x4000), parse(
        "fn @outer() -> () {\nentry:\nindirect_jump 0:bv32, 0x3000:bv64\n}",
    ).unwrap());
    fixture.functions.insert(address(0x3000), parse(
        "fn @linked_tail() -> () {\nentry:\ncall 0:bv32, 0x2000:bv64, resume\nresume:\nret\n}",
    ).unwrap());
    let bundle: Arc<[SourceInst]> = Arc::from([SourceInst {
        address: address(0x3000),
        bytes: Box::from([0xeb, 0]),
    }]);
    fixture.provenance.insert(address(0x3000), ir_core::provenance::Provenance::from([(term(0), bundle.clone()), (term(1), bundle)]));
    fixture.functions.insert(CALLEE, parse(
        "fn @leaf() -> () {\nentry:\nwrite_reg[17, bv1] 1:bv1\nwrite_reg[20, bv1] 0:bv1\nret\n}",
    ).unwrap());
    let text = fixture.show(false);
    assert!(text.contains("zf = 0x0;") && text.contains("zf = outer();"), "{text}");
    assert!(!text.contains("cf:bv1 = "), "{text}");
}

#[test]
fn mxcsr_guard_uses_capture_after_register_write_or_unknown_call() {
    for change in [
        "write_reg[23, bv32] 0x1f80:bv32",
        "call 0:bv32, 0x2000:bv64, check\ncheck:",
    ] {
        let fixture = Fixture::new(&format!(
            "fn @mxcsr_guard() -> () {{
entry:
    %state: bv32 = read_reg[23, bv32]
    {change}
    %controls: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %controls, 0x1f80:bv32
    br_if %ok, done, bad
bad:
    trap_exit[fp_control_state]
done:
    ret
}}"
        ));
        let text = fixture.show(false);
        assert!(
            text.contains("require_default_mxcsr(%0); // fp_control_state (exits)"),
            "{text}"
        );
    }
}

#[test]
fn dispatch_inlines_only_without_intervening_clobbers() {
    for (setup, capture, shape) in [
        ("", 2, "field_28"),
        (
            "%slot: bv64 = add %target, 0x58:bv64\n%target2: bv64 = read_mem[bv64, le, align=8] %slot",
            4,
            "vtable_28->slot_58",
        ),
    ] {
        let target = if setup.is_empty() {
            "%target"
        } else {
            "%target2"
        };
        for change in [
            "",
            "write_mem[bv64, le, align=8] %addr, 0:bv64",
            "device_write[3, bv64] 0:bv64",
            "barrier[fence]",
            "write_reg[1, bv64] 0:bv64",
        ] {
            let fixture = Fixture::new(&format!(
                "fn @dispatch() -> () {{
entry:
    %base: bv64 = read_reg[1, bv64]
    %addr: bv64 = add %base, 0x28:bv64
    %target: bv64 = read_mem[bv64, le, align=8] %addr
    {setup}
    {change}
    call 0:bv32, {target}, done
done:
    ret
}}"
            ));
            let text = fixture.render(
                &PseudoOptions::default(),
                MemoryContract::Normal,
                Some(&Overlay),
                None,
            );
            // The compact call syntax cannot express an alignment check.
            assert!(text.contains("/* le align=8 */"), "{text}");
            assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("%{capture}("))
                && line.contains(&format!("captured dispatch: receiver->{shape}"))), "{text}");
            let mut plain = fixture;
            for inst in &mut plain.functions.get_mut(&ENTRY).unwrap().blocks[0].insts {
                if let Op::ReadMem(access) = &mut inst.op { access.align = 1; }
            }
            let text = plain.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&Overlay), None);
            if change.is_empty() {
                assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("receiver->{shape}("))), "{text}");
            } else {
                assert!(text.lines().any(|line| line.trim_start().starts_with(&format!("%{capture}("))
                    && line.contains(&format!("captured dispatch: receiver->{shape}"))), "{text}");
            }
        }
    }
}

#[test]
fn object_fields_use_captured_base_after_write_or_unknown_call() {
    for change in [
        "write_reg[1, bv64] 0:bv64",
        "call 0:bv32, 0x2000:bv64, next\nnext:",
    ] {
        let text = Fixture::new(&format!(
            "fn @field() -> bv64 {{
entry:
    %base: bv64 = read_reg[1, bv64]
    {change}
    %addr: bv64 = add %base, 0x128:bv64
    %value: bv64 = read_mem[bv64, le, align=1] %addr
    ret %value
}}"
        ))
        .render(
            &PseudoOptions::default(),
            MemoryContract::Normal,
            Some(&Overlay),
            None,
        );
        assert!(
            text.contains("= receiver->callback /* +0x128:bv64 (overlay)"),
            "{text}"
        );
        assert!(!text.contains("rcx->callback"), "{text}");
    }
}
