#[test]
fn compact_open_signature_declares_only_witnessed_entry_aliases() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %dest: bv64) -> () {
entry:
    %payload: bv64 = read_reg[1, bv64]
    write_mem[bv64, le, align=1] %dest, %payload
    call 0:bv32, %target, next
next:
    ret
}");
    for (overlay, name) in [(None, "entry_rcx"), (Some(&Overlay as &dyn PresentationOverlay), "receiver")] {
        for verbose in [false, true] {
            let text = fixture.render(&PseudoOptions { verbose, ..Default::default() }, MemoryContract::Normal, overlay, None);
            let signature = text.lines().find(|line| line.starts_with("fn ")).unwrap();
            assert!(signature.contains(&format!("{name}: bv64")) && !signature.contains("entry_rdx"), "{text}");
            assert!(signature.contains("...") && signature.contains("open entry, arity unproved"), "{text}");
            let expected = if verbose { format!("= {name}:bv64;") } else { format!("= {name};") };
            assert!(text.contains(&expected), "{text}");
        }
    }
    let strict = fixture.show(true);
    assert!(!strict.contains("entry_rcx") && strict.contains("read_reg[rcx, bv64]"), "{strict}");
}

#[test]
fn compact_shift_and_shift_add_spelling_preserve_width_and_base() {
    for (operation, spelling) in [("shl", "<<"), ("lshr", ">>u"), ("ashr", ">>s")] {
        let fixture = Fixture::new(&format!("fn @shift(%x: bv32, %n: bv32) -> bv32 {{
entry:
    %r: bv32 = {operation} %x, %n
    ret %r
}}"));
        let text = fixture.show(false);
        assert!(text.contains(&format!("(%0 {spelling} %1)")), "{text}");
        let strict = fixture.show(true);
        assert!(strict.contains(&format!("= {operation} %0, %1")) && !strict.contains("bv32(%0"), "{strict}");
    }
    for (amount, base, factor) in [(2, "%x", Some("0x5")), (0, "%x", None),
        (2, "%y", None), (32, "%x", None)] {
        let text = Fixture::new(&format!("fn @scale(%x: bv32, %y: bv32) -> bv32 {{
entry:
    %shift: bv32 = shl %x, {amount}:bv32
    %sum: bv32 = add {base}, %shift
    ret %sum
}}")).show(false);
        if let Some(factor) = factor {
            assert!(text.contains(&format!("(%0 * {factor})")) && !text.contains(" << "), "{text}");
        } else {
            assert!(!text.contains(" * ") && text.contains(" << ") && text.contains(" + "), "{text}");
        }
    }
    let text = Fixture::new("fn @two_shifts(%x: bv32) -> (bv32, bv32) {
entry:
    %a: bv32 = shl %x, 1:bv32
    %b: bv32 = shl %x, 3:bv32
    %far: bv32 = shl %x, 31:bv32
    %sum: bv32 = add %a, %b
    %wrapped: bv32 = add %far, %far
    ret %sum, %wrapped
}").show(false);
    assert!(text.contains("(%0 * 0xa)") && text.contains("(%0 * 0x0)"), "{text}");
    let text = Fixture::new("fn @difference(%x: bv64) -> bv64 {
entry:
    %shift: bv64 = shl %x, 3:bv64
    %result: bv64 = sub %shift, %x
    ret %result
}").show(false);
    assert!(text.contains("(%0 * 0x7)") && !text.contains(" << "), "{text}");
    let text = Fixture::new("fn @mixed(%x: bv32) -> bv64 {
entry:
    %shift: bv32 = shl %x, 2:bv32
    %left: bv64 = zext[bv64] %shift
    %right: bv64 = zext[bv64] %x
    %sum: bv64 = add %left, %right
    ret %sum
}").show(false);
    assert!(!text.contains(" * ") && text.contains(" << ") && text.contains(" + "), "{text}");
}

#[test]
fn affine_stack_display_stays_in_one_pointer_width() {
    for (delta, expected) in [(48, "(entry_rsp + 0x8)"), (40, "entry_rsp")] {
        let f = Fixture::new(&format!("fn @offset() -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    %out: bv64 = add %frame, {delta}:bv64
    ret %out
}}"));
        let text = f.show(false);
        assert!(text.contains(&format!("return ({expected});")), "{text}");
        let strict = f.show(true);
        assert!(strict.contains("sub %0,") && strict.contains("add %1,") && !strict.contains("entry_rsp"), "{strict}");
    }
    for (middle, visible) in [
        ("%lo: bv32 = trunc[bv32] %frame\n%base: bv64 = zext[bv64] %lo", "zext64"),
        ("%lo: bv32 = trunc[bv32] %frame\n%base: bv64 = sext[bv64] %lo", "sext64"),
        ("%base: bv64 = add %frame, %index", "0x28"),
    ] {
        let text = Fixture::new(&format!("fn @offset(%index: bv64) -> bv64 {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    {middle}
    %out: bv64 = add %base, 48:bv64
    ret %out
}}")).show(false);
        assert!(text.contains(visible) && text.contains("0x30") && !text.contains("entry_rsp"), "{text}");
    }
}

#[test]
fn a_link_register_return_does_not_prove_a_restored_stack() {
    let abi = &arch_common::abi::O32;
    let fixture = Fixture::new("fn @unbalanced() -> () {
entry:
    %sp: bv64 = read_reg[29, bv64]
    %frame: bv64 = sub %sp, 32:bv64
    write_reg[29, bv64] %frame
    %target: bv64 = read_reg[31, bv64]
    indirect_jump 0:bv32, %target
}");
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, abi));
    assert!(text.contains("return;") && text.contains("$sp = ") && text.contains("0x20"), "{text}");
}

#[test]
fn rendered_sp_demand_distinguishes_proved_returns_from_observations() {
    for (observer, live) in [
        ("", false),
        ("barrier[1]", true),
        ("trap[unimplemented]", true),
        ("call 0:bv32, 0x2000:bv64, next\nnext:", true),
        ("br_if %cond, fault, next\nfault: trap[5]\ntrap_exit[5]\nnext:", true),
        ("br_if %cond, a, b\na: jump use\nb: jump use\nuse:\n%current: bv64 = read_reg[4, bv64]\nwrite_mem[bv64, le, align=1] %out, %current", true),
    ] {
        let f = Fixture::new(&format!("fn @stack(%cond: bv1, %out: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %frame
    {observer}
    %pc: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %pc
}}"));
        let text = f.show(false);
        if observer == "trap[unimplemented]" {
            assert!(text.contains("write_reg[rsp, bv64] %3;\n    trap[unimplemented];"), "{text}");
        } else {
            assert_eq!(text.contains("rsp = ") && text.contains("0x28"), live, "{text}");
        }
        if !live { assert!(text.contains("return;") && !text.contains("0x28"), "{text}"); }
        assert_eq!(f.show(true).matches("write_reg[rsp, bv64]").count(), 2);
    }
    for exit in ["ret", "indirect_jump 0:bv32, %next"] {
        let text = Fixture::new(&format!("fn @exposed(%next: bv64) -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %frame: bv64 = sub %sp, 40:bv64
    write_reg[4, bv64] %frame
    {exit}
}}")).show(false);
        assert!(text.contains("rsp = ") && text.contains("0x28"), "{text}");
    }
}

#[test]
fn compact_recursive_expressions_keep_bounded_nesting() {
    const DEPTH: usize = 48;
    let mut source = String::from("fn @deep(%seed: bv64, %mask: bv64) -> bv64 {\nentry:\n");
    for i in 0..DEPTH {
        let previous = if i == 0 { "%seed".to_owned() } else { format!("%x{}", i - 1) };
        writeln!(source, "%x{i}: bv64 = xor {previous}, %mask").unwrap();
    }
    writeln!(source, "ret %x{}\n}}", DEPTH - 1).unwrap();
    let text = Fixture::new(&source).show(false);
    assert_eq!(text.matches(" ^ ").count(), DEPTH, "{text}");
    assert!(text.lines().any(|line| line.contains(": bv64 =") && line.contains(" ^ ")), "{text}");
    for line in text.lines() {
        assert!(line.matches(" ^ ").count() <= 9, "{text}");
    }
}

#[test]
fn compact_mxcsr_rounding_shorthand_requires_the_exact_capture_and_bit_mapping() {
    for (top, low, high, source, short) in [
        (0, 13, 14, "%mxcsr", true),
        (1, 13, 14, "%mxcsr", false),
        (0, 12, 14, "%mxcsr", false),
        (0, 13, 15, "%mxcsr", false),
        (0, 13, 14, "%other", false),
    ] {
        let fixture = Fixture::new(&format!("fn @rounding(%other: bv32) -> bv3 {{
entry:
    %mxcsr: bv32 = read_reg[23, bv32]
    %lo: bv1 = extract[{low}, bv1] {source}
    %hi: bv1 = extract[{high}, bv1] %mxcsr
    %mixed: bv1 = xor %lo, %hi
    %pair: bv2 = concat %mixed, %hi
    %mode: bv3 = concat {top}:bv1, %pair
    ret %mode
}}"));
        let text = fixture.show(false);
        assert_eq!(text.lines().any(|line| line.trim_start().starts_with("return ") && line.contains("rm(")), short, "{text}");
        if short {
            assert!(text.contains("FP bookkeeping: expand"), "{text}");
        } else {
            assert!(text.contains("concat") && text.contains("extract"), "{text}");
        }
        let strict = fixture.show(true);
        assert!(!strict.contains("rm(") && strict.contains("concat"), "{strict}");
    }
}

#[test]
fn v20_aapcs_link_mode_requires_a_matching_direct_link_write() {
    let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "gba", "aapcs", Default::default());
    semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    let snapshot = Index {
        header: Header { semantic_contract, ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLEE.into();
            fixture.edit_identity().name = "arm_leaf".into();
            fixture.edit_local().inputs = vec![0];
            fixture.edit_local().direct_inputs = vec![0];
            fixture.edit_machine().effects = ir_index::EffectFlags { unresolved_indirect: true, host_observer: true, ..Default::default() };
            fixture.edit_local().effects_mode = Some(ir_index::LinkModeEffects { bit: false, ..Default::default() });
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        }],
        ..Default::default()
    };
    let abi = &arch_common::abi::AAPCS;
    let index = CalleeIndex::from_snapshot(&snapshot, DIGEST, "gba", abi.name).unwrap();
    for (setup, closed) in [
        ("write_reg[14, bv32] 0x1010:bv32", true),
        ("write_reg[14, bv32] 0x1011:bv32", false),
        ("", false),
    ] {
        let fixture = Fixture::new(&format!("fn @caller() -> () {{
entry:
    {setup}
    call 0:bv32, 0x2000:bv32, next
next:
    ret
}}"));
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index),
            (FrameContract::AbiPrivateLocals, abi));
        let call = text.lines().find(|line| line.contains("arm_leaf(")).unwrap();
        assert!(call.contains("r0"), "{text}");
        assert!(!call.contains("host observes state"), "{text}");
        assert_eq!(call.contains("arity unproved"), !closed, "{text}");
    }
}

#[test]
fn width_aware_overlay_separates_exact_overlapping_and_unmatched_accesses() {
    use ir_index::overlay::{FunctionNote, Overlay, OverlayProvenance, Stamped, StructDef, StructField};
    let mut overlay = Overlay::new("0123456789abcdef0123456789abcdef01234567").unwrap();
    overlay.structs.insert("Record".into(), StructDef {
        size: Some(Stamped::new(16, OverlayProvenance::Analyst)),
        fields: vec![
            StructField { offset: 4, width: 32, name: "tag".into(), type_hint: Some("u32".into()), enum_ref: None, comment: Some("proved".into()), provenance: OverlayProvenance::Analyst },
            StructField { offset: 8, width: 16, name: "lo".into(), type_hint: None, enum_ref: None, comment: None, provenance: OverlayProvenance::Analyst },
            StructField { offset: 10, width: 16, name: "hi".into(), type_hint: None, enum_ref: None, comment: None, provenance: OverlayProvenance::Analyst },
        ],
    });
    let mut fn_ov = FunctionNote::default();
    fn_ov.param_types.insert("rcx".into(), Stamped::new("Record*".into(), OverlayProvenance::Analyst));
    overlay.functions.insert(ir_index::overlay::pc_key(ENTRY.into()).to_string(), fn_ov);

    let text = Fixture::new("fn @overlay_widths() -> (bv32, bv16, bv32, bv16) {
entry:
    %base: bv64 = read_reg[1, bv64]
    %p4: bv64 = add %base, 4:bv64
    %exact: bv32 = read_mem[bv32, le, align=1] %p4
    %sub: bv16 = read_mem[bv16, be, align=1] %p4
    %p8: bv64 = add %base, 8:bv64
    %span: bv32 = read_mem[bv32, le, align=1] %p8
    %p12: bv64 = add %base, 12:bv64
    %miss: bv16 = read_mem[bv16, le, align=1] %p12
    ret %exact, %sub, %span, %miss
}").render(&PseudoOptions::default(), MemoryContract::Normal, Some(&overlay), None);

    // Exact match uses the field name (never elevating overlay comment "proved").
    assert!(text.contains("entry_rcx->tag /* +0x4:bv32 (overlay) (u32);"), "{text}");
    let body = text.split_once("bb0:").expect("bb0").1;
    assert!(!body.contains("proved"), "{body}");
    // Subfield access uses explicit byte view + non-authoritative alternative + L1 big-endian note.
    assert!(text.contains("*(bv16*)(entry_rcx + 0x4) /* +0x4:bv16 (overlay alt, non-authoritative): tag@+0x4:bv32;") && text.contains("/* be align=1 */"), "{text}");
    // Cross-field access lists both overlapping candidates explicitly.
    assert!(text.contains("*(bv32*)(entry_rcx + 0x8) /* +0x8:bv32 (overlay alt, non-authoritative): lo@+0x8:bv16, hi@+0xa:bv16;"), "{text}");
    // Unmatched offset stays raw overlay-type fallback (never labeled as tag/lo/hi).
    assert!(text.contains("entry_rcx->field_c /* +0xc:bv16 (overlay type);"), "{text}");
}

#[test]
fn function_proofs_rejects_mismatched_subject_body_and_unverified_authority() {
    use ir_report::pseudo::{FunctionProofs, ProofAuthority, ProofCompleteness, ProofSource, ProofValidity};
    let f = Fixture::new("fn @bound() -> bv32 {
entry:
    %x: bv32 = read_reg[1, bv32]
    ret %x
}");
    let other_entry = Address { context: ENTRY.context, pc: ENTRY.pc + 0x100 };
    let (body_id, _) = f.render_with_body_id(&PseudoOptions::default(), MemoryContract::Normal, None, None);

    // Mismatched subject_entry is ignored.
    let wrong_subject = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(other_entry),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["stale branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&wrong_subject), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("stale branch"), "{text}");

    // None == None body_id on a raw table is rejected (never accepts missing BodyIds).
    let none_body = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: None,
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["stale branch".into()],
        site_receipts: Vec::new(),
    })]);
    let text = f.render(&PseudoOptions { proofs: Some(&none_body), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("stale branch"), "{text}");

    // Unverified / External authority is never stamped as proved.
    let unverified = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority {
            source: ProofSource::External,
            run: None,
            scope: None,
            completeness: ProofCompleteness::Unknown,
            validity: ProofValidity::Unverified,
            premises: Vec::new(),
        },
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["unverified branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&unverified), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt") && !text.contains("unverified branch"), "{text}");

    // Conditional SatSmt proof explicitly surfaces its premises (including on branches).
    let conditional = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(Some("test".into()), ProofCompleteness::Partial, vec!["default-mxcsr".into()]),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: vec!["pruned branch".into()],
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&conditional), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("proved by sat-smt (partial; conditional: default-mxcsr)"), "{text}");
    assert!(text.contains("pruned branch (partial; conditional: default-mxcsr)"), "{text}");

    // Missing subject_entry is rejected.
    let no_subject = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: None,
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&no_subject), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!text.contains("proved by sat-smt"), "{text}");

    // Empty conditional premises cannot print "(conditional: )".
    let empty_premises = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority {
            source: ProofSource::SatSmt,
            run: None,
            scope: None,
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Conditional,
            premises: Vec::new(),
        },
        constants: BTreeMap::from([(ValueId(0), Bits::from_u64(Width::B32, 7))]),
        branches: Vec::new(),
        site_receipts: Vec::new(),
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&empty_premises), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("conditional: unspecified premises"), "{text}");
}

#[test]
fn structured_call_renders_site_receipt_and_capability_conflicts() {
    use ir_report::pseudo::{FunctionProofs, ProofAuthority, ProofCompleteness, ProofSource, ProofValidity, SiteReceiptAnnotation};
    let f = Fixture::new(
        "fn @caller() -> () {
          bb0:
            %p: bv32 = read_reg[0, bv32]
            call 0:bv32, 0x2000:bv32, bb1
          bb1:
            ret
        }",
    );
    let (body_id, _) = f.render_with_body_id(&PseudoOptions::default(), MemoryContract::Normal, None, None);
    let proofs = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::sat_smt(Some("caller".into()), ProofCompleteness::Complete, Vec::new()),
        constants: BTreeMap::new(),
        branches: Vec::new(),
        site_receipts: vec![SiteReceiptAnnotation {
            call_block: BlockId(0),
            invocation: Address { context: ENTRY.context, pc: 0x2000 },
            source: ProofSource::SatSmt,
            scope: Some("structured call".into()),
            observer: "GbaPhysical".into(),
            premises: vec!["a=b".into()],
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Conditional,
            guard_status: "Guarded".into(),
            termination: "Total".into(),
            reads: "Empty".into(),
            writes: "Preserve".into(),
            original_used: false,
        }],
    })]);
    let (_, text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&proofs), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(text.contains("receipt@0x2000/ctx"), "{text}");
    assert!(text.contains("scope=\"structured call\""), "{text}");
    assert!(text.contains("premises=[\"a=b\"]"), "{text}");
    assert!(text.contains("original_used=false"), "{text}");
    f.with_prepared(MemoryContract::Normal, None, |input| {
        let opts = PseudoOptions { proofs: Some(&proofs), ..Default::default() };
        let json = ir_report::pseudo::render_pseudo_json_to_string(input, &opts, None).unwrap();
        let doc: serde_json::Value = serde_json::from_str(&json).unwrap();
        let receipt = &doc["functions"][0]["site_receipt_annotations"][0];
        assert_eq!(receipt["scope"], "structured call");
        assert_eq!(receipt["premises"][0], "a=b");
        assert!(receipt.get("summary").is_none());
    });
    let (_, strict) = f.render_with_body_id(&PseudoOptions { strict: true, proofs: Some(&proofs), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(!strict.contains("receipt@0x2000"), "{strict}");
    // Site receipts remain visible with matching body_id even when function-wide
    // authority is default (while function-wide branches/constants stay suppressed).
    let default_auth = BTreeMap::from([(ENTRY, FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(body_id),
        authority: ProofAuthority::default(),
        constants: BTreeMap::new(),
        branches: vec!["should-not-print".into()],
        site_receipts: proofs[&ENTRY].site_receipts.clone(),
    })]);
    let (_, default_text) = f.render_with_body_id(&PseudoOptions { proofs: Some(&default_auth), ..Default::default() }, MemoryContract::Normal, None, None);
    assert!(default_text.contains("receipt@0x2000/ctx"), "{default_text}");
    assert!(!default_text.contains("should-not-print"), "{default_text}");
}

#[test]
fn strict_pseudo_window_and_root_only_window_behave_cleanly() {
    use ir_report::pseudo::PseudoWindow;
    let f = Fixture::new(
        "fn @win(%c: bv1, %x: bv32, %y: bv32) -> bv32 {
          bb0:
            br_if %c, bb1(%x), bb2
          bb1(%p: bv32):
            %a: bv32 = add %p, 1:bv32
            br_if %c, bb3, bb4
          bb2:
            jump bb1(%y)
          bb3:
            ret %p
          bb4:
            ret %x
        }",
    );
    let blocks = std::collections::BTreeSet::from([1usize]);
    let window = PseudoWindow::Blocks { blocks, limit_blocks: None };
    let (_, strict) = f.render_with_body_id(
        &PseudoOptions { strict: true, window: Some(&window), ..Default::default() },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(strict.contains("bb1"), "{strict}");
    assert!(!strict.contains("bb0:"), "{strict}");
    let (_, non_root) = f.render_with_body_id(
        &PseudoOptions {
            window: Some(&window),
            window_root: Some(Address { context: ENTRY.context, pc: ENTRY.pc + 0x100 }),
            ..Default::default()
        },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(non_root.contains("bb0:") && non_root.contains("return (%3);"), "{non_root}");
    assert!(!non_root.contains("omitted incoming:"), "{non_root}");
    let bb3_only = PseudoWindow::Blocks {
        blocks: std::collections::BTreeSet::from([3usize]),
        limit_blocks: None,
    };
    let (_, ext_param) = f.render_with_body_id(
        &PseudoOptions { window: Some(&bb3_only), ..Default::default() },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(ext_param.contains("external defs:") && ext_param.contains("bb1"), "{ext_param}");
}
