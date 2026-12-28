#[test]
fn phase60_5_presentation_hints_enums_and_strict_suppression() {
    use ir_index::overlay::{
        AbiParamAnchor, AnchoredLocal, EnumDef, FrameSlotAnchor, LocalAnchor, Overlay as DiskOverlay,
        OverlayProvenance, ReturnLaneHint, Stamped,
    };
    let mut ov = DiskOverlay::new(&"01".repeat(20)).expect("overlay");
    let fn_note = ov.functions.entry(ir_index::overlay::pc_key(ENTRY.into()).to_string()).or_default();
    fn_note.return_hint = Some(Stamped::new(
        ReturnLaneHint { name: Some("status".into()), type_hint: Some("u32".into()), enum_ref: Some("Flags".into()) },
        OverlayProvenance::Analyst,
    ));
    fn_note.locals.push(AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::Frame(FrameSlotAnchor { entry_sp_offset: -16, width_bits: 32, scope_end_offset: None }),
        name: Stamped::new("count".into(), OverlayProvenance::Analyst),
        type_hint: None, enum_ref: None, comment: None,
    });
    fn_note.locals.push(AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg: "rcx".into() }),
        name: Stamped::new("ctx".into(), OverlayProvenance::Analyst),
        type_hint: None, enum_ref: None, comment: None,
    });
    let mut members = std::collections::BTreeMap::new();
    members.insert(1, Stamped::new("FLAG_A".into(), OverlayProvenance::Analyst));
    members.insert(2, Stamped::new("FLAG_B".into(), OverlayProvenance::Analyst));
    ov.enums.insert("Flags".into(), EnumDef { width: 32, bitflags: true, members });

    let f = Fixture::new("fn @check(%v: bv32) -> bv32 {
entry:
    %masked: bv32 = and %v, 0x81:bv32
    %same: bv1 = eq %masked, 0x81:bv32
    %res: bv32 = select %same, 0x1:bv32, 0x0:bv32
    ret %res
}");
    let normal = f.render(&PseudoOptions::default(), MemoryContract::Normal, Some(&ov), None);
    assert!(normal.contains("return hint: name=status type=u32 enum=Flags [overlay]"), "{normal}");
    assert!(normal.contains("local hint: frame[entry_sp-0x10:bv32] = count [overlay:analyst]"), "{normal}");
    assert!(normal.contains("local hint: abi[rcx] = ctx [overlay:analyst]"), "{normal}");
    assert!(normal.contains("FLAG_A | 0x80 (overlay: Flags)"), "{normal}");
    assert!(normal.contains(" & 0x81)") && normal.contains(" == 0x81)"), "{normal}");
    let strict = f.render(&PseudoOptions { strict: true, ..PseudoOptions::default() }, MemoryContract::Normal, Some(&ov), None);
    assert!(!strict.contains("return hint:"), "{strict}");
    assert!(!strict.contains("local hint:"), "{strict}");
    assert!(!strict.contains("FLAG_A | 0x80"), "{strict}");
    // Legacy width-0 struct_access fallback is gone: default trait returns None.
    struct OnlyField;
    impl PresentationOverlay for OnlyField {
        fn struct_field(&self, _hint: &str, _offset: i64) -> Option<(&str, Option<&str>)> {
            Some(("wrong", None))
        }
    }
    assert!(OnlyField.struct_access("S", 0, 32, ir_core::ast::Endian::Little).is_none());
}

#[test]
fn open_call_prints_reaching_preparations_but_does_not_pass_them_through_an_open_call() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %cond: bv1) -> bv16 {
entry:
    write_reg[1, bv64] 7:bv64
    br_if %cond, setup, invoke
setup:
    write_reg[2, bv64] 8:bv64
    jump invoke
invoke:
    %undef: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %undef
    write_reg[19, bv1] %af
    call 0:bv32, %target, next
next:
    call 0:bv32, %target, done
done:
    %data: bv16 = read_input[0, bv16]
    ret %data
}");
    let text = fixture.source(inst(2, 0), 0x1010, &[0x85, 0xc0]).show(false);
    assert_eq!(text.matches("O=open arity (win64)").count(), 1, "{text}");
    assert!(text.contains("(rcx); /* [O,U]"), "{text}");
    assert!(text.contains(")(); /* [O,U]"), "{text}");
    assert_eq!(text.matches("read_input[0, bv16]()").count(), 1, "{text}");
    assert!(!text.contains("af = "), "{text}");
}

#[test]
fn open_win64_call_ignores_fp_setup_on_an_infeasible_path() {
    let abi = Abi { fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    br_if 0:bv1, unreachable_setup, invoke
unreachable_setup:
    write_reg[24, bv128] 0:bv128
    jump invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
    (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.contains("indirect(0x0:bv32, %0)(); /* open call: arity unproved; suspected win64"), "{text}");
}

#[test]
fn open_sysv_call_keeps_the_variadic_vector_count_in_al() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    write_reg[24, bv128] 0:bv128
    write_reg[0, bv64] 1:bv64
    call 0:bv32, %target, done
done:
    write_reg[0, bv64] 0:bv64
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
    (FrameContract::AbiPrivateLocals, &abi));
    let (setup, call) = text.split_once("indirect(").unwrap();
    assert!(setup.contains("rax = 0x1;") && call.contains("(xmm0 = "), "{text}");
}

#[test]
fn call_continuation_binds_the_pre_call_register_snapshot() {
    for (setup, capture) in [("", "%s"), ("%derived: bv64 = add %s, 1:bv64", "%derived")] {
        let text = Fixture::new(&format!("fn @caller(%target: bv64) -> bv64 {{
entry:
    %s: bv64 = read_reg[0, bv64]
    {setup}
    call 0:bv32, %target, done({capture}, {capture})
done(%v: bv64, %unused: bv64):
    ret %v
}}")).show(false);
        let (before, call) = text.split_once("indirect(").unwrap();
        let (expected, result) = if setup.is_empty() {
            ("%1: bv64 = read_reg<bv64>(rax);", "return (%1);")
        } else {
            ("%2: bv64 = (rax + 1);", "return (%2);")
        };
        assert!(before.contains(expected) && call.contains(result) && !call.contains("rax:bv64"), "{text}");
    }
}

#[test]
fn multi_use_call_result_is_captured_before_a_clobbering_continuation() {
    let mut fixture = Fixture::new("fn @caller(%out: bv64) -> bv64 {
entry:
    call 0:bv32, 0x2000:bv64, next
next:
    %first: bv64 = read_reg[0, bv64]
    write_mem[bv64, le, align=1] %out, %first
    %derived: bv64 = add %first, 1:bv64
    call 0:bv32, 0x2100:bv64, done(%derived)
done(%old: bv64):
    ret %old
}");
    for (addr, name, result) in [(CALLEE, "producer", 7), (address(0x2100), "overwrite", 29)] {
        fixture.functions.insert(addr, parse(&format!("fn @{name}() -> () {{
entry:
    write_reg[0, bv64] {result}:bv64
    ret
}}")).unwrap());
    }
    let text = fixture.show(false);
    let caller = text.split("fn producer(").next().unwrap();
    let (capture, after) = caller.split_once("overwrite(").unwrap();
    assert!(capture.contains("*(bv64*)(%0) = rax;") && capture.contains("%2: bv64 = (rax + 1);")
        && after.contains("return (%2);") && !after.contains("rax:bv64"), "{text}");
}

#[test]
fn structured_arm_substitutes_its_constant_parameter() {
    let text = Fixture::new("fn @structured(%cond: bv1, %addr: bv64) -> () {
entry:
    br_if %cond, arm(42:bv64), done
arm(%v: bv64):
    write_mem[bv64, le, align=1] %addr, %v
    jump done
done:
    ret
}").show(false);
    assert!(text.contains("if (%0)") && text.contains(" = 0x2a:bv64;")
        && !text.contains("bb1(") && !text.contains("%2"), "{text}");
}

#[test]
fn unused_data_inputs_stay_visible_after_pruning_block_parameters() {
    let text = Fixture::new("fn @data() -> () {
entry:
    %discard: bv16 = read_input[0, bv16]
    %unused: bv16 = read_input[0, bv16]
    jump done(%discard)
done(%unused_param: bv16):
    ret
}").show(false);
    assert_eq!(text.matches("read_input[0, bv16]()").count(), 2, "{text}");
    assert!(!text.contains("bb1("), "{text}");
}

#[test]
fn undefined_flags_require_every_extraction_to_end_in_a_dead_flag_write() {
    for (extra, edge, expected) in [
        ("", "done", false),
        ("", "done(%bit)", true),
        ("write_reg[0, bv1] %bit", "done", true),
        ("write_reg[17, bv1] %bit\n%carry: bv1 = read_reg[17, bv1]\nwrite_reg[0, bv1] %carry", "done", true),
    ] {
        let params = if edge == "done" { "" } else { "(%unused: bv1)" };
        let text = Fixture::new(&format!("fn @flags() -> () {{
entry:
    %u: bv16 = read_input[0, bv16]
    %bit: bv1 = extract[0, bv1] %u
    %low: bv8 = trunc[bv8] %u
    %other: bv1 = extract[1, bv1] %low
    write_reg[19, bv1] %bit
    write_reg[22, bv1] %other
    {extra}
    jump {edge}
done{params}:
    ret
}}")).source(inst(0, 0), 0x1010, &[0x85, 0xc0]).show(false);
        assert_eq!(text.contains("read_input[0, bv16]()"), expected, "{text}");
    }
}

#[test]
fn flag_projection_requires_an_exact_undefined_flags_encoding() {
    for bytes in [&[][..], &[0x90], &[0x85], &[0x85, 0xc0, 0x90]] {
        let text = Fixture::new("fn @synthetic() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[0, bv1] %u
    jump done(%af)
done(%bit: bv1):
    write_reg[19, bv1] %bit
    ret
}").source(inst(0, 0), 0x1010, bytes).show(false);
        assert!(text.contains("read_input[0, bv16]()") && !text.contains("af:bv1 ="), "{text}");
    }
}

#[test]
fn x86_flag_input_disclosure_and_elision_require_the_abi_premise() {
    let fixture = Fixture::new("fn @flags() -> () {
entry:
    %u: bv16 = read_input[0, bv16]
    %af: bv1 = extract[4, bv1] %u
    write_reg[19, bv1] %af
    ret
}").source(inst(0, 0), 0x1010, &[0x85, 0xc0]);
    let disclosure = "x86: dead undefined-flag inputs may be elided";
    let pretty = fixture.show(false);
    assert!(pretty.contains(disclosure) && !pretty.contains("read_input[0, bv16]()"), "{pretty}");
    let flat = fixture.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        FrameContract::StrictFlatMemory);
    assert!(!flat.contains(disclosure) && flat.contains("read_input[0, bv16]()"), "{flat}");
    let strict = fixture.show(true);
    assert!(!strict.contains(disclosure) && strict.contains("read_input[0, bv16];"), "{strict}");
}

#[test]
fn conditional_argument_setup_stays_visible_before_an_open_call() {
    let text = Fixture::new("fn @caller(%target: bv64, %cond: bv1) -> () {
entry:
    br_if %cond, setup, invoke
setup:
    write_reg[2, bv64] 8:bv64
    jump invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").show(false);
    assert!(text.contains("rdx = 0x8;"), "{text}");
    assert!(text.contains(")(); /* open call: arity unproved; suspected win64"), "{text}");
}

#[test]
fn modeled_sysv_call_can_read_rax_before_the_continuation_overwrites_it() {
    let abi = Abi { name: "sysv", arg_banks: ArgBankLayout::Independent, ..ABI };
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[0, bv64] 1:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    write_reg[0, bv64] 0:bv64
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @variadic() -> bv8 {
entry:
    %count: bv64 = read_reg[0, bv64]
    %al: bv8 = extract[0, bv8] %count
    ret %al
}").unwrap());
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.contains("variadic(rax = 0x1:bv64);") && !text.contains("open call: arity unproved"), "{text}");
}

#[test]
fn fp_preparation_on_the_returning_path_does_not_reach_an_open_call() {
    let abi = Abi { fp_args: &[RegId(24)], ..ABI };
    let text = Fixture::new("fn @caller(%target: bv64, %c: bv1) -> () {
entry:
    br_if %c, setup, merge
setup:
    write_reg[24, bv128] 7:bv128
    jump merge
merge:
    br_if %c, done, invoke
invoke:
    call 0:bv32, %target, done
done:
    ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    assert!(text.lines().any(|line| line.contains("indirect(")
        && line.contains(")(); /* open call: arity unproved; suspected win64")), "{text}");
}

#[test]
fn a_custom_eight_byte_entry_alignment_does_not_prove_a_sixteen_byte_spill() {
    let fixture = Fixture::new("fn @spill(%value: bv64) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=16] %slot, %old
    write_reg[4, bv64] %slot
    write_reg[3, bv64] %value
    %restore: bv64 = read_mem[bv64, le, align=16] %slot
    write_reg[3, bv64] %restore
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}");
    let custom = Abi { entry_stack: None, ..ABI };
    let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &custom));
    assert!(text.contains("align=16") && text.contains("return;"), "{text}");
    let win64 = fixture.show(false);
    assert!(!win64.contains("align=16") && win64.contains("return;"), "{win64}");
}

#[test]
fn visible_unimplemented_trap_can_observe_a_private_save() {
    let text = Fixture::new("fn @trap_split(%cond: bv1) -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %old: bv64 = read_reg[3, bv64]
    %slot: bv64 = sub %sp, 8:bv64
    write_mem[bv64, le, align=1] %slot, %old
    write_reg[4, bv64] %slot
    write_reg[3, bv64] 0:bv64
    br_if %cond, fault(1:bv64), done
fault(%p: bv64):
    trap[unimplemented]
    trap_exit[unimplemented]
done:
    %old_again: bv64 = read_mem[bv64, le, align=1] %slot
    write_reg[3, bv64] %old_again
    %retaddr: bv64 = read_mem[bv64, le, align=1] %sp
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    indirect_jump 0:bv32, %retaddr
}").pc(inst(0, 3), 0x1010).show(false);
    assert!(spill_store_at(&text, "@0x1010"), "{text}");
    assert!(text.contains("trap_exit[unimplemented]") && text.contains("jump_indirect("), "{text}");
}

#[test]
fn callee_fp_fault_preserves_incoming_flags_under_conservative_frame_contract() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[20, bv1] 1:bv1
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @callee() -> () {
entry:
    %v: bv32, %flags: bv5 = fsqrt[f32, daz=off, ftz=off, nan=canonical, tininess=after, trap_subnormal=on] 1:bv32, 0:bv3
    ret
}").unwrap());
    for frame in [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory] {
        let text = fixture.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None, frame);
        let (before, _) = text.split_once("callee();").unwrap();
        assert_eq!(before.contains("zf = 0x1;"), frame == FrameContract::StrictFlatMemory, "{text}");
    }
}

#[test]
fn snapshot_does_not_close_an_incomplete_resident_call() {
    let mut fixture = Fixture::new("fn @caller() -> () {
entry:
    write_reg[1, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, done
done:
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @wrapper() -> () {
entry:
    %target: bv64 = read_reg[1, bv64]
    call 0:bv32, %target, done
done:
    ret
}").unwrap());
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = CALLEE.into();
        fixture.edit_identity().name = "wrapper".into();
        fixture.edit_machine().declared = true;
        fixture.edit_joined().declared_here = true;
        fixture
    }]);
    let text = fixture.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
    assert!(text.lines().any(|line| line.contains("wrapper(rcx")
        && line.contains("open call: arity unproved; suspected win64")), "{text}");
}

#[test]
fn open_call_outputs_follow_live_continuation_reads() {
    let fixture = Fixture::new("fn @caller(%target: bv64, %cond: bv1, %addr: bv64) -> () {
entry:
    call 0:bv32, %target, next
next:
    br_if %cond, first, second
first:
    %a: bv64 = read_reg[0, bv64]
    %saved: bv64 = read_reg[3, bv64]
    %sum: bv64 = add %a, %saved
    write_mem[bv64, le, align=1] %addr, %sum
    ret
second:
    write_reg[0, bv64] 0:bv64
    %b: bv64 = read_reg[2, bv64]
    %c: bv1 = read_reg[17, bv1]
    write_mem[bv64, le, align=1] %addr, %b
    br_if %c, one, zero
one:
    barrier[1]
    ret
zero:
    ret
}");
    let text = fixture.show(false);
    assert!(text.contains("(rax, rdx, cf) = indirect(") && text.contains("ABI preservation assumed"), "{text}");
    let strict = fixture.show(true);
    assert!(!strict.contains("assumed preserved:") && !strict.contains(") = indirect("), "{strict}");
}

#[test]
fn complete_callee_reads_non_abi_ports_and_only_writes_observed_outputs() {
    let mut fixture = Fixture::new("fn @caller(%out: bv64) -> () {
entry:
    write_reg[3, bv64] 7:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    %changed: bv64 = read_reg[2, bv64]
    %preserved: bv64 = read_reg[0, bv64]
    %sum: bv64 = add %changed, %preserved
    write_mem[bv64, le, align=1] %out, %sum
    ret
}");
    fixture.functions.insert(CALLEE, parse("fn @helper() -> () {
entry:
    %extra: bv64 = read_reg[3, bv64]
    write_reg[2, bv64] %extra
    ret
}").unwrap());
    let text = fixture.show(false);
    assert!(text.contains("rdx = helper(rbx = 0x7:bv64);") && !text.contains("open call: arity unproved"), "{text}");
    assert!(text.lines().any(|line| line.contains("rdx =") && line.contains("rbx")), "{text}");
}

#[test]
fn open_call_keeps_entry_ports_only_in_the_prepared_bank() {
    let fixture = Fixture::new("fn @caller(%target: bv64) -> () {
entry:
    write_reg[24, bv128] 7:bv128
    call 0:bv32, %target, done
done:
    ret
}");
    for (layout, entry) in [(ArgBankLayout::Independent, false), (ArgBankLayout::PositionalPaired, true)] {
        let abi = Abi { fp_args: &[RegId(25), RegId(24)], arg_banks: layout, ..ABI };
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rcx = incoming(rcx)"), entry, "{text}");
        assert_eq!(text.contains("r#25 = incoming(r#25)"), !entry, "{text}");
        assert!(text.contains("xmm0 = 0x7:bv128"), "{text}");
    }
}

#[test]
fn unused_machine_origin_flag_input_is_discarded_without_discarding_data_input() {
    let fixture = Fixture::new("fn @flags() -> bv64 {
entry:
    %f: bv16 = read_input[0, bv16]
    %v: bv64 = read_input[1, bv64]
    ret %v
}").source(inst(0, 0), 0x1010, &[0x85, 0xc0]);
    let text = fixture.show(false);
    assert!(!text.contains("read_input[0, bv16]()") && text.contains("read_input[1, bv64]()"), "{text}");
    assert!(fixture.show(true).contains("read_input[0, bv16];"));
}

#[test]
fn mxcsr_status_elision_preserves_control_guards_and_real_status_reads() {
    let commit = "write_reg[23, bv32] %combined";
    for (result, before, observed) in [("%rounding", false, false), ("%rounding", true, true),
        ("%status", false, true), ("%status", true, true)] {
        let fixture = Fixture::new(&format!("fn @state(%bits: bv6) -> bv1 {{
entry:
    %saved: bv32 = read_reg[23, bv32]
    %sticky: bv32 = zext[bv32] %bits
    %combined: bv32 = or %saved, %sticky
    {}
    %mask: bv32 = and %combined, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, done, unsupported
unsupported:
    trap_exit[fp_control_state]
done:
    {}
    %actual: bv32 = read_reg[23, bv32]
    %rounding: bv1 = extract[13, bv1] %actual
    %status: bv1 = extract[0, bv1] %actual
    ret {result}
}}", if before { commit } else { "" }, if before { "" } else { commit }));
        let text = fixture.show(false);
        assert!(text.contains("require_default_mxcsr("), "{text}");
        assert_eq!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), !observed, "{text}");
        assert_eq!(text.contains("mxcsr = "), observed, "{text}");
        assert!(fixture.show(true).contains("write_reg[mxcsr, bv32]"));
    }
}
