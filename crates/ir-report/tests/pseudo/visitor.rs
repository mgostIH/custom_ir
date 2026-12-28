//! Small isolated IR shapes for the zoom/edit regressions; no guest image required.
use super::*;
use ir_report::pseudo::{
    DecompFunc, DecompVerifier, DisplayHint, ExprId, PseudoWindow, decompile_report,
};
use serde_json::{Value, json};

fn retained(f: &Fixture, strict: bool) -> DecompFunc {
    f.with_prepared(MemoryContract::Normal, None, |input| {
        decompile_report(
            input,
            ENTRY,
            &PseudoOptions {
                strict,
                ..Default::default()
            },
            None,
        )
        .unwrap()
    })
    .1
}

fn document(text: &str) -> Value {
    let doc: Value = serde_json::from_str(text).unwrap();
    assert_eq!(doc["format_version"], 3);
    doc
}

#[test]
fn cut_restores_an_undefined_flag_input_needed_by_an_exposed_binding() {
    let source = Fixture::new("fn @status() -> () {
        entry: %f: bv16 = read_input[0, bv16]
            %af: bv1 = extract[4, bv1] %f
            jump next(%af)
        next(%p: bv1):
            write_reg[19, bv1] %p
            ret
    }").source(inst(0, 0), 0x1010, &[0x85, 0xc0]);
    let f = retained(&source, false);
    assert!(!f.render().contains("read_input[0, bv16]"));
    let cut = f.zoom([BlockId(0)]).unwrap().render();
    assert!(cut.contains("read_input[0, bv16]()") && cut.contains("goto bb1("), "{cut}");
}

#[test]
fn later_insertion_recovery_revives_the_original_concat_even_in_a_snapshot() {
    let f = retained(&Fixture::new("fn @insert(%bad: bv1, %hi: bv96, %old: bv32, %v: bv32) -> () {
        entry: %base: bv128 = concat %hi, %old
            %top: bv96 = extract[32, bv96] %base
            %new: bv128 = concat %top, %v
            br_if %bad, fault, success
        fault: write_reg[32, bv128] %new
            trap[2]
            trap_exit[2]
        success: ret
    }"), false);
    let text = f.render();
    assert!(text.contains("insert_low32(") && text.contains("concat<bv128>(%1, %2)"), "{text}");
    let fault = f.zoom([BlockId(1)]).unwrap().render();
    assert!(fault.contains("external defs: %6: bv128") && fault.contains("trap_exit[2]"), "{fault}");
    let doc = document(&f.to_json().unwrap());
    assert_ne!(doc["functions"][0]["provenance"]["sites"][0]["disposition"]["kind"], "elided");
    assert_eq!(doc["functions"][0]["registers"]["32"], "xmm0");
}

#[test]
fn ring_pop_full_zoom_and_enclosed_loop_keep_both_memory_effects() {
    let f = retained(
        &Fixture::new(
            "fn @ring_pop(%p: bv64, %done: bv1) -> () {
        entry: jump head
        head: br_if %done, exit, body
        body: %v: bv32 = read_mem[bv32, be, align=4] %p
            write_mem[bv32, le, align=2] %p, %v
            jump head
        exit: ret
    }",
        ),
        false,
    );
    let full = f.zoom((0..4).map(BlockId)).unwrap().render();
    assert_eq!(full, f.render());
    let enclosed = f.zoom([BlockId(1), BlockId(2)]).unwrap().render();
    for text in [&full, &enclosed] {
        assert!(text.contains("while ("), "{text}");
        assert_eq!(text.matches("be align=4").count(), 1, "{text}");
        assert_eq!(text.matches("le align=2").count(), 1, "{text}");
    }
    assert!(
        enclosed.contains("goto bb3;") && enclosed.contains("%0: bv64"),
        "{enclosed}"
    );
    let cut = f.zoom([BlockId(1)]).unwrap();
    let text = cut.render();
    assert!(
        !text.contains("while (") && text.contains("goto bb2;") && text.contains("goto bb3;"),
        "{text}"
    );
    let doc = document(&cut.to_json().unwrap());
    let function = &doc["functions"][0];
    assert_eq!(function["zoom"]["external_defs"], json!([1]));
    assert_eq!(
        function["boundary_edges"]
            .as_array()
            .unwrap()
            .iter()
            .map(|edge| {
                (
                    edge["from"].as_u64().unwrap(),
                    edge["ordinal"].as_u64().unwrap(),
                    edge["edge"]["target"].as_u64().unwrap(),
                )
            })
            .collect::<Vec<_>>(),
        [(0, 0, 1), (1, 0, 3), (1, 1, 2), (2, 0, 1)]
    );
}

#[test]
fn run_filter_chain_dispatch_is_not_a_report_only_decoration() {
    let fixture = Fixture::new(
        "fn @run_filter_chain(%p: bv64) -> () {
        entry: %a: bv64 = add %p, 8:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %a
            %slot: bv64 = add %v, 24:bv64
            %dst: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %dst, retblock
        retblock: ret
    }",
    );
    let f = retained(&fixture, false);
    let call = f.provenance().statement(term(0)).unwrap();
    for text in [
        f.to_json().unwrap(),
        f.zoom([BlockId(0)]).unwrap().to_json().unwrap(),
        f.zoom([BlockId(0), BlockId(1)]).unwrap().to_json().unwrap(),
    ] {
        let doc = document(&text);
        let row = doc["functions"][0]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["id"] == call.0)
            .unwrap();
        assert_eq!(
            row["dispatch"],
            json!({"base":"%0", "vptr_offset":8, "slot_offset":24, "field":null})
        );
        assert!(row.get("fp_predicate").is_none());
    }
}

#[test]
fn dispatch_avx2_safe_bb0_keeps_omitted_unsupported_instruction_diagnostics() {
    let mut fixture = Fixture::new(
        "fn @dispatch_avx2_safe() -> () {
        entry: jump unavailable
        unavailable: trap[unimplemented]
            trap_exit[unimplemented]
    }",
    );
    for site in [inst(1, 0), term(1)] {
        fixture.provenance.entry(ENTRY).or_default().insert(
            site,
            Arc::from([SourceInst {
                address: Address {
                    context: ContextId(7),
                    pc: 0x401020,
                },
                bytes: Box::new([0x0f, 0x0b]),
            }]),
        );
    }
    let window = PseudoWindow::Blocks {
        blocks: [0].into(),
        limit_blocks: None,
    };
    for strict in [false, true] {
        let mut f = retained(&fixture, strict);
        let check = |text: &str| {
            assert!(
                text.contains("UnsupportedInstruction at 0x401020/ctx7"),
                "{text}"
            );
        };
        check(&fixture.show(strict));
        check(&fixture.render(
            &PseudoOptions {
                strict,
                window: Some(&window),
                ..Default::default()
            },
            MemoryContract::Normal,
            None,
            None,
        ));
        check(&f.render());
        check(&f.zoom([BlockId(0), BlockId(1)]).unwrap().render());
        f.set_node_comment(f.block(BlockId(0)).unwrap(), Some("hot path".into()))
            .unwrap();
        let zoom = f.zoom([BlockId(0)]).unwrap();
        check(&zoom.render());
        for text in [f.to_json().unwrap(), zoom.to_json().unwrap()] {
            let doc = document(&text);
            let diagnostics = &doc["functions"][0]["diagnostics"];
            assert!(
                diagnostics
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|d| d["kind"] == "UnsupportedInstruction"
                        && d["source"] == json!({"context":7,"pc":"0x401020"})),
                "{diagnostics}"
            );
        }
    }
}

#[test]
fn clampf_inverts_whole_parallel_edges_and_edits_never_dump_debug() {
    let fixture = Fixture::new(
        "fn @clampf(%choose: bv1, %x: bv32, %y: bv32) -> (bv32, bv32) {
        entry: %delta: bv32 = sub %x, %y
            write_reg[0, bv32] %delta
            br_if %choose, join(%x, %y), join(%y, %x)
        join(%a: bv32, %b: bv32): ret %a, %b
    }",
    );
    let mut f = retained(&fixture, true);
    let branch = f.provenance().statement(term(0)).unwrap();
    let join = f.block(BlockId(1)).unwrap();
    let original = f.render();
    let check = |f: &DecompFunc| {
        let text = f.render();
        assert!(
            text.contains("if (") && text.contains("goto bb1("),
            "{text}"
        );
        for dump in [
            "Binary(",
            "WriteReg(",
            "BranchIf {",
            "Call(",
            "BlockId(",
            "ValueId(",
            "Transfer {",
            "Return(",
            "ExprId(",
        ] {
            assert!(!text.contains(dump), "{text}");
        }
        text
    };
    let order = |text: &str| {
        text.find("goto bb1(%1, %2);").unwrap() < text.find("goto bb1(%2, %1);").unwrap()
    };
    assert!(order(&original));
    f.invert_conditional(branch).unwrap();
    assert!(!order(&check(&f)));
    assert!(!order(&f.zoom([BlockId(0)]).unwrap().render()));
    let doc = document(&f.zoom([BlockId(0)]).unwrap().to_json().unwrap());
    let edges = &doc["functions"][0]["boundary_edges"];
    for (i, pair) in [[1, 2], [2, 1]].into_iter().enumerate() {
        assert_eq!(edges[i]["ordinal"], i);
        let bindings = &edges[i]["edge"]["parallel_bindings"];
        for (j, value) in pair.into_iter().enumerate() {
            assert_eq!(bindings[j]["argument"], value);
        }
    }
    f.invert_conditional(branch).unwrap();
    assert_eq!(check(&f), original);
    f.rename_expression(ExprId(1), "value").unwrap();
    assert!(check(&f).contains("goto bb1(value, %2);"));
    f.set_node_comment(branch, Some("select the lane".into()))
        .unwrap();
    assert!(check(&f).contains("// select the lane"));
    f.toggle_expansion(ExprId(3)).unwrap();
    assert!(check(&f).contains("sub(value, %2)"));
    f.set_display_hint(ExprId(2), Some(DisplayHint::Type("limit".into())))
        .unwrap();
    assert!(check(&f).contains("type: limit"));
    f.toggle_collapse(join).unwrap();
    assert!(check(&f).contains("omitted 1 blocks"));
    f.toggle_collapse(join).unwrap();
    assert!(check(&f).contains("bb1("));
    DecompVerifier::verify(&f).unwrap();
}

#[test]
fn enclosing_switch_uses_one_transfer_per_cut_and_keeps_parallel_bindings() {
    let f = retained(
        &Fixture::new(
            "fn @permute(%key: bv32, %x: bv64, %y: bv64) -> (bv64, bv64) {
        entry: %first: bv1 = eq %key, 1:bv32
            br_if %first, join(%x, %y), next
        next: %second: bv1 = eq %key, 2:bv32
            br_if %second, join(%y, %x), fallback
        fallback: jump join(7:bv64, 8:bv64)
        join(%a: bv64, %b: bv64): ret %a, %b
    }",
        ),
        false,
    );
    let whole = f
        .zoom([BlockId(0), BlockId(1), BlockId(2)])
        .unwrap()
        .render();
    assert!(
        whole.contains("switch (") && whole.contains("case 0x2:") && whole.contains("default:"),
        "{whole}"
    );
    for pair in ["%1, %2", "%2, %1", "0x7:bv64, 0x8:bv64"] {
        assert_eq!(
            whole.matches(&format!("goto bb3({pair});")).count(),
            1,
            "{whole}"
        );
    }
    assert_eq!(whole.matches("goto bb3").count(), 3, "{whole}");
    assert!(!whole.contains("break;"), "{whole}");
    let opened = f.zoom([BlockId(0), BlockId(2)]).unwrap().render();
    assert!(
        !opened.contains("switch (") && !opened.contains("case "),
        "{opened}"
    );
    assert!(
        opened.contains("goto bb1;") && opened.contains("goto bb3(%1, %2);"),
        "{opened}"
    );
    assert!(!opened.contains("goto bb3(%2, %1);"), "{opened}");
}

#[test]
fn fp_predicate_stays_with_edge_zero_across_planner_and_user_inversions() {
    let mut f = retained(
        &Fixture::new(
            "fn @optional(%x: bv32, %y: bv32, %p: bv64) -> () {
        entry: %lt: bv1, %flags: bv5 = flt[f32, ieee] %x, %y, 0:bv3
            br_if %lt, done, store
        store: write_mem[bv32, le, align=1] %p, %x
            jump done
        done: ret
    }",
        ),
        false,
    );
    let branch = f.provenance().statement(term(0)).unwrap();
    // The empty true arm makes the planner lead with edge 1. Inverting
    // again must restore the ordered comparison, including its NaN behavior.
    for (inverted, op, target) in [(false, "f32.ge_or_unordered", 1), (true, "f32.lt", 2)] {
        if inverted {
            f.invert_conditional(branch).unwrap();
        }
        let text = f.render();
        assert!(text.contains(&format!("if ({op}(%0, %1)) {{")), "{text}");
        let cut = f.zoom([BlockId(0)]).unwrap();
        let text = cut.render();
        assert!(
            text.contains(&format!("if ({op}(%0, %1)) goto bb{target};")),
            "{text}"
        );
        for (full, json) in [
            (true, f.to_json().unwrap()),
            (false, cut.to_json().unwrap()),
        ] {
            let doc = document(&json);
            let row = doc["functions"][0]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["id"] == branch.0)
                .unwrap();
            if full {
                assert_eq!(row["transfer"], json!({"kind":"if","inverted":true}));
            }
            assert_eq!(row["invert_display"], inverted);
            assert_eq!(row["edges"][0]["target"], 2);
            assert_eq!(row["edges"][1]["target"], 1);
            assert_eq!(row["fp_predicate"]["operator"], "f32.lt");
        }
    }
}

#[test]
fn bound_call_continuation_does_not_repeat_call_or_folded_input_pcs() {
    let fixture = Fixture::new(
        "fn @conditional_call(%object: bv64, %other: bv64, %c: bv1) -> () {
        entry: br_if %c, invoke, done(%other)
        invoke: %table: bv64 = read_mem[bv64, le, align=1] %object
            %slot: bv64 = add %table, 0x60:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %method, done(%object)
        done(%p: bv64): write_mem[bv64, le, align=1] %p, 0:bv64
            ret
    }",
    )
    .pc(inst(1, 0), 0x1110)
    .pc(inst(1, 2), 0x1120)
    .pc(term(1), 0x1130);
    for verbose in [false, true] {
        let text = fixture.render(
            &PseudoOptions {
                verbose,
                ..Default::default()
            },
            MemoryContract::Normal,
            None,
            None,
        );
        assert!(
            text.lines().any(|line| line.trim() == "bind bb2(%0);"),
            "{text}"
        );
        for pc in ["@0x1110", "@0x1120", "@0x1130"] {
            assert_eq!(text.matches(pc).count(), 1, "{text}");
        }
        if !verbose {
            assert!(text.contains("// @0x1110 @0x1120 @0x1130"), "{text}");
        }
    }
}

#[test]
fn a_new_exit_in_an_implicit_else_stays_exclusive_after_inversion() {
    let mut f = retained(
        &Fixture::new(
            "fn @optional(%c: bv1, %p: bv64) -> () {
        entry: br_if %c, store, done
        store: write_mem[bv32, le, align=1] %p, 1:bv32
            jump done
        done: ret
    }",
        ),
        false,
    );
    let branch = f.provenance().statement(term(0)).unwrap();
    let arms = |f: &DecompFunc| {
        let text = f.zoom([BlockId(0), BlockId(1)]).unwrap().render();
        let (yes, no) = text.split_once("} else {").expect(&text);
        for arm in [yes, no] {
            assert_eq!(arm.matches("goto bb2;").count(), 1, "{text}");
        }
        (yes.contains("*(bv32*)"), no.contains("*(bv32*)"))
    };
    assert_eq!(arms(&f), (true, false));
    f.invert_conditional(branch).unwrap();
    assert_eq!(arms(&f), (false, true));
}

#[test]
fn a_cut_return_join_is_not_an_inline_return_or_a_fallthrough() {
    let f = retained(
        &Fixture::new(
            "fn @shared(%c: bv1, %a: bv64, %b: bv64) -> bv64 {
        entry: br_if %c, a, b
        a: jump join(%a)
        b: jump join(%b)
        join(%v: bv64): ret %v
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("return %1;") && full.contains("return %2;"),
        "{full}"
    );
    assert_eq!(full, f.zoom((0..4).map(BlockId)).unwrap().render());
    let partial = f.zoom([BlockId(1), BlockId(3)]).unwrap().render();
    assert!(
        partial.contains("goto bb3(%1);") && partial.contains("bb3(%3: bv64):"),
        "{partial}"
    );
    let returns = partial
        .lines()
        .filter(|s| s.trim_start().starts_with("return "));
    assert_eq!(returns.count(), 1, "{partial}");
    assert!(partial.contains("return (%3);"), "{partial}");
}

#[test]
fn zoom_imports_the_operand_of_a_recovered_alignment_guard() {
    let f = retained(
        &Fixture::new(
            "fn @align() -> () {
            entry: %ptr: bv64 = read_input[1, bv64]
                %masked: bv64 = and %ptr, 1:bv64
                %bad: bv1 = ne %masked, 0:bv64
                jump check
            check: br_if %bad, fault, success
            fault: trap[2]
                trap_exit[2]
            success: ret
            }",
        ),
        false,
    );
    let zoom = f.zoom([BlockId(1), BlockId(2)]).unwrap();
    DecompVerifier::verify_zoom(&zoom).unwrap();
    let text = zoom.render();
    assert!(text.contains("require_aligned(%0, 2)"), "{text}");
    assert!(text.contains("external defs: %0: bv64") && !text.contains("%2: bv1"), "{text}");
}

#[test]
fn zoom_declares_the_only_use_inside_an_inline_fault_snapshot() {
    let f = retained(
        &Fixture::new(
            "fn @snapshot(%bad: bv1) -> () {
            entry: %v: bv32 = read_input[1, bv32]
                jump check
            check: br_if %bad, fault, ok
            fault: write_reg[0, bv32] %v
                trap[2]
                trap_exit[2]
            ok: ret
            }",
        ),
        false,
    );
    let zoom = f.zoom([BlockId(1), BlockId(2)]).unwrap();
    DecompVerifier::verify_zoom(&zoom).unwrap();
    let text = zoom.render();
    assert!(text.contains("external defs: %1: bv32"), "{text}");
    assert!(text.lines().any(|line| line.contains("snapshot: {") && line.contains(" = %1;")), "{text}");
    assert_eq!(text.matches("%1").count(), 2, "{text}");
}

#[test]
fn zoom_expands_a_fault_snapshot_to_define_a_hinted_local_before_its_commit() {
    let mut f = retained(
        &Fixture::new(
            "fn @snapshot(%bad: bv1, %v: bv32) -> () {
            entry: br_if %bad, fault, ok
            fault: %sum: bv32 = add %v, 1:bv32
                write_reg[0, bv32] %sum
                trap[2]
                trap_exit[2]
            ok: ret
            }",
        ),
        false,
    );
    let blocks = [BlockId(0), BlockId(1)];
    let folded = f.zoom(blocks).unwrap().render();
    assert!(folded.contains("snapshot: {") && !folded.contains("%2"), "{folded}");

    f.set_display_hint(ExprId(2), Some(DisplayHint::Type("fault_word".into())))
        .unwrap();
    let zoom = f.zoom(blocks).unwrap();
    DecompVerifier::verify_zoom(&zoom).unwrap();
    let text = zoom.render();
    let (_, fault) = text.split_once("else { // trap[2] (exits)").expect(&text);
    let (definition, commit) = fault.split_once(" = %2 /* type: fault_word */;").expect(&text);
    assert!(definition.contains("%2 /* type: fault_word */: bv32 = "), "{text}");
    assert!(commit.contains("trap[2]();") && commit.contains("trap_exit[2];"), "{text}");
}

#[test]
fn guard_snapshot_has_one_owner_and_only_runs_on_the_fault_path() {
    let f = retained(
        &Fixture::new(
            "fn @guard(%ptr: bv64) -> () {
        entry: %mask: bv64 = and %ptr, 15:bv64
            %bad: bv1 = ne %mask, 0:bv64
            br_if %bad, fault, ok
        fault: trap[2]
            jump ok
        ok: ret
    }",
        ),
        false,
    );
    let enclosed = f.zoom([BlockId(0), BlockId(1)]).unwrap().render();
    assert!(
        enclosed.contains("require_aligned(") && enclosed.contains("goto bb2;"),
        "{enclosed}"
    );
    assert_eq!(enclosed.matches("trap[2]();").count(), 1, "{enclosed}");
    let outside = f.zoom([BlockId(0), BlockId(2)]).unwrap().render();
    assert!(
        !outside.contains("trap[2]();") && outside.contains("goto bb1;"),
        "{outside}"
    );
    let snapshot = f.zoom([BlockId(1)]).unwrap().render();
    assert_eq!(snapshot.matches("trap[2]();").count(), 1, "{snapshot}");
    assert!(snapshot.contains("goto bb2;"), "{snapshot}");
}

#[test]
fn intact_diamond_exits_skip_the_sibling_of_an_opened_branch() {
    let f = retained(
        &Fixture::new(
            "fn @nested(%outer: bv1, %inner: bv1, %p: bv64) -> () {
        entry: br_if %outer, diamond, b
        diamond: br_if %inner, left, right
        left: write_mem[bv32, le, align=1] %p, 1:bv32
            jump join
        right: write_mem[bv32, le, align=1] %p, 2:bv32
            jump join
        b: write_mem[bv32, le, align=1] %p, 3:bv32
            jump c
        c: write_mem[bv32, le, align=1] %p, 4:bv32
            jump join
        join: ret
    }",
        ),
        false,
    );
    let text = f.zoom([0, 1, 2, 3, 4, 6].map(BlockId)).unwrap().render();
    let (_, inner) = text.split_once("if (%1) {").expect(&text);
    let (arms, sibling) = inner.split_once("bb4:").expect(&text);
    let (left, right) = arms.split_once("} else {").expect(&text);
    for (arm, value) in [(left, 1), (right, 2)] {
        let (_, exit) = arm.split_once(&format!("= 0x{value}:bv32;")).expect(&text);
        assert!(exit.trim_start().starts_with("goto bb6;"), "{text}");
    }
    assert!(
        sibling.contains("= 0x3:bv32;") && sibling.contains("goto bb5;"),
        "{text}"
    );
    assert!(
        sibling.contains("bb6:") && !sibling.contains("= 0x4:bv32;"),
        "{text}"
    );
}

#[test]
fn zoom_reveals_unused_join_bindings_in_mutually_exclusive_arms() {
    let f = retained(
        &Fixture::new(
            "fn @bindings(%c: bv1, %p: bv64) -> () {
        prologue: jump test
        test: br_if %c, store, join(2:bv32)
        store: write_mem[bv32, le, align=1] %p, 1:bv32
            jump join(3:bv32)
        join(%unused: bv32): ret
    }",
        ),
        false,
    );
    assert!(!f.render().contains("bind bb3("));
    let text = f.zoom([1, 2, 3].map(BlockId)).unwrap().render();
    let (yes, no) = text.split_once("} else {").expect(&text);
    assert!(yes.contains("bind bb3(0x3:bv32);"), "{text}");
    assert!(no.trim_start().starts_with("bind bb3(0x2:bv32);"), "{text}");
    assert_eq!(text.matches("bind bb3(").count(), 2, "{text}");
    assert!(no.contains("bb3(%2: bv32):"), "{text}");
}

#[test]
fn zoom_defines_a_newly_visible_binding_rhs_in_its_own_arm() {
    let f = retained(
        &Fixture::new(
            "fn @bindings(%c: bv1, %p: bv64, %x: bv32) -> () {
        prologue: jump test
        test: br_if %c, store, compute
        store: write_mem[bv32, le, align=1] %p, 1:bv32
            jump join(3:bv32)
        compute: %rhs: bv32 = add %x, 1:bv32
            jump join(%rhs)
        join(%unused: bv32): ret
    }",
        ),
        false,
    );
    assert!(!f.render().contains("bind bb4("));
    let text = f.zoom([1, 2, 3, 4].map(BlockId)).unwrap().render();
    let (yes, no) = text.split_once("} else {").expect(&text);
    assert!(yes.contains("bind bb4(0x3:bv32);"), "{text}");
    let (before, _) = no.split_once("bind bb4(%3);").expect(&text);
    assert!(before.contains("%3: bv32 = (%2 + 1);"), "{text}");
    assert_eq!(text.matches("%3: bv32 =").count(), 1, "{text}");
}

#[test]
fn promoted_carry_binding_restores_all_adc_lanes_and_captures_the_sum_once() {
    // Exercise a dead producer, a folded sum, and a sum already printed at
    // its original site. All three plans originally suppress the carry.
    for stores in [
        "",
        "write_mem[bv32, le, align=1] %p, %sum",
        "write_mem[bv32, le, align=1] %p, %sum\nwrite_mem[bv32, le, align=1] %p, %sum",
    ] {
        let f = retained(
            &Fixture::new(&format!(
                "fn @carry(%cond: bv1, %x: bv32, %p: bv64) -> () {{
            prologue: jump test
            test: br_if %cond, compute, other
            compute: %sum: bv32, %carry: bv1, %overflow: bv1 = adc %x, 1:bv32, 0:bv1
                {stores}
                jump join(%carry)
            other: write_mem[bv32, le, align=1] %p, 0:bv32
                jump join(0:bv1)
            join(%unused: bv1): ret
        }}"
            )),
            false,
        );
        let full = f.render();
        assert!(
            !full.contains("adc<") && !full.contains("bind bb4("),
            "{full}"
        );
        let text = f.zoom([1, 2, 3, 4].map(BlockId)).unwrap().render();
        let (arm, _) = text.split_once("bind bb4(%4);").expect(&text);
        assert!(
            arm.contains("%3: bv32, %4: bv1, %5: bv1 = adc<bv32>(%1, 1, 0);"),
            "{text}"
        );
        assert_eq!(text.matches("adc<").count(), 1, "{text}");
        assert!(!text.contains("%1 + 0x1:bv32"), "{text}");
        assert_eq!(
            arm.matches(" = %3;").count(),
            stores.lines().count(),
            "{text}"
        );
    }
}

#[test]
fn renamed_sbb_flag_restores_the_original_borrow_chain_not_the_mask_rewrite() {
    let mut f = retained(
        &Fixture::new(
            "fn @mask(%y: bv32, %x: bv32) -> bv32 {
        entry:
            %d: bv32, %borrow: bv1, %overflow: bv1 = sbb 0:bv32, %y, 0:bv1
            %r: bv32, %cf: bv1, %of: bv1 = sbb %x, %x, %borrow
            ret %r
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("select<bv32>") && !full.contains("sbb<"),
        "{full}"
    );
    f.rename_expression(ExprId(6), "carry").unwrap();
    let text = f.render();
    assert!(
        text.contains("%2: bv32, %3: bv1, %4: bv1 = sbb<bv32>(0, %0, 0);"),
        "{text}"
    );
    assert!(
        text.contains("%5: bv32, carry: bv1, %7: bv1 = sbb<bv32>(%1, %1, %3);"),
        "{text}"
    );
    assert!(
        text.contains("return (%5);") && !text.contains("select<"),
        "{text}"
    );
}

#[test]
fn restored_sbb_revives_both_inputs_of_its_dead_join_parameter() {
    let mut f = retained(
        &Fixture::new(
            "fn @join_mask(%cond: bv1, %borrow: bv1, %x: bv32, %y: bv32) -> bv32 {
        entry: br_if %cond, left, right
        left: %rhs: bv32 = add %x, 1:bv32
            jump join(%rhs)
        right: jump join(%y)
        join(%same: bv32):
            %r: bv32, %cf: bv1, %of: bv1 = sbb %same, %same, %borrow
            ret %r
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("select<bv32>") && !full.contains("bind bb3("),
        "{full}"
    );
    f.rename_expression(ExprId(7), "carry").unwrap();
    let text = f.render();
    let (arms, join) = text.split_once("bb3(%5: bv32):").expect(&text);
    let (first, second) = arms.split_once("} else {").expect(&text);
    let (left, right) = if first.contains("if (!(%0))") {
        (second, first)
    } else {
        (first, second)
    };
    assert!(
        left.contains("%4: bv32 = (%2 + 1);") && left.contains("bind bb3(%4);"),
        "{text}"
    );
    assert!(right.contains("bind bb3(%3);"), "{text}");
    assert!(
        join.contains("%6: bv32, carry: bv1, %8: bv1 = sbb<bv32>(%5, %5, %1);"),
        "{text}"
    );
    assert_eq!(text.matches("bb3(%5: bv32):").count(), 1, "{text}");
}

#[test]
fn early_return_fallthrough_binds_the_restored_sbb_parameter() {
    let mut f = retained(
        &Fixture::new(
            "fn @early_mask(%early: bv1, %x: bv32, %borrow: bv1) -> bv32 {
        entry: br_if %early, stop, work(%x)
        stop: ret 7:bv32
        work(%same: bv32):
            %r: bv32, %cf: bv1, %of: bv1 = sbb %same, %same, %borrow
            jump done
        done: ret %r
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("select<bv32>") && !full.contains("bind bb2("),
        "{full}"
    );
    f.rename_expression(ExprId(5), "carry").unwrap();
    let text = f.render();
    let (early, work) = text.split_once("bind bb2(%1);").expect(&text);
    assert!(
        early.contains("return (0x7:bv32);") && early.trim_end().ends_with('}'),
        "{text}"
    );
    assert!(work.trim_start().starts_with("bb2(%3: bv32):"), "{text}");
    assert!(
        work.contains("%4: bv32, carry: bv1, %6: bv1 = sbb<bv32>(%3, %3, %2);"),
        "{text}"
    );
    assert_eq!(text.matches("bind bb2(").count(), 1, "{text}");
}

#[test]
fn implicit_do_while_backedge_binds_the_restored_sbb_parameter_only_on_continue() {
    for (latch, test) in [
        ("br_if %again, work(%next), done", "%0"),
        (
            "br_if %again, done, latch\nlatch: jump work(%next)",
            "!(%0)",
        ),
    ] {
        let mut f = retained(
            &Fixture::new(&format!(
                "fn @loop_mask(%again: bv1, %initial: bv32, %next: bv32, %borrow: bv1) -> bv32 {{
            entry: jump work(%initial)
            work(%same: bv32):
                %r: bv32, %cf: bv1, %of: bv1 = sbb %same, %same, %borrow
                {latch}
            done: ret %r
        }}"
            )),
            false,
        );
        let full = f.render();
        assert!(
            full.contains(&format!("}} while ({test});")) && !full.contains("bind bb1("),
            "{full}"
        );
        f.rename_expression(ExprId(6), "carry").unwrap();
        let text = f.render();
        let (entry, body) = text.split_once("loop {").expect(&text);
        assert!(
            entry.contains("bind bb1(%1);") && entry.contains("bb1(%4: bv32):"),
            "{text}"
        );
        let (compute, update) = body.split_once(&format!("if ({test}) {{")).expect(&text);
        assert!(compute.contains("sbb<bv32>(%4, %4, %3);") && !body.contains("while ("), "{text}");
        let (back, exit) = update.split_once("break;").expect(&text);
        assert_eq!(
            back.trim_end().strip_suffix('}').expect(&text).trim(),
            "continue bb1(%2); // parallel",
            "{text}"
        );
        assert_eq!(text.matches("bind bb1(").count(), 1, "{text}");
        assert!(exit.contains("return (%5);"), "{text}");
    }
}

#[test]
fn else_if_with_a_revived_incoming_binding_opens_before_the_nested_test() {
    let mut f = retained(
        &Fixture::new(
            "fn @cascade_mask(%first: bv1, %second: bv1, %x: bv32, %borrow: bv1, %p: bv64) -> () {
        entry: br_if %first, a, next(%x)
        a: write_mem[bv32, le, align=1] %p, 1:bv32
            jump done
        next(%same: bv32): br_if %second, b, c
        b: %r: bv32, %cf: bv1, %of: bv1 = sbb %same, %same, %borrow
            write_mem[bv32, le, align=1] %p, %r
            jump done
        c: write_mem[bv32, le, align=1] %p, 3:bv32
            jump done
        done: ret
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("} else if (%1)") && !full.contains("bind bb2("),
        "{full}"
    );
    f.rename_expression(ExprId(7), "carry").unwrap();
    let text = f.render();
    let (_, second) = text.split_once("} else {").expect(&text);
    let (setup, arm) = second.split_once("if (%1)").expect(&text);
    assert!(
        setup.trim_start().starts_with("bind bb2(%2);") && setup.contains("bb2(%5: bv32):"),
        "{text}"
    );
    assert!(arm.contains("sbb<bv32>(%5, %5, %3);"), "{text}");
    assert_eq!(text.matches("bind bb2(").count(), 1, "{text}");
}

#[test]
fn switch_miss_binds_a_revived_parameter_before_the_next_case_test() {
    let mut f = retained(
        &Fixture::new(
            "fn @case_mask(%key: bv32, %x: bv32, %borrow: bv1, %p: bv64) -> () {
        prologue: jump first
        first: %one: bv1 = eq %key, 1:bv32
            br_if %one, a, next(%x)
        a: write_mem[bv32, le, align=1] %p, 1:bv32
            jump done
        next(%same: bv32): %two: bv1 = eq %key, 2:bv32
            br_if %two, b, c
        b: %r: bv32, %cf: bv1, %of: bv1 = sbb %same, %same, %borrow
            write_mem[bv32, le, align=1] %p, %r
            jump done
        c: write_mem[bv32, le, align=1] %p, 3:bv32
            jump done
        done: ret
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("switch (") && !full.contains("bind bb3("),
        "{full}"
    );
    let zoom = f.zoom((1..7).map(BlockId)).unwrap().render();
    f.rename_expression(ExprId(8), "carry").unwrap();
    let edited = f.render();
    assert!(edited.contains("sbb<bv32>(%5, %5, %2);"), "{edited}");
    for text in [zoom, edited] {
        let (first, _) = text.split_once("bb3(%5: bv32):").expect(&text);
        assert!(
            first.contains("goto bb3(%1);") && !first.contains("switch ("),
            "{text}"
        );
        assert_eq!(text.matches("goto bb3(%1);").count(), 1, "{text}");
    }
}

#[test]
fn promoted_second_case_comparison_executes_on_the_first_miss_path() {
    let f = retained(
        &Fixture::new(
            "fn @case_result(%key: bv32) -> () {
        prologue: jump first
        first: %one: bv1 = eq %key, 1:bv32
            br_if %one, join(0:bv1), second
        second: %two: bv1 = eq %key, 2:bv32
            br_if %two, join(%two), fallback
        fallback: jump join(1:bv1)
        join(%unused: bv1): ret
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(
        full.contains("switch (") && full.contains("case 0x2:") && full.contains("break;"),
        "{full}"
    );
    let zoom = f.zoom([1, 2, 3, 4].map(BlockId)).unwrap();
    for (json, kind) in [
        (f.to_json().unwrap(), "case"),
        (zoom.to_json().unwrap(), "branch"),
    ] {
        let doc = document(&json);
        let nodes = doc["functions"][0]["nodes"].as_array().unwrap();
        for b in [1, 2] {
            let id = f.provenance().statement(term(b)).unwrap();
            let row = nodes.iter().find(|r| r["id"] == id.0).unwrap();
            assert_eq!(row["transfer"]["kind"], kind, "{row}");
        }
    }
    let text = zoom.render();
    assert!(
        !text.contains("switch (") && !text.contains("break;"),
        "{text}"
    );
    let (first, second) = text.split_once("bb2:").expect(&text);
    assert!(
        first.contains("goto bb4(0x0:bv1);") && first.contains("goto bb2;"),
        "{text}"
    );
    let (setup, branch) = second.split_once("if (%2)").expect(&text);
    assert!(setup.contains("%2: bv1 = (%0 == 2);"), "{text}");
    assert_eq!(text.matches("%2: bv1 =").count(), 1, "{text}");
    let (matched, miss) = branch.split_once("} else {").expect(&text);
    assert!(
        matched.contains("goto bb4(%2);") && miss.contains("goto bb3;"),
        "{text}"
    );
    assert!(
        miss.contains("goto bb4(0x1:bv1);") && miss.contains("bb4(%3: bv1):"),
        "{text}"
    );
}

#[test]
fn else_if_reifies_its_comparison_inside_else_when_the_load_is_imported() {
    let f = retained(
        &Fixture::new(
            "fn @cascade(%first: bv1, %p: bv64) -> () {
        prologue: %v: bv32 = read_mem[bv32, le, align=1] %p
            jump test
        test: br_if %first, a, other
        other: %c: bv1 = ult %v, 16:bv32
            br_if %c, b, c
        a: write_mem[bv32, le, align=1] %p, 1:bv32
            jump done
        b: write_mem[bv32, le, align=1] %p, 2:bv32
            jump done
        c: write_mem[bv32, le, align=1] %p, 3:bv32
            jump done
        done: ret
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(full.contains("} else if ("), "{full}");
    let text = f.zoom((1..7).map(BlockId)).unwrap().render();
    let (first, rest) = text.split_once("} else {").expect(&text);
    assert!(
        first.contains("%2: bv32") && first.contains("if (%0)"),
        "{text}"
    );
    let (definition, _) = rest.split_once("if (%3)").expect(&text);
    assert!(definition.contains("%3: bv1 = (%2 <u 0x10)"), "{text}");
    assert_eq!(text.matches("%3: bv1 =").count(), 1, "{text}");
}

#[test]
fn zoom_imports_the_predicate_not_the_omitted_load_behind_it() {
    let f = retained(
        &Fixture::new(
            "fn @import(%ptr: bv64) -> bv32 {
        entry: %v: bv32 = read_mem[bv32, le, align=1] %ptr
            %c: bv1 = ult %v, 16:bv32
            jump test
        test: br_if %c, yes, no
        yes: ret 1:bv32
        no: ret 0:bv32
    }",
        ),
        false,
    );
    let full = f.render();
    assert!(full.contains(" <u "), "{full}");
    let text = f.zoom([1, 2, 3].map(BlockId)).unwrap().render();
    assert!(
        text.contains("external defs: %2: bv1") && text.contains("if (%2)"),
        "{text}"
    );
    assert!(!text.contains("%1") && !text.contains(" <u "), "{text}");
}

#[test]
fn zoom_does_not_confuse_a_renamed_import_with_an_intrinsic() {
    let mut f = retained(
        &Fixture::new(
            "fn @import(%ptr: bv64) -> bv32 {
            entry: %v: bv32 = read_mem[bv32, le, align=1] %ptr
                %c: bv1 = ult %v, 16:bv32
                jump test
            test: br_if %c, yes, no
            yes: %r: bv32 = read_input[1, bv32]
                ret %r
            no: ret 0:bv32
            }",
        ),
        false,
    );
    f.rename_expression(ExprId(1), "read_input").unwrap();
    f.rename_expression(ExprId(2), "branch_bit").unwrap();
    let text = f.zoom([1, 2, 3].map(BlockId)).unwrap().render();
    assert!(text.contains("read_input[1, bv32]()") && text.contains("if (branch_bit)"), "{text}");
    let imports = text.lines().find(|line| line.contains("external defs:")).expect(&text);
    assert!(imports.contains("branch_bit: bv1") && !imports.contains("read_input"), "{text}");
}

#[test]
fn renamed_loop_test_is_recomputed_after_the_backedge_binding() {
    let mut f = retained(
        &Fixture::new(
            "fn @once() -> () {
        entry: jump head(0:bv1)
        head(%i: bv1): %test: bv1 = not %i
            br_if %test, body, done
        body: jump head(1:bv1)
        done: ret
    }",
        ),
        false,
    );
    let original = f.render();
    assert!(
        original.contains("while (") && !original.contains("while ({"),
        "{original}"
    );
    f.rename_expression(ExprId(1), "test").unwrap();
    let text = f.render();
    let (before, evaluation) = text.split_once("while ({").expect(&text);
    let (evaluation, body) = evaluation.split_once("}) {").expect(&text);
    assert!(!before.contains("test: bv1 ="), "{text}");
    assert!(
        evaluation.contains("test: bv1 = not<bv1>(%0);") && evaluation.trim_end().ends_with("test"),
        "{text}"
    );
    assert!(body.contains("bind bb1(0x1:bv1);"), "{text}");
    assert_eq!(text, f.zoom((0..4).map(BlockId)).unwrap().render());
}

fn folded_dispatch() -> DecompFunc {
    retained(
        &Fixture::new(
            "fn @dispatch(%object: bv64) -> () {
        entry: %table: bv64 = read_mem[bv64, le, align=1] %object
            %slot: bv64 = add %table, 0x60:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %method, done
        done: ret
    }",
        ),
        false,
    )
}

#[test]
fn named_table_and_slot_are_not_reloaded_by_inline_dispatch() {
    let mut f = folded_dispatch();
    f.rename_expression(ExprId(1), "table").unwrap();
    let text = f.render();
    let (_, call) = text.split_once("table: bv64 = *%0;").expect(&text);
    assert!(
        call.contains("table") && !call.contains("->vtable"),
        "{text}"
    );
    assert_eq!(text.matches("*%0").count(), 1, "{text}");

    f.rename_expression(ExprId(2), "slot").unwrap();
    let text = f.render();
    let (setup, call) = text.split_once("(*slot)(").expect(&text);
    assert!(
        setup.contains("slot: bv64 = (table + 0x60);"),
        "{text}"
    );
    assert!(
        !call.contains("->vtable") && !call.contains("*%0"),
        "{text}"
    );
}

#[test]
fn named_method_load_is_the_captured_dispatch_target() {
    let mut f = folded_dispatch();
    let original = f.render();
    assert!(original.contains("%0->vtable->slot_60("), "{original}");
    f.rename_expression(ExprId(3), "method").unwrap();
    let text = f.render();
    let (capture, call) = text.split_once("method: bv64 = ").expect(&text);
    assert!(!capture.contains("method("), "{text}");
    assert!(
        call.lines()
            .skip(1)
            .any(|line| line.trim_start().starts_with("method(")),
        "{text}"
    );
    assert!(!text.contains("->slot_60("), "{text}");
}

#[test]
fn site_slice_keeps_a_seeded_store_on_a_constant_false_branch() {
    let fixture = Fixture::new(
        "fn @slice(%x: bv64, %p: bv64) -> () {
        entry: %shifted: bv64 = shl %x, 1:bv64
            %odd: bv1 = extract[0, bv1] %shifted
            br_if %odd, yes, no
        yes: write_mem[bv8, le, align=1] %p, 42:bv8
            jump join
        no: write_mem[bv8, le, align=1] %p, 7:bv8
            jump join
        join: ret
        }",
    );
    let whole = fixture.show(false);
    assert!(!whole.contains("0x2a:bv8") && whole.contains("0x7:bv8"), "{whole}");
    let window = PseudoWindow::Slice {
        direction: "backward",
        seed: "site:bb1:0".into(),
        seed_sites: [inst(1, 0)].into(),
        retained_sites: [inst(1, 0)].into(),
        retained_blocks: [0, 1, 2, 3].into(),
        radius_blocks: None,
        limit_blocks: None,
        header_notes: vec![],
    };
    let text = fixture.render(
        &PseudoOptions { window: Some(&window), ..Default::default() },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(text.contains("*(bv8*)(%1) = 0x2a:bv8;"), "{text}");
}

#[test]
fn strict_return_slice_imports_a_load_from_the_same_block() {
    let fixture = Fixture::new(
        "fn @read(%p: bv64) -> bv32 {
        entry: %v: bv32 = read_mem[bv32, le, align=1] %p
            ret %v
    }",
    );
    let window = PseudoWindow::Slice {
        direction: "backward",
        seed: "site:bb0:term".into(),
        seed_sites: [term(0)].into(),
        retained_sites: [term(0)].into(),
        retained_blocks: [0].into(),
        radius_blocks: None,
        limit_blocks: None,
        header_notes: vec![],
    };
    let text = fixture.render(
        &PseudoOptions {
            strict: true,
            window: Some(&window),
            ..Default::default()
        },
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(
        text.contains("external defs: %1: bv32") && text.contains("return (%1);"),
        "{text}"
    );
    assert!(
        !text.contains("%1: bv32 =") && !text.contains("*(bv32*)"),
        "{text}"
    );
}

#[test]
fn non_strict_branch_slice_keeps_the_comparison_of_an_imported_load() {
    let fixture = Fixture::new(
        "fn @check(%p: bv64) -> bv32 {
        entry: %v: bv32 = read_mem[bv32, le, align=1] %p
            %c: bv1 = ult %v, 16:bv32
            br_if %c, yes, no
        yes: ret 1:bv32
        no: ret 0:bv32
    }",
    );
    let window = PseudoWindow::Slice {
        direction: "backward",
        seed: "site:bb0:term".into(),
        seed_sites: [term(0)].into(),
        retained_sites: [term(0)].into(),
        retained_blocks: [0].into(),
        radius_blocks: None,
        limit_blocks: None,
        header_notes: vec![],
    };
    let text = fixture.render(
        &PseudoOptions {
            window: Some(&window),
            ..Default::default()
        },
        MemoryContract::Normal,
        None,
        None,
    );
    let (before, _) = text.split_once("if (%2)").expect(&text);
    assert!(
        before.contains("external defs: %1: bv32") && !text.contains("%1: bv32 ="),
        "{text}"
    );
    assert!(before.contains("%2: bv1 = (%1 <u 0x10)"), "{text}");
    assert_eq!(text.matches("%2: bv1 =").count(), 1, "{text}");
}

#[test]
fn prepared_text_uses_the_supplied_win64_argument_bank_but_retained_reports_do_not() {
    let fixture = Fixture::new(
        "fn @capture() -> bv64 {
        entry: %arg: bv64 = read_reg[7, bv64]
            ret %arg
    }",
    );
    let abi = Abi {
        args: &[RegId(7)],
        ..ABI
    };
    let opts = PseudoOptions::default();
    let raw = fixture.render_abi(
        &opts,
        MemoryContract::Normal,
        None,
        None,
        (FrameContract::AbiPrivateLocals, &abi),
    );
    let (_, prepared) = fixture.with_prepared_abi(&abi, MemoryContract::Normal, None, |input| {
        let text = render_pseudo_to_string(input, &opts, None).unwrap();
        let err = decompile_report(input, ENTRY, &opts, None).unwrap_err();
        assert!(err.to_string().contains("invalid recovery recipe"), "{err}");
        text
    });
    assert!(prepared.contains("return (entry_rdi);"), "{prepared}");
    assert_eq!(prepared, raw);
}

#[test]
fn replayed_disproof_survives_a_zoom_that_omits_the_entry() {
    use ir_core::ast::{Bits, Width};
    use ir_report::pseudo::BranchArm;
    let mut f = retained(
        &Fixture::new(
            "fn @branch(%c: bv1) -> () {
        entry: br_if %c, yes, no
        yes: ret
        no: ret
    }",
        ),
        false,
    );
    f.disprove_entry_exclusion(BranchArm::Else, vec![Bits::from_u64(Width::B1, 0)])
        .unwrap();
    let zoom = f.zoom([BlockId(1)]).unwrap();
    for text in [f.render(), zoom.render()] {
        assert!(
            text.contains("Disproven: replay reached the entry else arm"),
            "{text}"
        );
    }
    let doc = document(&zoom.to_json().unwrap());
    assert_eq!(doc["functions"][0]["proof"]["status"], "Disproven");
}

#[test]
fn strict_infix_and_memory_keep_the_original_listing_bytes() {
    let fixture = Fixture::new(
        "fn @read(%p: bv64, %n: bv32) -> bv32 {
        entry: %x: bv32 = read_mem[bv32, be, align=4] %p
            %y: bv32 = add %x, %n
            write_mem[bv32, le, align=1] %p, %y
            ret %y
    }",
    );
    let opts = PseudoOptions {
        strict: true,
        infix: true,
        ..Default::default()
    };
    let (_, f) = fixture.with_prepared(MemoryContract::Normal, None, |input| {
        decompile_report(input, ENTRY, &opts, None).unwrap()
    });
    let golden = "fn read(%0: bv64, %1: bv32) -> (bv32) { // @0x1000 (ctx 0)
  bb0:
    %2: bv32 = *(bv32*)(%0) /* be align=4 */;
    %3: bv32 = bv32(%2 + %1);
    *(bv32*)(%0) = %3;
    return (%3);
}
";
    for text in [
        fixture.render(&opts, MemoryContract::Normal, None, None),
        f.render(),
        f.zoom([BlockId(0)]).unwrap().render(),
    ] {
        assert!(text.ends_with(golden), "{text}");
    }
}
