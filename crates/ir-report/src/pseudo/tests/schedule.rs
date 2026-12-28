use std::sync::Arc;

use ir_analysis::{
    discover::{DiagnosticKind, Discovery, Limits},
    view::{IrView, PreparedModule},
};
use ir_core::{
    ast::{ContextId, Endian, Op, ValueId},
    provenance::{Provenance, SourceInst},
    text::parse,
};

use super::{DisplayKind as D, *};
use crate::{
    dossier::{Image, Input, ReadonlyContract, Supplements},
    pseudo::{
        DecompFunc, DecompVerifier, ElisionReason, NodeKind, ProofAnnotation, ProofAuthority, ProofStatus,
        PseudoOptions, SummaryKind, TransferKind, decompile_report, tests::fixture_in_frame,
    },
};

type Test = Result<(), Box<dyn std::error::Error>>;
const ENTRY: BlockId = BlockId(0);
const PARALLEL: &str = "fn @clamp(%x: bv32, %y: bv32, %c: bv1) -> (bv32, bv32) {
    entry: br_if %c, end(%x, %y), end(%y, %x)
    end(%a: bv32, %b: bv32): ret %a, %b
}";

fn fixture(text: &str) -> Result<DecompFunc, Box<dyn std::error::Error>> {
    fixture_in_frame(text, PseudoOptions::default(), FrameContract::StrictFlatMemory)
}

fn reject(f: &DecompFunc, reason: &str) {
    let error = DecompVerifier::verify(f).expect_err(reason);
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

// Change only the displayed choice. All other planner evidence and L1 owners
// stay intact, including when a second corruption targets the same site.
fn corrupt(f: &mut DecompFunc, site: Site, change: impl FnOnce(&mut Recovery)) {
    let i = f.display.recipe_id(site).expect("recipe").0;
    let original = f.display.recipes[i].recovery.clone();
    change(&mut f.display.recipes[i].recovery);
    reject(f, "recovery");
    f.display.recipes[i].recovery = original;
}

fn call(r: &mut Recovery) -> &mut CallRecipe {
    let Recovery::Call(c) = r else { panic!("call") };
    Arc::make_mut(c)
}

fn rewrite(r: &mut Recovery) -> &mut Rewrite {
    let Recovery::Rewrite(op) = r else { panic!("rewrite") };
    Arc::make_mut(op)
}

fn edge(source: u32, ordinal: usize) -> EdgeId {
    EdgeId { source: BlockId(source), ordinal }
}

const DIAMOND: &str = "fn @cond(%x: bv32, %y: bv32, %ok: bv1) -> (bv32, bv32) {
        entry: br_if %ok, left, right
        left: barrier[1]
            jump end(%x, %y)
        right: barrier[2]
            jump end(%y, %x)
        end(%a: bv32, %b: bv32): ret %a, %b
    }";

#[test]
fn diamond_sequences_have_one_join_and_exclusive_effects() -> Test {
    let f = fixture(DIAMOND)?;
    let p = f.display_program();
    assert_eq!(p, fixture(DIAMOND)?.display_program());
    let root: Vec<_> = p.children(p.root()).map(|(_, n)| n.kind).collect();
    assert!(root.starts_with(&[
        D::Label(ENTRY),
        D::Conditional { first: edge(0, 0), structured: true },
        D::Join(BlockId(3))
    ]));
    let branch = p.site(Site::Term(ENTRY)).ok_or("conditional")?.owner;
    let arms: Vec<_> = p.children(branch).collect();
    assert_eq!(arms[0].1.kind, D::Sequence(Sequence::Then(edge(0, 0))));
    assert_eq!(arms[1].1.kind, D::Sequence(Sequence::Else(edge(0, 1))));
    for (arm, b) in arms.into_iter().zip([BlockId(1), BlockId(2)]) {
        let sites: Vec<_> = p.children(arm.0).filter_map(|(_, n)| n.kind.site()).collect();
        assert_eq!(sites, [Site::Inst(b, 0), Site::Term(b)]);
        assert!(matches!(f.operation(p.site(sites[0]).ok_or("barrier")?.statement), Some(Op::Barrier(_))));
    }
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn else_barrier_cannot_move_past_the_then_terminator() -> Test {
    let mut f = fixture(DIAMOND)?;
    let p = &mut f.display;
    let branch = p.site(Site::Term(ENTRY)).ok_or("branch")?.owner;
    let (then, otherwise) = {
        let mut arms = p.children(branch).map(|(id, _)| id);
        (arms.next().ok_or("then")?, arms.next().ok_or("else")?.0)
    };
    let site = Site::Inst(BlockId(2), 0);
    let recipe = p.recipe_id(site).ok_or("right barrier")?;
    let old = p.recipes[recipe.0].owner.0;
    // Keep ownership, intervals, per-block order and every transfer intact.
    // Only the path on which the right-hand barrier executes has changed.
    p.nodes[otherwise..=old].rotate_right(1);
    p.nodes[then.0].end += 1;
    p.nodes[otherwise].end = otherwise + 1;
    for node in &mut p.nodes[otherwise + 2..=old] {
        node.end += 1;
    }
    p.recipes[recipe.0].owner = DisplayId(otherwise);
    assert!(p.children(then).filter_map(|(_, n)| n.kind.site()).eq([
        Site::Inst(BlockId(1), 0),
        Site::Term(BlockId(1)),
        site
    ]));
    reject(&f, "reordered display control or effect: Instructions");
    Ok(())
}

#[test]
fn raw_else_cannot_enclose_a_same_target_shared_barrier() -> Test {
    let mut f = fixture(
        "fn @shared(%c: bv1) -> () {
            entry: br_if %c, shared, shared
            shared: barrier[7]
                ret
        }",
    )?;
    let p = &mut f.display;
    let branch = p.site(Site::Term(ENTRY)).ok_or("branch")?.owner;
    assert_eq!(p.nodes[branch.0].kind, D::Conditional { first: edge(0, 0), structured: false });
    let otherwise = p.children(branch).last().ok_or("else")?.0;
    assert_eq!(p.nodes[otherwise.0].kind, D::Sequence(Sequence::Else(edge(0, 1))));
    assert!(p.children(otherwise).next().is_none());
    let barrier = p.site(Site::Inst(BlockId(1), 0)).ok_or("shared barrier")?.owner;
    assert!(p.children(p.root()).any(|(id, _)| id == barrier));

    // Change only the two closing positions. Preorder, instruction runs,
    // semantic owners and both original edge ordinals remain unchanged.
    p.nodes[branch.0].end = barrier.0 + 1;
    p.nodes[otherwise.0].end = barrier.0 + 1;
    assert_eq!(p.children(otherwise).last().map(|(id, _)| id), Some(barrier));
    reject(&f, "display scope boundary");
    Ok(())
}

#[test]
fn loop_tests_distinguish_backedges_and_exit_arguments() -> Test {
    let f = fixture(
        "fn @swap(%x: bv64, %y: bv64) -> (bv64, bv64) {
        entry: jump head(%x, %y)
        head(%a: bv64, %b: bv64):
            %again: bv1 = ult %a, %b
            br_if %again, head(%b, %a), done(%a, %b)
        done(%left: bv64, %right: bv64): ret %left, %right
    }",
    )?;
    let p = f.display_program();
    let loop_node = p
        .children(p.root())
        .find(|(_, n)| n.kind == D::Loop { header: BlockId(1), form: LoopForm::DoWhile })
        .ok_or("do loop")?
        .0;
    let test = p.children(loop_node).last().ok_or("loop test")?;
    assert_eq!(test.1.kind, D::LoopTest { again: edge(1, 0), capture: true });
    assert_eq!(
        p.children(test.0).next().ok_or("backedge")?.1.kind,
        D::Edge { id: edge(1, 0), action: EdgeAction::Bind }
    );
    let back = f.edge(edge(1, 0)).ok_or("back")?;
    let exit = f.edge(edge(1, 1)).ok_or("exit")?;
    assert_eq!(back.bindings[0].argument, exit.bindings[1].argument);
    assert_eq!(back.bindings[1].argument, exit.bindings[0].argument);
    let f = fixture(
        "fn @loop(%done: bv1) -> () {
        entry: jump head
        head: br_if %done, exit, body
        body: barrier[1]
            jump head
        exit: ret
    }",
    )?;
    assert!(
        f.display_program()
            .nodes()
            .iter()
            .any(|n| n.kind == D::Loop { header: BlockId(1), form: LoopForm::While { enter: edge(1, 1) } })
    );
    Ok(())
}

const SWITCH: &str = "fn @switch(%key: bv32, %x: bv64, %y: bv64) -> bv64 {
        entry: %first: bv1 = ne %key, 1:bv32
            br_if %first, next, join(%x)
        next: %second: bv1 = eq %key, 2:bv32
            br_if %second, join(%y), fallback
        fallback: jump join(7:bv64)
        join(%out: bv64): ret %out
    }";

#[test]
fn switch_uses_original_match_polarities_and_one_return_corridor() -> Test {
    let mut f = fixture(SWITCH)?;
    let p = f.display_program();
    let switch = p.children(p.root()).find(|(_, n)| matches!(n.kind, D::Switch { .. })).ok_or("switch")?.0;
    let arms: Vec<_> = p
        .children(switch)
        .filter_map(|(_, n)| {
            if let D::Case { matched, key, .. } = n.kind {
                Some((matched, Some(key)))
            } else if let D::Default(id) = n.kind {
                Some((id, None))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(arms, [(edge(0, 1), Some(1)), (edge(1, 0), Some(2)), (edge(1, 1), None)]);
    let join = BlockId(3);
    assert_eq!(p.return_join(join), Some(join));
    assert_eq!(p.nodes().iter().filter(|n| n.kind.site() == Some(Site::Term(join))).count(), 1);
    assert_eq!(
        p.site(Site::Term(join)).ok_or("join")?.disposition,
        PlanDisposition::Summarized(SummaryKind::ReturnJoin)
    );
    assert!(p.children(p.root()).any(|(_, n)| n.kind == D::ReturnJoin { entry: join, exit: join }));
    let D::Switch { selector, context } = p.nodes()[switch.0].kind else { panic!("switch") };
    let bad = ExprId(usize::MAX);
    for kind in [D::Switch { selector: bad, context }, D::Switch { selector, context: Some(bad) }] {
        f.display.nodes[switch.0].kind = kind;
        reject(&f, "unknown switch expression");
    }
    Ok(())
}

#[test]
fn switch_arm_contents_cannot_slide_out_before_the_next_case_or_close() -> Test {
    let mut f = fixture(SWITCH)?;
    for default in [false, true] {
        let arm = f
            .display
            .nodes
            .iter()
            .position(|n| {
                if default { matches!(n.kind, D::Default(_)) } else { matches!(n.kind, D::Case { .. }) }
            })
            .ok_or("switch arm")?;
        let end = f.display.nodes[arm].end;
        assert!(end > arm + 1);
        // Detach the arm's children into the surrounding switch without
        // moving any nodes or changing the switch's own closing position.
        f.display.nodes[arm].end = arm + 1;
        reject(&f, "display scope boundary");
        f.display.nodes[arm].end = end;
    }
    Ok(())
}

#[test]
fn switch_cannot_change_a_key_or_context_in_both_arenas() -> Test {
    let mut f = fixture(SWITCH)?;
    let recipe = f.display.site(Site::Term(ENTRY)).ok_or("case")?;
    let (owner, statement) = (recipe.owner, recipe.statement);
    let D::Case { matched, context: None, key: 1 } = f.display.nodes[owner.0].kind else {
        panic!("first switch arm")
    };
    for (context, key) in [(None, 42), (Some(7), 1)] {
        f.display.nodes[owner.0].kind = D::Case { matched, context, key };
        let NodeKind::Transfer { kind, .. } = &mut f.nodes[statement.0].kind else { panic!("transfer") };
        *kind = TransferKind::Case { context, key };
        reject(&f, "reordered display control or effect: Case");
    }
    Ok(())
}

#[test]
fn same_width_alias_cannot_hide_a_definition() -> Test {
    let mut f = fixture(
        "fn @alias(%x: bv32, %other: bv32) -> bv32 {
        entry: %sum: bv32 = add %x, 7:bv32
            ret %sum
    }",
    )?;
    let add = f.display.site(Site::Inst(ENTRY, 0)).ok_or("add")?;
    let NodeKind::Statement { results, .. } = &f.nodes[add.statement.0].kind else { panic!("add") };
    let sum = results[0];
    assert_eq!(f.definition_recipe(sum), Some(add));
    Arc::make_mut(&mut f.display.projection).aliases.insert(sum, ExprId(1));
    assert!(f.definition_recipe(sum).is_none());
    reject(&f, "aliases");
    Ok(())
}

#[test]
fn swapped_parallel_parameters_must_stay_live() -> Test {
    let mut f = fixture(PARALLEL)?;
    let end = f.block(BlockId(1)).ok_or("end")?;
    let NodeKind::Block { parameters, .. } = &f.nodes[end.0].kind else { panic!("end") };
    assert_eq!(parameters.len(), 2);
    assert!(parameters.iter().all(|&id| f.display.live_parameter(id)));
    Arc::make_mut(&mut f.display.projection).live_params = Box::new([]);
    reject(&f, "live parameters");
    Ok(())
}

#[test]
fn carry_and_overflow_result_counts_follow_the_plan_in_both_directions() -> Test {
    for op in ["adc", "sbb"] {
        for (ty, ret, planned, forged) in
            [("(bv32, bv1, bv1)", "%sum, %c, %of", 3, 1), ("bv32", "%sum", 1, 3)]
        {
            let mut f = fixture(&format!(
                "fn @flags(%x: bv32, %y: bv32) -> {ty} {{
                entry: %sum: bv32, %c: bv1, %of: bv1 = {op} %x, %y, 0:bv1
                    ret {ret}
            }}"
            ))?;
            let id = f.display.recipe_id(Site::Inst(ENTRY, 0)).ok_or("arithmetic")?;
            assert_eq!(f.display.recipes[id.0].result_count, planned);
            f.display.recipes[id.0].result_count = forged;
            reject(&f, "invalid recovery recipe");
        }
    }
    Ok(())
}

#[test]
fn same_target_branch_preserves_simultaneous_swaps_across_edits_and_cuts() -> Test {
    let mut f = fixture(PARALLEL)?;
    let subject = f.subject().clone();
    let branch = f.provenance().statement(Site::Term(ENTRY)).ok_or("branch")?;
    let expected = fixture(PARALLEL)?;
    f.invert_conditional(branch)?;
    f.rename("named")?;
    f.set_node_comment(branch, Some("do not elide".into()))?;
    f.annotate_proof(ProofAnnotation {
        subject: subject.clone(),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, vec![]),
        note: "descriptive only".into(),
    })?;
    assert_eq!(f.subject(), &subject);
    assert_eq!(f.proof_status(), &ProofStatus::Unattempted);
    let p = f.display_program();
    assert_eq!(p, expected.display_program());
    assert_eq!(p.policy().proof_completeness, ProofCompleteness::Unknown);
    let ids = p.outgoing(ENTRY).ok_or("branch")?;
    assert_eq!(ids, [edge(0, 0), edge(0, 1)]);
    let cut = f.zoom([BlockId(1)])?;
    let boundary = &cut.omitted().ok_or("entry omitted")?.boundary;
    for (&id, args) in ids.iter().zip([[ValueId(0), ValueId(1)], [ValueId(1), ValueId(0)]]) {
        let transfer = f.edge(id).ok_or("arm")?;
        assert!(std::ptr::eq(transfer, boundary[id.ordinal].edge));
        assert_eq!(transfer.target, BlockId(1));
        let params = &f.body().function().blocks[1].params;
        assert_eq!(transfer.bindings.len(), 2);
        for (i, bind) in transfer.bindings.iter().enumerate() {
            assert_eq!(bind.parameter, params[i].id);
            assert_eq!(f.expression(bind.argument).and_then(|e| e.value()), Some(args[i]));
        }
    }
    DecompVerifier::verify_zoom(&cut)?;
    Ok(())
}

#[test]
fn guard_snapshot_owns_commits_callback_and_fault_exit_in_order() -> Test {
    let f = fixture(
        "fn @guard(%ok: bv1, %sticky: bv1) -> () {
        entry: br_if %ok, success, fault
        fault: write_reg[17, bv1] %sticky
            trap[2]
            trap_exit[2]
        success: ret
    }",
    )?;
    let p = f.display_program();
    let owner = p.site(Site::Term(ENTRY)).ok_or("guard")?;
    let Recovery::Guard(g) = &owner.recovery else { panic!("guard") };
    assert_eq!((g.fault, g.success), (edge(0, 1), edge(0, 0)));
    let fault = BlockId(1);
    assert_eq!(g.callback, Some(Site::Inst(fault, 1)));
    assert!(!g.resumes);
    let snapshot = p.children(owner.owner).next().ok_or("snapshot")?;
    assert_eq!(snapshot.1.kind, D::Sequence(Sequence::Snapshot(g.fault)));
    let sites: Vec<_> = p.children(snapshot.0).filter_map(|(_, n)| n.kind.site()).collect();
    assert_eq!(sites, [Site::Inst(fault, 0), Site::Inst(fault, 1), Site::Term(fault)]);
    Ok(())
}

#[test]
fn resuming_guard_keeps_distinct_edges_with_equal_literal_arguments() -> Test {
    let f = fixture(
        "fn @resume() -> bv32 {
        entry:
            write_reg[17, bv1] 1:bv1
            br_if 1:bv1, success(7:bv32), fault
        fault:
            trap[2]
            jump success(7:bv32)
        success(%arg: bv32): ret %arg
    }",
    )?;
    let row = f.display_program().site(Site::Term(ENTRY)).ok_or("guard")?;
    let Recovery::Guard(g) = &row.recovery else { panic!("guard") };
    assert!(g.resumes);
    assert_eq!(g.success, edge(0, 0));
    assert_eq!(g.callback, Some(Site::Inst(BlockId(1), 0)));
    let bypass = f.edge(g.success).ok_or("bypass")?;
    let resume = f.edge(edge(1, 0)).ok_or("resume")?;
    assert!(!std::ptr::eq(bypass, resume));
    assert_eq!(bypass.target, resume.target);
    let literal = |id| f.expression(id).map(|e| &e.kind);
    assert_eq!(literal(bypass.bindings[0].argument), literal(resume.bindings[0].argument));
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn recipe_dag_keeps_literals_memory_dispatch_and_fp_policy() -> Test {
    let mut f = fixture("fn @dispatch(%p: bv64, %lhs: bv32, %rhs: bv32) -> () {
        entry: %a: bv64 = add %p, 8:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %a
            %slot: bv64 = add %v, 24:bv64
            %dst: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %dst, retblock
        retblock:
            %res: bv32, %fl: bv5 = fadd[f32, daz=off, ftz=off, nan=first_negative, tininess=after, trap_subnormal=off] %lhs, %rhs, 0:bv3
            write_mem[bv32, be, align=4] %p, %res
            ret
    }")?;
    let p = f.display_program();
    let Recovery::Call(c) = &p.site(Site::Term(ENTRY)).ok_or("call")?.recovery else { panic!("call") };
    let d = c.dispatch.as_ref().ok_or("receiver dispatch")?;
    assert_eq!((d.vptr, d.offset), (Some(8), 24));
    assert_eq!(f.expression(d.base).and_then(|e| e.value()), Some(ValueId(0)));
    let store = p.site(Site::Inst(BlockId(1), 1)).ok_or("store")?;
    let Recovery::Memory(m) = &store.recovery else { panic!("memory") };
    assert_eq!((m.access.width, m.access.endian, m.access.align), (Width::B32, Endian::Big, 4));
    let NodeKind::Statement { operands, .. } = &f.nodes()[store.statement.0].kind else { panic!("store") };
    let fp = f.definition_recipe(operands[1]).ok_or("FP definition")?;
    let Some(Op::Fp(op)) = f.operation(fp.statement) else { panic!("FP") };
    assert_eq!(fp.recovery, Recovery::FloatingPoint(op.policy));
    let NodeKind::Statement { operands, results, .. } = &f.nodes()[fp.statement.0].kind else {
        panic!("FP node")
    };
    assert_eq!(results.len(), 2);
    assert!(
        matches!(&f.expressions()[operands[2].0].kind, crate::pseudo::ExprKind::Literal(b) if b.low_u64() == 0 && b.width().bits() == 3)
    );
    let base = d.base;
    corrupt(&mut f, Site::Term(ENTRY), |r| call(r).dispatch.as_mut().expect("dispatch").offset += 8);
    for form in [AddressForm::Local(-4), AddressForm::Stack(-4), AddressForm::Field { base, offset: 8 }] {
        corrupt(&mut f, Site::Inst(BlockId(1), 1), |r| {
            let Recovery::Memory(m) = r else { panic!("memory") };
            Arc::make_mut(m).form = form;
        });
    }
    Ok(())
}

fn unsupported() -> Result<DecompFunc, Box<dyn std::error::Error>> {
    let entry = Address { pc: 0x1000, context: ContextId(0) };
    let addr = |mode| Address { pc: 0x1010, context: ContextId(mode) };
    let body = parse("fn @missing() -> () { entry: trap[unimplemented]\ntrap_exit[unimplemented] }")?;
    let mut source = Provenance::new();
    for (site, mode) in [(Site::Inst(ENTRY, 0), 2), (Site::Term(ENTRY), 7)] {
        source.insert(site, Arc::from([SourceInst { address: addr(mode), bytes: Box::new([0xab]) }]));
    }
    let mut discovery = Discovery::default();
    discovery.insert_standalone(entry, body, source)?;
    discovery.graph.diagnostics.push(Diagnostic {
        function: entry,
        source: addr(2),
        target: None,
        kind: DiagnosticKind::UnsupportedInstruction,
    });
    standalone(&discovery, entry)
}

fn standalone(discovery: &Discovery, entry: Address) -> Result<DecompFunc, Box<dyn std::error::Error>> {
    let module = PreparedModule::canonical_entry(discovery, entry)?;
    let abi = &arch_common::abi::SYSV;
    let frame = FrameContract::StrictFlatMemory;
    let bytes = [0x42; 256];
    let readonly = [(0x2000, bytes.as_slice())];
    let analysis = module.analyze(abi, 100_000, frame, &readonly)?;
    let input = Input {
        module: "synthetic",
        isa: "x86",
        abi_name: abi.name,
        abi,
        image: Image {
            origin: "test",
            digest: None,
            mappings: &[],
            readonly: &readonly,
            readonly_contract: ReadonlyContract::Supplied,
            placement: ir_index::ImagePlacement::Unmapped,
        },
        discovery,
        view: IrView::Canonical,
        functions: &module,
        provenance: &module,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: Limits::default(),
        supplements: Supplements::default(),
    };
    let owner = &module.bodies[&entry];
    let refs = Arc::strong_count(owner);
    let f = decompile_report(&input, entry, &PseudoOptions::default(), None)?;
    assert!(std::ptr::eq(f.body(), owner.as_ref()));
    assert_eq!(Arc::strong_count(owner), refs + 1);
    Ok(f)
}

#[test]
fn discovery_diagnostics_need_not_be_a_prefix_of_the_schedule_for_text() -> Test {
    let mut f = unsupported()?;
    // Exercise both discovery and synthesized diagnostics at the same PC.
    // The full verifier separately checks the canonical order at admission.
    DecompVerifier::verify(&f)?;
    f.display.diagnostics.swap(0, 1);
    let text = f.render();
    for mode in [2, 7] {
        assert_eq!(text.matches(&format!("UnsupportedInstruction at 0x1010/ctx{mode}")).count(), 1, "{text}");
    }
    Ok(())
}

#[test]
fn unsupported_diagnostics_outlive_image_and_keep_same_pc_distinct_contexts() -> Test {
    fn owned<T: 'static + Send + Sync>() {}
    owned::<DisplayProgram>();
    owned::<DecompFunc>();
    let f = unsupported()?;
    let p = f.display_program();
    assert!(f.strict());
    assert_eq!(
        p.nodes()
            .iter()
            .filter_map(|n| if let D::Verbatim(s) = n.kind { Some(s) } else { None })
            .collect::<Vec<_>>(),
        [Site::Inst(ENTRY, 0), Site::Term(ENTRY)]
    );
    assert_eq!(f.diagnostics().len(), 1); // The v2 discovery view is unchanged.
    assert_eq!(p.diagnostics().len(), 2);
    for (i, mode) in [2, 7].into_iter().enumerate() {
        let d = &p.diagnostics()[i];
        assert_eq!(d.source, Address { pc: 0x1010, context: ContextId(mode) });
        assert_eq!(d.kind, DiagnosticKind::UnsupportedInstruction);
        assert_eq!(
            p.addresses(if i == 0 { Site::Inst(ENTRY, 0) } else { Site::Term(ENTRY) }),
            Some([d.source].as_slice())
        );
    }
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn lost_context_reason_or_fallback_fails_verification() -> Test {
    let mut f = unsupported()?;
    f.display.pcs[0].context = ContextId(7);
    reject(&f, "PC or context");
    f.display.pcs[0].context = ContextId(2);
    f.display.diagnostics[0].source.context = ContextId(7);
    reject(&f, "diagnostic");
    f.display.diagnostics[0] = f.diagnostics[0].clone();
    f.display.diagnostics[1].kind = DiagnosticKind::Unavailable;
    reject(&f, "UnsupportedInstruction");
    f.display.diagnostics.pop();
    reject(&f, "UnsupportedInstruction");
    Ok(())
}

#[test]
fn predicate_operands_operator_signedness_and_ieee_unordered_bit_are_exact() -> Test {
    let mut f = fixture(
        "fn @cmp(%x: bv32, %y: bv32) -> bv32 {
        entry: %ok: bv1 = eq %x, %y
            br_if %ok, yes, no
        yes: ret %x
        no: ret %y
    }",
    )?;
    let term = Site::Term(ENTRY);
    for change in 0..4 {
        corrupt(&mut f, term, |r| {
            let Recovery::Predicate(Predicate::Integer { lhs, rhs, operator, signed, test }) = r else {
                panic!("integer predicate")
            };
            assert_eq!(*operator, "==");
            match change {
                0 => *operator = "!=",
                1 => std::mem::swap(lhs, rhs),
                2 => *signed = !*signed,
                _ => *test = !*test,
            }
        });
    }
    corrupt(&mut f, term, |r| *r = Recovery::Original);
    let mut f = fixture(
        "fn @fp(%a: bv32, %b: bv32) -> bv32 {
        entry: %u: bv1, %fu: bv5 = funordered[f32, ieee] %a, %b, 0:bv3
            %lt: bv1, %fl: bv5 = flt[f32, ieee] %a, %b, 0:bv3
            %c: bv1 = or %lt, %u
            br_if %c, yes, no
        yes: ret %a
        no: ret %b
    }",
    )?;
    corrupt(&mut f, term, |r| {
        let Recovery::Predicate(Predicate::Float { mask, .. }) = r else { panic!("IEEE predicate") };
        assert_eq!(*mask, 0b1001);
        *mask ^= 0b1000;
    });
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn rewrite_coefficients_operands_extensions_displacements_and_literals_are_exact() -> Test {
    let mut f = fixture(
        "fn @scale(%x: bv32, %y: bv32) -> (bv32, bv32, bv32, bv64) {
        entry: %shift: bv32 = shl %x, 2:bv32
            %sum: bv32 = add %x, %shift
            %hi: bv32 = shl %y, 16:bv32
            %signed: bv32 = ashr %hi, 16:bv32
            %inner: bv32 = add %x, 5:bv32
            %off: bv32 = add %inner, 6:bv32
            %wide: bv64 = sext[bv64] 0xfffffff0:bv32
            %literal: bv64 = add %wide, 3:bv64
            ret %sum, %signed, %off, %literal
    }",
    )?;
    let inst = |i| Site::Inst(ENTRY, i);
    corrupt(&mut f, inst(1), |r| {
        let Rewrite::Multiply(_, factor) = rewrite(r) else { panic!("multiply") };
        assert_eq!(factor.low_u64(), 5);
        *factor = Bits::from_u64(Width::B32, 3);
    });
    corrupt(&mut f, inst(1), |r| {
        let Rewrite::Multiply(base, _) = rewrite(r) else { panic!("multiply") };
        *base = ExprId(1);
    });
    corrupt(&mut f, inst(3), |r| {
        let Rewrite::Extend { signed, .. } = rewrite(r) else { panic!("extend") };
        *signed = !*signed;
    });
    corrupt(&mut f, inst(5), |r| {
        let Rewrite::Offset { delta, .. } = rewrite(r) else { panic!("offset") };
        *delta = Bits::from_u64(Width::B32, 12);
    });
    corrupt(&mut f, inst(7), |r| {
        let Rewrite::Literal(literal) = rewrite(r) else { panic!("literal") };
        *literal = Bits::from_u64(Width::B64, 13);
    });
    Ok(())
}

#[test]
fn machine_return_lanes_and_entry_capture_cannot_be_substituted() -> Test {
    let mut f = fixture_in_frame(
        "fn @ret(%other: bv64) -> () {
        entry: %arg: bv64 = read_reg[7, bv64]
            %sp: bv64 = read_reg[4, bv64]
            %addr: bv64 = read_mem[bv64, le, align=1] %sp
            %pop: bv64 = add %sp, 8:bv64
            write_reg[4, bv64] %pop
            write_reg[0, bv64] %arg
            indirect_jump 0:bv32, %addr
    }",
        PseudoOptions::default(),
        FrameContract::AbiPrivateLocals,
    )?;
    corrupt(&mut f, Site::Inst(ENTRY, 0), |r| {
        let Recovery::Capture { entry, .. } = r else { panic!("entry capture") };
        assert_eq!(*entry, Some(RegId(7)));
        *entry = Some(RegId(6));
    });
    corrupt(&mut f, Site::Inst(ENTRY, 0), |r| {
        *r = Recovery::Capture { entry: None, stack: Some(0) };
    });
    corrupt(&mut f, Site::Term(ENTRY), |r| {
        let Recovery::Return(lanes) = r else { panic!("machine return") };
        assert!(matches!(lanes.as_ref(), [ReturnLane::Value(_)]));
        Arc::make_mut(lanes)[0] = ReturnLane::Value(ExprId(0));
    });
    corrupt(&mut f, Site::Term(ENTRY), |r| *r = Recovery::Return(Arc::from([])));
    Ok(())
}

#[test]
fn retained_call_requires_real_sp_push_and_exact_abi_evidence() -> Test {
    let entry = Address { pc: 0x1000, context: ContextId(0) };
    let body = parse(
        "fn @push() -> () {
        entry: %sp: bv64 = read_reg[4, bv64]
            %next: bv64 = sub %sp, 8:bv64
            write_mem[bv64, le, align=1] %next, 0x1005:bv64
            write_reg[4, bv64] %next
            write_reg[7, bv64] %next
            write_reg[16, bv64] 0x2000:bv64
            call 0:bv32, 0x2000:bv64, done
        done: ret
    }",
    )?;
    let mut source = Provenance::new();
    let term = Site::Term(ENTRY);
    for site in [Site::Inst(ENTRY, 2), Site::Inst(ENTRY, 3), term] {
        source.insert(
            site,
            Arc::from([SourceInst { address: entry, bytes: Box::new([0xe8, 0xfb, 0xf, 0, 0]) }]),
        );
    }
    let mut discovery = Discovery::default();
    discovery.insert_standalone(entry, body, source)?;
    let mut f = standalone(&discovery, entry)?;
    corrupt(&mut f, term, |r| {
        let c = call(r);
        let push = c.push.as_mut().expect("retained call push");
        assert_eq!(push.sp_write, Site::Inst(ENTRY, 3));
        std::mem::swap(&mut push.sp_write, &mut c.commits[0]);
    });
    corrupt(&mut f, term, |r| call(r).push.as_mut().expect("push").return_pc += 1);
    corrupt(&mut f, term, |r| call(r).target.as_mut().expect("direct").context = ContextId(7));
    corrupt(&mut f, term, |r| {
        let c = call(r);
        c.known = !c.known;
    });
    corrupt(&mut f, term, |r| call(r).arguments[0].entry = Some(RegId(6)));
    corrupt(&mut f, term, |r| call(r).results = Box::new([RegId(0)]));
    corrupt(&mut f, term, |r| call(r).stack = Some((ExprId(0), -8)));
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn return_join_requires_a_complete_proved_fallthrough_corridor() -> Test {
    let mut f = fixture_in_frame(
        "fn @corridor(%c: bv1, %a: bv64, %b: bv64) -> bv64 {
        entry: %sp: bv64 = read_reg[4, bv64]
            %low: bv64 = and %sp, 7:bv64
            %aligned: bv1 = eq %low, 0:bv64
            br_if %c, left, right
        left: jump join(%a)
        right: jump join(%b)
        join(%out: bv64): br_if %aligned, check, bad
        bad: trap_exit[2]
        check: br_if %aligned, exit, fault
        fault: trap_exit[2]
        exit: ret %out
    }",
        PseudoOptions::default(),
        FrameContract::AbiPrivateLocals,
    )?;
    let join = BlockId(3);
    let exit = BlockId(7);
    assert_eq!(f.display.return_join(join), Some(exit));
    let corridor = f
        .display
        .nodes
        .iter()
        .position(|n| n.kind == D::ReturnJoin { entry: join, exit })
        .ok_or("return corridor")?;
    let guards: Vec<_> = f
        .display
        .children(DisplayId(corridor))
        .filter_map(|(id, n)| matches!(n.kind, D::Guard { goto_success: false, .. }).then_some(id.0))
        .collect();
    assert_eq!(guards.len(), 2);
    for i in guards {
        let D::Guard { fault, .. } = f.display.nodes[i].kind else { panic!("guard") };
        f.display.nodes[i].kind = D::Guard { fault, goto_success: true };
        reject(&f, "return corridor");
        f.display.nodes[i].kind = D::Guard { fault, goto_success: false };
    }
    for i in [0, 5, 7] {
        f.display.blocks[i].return_join = Some(exit);
        reject(&f, "return join");
        f.display.blocks[i].return_join = None;
    }
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn zoom_requires_exact_external_values_for_sites_and_both_cut_directions() -> Test {
    let f = fixture(
        "fn @cut(%x: bv32, %y: bv32, %c: bv1, %unused: bv32) -> bv32 {
        entry: %rhs: bv32 = add %x, 1:bv32
            jump visible(%rhs)
        visible(%in: bv32): %sum: bv32 = add %in, %y
            br_if %c, end(%x), end(%sum)
        end(%result: bv32): ret %result
    }",
    )?;
    let mut z = f.zoom([BlockId(1)])?;
    // %x only on outgoing RHS, %y only in add, %c only on the transfer,
    // %rhs only on the incoming cut. The destination parameter is local.
    let rhs = f.edge(edge(0, 0)).ok_or("incoming")?.bindings[0].argument;
    let expected = [ExprId(0), ExprId(1), ExprId(2), rhs];
    assert_eq!(z.external_defs(), expected);
    DecompVerifier::verify_zoom(&z)?;
    for i in 0..expected.len() {
        let dropped = z.external_defs.remove(i);
        assert!(DecompVerifier::verify_zoom(&z).expect_err("missing definition").contains("external"));
        z.external_defs.insert(i, dropped);
    }
    z.external_defs.insert(3, ExprId(3));
    assert!(DecompVerifier::verify_zoom(&z).expect_err("unused input").contains("external"));
    let mut all = f.zoom([ENTRY, BlockId(1), BlockId(2)])?;
    DecompVerifier::verify_zoom(&all)?;
    all.external_defs.push(rhs);
    assert!(DecompVerifier::verify_zoom(&all).expect_err("internal definition").contains("external"));
    let pair = f.zoom([BlockId(1), BlockId(2)])?;
    assert_eq!(pair.external_defs(), expected);
    DecompVerifier::verify_zoom(&pair)?;
    Ok(())
}

#[test]
fn verifier_rejects_duplicate_dropped_and_reordered_effect_owners() -> Test {
    let mut f = fixture(
        "fn @effects(%p: bv64, %x: bv32) -> () {
        entry: write_mem[bv32, le, align=1] %p, %x
            device_write[3, bv32] %x
            barrier[1]
            call 0:bv32, 0x2000:bv64, done
        done: trap[2]
            trap_exit[2]
    }",
    )?;
    let store = f.display.site(Site::Inst(ENTRY, 0)).ok_or("store")?.owner.0;
    let device = f.display.site(Site::Inst(ENTRY, 1)).ok_or("device")?.owner.0;
    let a = (f.display.nodes[store].kind, f.display.nodes[store].recipe);
    let b = (f.display.nodes[device].kind, f.display.nodes[device].recipe);
    (f.display.nodes[device].kind, f.display.nodes[device].recipe) = a;
    reject(&f, "duplicate semantic owner");
    (f.display.nodes[store].kind, f.display.nodes[store].recipe) = b;
    reject(&f, "reordered display effect");
    (f.display.nodes[store].kind, f.display.nodes[store].recipe) = a;
    (f.display.nodes[device].kind, f.display.nodes[device].recipe) = b;
    let barrier = f.display.site(Site::Inst(ENTRY, 2)).ok_or("barrier")?.owner.0;
    f.display.nodes.remove(barrier);
    for n in &mut f.display.nodes {
        if n.end > barrier {
            n.end -= 1;
        }
    }
    reject(&f, "dropped");
    Ok(())
}

#[test]
fn folded_and_summarized_sites_cannot_lose_or_exchange_recipes() -> Test {
    let mut f = fixture(
        "fn @fold(%x: bv32) -> bv32 {
        entry: %y: bv32 = add %x, 1:bv32
            jump done
        done: ret %y
    }",
    )?;
    let term = Site::Term(ENTRY);
    assert_eq!(
        f.display.site(term).ok_or("jump")?.disposition,
        PlanDisposition::Summarized(SummaryKind::StructuredTransfer)
    );
    let mut fold = fixture("fn @fold(%x: bv32) -> bv32 { entry: %y: bv32 = add %x, 1:bv32\n ret %y }")?;
    let source = Site::Inst(ENTRY, 0);
    assert_eq!(fold.display.site(source).ok_or("fold")?.disposition, PlanDisposition::FoldedInto(term));
    for (function, site) in [(&mut f, term), (&mut fold, source)] {
        let owner = function.display.site(site).ok_or("site")?.owner.0;
        function.display.nodes[owner].recipe = None;
        reject(function, "display recipe");
        function.display.nodes[owner].recipe = Some(RecipeId(usize::MAX));
        reject(function, "display recipe");
    }
    Ok(())
}

#[test]
fn verifier_rejects_edge_source_ordinal_polarity_and_argument_corruption() -> Test {
    let mut f = fixture(PARALLEL)?;
    f.display.edges.swap(0, 1);
    reject(&f, "edge source or ordinal");
    f.display.edges.swap(0, 1);
    f.display.edges[1].source = BlockId(1);
    reject(&f, "edge source or ordinal");
    f.display.edges[1].source = ENTRY;
    let branch = f.display.site(Site::Term(ENTRY)).ok_or("branch")?;
    let (owner, node) = (branch.owner, branch.statement);
    f.display.nodes[owner.0].kind = D::Conditional { first: edge(0, 1), structured: false };
    reject(&f, "polarity");
    f.display.nodes[owner.0].kind = D::Conditional { first: edge(0, 0), structured: false };
    let NodeKind::Transfer { edges, .. } = &mut f.nodes[node.0].kind else { panic!("transfer") };
    edges.swap(0, 1);
    reject(&f, "parallel binding");
    let NodeKind::Transfer { edges, .. } = &mut f.nodes[node.0].kind else { panic!("transfer") };
    edges.swap(0, 1);
    edges[0].bindings.swap(0, 1);
    reject(&f, "parallel binding");
    Ok(())
}

#[test]
fn selection_counts_sites_even_if_the_plan_elided_them() -> Test {
    let f = fixture(
        "fn @slice(%x: bv32) -> bv32 {
        entry: %unused: bv32 = sub %x, 1:bv32
            jump next
        next: ret %x
    }",
    )?;
    let unused = Site::Inst(ENTRY, 0);
    let selected = f.zoom([ENTRY])?;
    assert_eq!(
        selected.site_projection(unused),
        Some(SiteProjection::Selected(PlanDisposition::Elided(ElisionReason::UnusedProducer)))
    );
    let mut cut = f.zoom([BlockId(1)])?;
    assert_eq!(cut.site_projection(unused), Some(SiteProjection::OmittedBySelection));
    DecompVerifier::verify_zoom(&cut)?;
    let omitted = cut.omitted.as_mut().ok_or("omitted entry")?;
    assert_eq!(omitted.sites, 2);
    omitted.sites -= 1;
    assert!(
        DecompVerifier::verify_zoom(&cut).expect_err("hidden site must count").contains("selection omission")
    );
    Ok(())
}
