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
        PseudoOptions, SummaryKind, decompile_report, tests::fixture_in_frame,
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

fn edge(source: u32, ordinal: usize) -> EdgeId {
    EdgeId { source: BlockId(source), ordinal }
}

#[test]
fn diamond_sequences_have_one_join_and_exclusive_effects() -> Test {
    let source = "fn @cond(%x: bv32, %y: bv32, %ok: bv1) -> (bv32, bv32) {
        entry: br_if %ok, left, right
        left: barrier[1]
            jump end(%x, %y)
        right: barrier[2]
            jump end(%y, %x)
        end(%a: bv32, %b: bv32): ret %a, %b
    }";
    let f = fixture(source)?;
    let p = f.display_program();
    assert_eq!(p, fixture(source)?.display_program());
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

#[test]
fn switch_uses_original_match_polarities_and_one_return_corridor() -> Test {
    let f = fixture(
        "fn @switch(%key: bv32, %x: bv64, %y: bv64) -> bv64 {
        entry: %first: bv1 = ne %key, 1:bv32
            br_if %first, next, join(%x)
        next: %second: bv1 = eq %key, 2:bv32
            br_if %second, join(%y), fallback
        fallback: jump join(7:bv64)
        join(%out: bv64): ret %out
    }",
    )?;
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
    let f = fixture("fn @dispatch(%p: bv64, %lhs: bv32, %rhs: bv32) -> () {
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
    let Recovery::Call(call) = &p.site(Site::Term(ENTRY)).ok_or("call")?.recovery else { panic!("call") };
    let d = call.dispatch.as_ref().ok_or("receiver dispatch")?;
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
    let module = PreparedModule::canonical_entry(&discovery, entry)?;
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
        discovery: &discovery,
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
