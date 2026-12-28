use super::*;
use ir_core::ast::{Bits, Endian};
use serde_json::Value;
use std::fmt::Write as _;

type Test = Result<(), Box<dyn std::error::Error>>;
const SELECT: &str = "fn @select(%x: bv32, %c: bv1) -> bv32 {
entry:
    %y: bv32 = sub %x, 2:bv32
    br_if %c, left(%x), right(%y)
left(%a: bv32): ret %a
right(%b: bv32): ret %b
}";

#[test]
fn one_analysis_four_hundred_blocks_many_zooms_and_replay() -> Test {
    let mut source =
        String::from("fn @huge(%x: bv32, %c: bv1) -> bv32 { entry: br_if %c, p0, done\n");
    for i in 0..400 {
        writeln!(source, "p{i}: jump p{}", i + 1)?;
    }
    source.push_str(
        "p400: call 0:bv32, 0x3000:bv64, next
        next: jump head(%x)
        head(%a: bv32): br_if %c, latch, done
        latch: jump head(%a)
        done: %y: bv32 = sub %x, 2:bv32
        ret %y }",
    );
    ANALYSIS_RUNS.with(|n| n.set(0));
    let mut f = fixture(&source, PseudoOptions::default())?;
    assert_eq!(f.blocks.len(), 406);
    assert_eq!(ANALYSIS_RUNS.with(|n| n.get()), 1);
    let addr = |n| Address {
        pc: ENTRY.pc + n,
        ..ENTRY
    };
    let folded = Site::Inst(BlockId(405), 0);
    let ret = Site::Term(BlockId(405));
    assert_eq!(
        f.provenance.disposition(folded),
        Some(PlanDisposition::FoldedInto(ret))
    );
    let owners = f.provenance.for_pc(addr(405));
    for site in [folded, ret] {
        assert!(owners.contains(&f.provenance.statement(site).ok_or("site")?));
    }
    assert!(
        f.zoom_at(
            Address {
                context: ContextId(1),
                ..addr(405)
            },
            0
        )
        .is_err()
    );
    for n in [405, 401, 404, 403, 402, 0] {
        let z = f.zoom_at(addr(n), 0)?;
        let summary = z.omitted().ok_or("cut")?;
        assert_eq!(summary.blocks, 405);
        assert!(!summary.boundary.is_empty());
        assert_eq!(z.entry_omitted(), n != 0);
        if matches!(n, 402..=405) {
            assert!(!z.external_defs().is_empty());
        }
        if n == 404 {
            assert!(summary.boundary.iter().any(|e| e.from == BlockId(404)
                && e.edge.target == BlockId(403)
                && e.edge.bindings.len() == 1));
        }
        let json = z.to_json()?;
        let doc: Value = serde_json::from_str(&json)?;
        assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
        let func = &doc["functions"][0];
        assert_eq!(func["proof"]["status"], "Unattempted");
        assert_eq!(func["zoom"]["entry_omitted"], n != 0);
        assert_eq!(func["zoom"]["omitted"]["blocks"], 405);
        assert_eq!(
            func["boundary_edges"].as_array().ok_or("edges")?.len(),
            summary.boundary.len()
        );
        if n == 401 {
            let text = z.render();
            assert!(text.contains("sub_3000(") && text.contains("goto bb402;"), "{text}");
        }
        if n == 404 {
            assert!(z.render().contains(":="));
        }
        for _ in 0..3 {
            let repeat = f.zoom_at(addr(n), 0)?;
            assert_eq!(json, repeat.to_json()?);
            assert_eq!(z.render(), repeat.render());
        }
    }
    let arm = BranchArm::Then;
    let assign = |bit| {
        vec![
            Bits::from_u64(Width::B32, 0),
            Bits::from_u64(Width::B1, bit),
        ]
    };
    assert!(f.disprove_entry_exclusion(arm, assign(0)).is_err());
    assert!(f.disprove_entry_exclusion(arm, vec![]).is_err());
    assert_eq!(f.proof_status(), &ProofStatus::Unattempted);
    f.disprove_entry_exclusion(arm, assign(1))?;
    let ProofStatus::Disproven(w) = f.proof_status() else {
        panic!("no counterexample")
    };
    assert!(w.replay(&f));
    DecompVerifier::verify(&f)?;
    assert!(f.zoom_at(ENTRY, 1)?.to_json()?.contains("Disproven"));
    assert_eq!(ANALYSIS_RUNS.with(|n| n.get()), 1);
    Ok(())
}

#[test]
fn structured_json_holds_both_directions_and_each_parallel_binding() -> Test {
    let f = fixture(LOOP, PseudoOptions::default())?;
    let doc: Value = serde_json::from_str(&f.to_json()?)?;
    assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
    let func = &doc["functions"][0];
    let nodes = func["nodes"].as_array().ok_or("nodes")?;
    let latches = nodes
        .iter()
        .find(|row| row["kind"] == "loop")
        .ok_or("loop")?;
    assert_eq!(latches["latches"], serde_json::json!([2, 3]));
    assert_eq!(nodes.len(), f.walk().count());
    for row in func["provenance"]["sites"].as_array().ok_or("sites")? {
        for node in row["nodes"].as_array().ok_or("owners")? {
            let origins = &nodes[node.as_u64().ok_or("id")? as usize]["origins"];
            assert!(
                origins["sites"]
                    .as_array()
                    .ok_or("origins")?
                    .contains(&row["site"])
            );
        }
    }
    for b in [2, 3] {
        let latch = f
            .provenance
            .statement(Site::Term(BlockId(b)))
            .ok_or("latch")?;
        let binds = nodes[latch.0]["edges"][0]["parallel_bindings"]
            .as_array()
            .ok_or("binds")?;
        assert_eq!(binds.len(), 2);
        assert_ne!(binds[0], binds[1]);
    }
    assert!(
        func["expressions"]
            .as_array()
            .is_some_and(|e| !e.is_empty())
    );
    assert!(func["diagnostics"].is_array());
    Ok(())
}

#[test]
fn live_edit_is_layout_or_local_recovery_not_a_second_lift() -> Test {
    let mut f = fixture(
        SELECT,
        PseudoOptions {
            strict: true,
            ..Default::default()
        },
    )?;
    assert!(f.strict());
    let subject = f.subject().clone();
    let original = f.render();
    let entry = f
        .provenance
        .statement(Site::Term(BlockId(0)))
        .ok_or("entry")?;
    let ret = f
        .provenance
        .statement(Site::Term(BlockId(1)))
        .ok_or("ret")?;
    f.rename("editor")?;
    f.set_comment(Some("one analysis".into()));
    assert!(!f.strict());
    assert_ne!(original, f.render());
    let layout = f.rename_expression(ExprId(0), "count")?;
    assert_eq!(layout.invalidate, Invalidation::Layout);
    assert!(f.rename_expression(ExprId(1), "count").is_err());
    for hint in [
        DisplayHint::Type("Counter".into()),
        DisplayHint::Field("length".into()),
        DisplayHint::Enum("Flags".into()),
    ] {
        let refresh = f.set_display_hint(ExprId(0), Some(hint.clone()))?;
        assert_eq!(refresh.invalidate, Invalidation::Recovery);
        assert!(refresh.nodes.contains(&entry) && refresh.nodes.contains(&ret));
        assert!(f.render().contains(hint.text()));
    }
    assert!(f.toggle_expansion(ExprId(0)).is_err());
    f.toggle_expansion(ExprId(2))?;
    f.set_node_comment(entry, Some("edge pairs".into()))?;
    let before = f.render();
    assert!(before.contains("edge pairs"));
    f.invert_conditional(entry)?;
    assert_ne!(before, f.render());
    assert!(f.invert_conditional(ret).is_err());
    f.invert_conditional(entry)?;
    assert_eq!(before, f.render());
    let block = f.block(BlockId(1)).ok_or("block")?;
    f.toggle_collapse(block)?;
    assert!(f.render().contains("omitted 1 blocks"));
    f.toggle_collapse(block)?;
    assert_eq!(before, f.render());
    assert!(f.toggle_collapse(entry).is_err());
    assert_eq!(&subject, f.subject());
    DecompVerifier::verify(&f)?;
    Ok(())
}

#[test]
fn replayed_disproof_survives_layout_and_proof_accounting_refresh() -> Test {
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    f.disprove_entry_exclusion(
        BranchArm::Then,
        vec![Bits::from_u64(Width::B32, 7), Bits::from_u64(Width::B1, 1)],
    )?;
    let witness = f.proof_status().clone();
    assert_eq!(
        f.refresh(fixture(SELECT, PseudoOptions::default())?)
            .invalidate,
        Invalidation::Layout
    );
    assert_eq!(f.proof_status(), &witness);
    f.rename("still_disproven")?;
    let proofs = std::collections::BTreeMap::from([(
        ENTRY,
        FunctionProofs {
            subject_entry: Some(ENTRY),
            body_id: Some(f.subject.body_id),
            authority: ProofAuthority::sat_smt(
                Some("bounded search".into()),
                ProofCompleteness::Partial,
                vec![],
            ),
            ..Default::default()
        },
    )]);
    let next = fixture(
        SELECT,
        PseudoOptions {
            proofs: Some(&proofs),
            ..Default::default()
        },
    )?;
    assert!(matches!(
        next.proof_status(),
        ProofStatus::Incomplete { .. }
    ));
    assert_eq!(f.refresh(next).invalidate, Invalidation::Accounting);
    assert_eq!(f.name(), "still_disproven");
    assert_eq!(f.proof_status(), &witness);
    DecompVerifier::verify(&f)?;
    assert_eq!(
        f.refresh(fixture(LOOP, PseudoOptions::default())?)
            .invalidate,
        Invalidation::PreparedBody
    );
    assert_eq!(f.proof_status(), &ProofStatus::Unattempted);
    Ok(())
}

#[test]
fn whole_body_status_cannot_outrank_site_receipts() -> Test {
    let mut facts = FunctionProofs {
        subject_entry: Some(ENTRY),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, vec![]),
        site_receipts: vec![SiteReceiptAnnotation {
            call_block: BlockId(0),
            invocation: ENTRY,
            source: ProofSource::SatSmt,
            scope: None,
            observer: "state".into(),
            premises: vec!["aligned".into()],
            completeness: ProofCompleteness::Complete,
            validity: ProofValidity::Conditional,
            guard_status: "guarded".into(),
            termination: "returns".into(),
            reads: "none".into(),
            writes: "none".into(),
            original_used: false,
        }],
        ..Default::default()
    };
    assert_eq!(
        ProofStatus::from_facts(Some(&facts)),
        ProofStatus::Conditional {
            premises: vec!["aligned".into()]
        }
    );
    facts.site_receipts[0].premises.clear();
    facts.site_receipts[0].validity = ProofValidity::Valid;
    assert_eq!(ProofStatus::from_facts(Some(&facts)), ProofStatus::Proved);
    for completeness in [ProofCompleteness::Partial, ProofCompleteness::Unknown] {
        facts.site_receipts[0].completeness = completeness;
        assert!(matches!(
            ProofStatus::from_facts(Some(&facts)),
            ProofStatus::Incomplete { .. }
        ));
    }
    facts.site_receipts[0].completeness = ProofCompleteness::Complete;
    facts.site_receipts[0].validity = ProofValidity::Unverified;
    assert!(matches!(
        ProofStatus::from_facts(Some(&facts)),
        ProofStatus::Incomplete { .. }
    ));
    facts.site_receipts[0].validity = ProofValidity::Valid;
    facts.site_receipts[0].source = ProofSource::External;
    assert!(matches!(
        ProofStatus::from_facts(Some(&facts)),
        ProofStatus::Incomplete { .. }
    ));
    Ok(())
}

#[test]
fn refresh_separates_verified_accounting_cfg_and_image_replacement() -> Test {
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    let value = f.body().function().blocks[0].insts[0].results[0].id;
    let mut facts = FunctionProofs {
        subject_entry: Some(ENTRY),
        body_id: Some(f.body().id()),
        authority: ProofAuthority::sat_smt(
            Some("budget".into()),
            ProofCompleteness::Partial,
            vec![],
        ),
        ..Default::default()
    };
    assert_eq!(ProofStatus::from_facts(Some(&facts)).label(), "Incomplete");
    facts.constants.insert(value, Bits::from_u64(Width::B32, 0));
    facts.authority = ProofAuthority::sat_smt(None, ProofCompleteness::Complete, vec![]);
    assert_eq!(ProofStatus::from_facts(Some(&facts)), ProofStatus::Proved);
    let proofs = std::collections::BTreeMap::from([(ENTRY, facts.clone())]);
    let next = fixture(
        SELECT,
        PseudoOptions {
            proofs: Some(&proofs),
            ..Default::default()
        },
    )?;
    f.rename("keep_me")?;
    let refresh = f.refresh(next);
    assert_eq!(refresh.invalidate, Invalidation::Accounting);
    assert!(
        refresh.nodes.contains(
            &f.provenance
                .statement(Site::Term(BlockId(0)))
                .ok_or("use")?
        )
    );
    assert_eq!(f.name(), "keep_me");
    facts.authority =
        ProofAuthority::sat_smt(None, ProofCompleteness::Complete, vec!["aligned".into()]);
    assert!(
        matches!(ProofStatus::from_facts(Some(&facts)),ProofStatus::Conditional{premises} if premises==["aligned"])
    );
    let old = f.subject.clone();
    assert_eq!(
        f.refresh(fixture(LOOP, PseudoOptions::default())?)
            .invalidate,
        Invalidation::PreparedBody
    );
    assert_ne!(old.body_id, f.subject.body_id);
    assert_ne!(f.name(), "keep_me");
    let mut patched = fixture(LOOP, PseudoOptions::default())?;
    let DecompSource::Image { digest, .. } = &mut patched.subject.source else {
        panic!("image")
    };
    *digest = "revision".into();
    assert_eq!(f.refresh(patched).invalidate, Invalidation::SemanticSubject);
    Ok(())
}

#[test]
fn verifier_rejects_duplicate_owner_cycle_and_reordered_effects() -> Test {
    let mut f = fixture(LOOP, PseudoOptions::default())?;
    let region = f
        .walk()
        .find_map(|(id, node)| matches!(node.kind, NodeKind::Loop { .. }).then_some(id))
        .ok_or("loop")?;
    f.nodes[region.0].children.push(region);
    rejected(&f, "ownership");
    f.nodes[region.0].children.pop();
    f.nodes[f.root.0].children.push(region);
    rejected(&f, "ownership");
    let mut f = fixture(
        "fn @two() -> () { entry: barrier[1]\nbarrier[2]\nret }",
        PseudoOptions::default(),
    )?;
    let block = f.block(BlockId(0)).ok_or("entry")?;
    f.nodes[block.0].children.swap(0, 1);
    rejected(&f, "reordered");
    f.nodes[block.0].children.remove(0);
    rejected(&f, "missing or duplicated");
    Ok(())
}

#[test]
fn verifier_rejects_forged_symmetric_links_missing_edge_and_wrong_operand() -> Test {
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    f.provenance.origins[f.root.0].pcs.push(ENTRY);
    f.provenance
        .pcs
        .get_mut(&ENTRY)
        .ok_or("pc")?
        .insert(0, f.root);
    rejected(&f, "fabricated");
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    let def = f
        .provenance
        .statement(Site::Inst(BlockId(0), 0))
        .ok_or("definition")?;
    let NodeKind::Statement { operands, .. } = &mut f.nodes[def.0].kind else {
        panic!("statement")
    };
    operands[0] = ExprId(1);
    rejected(&f, "operand mismatch");
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    f.predecessors[1].clear();
    rejected(&f, "predecessor");
    f.predecessors[1].push(BlockId(0));
    let term = f
        .provenance
        .statement(Site::Term(BlockId(0)))
        .ok_or("branch")?;
    let NodeKind::Transfer { edges, .. } = &mut f.nodes[term.0].kind else {
        panic!("transfer")
    };
    edges.pop();
    rejected(&f, "edge");
    Ok(())
}

#[test]
fn verifier_rejects_proof_relabels_and_invented_status() -> Test {
    let mut f = fixture(SELECT, PseudoOptions::default())?;
    let mut stale = f.subject.clone();
    stale.assume_aligned_loads = true;
    let mut other = f.subject.clone();
    other.readonly_contract = ReadonlyContract::LoadBound;
    for subject in [stale, other] {
        let annotation = ProofAnnotation {
            subject,
            authority: ProofAuthority::default(),
            note: "wrong context".into(),
        };
        assert!(f.annotate_proof(annotation.clone()).is_err());
        f.proof = Some(annotation);
        rejected(&f, "proof subject");
        f.proof = None;
    }
    let original = f.subject.clone();
    f.subject.assume_aligned_loads = true;
    rejected(&f, "policy mismatch");
    f.subject = original.clone();
    f.subject.mxcsr = ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
    rejected(&f, "policy mismatch");
    f.subject = original.clone();
    f.subject.readonly_contract = ReadonlyContract::LoadBound;
    rejected(&f, "policy mismatch");
    f.subject = original;
    f.status = ProofStatus::Proved;
    rejected(&f, "unwitnessed proof");
    Ok(())
}

#[test]
fn overlay_bit_significance_depends_on_guest_endian_not_host_order() -> Test {
    use ir_index::overlay::{Overlay, OverlayProvenance, StructDef, StructField};
    let mut overlay = Overlay::new(&"01".repeat(20))?;
    let field = |offset, name: &str| StructField {
        offset,
        width: 16,
        name: name.into(),
        type_hint: None,
        enum_ref: None,
        comment: None,
        provenance: OverlayProvenance::Analyst,
    };
    overlay.structs.insert(
        "Pair".into(),
        StructDef {
            size: None,
            fields: vec![field(0, "first"), field(2, "last")],
        },
    );
    for (endian, expected) in [
        (Endian::Little, ["first", "last"]),
        (Endian::Big, ["last", "first"]),
    ] {
        let Some(FieldMatch::Overlapping { candidates, .. }) =
            overlay.struct_access("Pair", 0, 32, endian)
        else {
            panic!("pair")
        };
        assert_eq!(
            candidates.iter().map(|c| c.name).collect::<Vec<_>>(),
            expected
        );
        assert!(
            matches!(overlay.struct_access("Pair",0,16,endian),Some(FieldMatch::Exact(field)) if field.name=="first")
        );
    }
    Ok(())
}
